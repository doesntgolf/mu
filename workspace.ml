(* The workspace: a structure editor for Mu programs, in the browser.

   The program is a tree, which is checked and drawn from its shape. In
   normal mode, a cursor moves between nodes. In editing mode, a cell of raw
   text sits in place of a node, or before or after it, and as each token
   typed in it is finished, the cell's text is read there, framed by what
   the place needs, with whatever it's missing filled in, like the holes and
   closing tokens of a construct, and the cell moves on into the next hole.
   A cell before a node wraps it in what's typed. *)
open Js_of_ocaml
open Bootstrap

let doc = Dom_html.document

(* The prelude, or if it doesn't load, an empty one and why *)
let prelude, prelude_error =
  match load_prelude Prelude.source with
  | Ok prelude -> prelude, ""
  | Error msg -> {vars = []; env = []}, msg

let ( let* ) = Option.bind

type path = int list

let split path =
  match List.rev path with
  | i :: rest -> Some (List.rev rest, i)
  | [] -> None

(* The nodes of a program as the editor sees them: its expressions, patterns
   and types, and the parts of constructs that hold them, which are items of
   a list or rows the editor can rearrange *)
type ('e, 'p) node =
  | E of 'e
  | P of 'p
  | T of Annot.t
  | Entry of string option * ('e, 'p) node (* of a record, named or positional *)
  | Item of string * ('e, 'p) node (* a named argument, payload field or parameter *)
  | Using of ('e, 'p) node
  | Rest of ('e, 'p) node option (* `..r` in a record, and `..` in a record pattern *)
  | Clause of 'p * 'e
  | Binding of 'p * 'e (* a let's `p = e`, without the body *)
  | Acc of 'p * 'e (* a recur's accumulator, `p = init` *)

(* How to see the shapes of a tree's nodes, checked or not *)
type ('e, 'p) shapes = {of_expr : 'e -> ('e, 'p) Expr.t; of_pat : 'p -> 'p Pat.t}

let untyped = {of_expr = (fun (e : _ Expr.untyped) -> e.expr); of_pat = (fun (p : _ Pat.untyped) -> p.pat)}
let typed = {of_expr = (fun (e : _ Type.expr) -> e.expr); of_pat = (fun (p : _ Type.pat) -> p.pat)}

(* The program, which has no locations *)
type expr = unit Expr.untyped
type pat = unit Pat.untyped
type tree = (expr, pat) node

(* The program checked, located by path *)
type checked = (path Type.expr, path Type.pat) node

(* What's read from text, located in it *)
type fragment = (Parsing.span Expr.untyped, Parsing.span Pat.untyped) node

let hole_expr : expr = {expr = Hole; loc = ()}
let wildcard : pat = {pat = Wildcard; loc = ()}

let rec strip (e : _ Expr.untyped) : expr = {expr = Expr.map strip strip_pat e.expr; loc = ()}
and strip_pat (p : _ Pat.untyped) : pat = {pat = Pat.map strip_pat p.pat; loc = ()}

let rec strip_node : fragment -> tree = function
  | E e -> E (strip e)
  | P p -> P (strip_pat p)
  | T ann -> T ann
  | Entry (name, x) -> Entry (name, strip_node x)
  | Item (name, x) -> Item (name, strip_node x)
  | Using x -> Using (strip_node x)
  | Rest x -> Rest (Option.map strip_node x)
  | Clause (p, e) -> Clause (strip_pat p, strip e)
  | Binding (p, e) -> Binding (strip_pat p, strip e)
  | Acc (p, e) -> Acc (strip_pat p, strip e)

(* Fields, with None for the name of each positional one *)
let named fields =
  let rec go i = function
    | [] -> []
    | (name, x) :: rest when name = label i -> (None, x) :: go (i + 1) rest
    | (name, x) :: rest -> (Some name, x) :: go i rest
  in
  go 0 fields

(* Fields from positional and named ones, whose names can't repeat *)
let unnamed items =
  let rec go i = function
    | [] -> []
    | (None, x) :: rest -> (label i, x) :: go (i + 1) rest
    | (Some name, x) :: rest -> (name, x) :: go i rest
  in
  let fields = go 0 items in
  let names = List.map fst fields in
  if List.length (List.sort_uniq compare names) < List.length names then
    invalid_arg "repeated field";
  fields

(* A let or a named entry whose value is a function, which is written
   `let f(x) = e` or `{.f(x) = e}` *)
let sugar s = function
  | Binding (p, e) ->
    begin match s.of_pat p, s.of_expr e with
      | Var _, Function _ -> true
      | _ -> false
    end
  | Entry (Some _, E e) -> (match s.of_expr e with Function _ -> true | _ -> false)
  | _ -> false

(* Whether a node's [i]th child is a function written `(x) = e` *)
let shows_sugar s node i =
  match node with
  | Binding _ -> i = 1 && sugar s node
  | Entry _ -> i = 0 && sugar s node
  | _ -> false

let rec annotation : Annot.t -> string = function
  | Var name -> "'" ^ name
  | Name name -> name
  | Record row -> "{" ^ annotation_row row ^ "}"
  | Variant {fields; rest} ->
    let tag (name, payload) =
      match payload with
      | Annot.Record {fields = []; rest = None} -> "#" ^ name
      | Annot.Record row -> "#" ^ name ^ "(" ^ annotation_row row ^ ")"
      | ty -> "#" ^ name ^ "(" ^ annotation ty ^ ")"
    in
    let rest = match rest with Some r -> [".." ^ annotation r] | None -> [] in
    "[" ^ String.concat ", " (List.map tag fields @ rest) ^ "]"
  | Function {inputs; deps; output} ->
    let deps = match deps with Some d -> ["using " ^ annotation d] | None -> [] in
    "fun(" ^ String.concat ", " (annotation_items inputs @ deps) ^ ") -> " ^ annotation output
  | Rec (name, body) -> "rec '" ^ name ^ ". " ^ annotation body

and annotation_items ({fields; rest} : Annot.row) =
  List.map (function
      | None, ty -> annotation ty
      | Some name, ty -> "." ^ name ^ " : " ^ annotation ty)
    (named fields)
  @ (match rest with Some r -> [".." ^ annotation r] | None -> [])

and annotation_row row = String.concat ", " (annotation_items row)

(* A node's concrete syntax: its text, and the nodes within it. A function
   can be [sugared], written `(x) = e`. *)
type ('e, 'p) part = Text of string | Part of ('e, 'p) node

let parts ?(sugared = false) s node =
  let sep_by sep groups =
    List.concat (List.mapi (fun i group -> if i = 0 then group else Text sep :: group) groups)
  in
  let parens cond node = if cond then [Text "("; Part node; Text ")"] else [Part node] in
  let items wrap fields =
    List.map (function
        | None, x -> [Part (wrap x)]
        | Some name, x -> [Part (Item (name, wrap x))])
      (named fields)
  in
  let using wrap = function Some x -> [[Part (Using (wrap x))]] | None -> [] in
  let e x = E x and p x = P x in
  let function_parts arrow f =
    match s.of_expr f with
    | Function {params; deps; body} ->
      Text "(" :: sep_by ", " (items p params @ using p deps) @ [Text (") " ^ arrow ^ " "); Part (E body)]
    | _ -> invalid_arg "function_parts"
  in
  (* Operands that need parentheses, to be read back the same: what would
     take in a postfix after it, and a match on the left of a postfix
     operand of `&` or `the`, which would take the match *)
  let open_ended x =
    match s.of_expr x with
    | Let _ | Function _ | Abstract _ | Alias _ | Recur _ | With _ | Bind _ -> true
    | _ -> false
  in
  let prefixed x = match s.of_expr x with The _ | Roll _ | Pure _ -> true | _ -> false in
  let rec has_match x =
    match s.of_expr x with
    | Match _ -> true
    | Field (l, _) -> has_match l
    | Apply {f; _} -> has_match f
    | _ -> false
  in
  let rec open_pattern q =
    match s.of_pat q with
    | The _ -> true
    | Roll r -> (match s.of_pat r with Or _ -> false | _ -> open_pattern r)
    | _ -> false
  in
  match node with
  | E x ->
    begin match s.of_expr x with
      | Var name -> [Text name]
      | Hole -> [Text "_"]
      | Literal n -> [Text (write_literal n)]
      | Dep name -> [Text ("@" ^ name)]
      | Record {fields; rest} ->
        let entries = List.map (fun (name, x) -> [Part (Entry (name, E x))]) (named fields) in
        let rest = match rest with Some r -> [[Part (Rest (Some (E r)))]] | None -> [] in
        Text "{" :: sep_by ", " (entries @ rest) @ [Text "}"]
      | Field (l, name) -> parens (open_ended l || prefixed l) (E l) @ [Text ("." ^ name)]
      | Variant (tag, []) -> [Text ("#" ^ tag)]
      | Variant (tag, fields) -> Text ("#" ^ tag ^ "(") :: sep_by ", " (items e fields) @ [Text ")"]
      | Match (l, clauses) ->
        parens (open_ended l) (E l)
        @ Text " [" :: sep_by ", " (List.map (fun (q, b) -> [Part (Clause (q, b))]) clauses) @ [Text "]"]
      | Function _ when sugared -> function_parts "=" x
      | Function _ -> Text "fun" :: function_parts "->" x
      | Apply {f; args; deps} ->
        let bare = match s.of_expr f with Variant (_, []) -> true | _ -> false in
        parens (open_ended f || prefixed f || bare) (E f)
        @ Text "(" :: sep_by ", " (items e args @ using e deps) @ [Text ")"]
      | Let {pat; defn; body} -> [Text "let "; Part (Binding (pat, defn)); Text " in "; Part (E body)]
      | Roll r -> Text "&" :: parens (has_match r) (E r)
      | Recur {name; root; input; accs; body} ->
        [Text ("recur " ^ name ^ "("); Part (P root); Text " <- "; Part (E input)]
        @ List.concat_map (fun (q, init) -> [Text ", "; Part (Acc (q, init))]) accs
        @ [Text ") do "; Part (E body)]
      | The (ann, r) -> [Text "the "; Part (T ann); Text " "] @ parens (has_match r) (E r)
      | With {builder; body} -> [Text "with "; Part (E builder); Text " do "; Part (E body)]
      | Bind {pat; defn; body} ->
        [Text "let "; Part (P pat); Text " <- "; Part (E defn); Text " in "; Part (E body)]
      | Pure r -> Text "pure " :: parens (has_match r) (E r)
      | Abstract (name, body) -> [Text ("abstract " ^ name ^ " in "); Part (E body)]
      | Alias (name, ann, body) -> [Text ("type " ^ name ^ " = "); Part (T ann); Text " in "; Part (E body)]
    end
  | P q ->
    begin match s.of_pat q with
      | Var name -> [Text name]
      | Wildcard -> [Text "_"]
      | Literal n -> [Text (write_literal n)]
      | Record {fields; rest} ->
        let entries = List.map (fun (name, x) -> [Part (Entry (name, P x))]) (named fields) in
        let rest = if rest then [[Part (Rest None)]] else [] in
        Text "{" :: sep_by ", " (entries @ rest) @ [Text "}"]
      | Variant (tag, []) -> [Text ("#" ^ tag)]
      | Variant (tag, fields) -> Text ("#" ^ tag ^ "(") :: sep_by ", " (items p fields) @ [Text ")"]
      | Roll r -> Text "&" :: parens (match s.of_pat r with Or _ | As _ -> true | _ -> false) (P r)
      | The (ann, r) -> [Text "the "; Part (T ann); Text " "; Part (P r)]
      | Or (l, r) ->
        parens (match s.of_pat l with Or _ | As _ -> true | _ -> open_pattern l) (P l)
        @ Text " or " :: parens (match s.of_pat r with As _ -> true | _ -> false) (P r)
      | As (l, name) -> parens (open_pattern l) (P l) @ [Text (" as " ^ name)]
    end
  | T ann -> [Text (annotation ann)]
  | Entry (None, x) -> [Part x]
  | Entry (Some name, x) when sugar s node -> [Text ("." ^ name); Part x]
  | Entry (Some name, x) | Item (name, x) -> [Text ("." ^ name ^ " = "); Part x]
  | Using x -> [Text "using "; Part x]
  | Rest (Some x) -> [Text ".."; Part x]
  | Rest None -> [Text ".."]
  | Clause (q, b) -> [Part (P q); Text " -> "; Part (E b)]
  | Binding (q, d) when sugar s node -> [Part (P q); Part (E d)]
  | Binding (q, d) | Acc (q, d) -> [Part (P q); Text " = "; Part (E d)]

let children s node = List.filter_map (function Part n -> Some n | Text _ -> None) (parts s node)

let form s = function
  | E x ->
    begin match s.of_expr x with
      | Record _ -> "record" | Field _ -> "field" | Variant _ -> "variant" | Match _ -> "match"
      | Function _ -> "fun" | Apply _ -> "apply" | Dep _ -> "dep" | Var _ -> "var" | Let _ -> "let"
      | Roll _ -> "roll" | Recur _ -> "recur" | The _ -> "the" | Abstract _ -> "abstract"
      | Alias _ -> "alias" | Literal _ -> "literal" | With _ -> "with" | Bind _ -> "bind"
      | Pure _ -> "pure" | Hole -> "hole"
    end
  | P q ->
    begin match s.of_pat q with
      | Var _ -> "var" | Wildcard -> "wildcard" | Record _ -> "record" | Variant _ -> "variant"
      | Roll _ -> "roll" | The _ -> "the" | Or _ -> "or" | As _ -> "as" | Literal _ -> "literal"
    end
  | T _ -> "type"
  | Entry _ -> "entry"
  | Item _ -> "item"
  | Using _ -> "using"
  | Rest _ -> "rest"
  | Clause _ -> "clause"
  | Binding _ -> "binding"
  | Acc _ -> "accumulator"

(* Holes, and wildcards, which are what's missing from a pattern. An entry of
   a hole is one too, so what's typed in it can name it. *)
let rec is_hole s = function
  | E x -> (match s.of_expr x with Hole -> true | _ -> false)
  | P q -> (match s.of_pat q with Wildcard -> true | _ -> false)
  | Entry (None, x) -> is_hole s x
  | _ -> false

let hole node = is_hole untyped node

let rec find s node = function
  | [] -> Some node
  | i :: path -> Option.bind (List.nth_opt (children s node) i) (fun child -> find s child path)

let get s node path =
  match find s node path with
  | Some node -> node
  | None -> invalid_arg "get"

(* The longest prefix of a path that's in the tree *)
let valid root path =
  let rec go node acc = function
    | i :: path ->
      begin match List.nth_opt (children untyped node) i with
        | Some child -> go child (i :: acc) path
        | None -> List.rev acc
      end
    | [] -> List.rev acc
  in
  go root [] path

(* Text, and where each node within it is, by path *)
let print_spans ?sugared s node =
  let buf = Buffer.create 64 and spans = ref [] in
  let rec go ?sugared path node =
    let start = Buffer.length buf in
    ignore (List.fold_left (fun i -> function
        | Text t -> Buffer.add_string buf t; i
        | Part child -> go ~sugared:(shows_sugar s node i) (path @ [i]) child; i + 1)
        0 (parts ?sugared s node));
    spans := (path, (start, Buffer.length buf)) :: !spans
  in
  go ?sugared [] node;
  Buffer.contents buf, !spans

let print ?sugared s node = fst (print_spans ?sugared s node)

(* Whether the node at a path in the program is a function written
   `(x) = e`, and that node's syntax and text *)
let sugared root path =
  match split path with
  | Some (parent, i) -> shows_sugar untyped (get untyped root parent) i
  | None -> false

let parts_at root path = parts ~sugared:(sugared root path) untyped (get untyped root path)
let print_spans_at root path = print_spans ~sugared:(sugared root path) untyped (get untyped root path)
let print_at root path = fst (print_spans_at root path)

(* A node with new children, which must be the kinds of node it can hold, and
the location [loc], if it has one *)
let rebuild_at (type a l) (loc : l) (node : (a Expr.untyped, a Pat.untyped) node)
    (children : (l Expr.untyped, l Pat.untyped) node list) : (l Expr.untyped, l Pat.untyped) node =
  let bad () = invalid_arg "rebuild" in
  let e = function E x -> x | _ -> bad () in
  let p = function P x -> x | _ -> bad () in
  (* Items, named or positional, then an optional `using` *)
  let items get cs =
    let fields cs = unnamed (List.map (function Item (name, x) -> Some name, get x | x -> None, get x) cs) in
    match List.rev cs with
    | Using x :: rest -> fields (List.rev rest), Some (get x)
    | _ -> fields cs, None
  in
  let plain get cs = match items get cs with fields, None -> fields | _ -> bad () in
  let entries get cs = unnamed (List.map (function Entry (name, x) -> name, get x | _ -> bad ()) cs) in
  let fn cs : (l Expr.untyped, l Pat.untyped) Expr.t =
    match List.rev cs with
    | E body :: rest ->
      let params, deps = items p (List.rev rest) in
      Function {params; deps; body}
    | _ -> bad ()
  in
  match node, children with
  | E x, cs ->
    let shape : (l Expr.untyped, l Pat.untyped) Expr.t =
      match x.expr, cs with
      | Record _, cs ->
        let cs, rest =
          match List.rev cs with
          | Rest (Some r) :: rest -> List.rev rest, Some (e r)
          | _ -> cs, None
        in
        Record {fields = entries e cs; rest}
      | Field (_, name), [l] -> Field (e l, name)
      | Variant (tag, _), cs -> Variant (tag, plain e cs)
      | Match _, l :: cs ->
        Match (e l, List.map (function Clause (q, b) -> q, b | _ -> bad ()) cs)
      | Function _, cs -> fn cs
      | Apply _, f :: cs ->
        let args, deps = items e cs in
        Apply {f = e f; args; deps}
      | Let _, [Binding (pat, defn); body] -> Let {pat; defn; body = e body}
      | Roll _, [r] -> Roll (e r)
      | Recur r, P root :: E input :: cs ->
        begin match List.rev cs with
          | E body :: accs ->
            let accs = List.rev_map (function Acc (q, init) -> q, init | _ -> bad ()) accs in
            Recur {name = r.name; root; input; accs; body}
          | _ -> bad ()
        end
      | The _, [T ann; r] -> The (ann, e r)
      | With _, [builder; body] -> With {builder = e builder; body = e body}
      | Bind _, [P pat; defn; body] -> Bind {pat; defn = e defn; body = e body}
      | Pure _, [r] -> Pure (e r)
      | Abstract (name, _), [body] -> Abstract (name, e body)
      | Alias (name, _, _), [T ann; body] -> Alias (name, ann, e body)
      | Var name, [] -> Var name
      | Dep name, [] -> Dep name
      | Literal n, [] -> Literal n
      | Hole, [] -> Hole
      | _ -> bad ()
    in
    E {expr = shape; loc}
  | P x, cs ->
    let shape : l Pat.untyped Pat.t =
      match x.pat, cs with
      | Record _, cs ->
        let cs, rest =
          match List.rev cs with
          | Rest None :: rest -> List.rev rest, true
          | _ -> cs, false
        in
        Record {fields = entries p cs; rest}
      | Variant (tag, _), cs -> Variant (tag, plain p cs)
      | Roll _, [r] -> Roll (p r)
      | The _, [T ann; r] -> The (ann, p r)
      | Or _, [l; r] -> Or (p l, p r)
      | As (_, name), [l] -> As (p l, name)
      | Var name, [] -> Var name
      | Wildcard, [] -> Wildcard
      | Literal n, [] -> Literal n
      | _ -> bad ()
    in
    P {pat = shape; loc}
  | T ann, [] -> T ann
  | Entry (name, _), [x] -> Entry (name, x)
  | Item (name, _), [x] -> Item (name, x)
  | Using _, [x] -> Using x
  | Rest (Some _), [x] -> Rest (Some x)
  | Rest None, [] -> Rest None
  | Clause _, [P q; E b] -> Clause (q, b)
  | Binding _, [P q; E d] -> Binding (q, d)
  | Acc _, [P q; E init] -> Acc (q, init)
  | _ -> bad ()

let rebuild (node : tree) (children : tree list) : tree = rebuild_at () node children

(* The program, with each expression and pattern located by its path, to
   check it *)
let rec locate path node =
  rebuild_at path node (List.mapi (fun i child -> locate (path @ [i]) child) (children untyped node))

let rec update node path f =
  match path with
  | [] -> f node
  | i :: path ->
    let cs = children untyped node in
    if i >= List.length cs then invalid_arg "update";
    rebuild node (List.mapi (fun j child -> if j = i then update child path f else child) cs)

(* Removes the [i]th child of the node at a path *)
let remove root path i =
  update root path (fun node ->
      rebuild node (List.filteri (fun j _ -> j <> i) (children untyped node)))

(* Reading text *)

let tokens text =
  let rec go pos acc =
    match Parsing.tokenize text pos with
    | Parsing.EOF, _ -> List.rev acc
    | token, next -> go next ((token, Parsing.skip text pos, next) :: acc)
    | exception Parsing.Syntax_error _ -> List.rev acc
  in
  go 0 []

(* Whether typing more could make it a different token *)
let extendable : Parsing.token -> bool = function
  | Ident _ | Field _ | Tag _ | TypeVar _ | Dep _ | Literal (Number _ | Char _) | Dot | Underscore
  | Let | In | Fun | Using | Abstract | Type | The | Rec | Recur | Do | With | Pure | Or | As -> true
  | _ -> false

(* Whether some text is only holes and the tokens around them, which reading
   would put back *)
let refillable text =
  List.for_all (fun (token, _, _) ->
      match (token : Parsing.token) with
      | Underscore | RightParen | RightCurly | RightSquare | Comma | Equal | Arrow | LeftArrow
      | In | Do -> true
      | _ -> false)
    (tokens text)

(* How text is read in a place in the program: [prefix] and [suffix] frame
   it, so that [parse] reads it as what it stands for there, which is
   [items] of what's read: the children of the node at a path, from child
   [first], or else the whole of it. [standin] reads as one item, or the
   whole. *)
type frame = {
  prefix : string;
  suffix : string;
  parse : string -> fragment;
  standin : string;
  items : fragment -> ((path * int) option * fragment list) option;
}

let parse_expr text = E (Parsing.parse text)
let parse_pat text = P (Parsing.parse_pattern text)

let whole parse = {prefix = ""; suffix = ""; parse; standin = "_"; items = fun read -> Some (None, [read])}
let expr_frame = whole parse_expr
let pat_frame = whole parse_pat
let type_frame = {(whole (fun text -> T (Parsing.parse_type text))) with standin = ""}

let shape_of = function E e -> Some (untyped.of_expr e) | _ -> None
let pat_shape_of = function P p -> Some (untyped.of_pat p) | _ -> None
let all_but_last xs = List.take (List.length xs - 1) xs

(* The frames of lists' items. Around the items are holes. *)
let list_frame prefix suffix parse standin items = {prefix; suffix; parse; standin; items}

let record_frame = list_frame "{" "}" parse_expr "_" (fun read ->
    match shape_of read with Some (Record _) -> Some (Some ([], 0), children untyped read) | _ -> None)

let variant_frame = list_frame "#x(" ")" parse_expr "_" (fun read ->
    match shape_of read with Some (Variant ("x", _)) -> Some (Some ([], 0), children untyped read) | _ -> None)

let params_frame = list_frame "fun(" ") -> _" parse_expr "_" (fun read ->
    match shape_of read with
    | Some (Function {body; _}) when hole (E body) -> Some (Some ([], 0), all_but_last (children untyped read))
    | _ -> None)

let args_frame = list_frame "_(" ")" parse_expr "_" (fun read ->
    match shape_of read with
    | Some (Apply {f; _}) when hole (E f) -> Some (Some ([], 1), List.tl (children untyped read))
    | _ -> None)

let clauses_frame = list_frame "_ [" "]" parse_expr "_ -> _" (fun read ->
    match shape_of read with
    | Some (Match (l, _)) when hole (E l) -> Some (Some ([], 1), List.tl (children untyped read))
    | _ -> None)

let accs_frame = list_frame "recur f(_ <- _, " ") do _" parse_expr "_ = _" (fun read ->
    match shape_of read with
    | Some (Recur {root; input; body; _}) when hole (P root) && hole (E input) && hole (E body) ->
      Some (Some ([], 2), all_but_last (List.drop 2 (children untyped read)))
    | _ -> None)

let pat_record_frame = list_frame "{" "}" parse_pat "_" (fun read ->
    match pat_shape_of read with Some (Record _) -> Some (Some ([], 0), children untyped read) | _ -> None)

let pat_variant_frame = list_frame "#x(" ")" parse_pat "_" (fun read ->
    match pat_shape_of read with
    | Some (Variant ("x", _)) -> Some (Some ([], 0), children untyped read)
    | _ -> None)

let binding_frame = list_frame "let " " in _" parse_expr "_ = _" (fun read ->
    match shape_of read, children untyped read with
    | Some (Let {body; _}), [binding; _] when hole (E body) -> Some (Some ([], 0), [binding])
    | _ -> None)

(* A function written `(x) = e`, as a let's *)
let lambda_frame = list_frame "let f" " in _" parse_expr "(_) = _" (fun read ->
    match shape_of read, children untyped read with
    | Some (Let {body; _}), [binding; _] when hole (E body) && sugar untyped binding ->
      Some (Some ([0], 1), [List.nth (children untyped binding) 1])
    | _ -> None)

(* The list a node holds, if it holds one: its frame, and which of its
   children are items, from [first] up to [trailing] from the end *)
let list_of (node : tree) =
  match node with
  | E e ->
    begin match e.expr with
      | Record _ -> Some (record_frame, 0, 0)
      | Variant _ -> Some (variant_frame, 0, 0)
      | Function _ -> Some (params_frame, 0, 1)
      | Apply _ -> Some (args_frame, 1, 0)
      | Match _ -> Some (clauses_frame, 1, 0)
      | Recur _ -> Some (accs_frame, 2, 1)
      | _ -> None
    end
  | P p ->
    begin match p.pat with
      | Record _ -> Some (pat_record_frame, 0, 0)
      | Variant _ -> Some (pat_variant_frame, 0, 0)
      | _ -> None
    end
  | _ -> None

(* How text is read in place of the node at a path, and if it's an item of a
   list, the list's node and the item's index *)
let slot root path =
  let alone () =
    match get untyped root path with
    | P _ -> pat_frame
    | T _ -> type_frame
    | Binding _ -> binding_frame
    | E _ when sugared root path -> lambda_frame
    | _ -> expr_frame
  in
  match split path with
  | Some (parent_path, i) ->
    let parent = get untyped root parent_path in
    begin match list_of parent with
      | Some (frame, first, trailing)
        when first <= i && i < List.length (children untyped parent) - trailing ->
        frame, Some (parent_path, i)
      | _ -> alone (), None
    end
  | None -> alone (), None

(* Reads [src] in a frame, with whatever it's missing filled in at its end,
   and given [inner], at that offset too. What's filled in at the end must
   finish with the frame's suffix, rather than the suffix being taken into
   what's read. Returns the text with what was filled in, and what's read. *)
let read frame ?inner src =
  let token_list text = List.map (fun (token, _, _) -> token) (tokens text) in
  let suffix = token_list frame.suffix in
  let rec go src inner added n =
    match frame.parse src with
    | read ->
      let added = token_list added in
      let extra = List.length added - List.length suffix in
      if extra >= 0 && List.drop extra added = suffix then Some (src, read) else None
    | exception Parsing.Syntax_error {pos; expected = Some token; _} when n < 100 ->
      let token = " " ^ token in
      if pos >= String.length src then go (src ^ token) inner (added ^ token) (n + 1)
      else begin match inner with
        | Some i when Parsing.skip src i = pos ->
          let src = String.sub src 0 i ^ token ^ String.sub src i (String.length src - i) in
          go src (Some (i + String.length token)) added (n + 1)
        | _ -> None
      end
    | exception Parsing.Syntax_error _ -> None
  in
  go src inner "" 0

(* The program with [items] in place of the node at a path *)
let replace root path list items =
  match list, items with
  | Some (parent_path, i), items ->
    update root parent_path (fun parent ->
        let cs = children untyped parent in
        rebuild parent (List.take i cs @ items @ List.drop (i + 1) cs))
  | None, [item] -> update root path (fun _ -> item)
  | None, _ -> invalid_arg "replace"

(* The expressions and patterns of what's read, by path, with their spans *)
let rec located path (node : fragment) =
  let here = match node with E e -> [path, e.loc] | P p -> [path, p.loc] | _ -> [] in
  here @ List.concat (List.mapi (fun i child -> located (path @ [i]) child) (children untyped node))

(* Where the cell is: in place of the node at a path, or after or before it *)
type position = Into of path | After of path | Before of path

let path_of = function Into path | After path | Before path -> path

(* Where the cell goes into a hole. An entry of a hole is the hole, so what's
   typed there can name it. *)
let into root path =
  match split path with
  | Some (parent, _) when (match get untyped root parent with Entry (None, _) -> true | _ -> false) -> parent
  | _ -> path

(* Reads [text] at a position, in place of the node at a path, or after or
   before it, where the node stands for itself. Returns the new program,
   where the cell goes next, and the tokens filled in before it, which typing
   steps over. The cell goes into the next hole if only what was filled in
   comes before it, or for text before a node, stays before it, or else goes
   after the node the text ends. *)
let place root at text =
  let path = path_of at in
  let frame, list = slot root path in
  let original = get untyped root path in
  let standin = match original with E _ | P _ -> "_" | _ -> frame.standin in
  let start = String.length frame.prefix in
  (* `using` after a literal names its notation, so it's read with the
     literal, rather than what stands for it *)
  let names_notation =
    match at, original, tokens text with
    | After _, (E {expr = Literal {notation = None; _}; _} | P {pat = Literal {notation = None; _}; _}),
      (Parsing.Using, _, _) :: _ -> true
    | _ -> false
  in
  let src, inner, standin_at, caret =
    match at with
    | Into _ -> frame.prefix ^ text, None, None, start + String.length text
    | After _ when names_notation ->
      let src = frame.prefix ^ print untyped original ^ " " ^ text in
      src, None, None, String.length src
    | After _ ->
      frame.prefix ^ standin ^ " " ^ text, None, Some start,
      start + String.length standin + 1 + String.length text
    | Before _ ->
      let caret = start + String.length text in
      frame.prefix ^ text ^ " " ^ standin, Some caret, Some (caret + 1), caret
  in
  let* () = if standin_at = None || standin <> "" then Some () else None in
  let* src, read = read frame ?inner src in
  let* first, items = frame.items read in
  let count = List.length items in
  let* () = if list <> None || count = 1 then Some () else None in
  let nodes = located [] read in
  (* Which item a path in what's read is in, and the path within it *)
  let locate fpath =
    match first with
    | None -> Some (0, fpath)
    | Some (at, first) ->
      let n = List.length at in
      match List.drop n fpath with
      | c :: rest when List.take n fpath = at && c >= first && c - first < count -> Some (c - first, rest)
      | _ -> None
  in
  let hole_at pos =
    List.find_map (fun (fpath, (start, _)) ->
        if start = pos && hole (get untyped read fpath) then locate fpath else None)
      nodes
  in
  let items = Array.of_list (List.map strip_node items) in
  (* The original, in place of the stand-in *)
  let* standin_loc =
    match standin_at with
    | None -> Some None
    | Some pos ->
      let* k, rest = hole_at pos in
      begin match original, get untyped items.(k) rest with
        | (E _, E _ | P _, P _) ->
          items.(k) <- update items.(k) rest (fun _ -> original);
          Some (Some (k, rest))
        | (E _ | P _), _ -> None
        | _ when print untyped items.(k) = standin ->
          items.(k) <- original;
          Some (Some (k, []))
        | _ -> None
      end
  in
  let root = replace root path list (Array.to_list items) in
  let in_program (k, rest) =
    match list with
    | Some (parent, i) -> parent @ [i + k] @ rest
    | None -> path @ rest
  in
  let next_hole =
    let rec next pos filled =
      match Parsing.tokenize src pos with
      | Parsing.Underscore, stop ->
        let* loc = hole_at (stop - 1) in
        if Some (stop - 1) = standin_at then
          Option.map (fun loc -> Before (in_program loc), List.rev filled) standin_loc
        else Some (Into (into root (in_program loc)), List.rev filled)
      | Parsing.EOF, _ -> None
      | token, stop -> next stop (( = ) token :: filled)
      | exception Parsing.Syntax_error _ -> None
    in
    next caret []
  in
  let ending =
    List.filter_map (fun (fpath, (_, stop)) -> if stop = caret then locate fpath else None) nodes
    |> List.fold_left (fun found (k, rest) ->
        match found with
        | Some (_, longest) when List.length longest >= List.length rest -> found
        | _ -> Some (k, rest))
      None
    |> Option.map (fun loc -> After (in_program loc), [])
  in
  let last =
    match list with
    | Some (parent, i) when count > 0 -> parent @ [i + count - 1]
    | Some (parent, _) -> parent
    | None -> path
  in
  let at, filled = Option.value (if next_hole <> None then next_hole else ending) ~default:(After last, []) in
  Some (root, at, filled)

(* Text after or before a node that doesn't fit with it might with what the
   node is the last or first part of *)
let rec around root at text =
  (* `as` names the whole of the patterns that end where it's typed, as
     it does when read: `&l as x` names the `&l`, and `p or q as x` either *)
  let rec named path =
    match split path with
    | Some (parent, i) ->
      begin match get untyped root parent with
        | P {pat = Roll _; _} -> named parent
        | P {pat = Or _; _} when i = 1 -> named parent
        | _ -> path
      end
    | None -> path
  in
  let outer =
    match at, tokens text with
    | After path, (Parsing.As, _, _) :: _ when named path <> path -> place root (After (named path)) text
    | _ -> None
  in
  match if outer <> None then outer else place root at text with
  | Some placed -> Some placed
  | None ->
    let* parent, i = split (path_of at) in
    let parent_node = get untyped root parent in
    let parts = parts_at root parent in
    let count = List.length (children untyped parent_node) in
    let starts = match parts with Part _ :: _ -> true | _ -> false in
    let ends = match List.rev parts with Part _ :: _ -> true | _ -> false in
    match at with
    | After _ when ends && i = count - 1 -> around root (After parent) text
    | Before _ when starts && i = 0 -> around root (Before parent) text
    | _ -> None

(* Typing a token that's next steps over it, to the node after it, or past
   the construct it ends. An empty item the cell was in goes if the token
   ends its list, like the `)` of `fun()`. The rest of the tokens between
   them are returned, for typing to step over. *)
let step_over root at token =
  let* path, empty =
    match at with
    | Into path when hole (get untyped root path) -> Some (path, true)
    | After path -> Some (path, false)
    | Into _ | Before _ -> None
  in
  let rec next path =
    let* parent, i = split path in
    let rec after k = function
      | Part _ :: rest when k = i -> Some rest
      | Part _ :: rest -> after (k + 1) rest
      | Text _ :: rest -> after k rest
      | [] -> None
    in
    let* rest = after 0 (parts_at root parent) in
    let rec texts acc = function
      | Text t :: rest -> texts (acc ^ t) rest
      | rest -> acc, rest <> []
    in
    (* A function written `(x) = e` was typed `(x) -> e` if it's in a record *)
    let is token (t : Parsing.token) =
      t = token
      || t = Equal && token = Arrow && sugared root parent
    in
    let rec rest_after = function
      | t :: rest -> if is token t then Some (List.map (fun t typed -> is typed t) rest) else rest_after rest
      | [] -> None
    in
    match texts "" rest with
    | "", false -> next parent
    | text, more ->
      let* filled = rest_after (List.map (fun (t, _, _) -> t) (tokens text)) in
      Some (parent, i, (if more then Some (i + 1) else None), filled)
  in
  let* parent, i, after, filled = next path in
  let item = path = parent @ [i] && snd (slot root path) <> None in
  let to_item = match after with Some j -> snd (slot root (parent @ [j])) <> None | None -> false in
  let root, removed =
    if empty && item && not to_item then (try remove root parent i, true with Invalid_argument _ -> root, false)
    else root, false
  in
  match after with
  | Some j ->
    let target = parent @ [if removed then j - 1 else j] in
    Some (root, (if hole (get untyped root target) then Into (into root target) else Before target), filled)
  | None -> Some (root, After parent, filled)

(* Tokens that change what's before them: `(` after a let's name makes it a
   function's, `let f(_) = e`, with e its body, and right after an entry's
   name, `{.f(_) = _}`, and after a tag, gives it a payload, `,` after
   the input of a recur starts its accumulators, and `<-` after a let's
   pattern, before its `=`, makes it a bind *)
let special root at ~named (token : Parsing.token) =
  let bind binding =
    let* let_path, j = split binding in
    match get untyped root let_path, get untyped root binding with
    | E ({expr = Let {pat; defn; body}; _} as e), (Binding _ as binding) when j = 0 && not (sugar untyped binding) ->
      let root = update root let_path (fun _ -> E {e with expr = Bind {pat; defn; body}}) in
      let defn_path = let_path @ [1] in
      Some (root, (if hole (E defn) then Into defn_path else Before defn_path), [])
    | _ -> None
  in
  match at, token with
  | After path, LeftArrow ->
    let* binding, i = split path in
    if i = 0 then bind binding else None
  | Into path, LeftArrow when named ->
    let* binding, i = split path in
    if i = 1 then bind binding else None
  (* After the input, or after the last of what ends it, like a payload's *)
  | After path, Comma ->
    let rec input path =
      let* parent, i = split path in
      let node = get untyped root parent in
      match node, List.rev (parts_at root parent) with
      | E {expr = Recur ({accs = []; _} as r); _}, _ when i = 1 ->
        let acc = wildcard, hole_expr in
        Some (update root parent (fun _ -> match node with
            | E e -> E {e with expr = Recur {r with accs = [acc]}}
            | _ -> node),
              Into (parent @ [2; 0]), [])
      | _, Part _ :: _ when i = List.length (children untyped node) - 1 -> input parent
      | _ -> None
    in
    input path
  | After path, LeftParen ->
    begin match get untyped root path, split path with
      | E ({expr = Variant (tag, []); _} as e), _ ->
        Some (update root path (fun _ -> E {e with expr = Variant (tag, [label 0, hole_expr])}), Into (path @ [0]), [])
      | P ({pat = Variant (tag, []); _} as p), _ ->
        Some (update root path (fun _ -> P {p with pat = Variant (tag, [label 0, wildcard])}), Into (path @ [0]), [])
      | _, Some (parent, 0) ->
        begin match get untyped root parent with
          | Binding (({pat = Var _; _} as name), defn) as binding when not (sugar untyped binding) ->
            let defn = {defn with expr = Function {params = [label 0, wildcard]; deps = None; body = defn}} in
            Some (update root parent (fun _ -> Binding (name, defn)), Into (parent @ [1; 0]), [])
          | _ -> None
        end
      | _ -> None
    end
  (* Right after an entry's name, before its `=`, it's a function's *)
  | Into path, LeftParen when named ->
    let* parent, _ = split path in
    begin match get untyped root parent with
      | Entry (Some name, E ({expr = Hole; _} as value)) ->
        let value = {value with expr = Function {params = [label 0, wildcard]; deps = None; body = hole_expr}} in
        Some (update root parent (fun _ -> Entry (Some name, E value)), Into (parent @ [0; 0]), [])
      | _ -> None
    end
  | _ -> None

(* Editing *)

(* The cell being edited, raw text at a position in the program *)
type cell = {
  mutable at : position;
  mutable text : string;
  mutable anchor : int; (* the selection in the text, from anchor to caret *)
  mutable caret : int;
  mutable filled : (Parsing.token -> bool) list; (* filled in after the cell, which typing steps over *)
  origin : path; (* the node editing began at, which what's typed before wraps *)
  before : expr; (* the program when editing began, for undo *)
}

(* The notations a literal can be chosen to be in, as a menu under it, with
   one picked out *)
type menu = {
  where : path;
  choices : (string * string list) option list; (* with None for the naturals' own *)
  mutable picked : int;
}

type state = {
  mutable doc : expr;
  mutable cursor : path; (* the selected node *)
  mutable editing : cell option;
  mutable message : string;
  mutable undo : expr list;
  area : Dom_html.element Js.t; (* the cell's element, kept across redraws *)
  mutable menu : menu option;
}

let root st = E st.doc

let set st = function
  | E e -> st.doc <- e
  | _ -> invalid_arg "set"

(* Saved in the browser as text, so a reload doesn't lose the program *)
let storage_key = Js.string "mu-workspace"

let load () =
  try
    Js.Optdef.to_option Dom_html.window##.localStorage
    |> Fun.flip Option.bind (fun s -> Js.Opt.to_option (s##getItem storage_key))
    |> Option.map Js.to_string
  with _ -> None

(* Whether types are shown beside the program, rather than values, which is
   also saved in the browser *)
let types_key = Js.string "mu-workspace-beside"

let showing_types =
  ref (try
         Js.Optdef.case Dom_html.window##.localStorage (fun () -> false) (fun s ->
             Js.Opt.case (s##getItem types_key) (fun () -> false) (fun v -> Js.to_string v = "types"))
       with _ -> false)

let show_types on =
  showing_types := on;
  try
    Js.Optdef.iter Dom_html.window##.localStorage (fun s ->
        s##setItem types_key (Js.string (if on then "types" else "values")))
  with _ -> ()

let save st =
  try
    Js.Optdef.iter Dom_html.window##.localStorage (fun s ->
        s##setItem storage_key (Js.string (print untyped (root st))))
  with _ -> ()

let attempt f = try f () with Invalid_argument _ | Failure _ | Not_found -> None

(* Puts [text] in place of the node at a path, if it reads as one node there *)
let fill st path text =
  let placed =
    attempt (fun () ->
        let frame, list = slot (root st) path in
        let* read =
          try Some (frame.parse (frame.prefix ^ text ^ frame.suffix))
          with Parsing.Syntax_error _ -> None
        in
        let* _, items = frame.items read in
        match items with
        | [item] -> Some (replace (root st) path list [strip_node item])
        | _ -> None)
  in
  Option.iter (set st) placed;
  placed <> None

(* Puts what stands for nothing in place of the node at a path: a hole, or
   an item of holes *)
let clear st path =
  Option.iter (fun (root, _, _) -> set st root) (attempt (fun () -> place (root st) (Into path) ""))

(* Puts the cell's text in place of its node if it reads as one, or else
   clears it. Returns whether nothing is left that doesn't fit. Text before
   or after a node isn't put there until it's finished. *)
let settle st cell =
  let text = String.trim cell.text in
  match cell.at with
  | Into path -> (text <> "" && fill st path text) || (clear st path; text = "")
  | After _ | Before _ -> text = ""

(* Puts finished text at the cell, which moves on. A token that's already
   next is stepped over instead. *)
let step st cell ?token text =
  let root = root st in
  let stepped =
    match token, cell.filled with
    | Some token, next :: filled when next token -> Some (root, cell.at, filled)
    | Some token, _ ->
      attempt (fun () ->
          match step_over root cell.at token with
          | None ->
            let named = match cell.filled with next :: _ -> next Parsing.Equal | [] -> false in
            special root cell.at ~named token
          | stepped -> stepped)
    | None, _ -> None
  in
  let placed () =
    attempt (fun () ->
        match cell.at with
        | Into _ -> place root cell.at text
        | After _ | Before _ -> around root cell.at text)
  in
  match if stepped <> None then stepped else placed () with
  | Some (root, at, filled) ->
    set st root;
    cell.at <- at;
    cell.filled <- filled;
    true
  | None -> false

(* Turns the finished tokens before the cell's caret into structure, one at a
   time, leaving the rest as its text. With [all], the whole text is
   finished. A token that doesn't fit by itself is tried along with the ones
   after it, for `abstract t in` and annotations, which only fit whole.
   Returns whether nothing is left that doesn't fit. *)
let commit_tokens st cell ~all =
  let upto = if all then String.length cell.text else cell.caret in
  let prefix = String.sub cell.text 0 upto in
  let finished =
    match List.rev (tokens prefix) with
    | (token, _, stop) :: rest when not all && stop = upto && extendable token -> List.rev rest
    | found -> List.rev found
  in
  (* Space at the start means nothing *)
  let blank = min (Parsing.skip cell.text 0) cell.caret in
  if blank > 0 && finished = [] then begin
    cell.text <- String.sub cell.text blank (String.length cell.text - blank);
    cell.caret <- cell.caret - blank;
    cell.anchor <- cell.caret
  end;
  if finished <> [] then begin
    (match cell.at with Into path -> clear st path | After _ | Before _ -> ());
    let last = List.fold_left (fun _ (_, _, stop) -> stop) 0 finished in
    (* Each token by itself, or else, if it can be [joined], along with
       those after it *)
    let rec go ~joined = function
      | [] -> last
      | (token, start, stop) :: rest ->
        if step st cell ~token (String.sub prefix start (stop - start)) then go ~joined rest
        else if not joined then start
        else
          (* Along with all the tokens after it, so what only fits whole,
             like an annotation, is read whole. Or else along with fewer,
             if those left, like the bracket after `5 using nat`, then go
             on each by itself. *)
          let rec ends = function
            | [] -> []
            | (_, _, stop) :: rest -> (stop, rest) :: ends rest
          in
          let rec join = function
            | [] -> start
            | (stop, rest) :: shorter ->
              let doc = st.doc and at = cell.at and filled = cell.filled in
              let undo () = st.doc <- doc; cell.at <- at; cell.filled <- filled in
              if not (step st cell (String.sub prefix start (stop - start))) then join shorter
              else if go ~joined:false rest = last then last
              else (undo (); join shorter)
          in
          join (List.rev (ends rest))
    in
    let consumed = go ~joined:true finished in
    let rest = String.sub cell.text consumed (String.length cell.text - consumed) in
    let trimmed = Parsing.skip rest 0 in
    cell.text <- String.sub rest trimmed (String.length rest - trimmed);
    cell.caret <- max 0 (cell.caret - consumed - trimmed);
    cell.anchor <- cell.caret
  end;
  settle st cell

(* Like [commit_tokens], but with [all], text that reads whole in place of
   the node is put there as it is, and the cell goes after it *)
let commit st cell ~all =
  let whole = String.trim cell.text in
  match cell.at with
  | Into path when all && whole <> "" && fill st path whole ->
    cell.at <- After path;
    cell.text <- "";
    cell.anchor <- 0;
    cell.caret <- 0;
    cell.filled <- [];
    true
  | _ -> commit_tokens st cell ~all

(* Backspace at the start of the cell takes apart what's before it. An empty
   item goes with the comma before it, into the end of the item before that.
   Otherwise the smallest node with text before the cell, from the end of
   which the last character goes, becomes the cell's text, around what's in
   the cell. *)
let melt st cell =
  let root = root st in
  let joined =
    match cell.at with
    | Into path when cell.text = "" ->
      begin match slot root path with
        | _, Some (parent, i) ->
          let first = match list_of (get untyped root parent) with Some (_, first, _) -> first | None -> 0 in
          i > first && refillable (print_at root path)
          && begin match remove root parent i with
            | root ->
              let earlier = parent @ [i - 1] in
              set st root;
              cell.at <- Into earlier;
              cell.filled <- [];
              cell.text <- print_at root earlier;
              cell.caret <- String.length cell.text;
              true
            | exception Invalid_argument _ -> false
          end
        | _, None -> false
      end
    | _ -> false
  in
  if not joined then begin
    let path = path_of cell.at in
    let rec around node_path =
      let text, spans = print_spans_at root node_path in
      let start, stop = List.assoc (List.drop (List.length node_path) path) spans in
      let before, after =
        match cell.at with
        | Into _ -> start, stop
        | Before _ -> start, start
        | After _ -> stop, stop
      in
      let prefix = String.trim (String.sub text 0 before) in
      if prefix <> "" then Some (node_path, text, before, after)
      else Option.bind (split node_path) (fun (parent, _) -> around parent)
    in
    let outer = match cell.at with After _ -> Some path | Into _ | Before _ -> Option.map fst (split path) in
    match Option.bind outer around with
    | None -> ()
    | Some (node_path, text, before, after) ->
      let rec trim_end n = if n > 0 && text.[n - 1] = ' ' then trim_end (n - 1) else n in
      let prefix = String.sub text 0 (trim_end before - 1) in
      let suffix = String.sub text after (String.length text - after) in
      cell.text <- prefix ^ cell.text ^ (if refillable suffix then "" else suffix);
      cell.caret <- String.length prefix;
      cell.at <- Into node_path;
      cell.filled <- []
  end;
  cell.anchor <- cell.caret;
  ignore (settle st cell)

(* Edits the selected node as text, all selected, so typing replaces it. A
   hole is edited empty. *)
let edit st =
  let path = into (root st) st.cursor in
  let node = get untyped (root st) path in
  let text = if hole node then "" else print_at (root st) path in
  st.editing <- Some {at = Into path; text; anchor = 0; caret = String.length text; filled = [];
                      origin = path; before = st.doc};
  st.message <- ""

(* Edits at the start or end of the selected node. What's typed at the start
   wraps it, and at the end, extends it, like with a field or arguments. *)
let insert st ~before =
  let node = get untyped (root st) st.cursor in
  if before && hole node then edit st
  else begin
    (* Around an entry's value *)
    let path = match node with Entry (None, _) -> st.cursor @ [0] | _ -> st.cursor in
    let at = if before then Before path else After path in
    st.editing <- Some {at; text = ""; anchor = 0; caret = 0; filled = []; origin = st.cursor; before = st.doc};
    st.message <- ""
  end

(* The holes, in order *)
let holes root =
  let rec go path node =
    if hole node then [path]
    else List.concat (List.mapi (fun i child -> go (path @ [i]) child) (children untyped node))
  in
  go [] root

let rec is_prefix p q =
  match p, q with
  | [], _ -> true
  | a :: p, b :: q -> a = b && is_prefix p q
  | _ -> false

(* Moves the cell to the next or previous hole, if there is one *)
let to_hole st cell forward =
  let holes = holes (root st) in
  let last p = List.fold_left (fun found h -> if p h then Some h else found) None holes in
  let target =
    match cell.at, forward with
    | Before p, true -> List.find_opt (fun h -> compare h p >= 0) holes
    | (Into p | After p), true -> List.find_opt (fun h -> compare h p > 0 && not (is_prefix p h)) holes
    | (Into p | Before p), false -> last (fun h -> compare h p < 0)
    | After p, false -> last (fun h -> compare h p < 0 || is_prefix p h)
  in
  Option.iter (fun h ->
      cell.at <- Into h;
      cell.filled <- [];
      cell.text <- "";
      cell.anchor <- 0;
      cell.caret <- 0)
    target

(* Stops editing, selecting the node that was edited, or that the cell was
   after, or what the node it was before was wrapped in. Text that doesn't fit
   is dropped. *)
let leave st cell =
  if not (commit st cell ~all:true) then begin
    cell.text <- "";
    ignore (settle st cell)
  end;
  st.editing <- None;
  if st.doc <> cell.before then begin
    st.undo <- cell.before :: st.undo;
    save st
  end;
  let path = match cell.at with Into p | After p -> p | Before _ -> cell.origin in
  st.cursor <- valid (root st) path

(* Keys while editing, other than typing. Returns whether the key was used. *)
let editing_key st cell key shift =
  let at_start = cell.anchor = 0 && cell.caret = 0 in
  let at_end = cell.anchor = cell.caret && cell.caret = String.length cell.text in
  let finished () =
    commit st cell ~all:true || (st.message <- "this doesn't fit here"; false)
  in
  match key with
  | "Enter" ->
    if finished () then begin
      let before = cell.at in
      to_hole st cell true;
      if cell.at = before then leave st cell
    end;
    true
  | "Tab" -> if finished () then to_hole st cell (not shift); true
  | "ArrowRight" when at_end -> if finished () then to_hole st cell true; true
  | "ArrowLeft" when at_start -> if finished () then to_hole st cell false; true
  | "Backspace" when at_start -> melt st cell; true
  | "Escape" -> leave st cell; true
  | _ -> false

(* Changes to the program in normal mode *)

let change st root cursor =
  st.undo <- st.doc :: st.undo;
  set st root;
  st.cursor <- valid root cursor;
  st.message <- "";
  save st

(* Choosing a literal's notation *)

let literal_at st path =
  match get untyped (root st) path with
  | E {expr = Literal n; _} | P {pat = Literal n; _} -> Some n
  | _ -> None

(* The notations the literal at [path] could be in: the variables known
   before running in scope there, and fields within them a few deep, which
   are notations for the type it needs. That's found with a hole, or a
   wildcard, in its place. *)
let notations st path =
  let blank = update (root st) path (function E _ -> E hole_expr | P _ -> P wildcard | node -> node) in
  let found = ref None in
  begin match locate [] blank with
    | E located ->
      ignore (check ~vars:prelude.vars located ~holes:(fun loc known expected ->
          if loc = path then found := Some (known, expected)))
    | _ -> ()
  end;
  match !found, literal_at st path with
  | Some (known, expected), Some n -> Type.notations_for known n.written expected
  | _ -> []

(* The notation the literal at [path] is inferred to be in, if it's written
   without one and only one fits *)
let inferred st path (node : checked) =
  match node, literal_at st path with
  | (E {expr = Literal {notation = Some notation; _}; _} | P {pat = Literal {notation = Some notation; _}; _}),
    Some {notation = None; _} -> Some notation
  | _ -> None

(* Opens the menu of notations for the selected literal, if it is one *)
let open_menu st =
  match literal_at st st.cursor with
  | Some n ->
    let choices = None :: List.map Option.some (notations st st.cursor) in
    let choices = if List.mem n.notation choices then choices else choices @ [n.notation] in
    let picked = Option.value (List.find_index (( = ) n.notation) choices) ~default:0 in
    st.menu <- Some {where = st.cursor; choices; picked}
  | None -> st.message <- "only a literal has a notation to choose"

(* Puts the literal the menu is for in the notation picked *)
let choose st m =
  st.menu <- None;
  let notation = List.nth m.choices m.picked in
  let root =
    update (root st) m.where (function
        | E ({expr = Literal n; _} as e) -> E {e with expr = Literal {n with notation}}
        | P ({pat = Literal n; _} as p) -> P {p with pat = Literal {n with notation}}
        | node -> node)
  in
  change st root m.where

let menu_key st m key =
  let count = List.length m.choices in
  match key with
  | "ArrowDown" | "j" -> m.picked <- (m.picked + 1) mod count; true
  | "ArrowUp" | "k" -> m.picked <- (m.picked + count - 1) mod count; true
  | "Enter" -> choose st m; true
  | "Escape" | "n" -> st.menu <- None; true
  | _ -> st.menu <- None; false

let choice_label = function
  | None -> "none: inferred from its use"
  | Some (name, fields) -> String.concat "." (name :: fields)

(* Rows are a record's entries, a match's clauses, a recur's accumulators,
   and the bindings of a chain of lets, which can be rearranged *)
let is_row = function Entry _ | Clause _ | Binding _ | Acc _ -> true | _ -> false

(* The innermost row at or around the cursor *)
let enclosing_row st =
  let rec go path =
    if is_row (get untyped (root st) path) then Some path
    else Option.bind (split path) (fun (parent, _) -> go parent)
  in
  go st.cursor

(* The paths of the rows before and after one. A binding's are the bindings
   of the lets around and within its own. *)
let neighbours root path =
  let node = get untyped root path in
  let parent_path, i = Option.get (split path) in
  match node with
  | Binding _ ->
    let is_let path = form untyped (get untyped root path) = "let" in
    let before =
      match split parent_path with
      | Some (outer, 1) when is_let outer -> Some (outer @ [0])
      | _ -> None
    in
    let after = if is_let (parent_path @ [1]) then Some (parent_path @ [1; 0]) else None in
    before, after
  | _ ->
    let rows =
      List.concat (List.mapi (fun j child -> if form untyped child = form untyped node then [j] else [])
                     (children untyped (get untyped root parent_path)))
    in
    let before = List.fold_left (fun acc j -> if j < i then Some j else acc) None rows in
    let after = List.find_opt (fun j -> j > i) rows in
    Option.map (fun j -> parent_path @ [j]) before, Option.map (fun j -> parent_path @ [j]) after

(* Swaps the row around the cursor with the one before or after it *)
let move_row st up =
  match enclosing_row st with
  | None -> st.message <- "not in a row"
  | Some path ->
    let root = root st in
    let before, after = neighbours root path in
    match if up then before else after with
    | None -> ()
    | Some other ->
      let a = get untyped root path and b = get untyped root other in
      match update (update root path (fun _ -> b)) other (fun _ -> a) with
      | root -> change st root other
      | exception Invalid_argument _ -> st.message <- "can't move this here"

let expr_of = function E e -> e | _ -> invalid_arg "expr_of"

(* Deletes a row. A binding goes with the rest of its let, leaving the let's
   body. *)
let delete_row st path =
  let root = root st in
  let parent, i = Option.get (split path) in
  let node = get untyped root path in
  match node with
  | Binding _ -> change st (update root parent (fun _ -> get untyped root (parent @ [1]))) parent
  | _ ->
    match remove root parent i with
    | exception Invalid_argument _ -> st.message <- "can't delete this"
    | after ->
      (* The next row, which takes its place, or else the one before *)
      let is_row path = Option.map (form untyped) (find untyped after path) = Some (form untyped node) in
      let cursor = List.find_opt is_row (path :: if i > 0 then [parent @ [i - 1]] else []) in
      change st after (Option.value cursor ~default:parent)

(* An item of holes, for a list read in a frame *)
let template frame =
  let* _, read = read frame (frame.prefix ^ frame.standin) in
  let* _, items = frame.items read in
  match items with [item] -> Some (strip_node item) | _ -> None

(* Inserts a row of holes before or after the one around the cursor, and
   edits its first hole *)
let insert_row st after =
  match enclosing_row st with
  | None -> st.message <- "not in a row"
  | Some path ->
    let root = root st in
    let parent, i = Option.get (split path) in
    let fresh body = E {Expr.expr = Let {pat = wildcard; defn = hole_expr; body = expr_of body}; loc = ()} in
    let inserted =
      attempt (fun () ->
          match get untyped root path with
          | Binding _ ->
            if after then Some (update root (parent @ [1]) fresh, parent @ [1; 0])
            else Some (update root parent fresh, parent @ [0])
          | _ ->
            let* frame, _, _ = list_of (get untyped root parent) in
            let* row = template frame in
            let j = if after then i + 1 else i in
            let root =
              update root parent (fun node ->
                  let cs = children untyped node in
                  rebuild node (List.take j cs @ [row] @ List.drop j cs))
            in
            Some (root, parent @ [j]))
    in
    match inserted with
    | None -> st.message <- "can't insert a row here"
    | Some (root, row) ->
      change st root row;
      Option.iter (fun h -> st.cursor <- h)
        (List.find_opt (is_prefix row) (holes (E st.doc)));
      edit st

(* Replaces the selected node with a hole, or removes it from its list if
   it's a row, a named item, or already a hole *)
let delete st =
  let root = root st in
  let path = st.cursor in
  match get untyped root path with
  | node when is_row node -> delete_row st path
  | node when hole node && snd (slot root path) <> None ->
    let parent, i = Option.get (split path) in
    begin match remove root parent i with
      | after ->
        (* The next item, which takes its place, or else the one before *)
        let is_item path = attempt (fun () -> snd (slot after path)) <> None in
        let cursor = List.find_opt is_item (path :: if i > 0 then [parent @ [i - 1]] else []) in
        change st after (Option.value cursor ~default:parent)
      | exception Invalid_argument _ -> st.message <- "can't delete this"
    end
  | E _ -> change st (update root path (fun _ -> E hole_expr)) path
  | P _ -> change st (update root path (fun _ -> P wildcard)) path
  | Item _ | Using _ | Rest _ ->
    let parent, i = Option.get (split path) in
    begin match remove root parent i with
      | root -> change st root parent
      | exception Invalid_argument _ -> st.message <- "can't delete this"
    end
  | _ -> st.message <- "can't delete this"

(* Drawing *)

(* Layout. Blocks span several lines; everything else is inline. *)
let rec is_block node =
  match form typed node with
  | "let" | "abstract" | "alias" | "recur" -> true
  | "match" -> List.length (children typed node) > 2 || List.exists is_block (children typed node)
  | _ -> List.exists is_block (children typed node)

(* Where a block's lines break. Keywords like `in` and `->` end a line, and
   separators start one, so a list in brackets is laid out as
     { a
     , b
     }
   Each break is before a child, or before the closing bracket. *)
type break = Ends_line of bool | Starts_line of bool (* whether it's indented *)

let line_break node i child =
  let last = i = List.length (children typed node) - 1 in
  let when_ cond break = if cond then Some break else None in
  match form typed node with
  | "let" | "abstract" | "alias" -> when_ last (Ends_line false)
  | "recur" -> when_ last (Ends_line true)
  | "match" -> when_ (i > 0) (Starts_line true)
  | "record" | "variant" -> when_ (i > 0) (Starts_line false)
  | "apply" -> when_ (i > 1) (Starts_line false)
  (* Other blocks can start on the same line, and break within *)
  | _ -> when_ (last && List.mem (form typed child) ["let"; "abstract"; "alias"]) (Ends_line true)

let closing_break node =
  match form typed node with
  | "match" -> Some (Starts_line true)
  | "record" | "variant" | "apply" -> Some (Starts_line false)
  | _ -> None

let text s = (doc##createTextNode (Js.string s) :> Dom.node Js.t)

(* Text as it's shown, with arrows drawn as arrows rather than as they're
   typed. Text in the cell is as typed. *)
let arrows s =
  let buf = Buffer.create (String.length s) in
  let n = String.length s in
  let rec go i =
    if i < n then
      match s.[i], if i + 1 < n then s.[i + 1] else ' ' with
      | '-', '>' -> Buffer.add_string buf "→"; go (i + 2)
      | '<', '-' -> Buffer.add_string buf "←"; go (i + 2)
      | c, _ -> Buffer.add_char buf c; go (i + 1)
  in
  go 0;
  Buffer.contents buf

let code s = text (arrows s)

let trim_end s =
  let n = ref (String.length s) in
  while !n > 0 && s.[!n - 1] = ' ' do decr n done;
  String.sub s 0 !n

(* Set below, once drawing the whole workspace is defined *)
let redraw = ref (fun () -> ())

(* What a slot shows: a value, or for a function, an input for arguments
   to call it with, and what it returns. If the function's body is shown,
   with its bindings' values, it returns its last expression's, at
   [returns]. *)
type slot = Value | Call of {key : string list; returns : path option}

(* Evaluating the program. Its values are found in order: those bound by
   its top-level lets, then the whole program's, each shown by the path of
   its binding, or of the final body, and within the functions called. It
   runs a slice of time at a time, so the browser can take input in
   between. *)
type evaluation = {
  slots : (path * (slot * int)) list; (* where values go, and how many calls in *)
  mutable found : (path * (string * string)) list; (* each with a tooltip *)
  mutable calls : (path * (string, string) result) list; (* what each call returns, or what's wrong *)
  mutable problems : (path * string) list; (* literals their notations don't read *)
  mutable rest : (unit -> unit Runtime.result) option; (* what's left, unless it's done *)
}

(* The arguments given to functions, by the names of the bindings they're
   in, within those of the functions called, with "" for a final value *)
let inputs : (string list, string) Hashtbl.t = Hashtbl.create 8

let given key = match Hashtbl.find_opt inputs key with Some text -> String.trim text <> "" | None -> false

let is_function ty = match (Type.prune ty).shape with Function _ -> true | _ -> false

(* Where a function's body is among its parts *)
let body_index params deps = List.length params + Option.fold ~none:0 ~some:(fun _ -> 1) deps

(* The last expression of a chain of lets *)
let rec final path (e : path Type.expr) =
  match e.expr with
  | Let {body; _} | Alias (_, _, body) -> final (path @ [1]) body
  | Abstract (_, body) -> final (path @ [0]) body
  | _ -> path

(* The slots of a chain of lets at [path], [depth] calls in, within the
   functions named [key] *)
let rec layout key depth path (e : path Type.expr) =
  (* The slot at [at] for [value], at [value_path], which is a call if it's a
     function, showing its body if it's written out *)
  let slot at name ty (value : path Type.expr) value_path =
    if not (is_function ty) then [at, (Value, depth)]
    else
      let key = key @ [name] in
      match value.expr with
      | Function {params; deps; body} when given key ->
        let body_path = value_path @ [body_index params deps] in
        (at, (Call {key; returns = Some (final body_path body)}, depth))
        :: layout key (depth + 1) body_path body
      | _ -> [at, (Call {key; returns = None}, depth)]
  in
  match e.expr with
  | Let {pat; defn; body} ->
    let here =
      match pat.pat with
      | Var name -> slot (path @ [0]) name pat.ty defn (path @ [0; 1])
      | _ -> [path @ [0], (Value, depth)]
    in
    here @ layout key depth (path @ [1]) body
  | Abstract (_, body) -> layout key depth (path @ [0]) body
  | Alias (_, _, body) -> layout key depth (path @ [1]) body
  | _ -> slot path "" e.ty e path

(* The types beside a chain of lets at [path], [depth] functions in: what
   each let binds, and the chain's last expression, and within the functions
   written out in it, the same for their bodies. Each slot has its names,
   if any, with their types. *)
let rec type_layout depth path (e : path Type.expr) =
  let within (value : path Type.expr) value_path =
    match value.expr with
    | Function {params; deps; body} -> type_layout (depth + 1) (value_path @ [body_index params deps]) body
    | _ -> []
  in
  match e.expr with
  | Let {pat; defn; body} ->
    let bound =
      match Type.bound pat with
      | [] -> [None, pat.ty]
      | names -> List.map (fun (name, ty) -> Some name, ty) names
    in
    ((path @ [0], (Value, depth)), bound) :: within defn (path @ [0; 1]) @ type_layout depth (path @ [1]) body
  | Abstract (_, body) -> type_layout depth (path @ [0]) body
  | Alias (_, _, body) -> type_layout depth (path @ [1]) body
  | _ -> ((path, (Value, depth)), [None, e.ty]) :: within e path

(* The types beside the program, as if they were values found. Each slot
   outside any function is shown together with those within it, so a type
   variable has the same name in each. A type that's an error isn't shown. *)
let types program =
  let rec groups = function
    | [] -> []
    | slot :: rest ->
      let inner = List.take_while (fun ((_, (_, depth)), _) -> depth > 0) rest in
      (slot :: inner) :: groups (List.drop (List.length inner) rest)
  in
  let show group =
    let tys = List.concat_map (fun (_, bound) -> List.filter_map (fun (_, ty) ->
        if Type.is_error (Type.prune ty) then None else Some ty) bound) group in
    let shown = ref (Type.show_all tys) in
    List.map (fun ((path, _), bound) ->
        let each (name, ty) =
          let ty =
            if Type.is_error (Type.prune ty) then ""
            else match !shown with s :: rest -> shown := rest; s | [] -> ""
          in
          match name with Some name -> name ^ " : " ^ ty | None -> ty
        in
        let text = String.concat ", " (List.map each bound) in
        path, (text, text))
      group
  in
  let layout = type_layout 0 [] program in
  {slots = List.map fst layout; found = List.concat_map show (groups layout);
   calls = []; problems = []; rest = None}

(* The free variables of each node, by path *)
let free_variables (program : path Type.expr) =
  let table = Hashtbl.create 64 in
  ignore (Expr.free typed.of_expr typed.of_pat program
            ~each:(fun (e : path Type.expr) vars -> Hashtbl.replace table e.loc vars));
  table

(* Values of the program's nodes outside any function, kept between
   evaluations. A node's entries are found by the node in the program as
   edited, which edits elsewhere leave as it is, and each holds while the
   values of the node's free variables, and where its type errors are, are
   the same. *)
module Nodes = Hashtbl.Make (struct
    type t = expr
    let equal = ( == )
    let hash = Hashtbl.hash
  end)

type entry = {
  inputs : (string * Runtime.value option) list;
  errors : path list; (* within the node *)
  mutable state : Runtime.value Runtime.result; (* the value, or the rest of finding it *)
  mutable used : int; (* the last evaluation it was used in *)
}

let entries : entry list Nodes.t = Nodes.create 256

(* Finished evaluations are counted, so entries not used lately can be
   dropped. Those used by evaluations since the last finished one are
   marked with the next number. *)
let generation = ref 0

(* Keeps an entry's state up to date with its evaluation, so a later
   evaluation can carry on with it *)
let rec track entry (r : Runtime.value Runtime.result) =
  entry.state <- r;
  match r with
  | Done _ -> r
  | Paused rest -> Paused (fun () -> track entry (rest ()))

(* Once an evaluation finishes, drops the entries neither it nor the one
   that finished before it used, which are kept for undo *)
let prune () =
  Nodes.filter_map_inplace (fun _ es ->
      match List.filter (fun entry -> entry.used >= !generation - 1) es with
      | [] -> None
      | es -> Some es)
    entries;
  incr generation

(* The cache for evaluating the program [doc], which was checked as
   [program], with type errors at [errors] *)
let cache doc (program : path Type.expr) errors : path Runtime.cache =
  let free = free_variables program in
  let same (m, x) (n, y) =
    String.equal m n
    && match x, y with Some x, Some y -> Runtime.same x y | None, None -> true | _ -> false
  in
  fun node env compute ->
    match find untyped (E doc) node.loc with
    | Some (E e) ->
      let inputs = List.map (fun name -> name, List.assoc_opt name env) (Hashtbl.find free node.loc) in
      let n = List.length node.loc in
      let errors =
        List.filter_map (fun path ->
            if List.take n path = node.loc then Some (List.drop n path) else None)
          errors
      in
      let existing = Option.value (Nodes.find_opt entries e) ~default:[] in
      let fits entry =
        List.compare_lengths entry.inputs inputs = 0
        && List.for_all2 same entry.inputs inputs && entry.errors = errors
      in
      let entry =
        match List.find_opt fits existing with
        | Some entry -> entry
        | None ->
          let entry = {inputs; errors; state = Paused compute; used = !generation} in
          Nodes.replace entries e (entry :: existing);
          entry
      in
      entry.used <- !generation;
      begin match entry.state with
        | Done _ as r -> r
        | Paused rest -> track entry (rest ())
      end
    | _ -> compute ()

(* A program being evaluated: the one edited, or one made from it to call a
   function, whose nodes are where [real] says in the one edited *)
type scope = {
  source : expr;
  program : path Type.expr;
  cache : path Runtime.cache;
  literals : path Runtime.literals;
  real : path -> path;
}

(* The arguments given to a function, as the fields of a record *)
let arguments key : (expr, string) result =
  match strip (Parsing.parse ("{" ^ Hashtbl.find inputs key ^ "}")) with
  | {expr = Record {rest = None; _}; _} as args -> Ok args
  | _ -> Error "expected arguments"
  | exception Parsing.Syntax_error {msg; _} -> Error msg

let evaluation doc (program : path Type.expr) errors =
  let ev = {slots = layout [] 0 [] program; found = []; calls = []; problems = []; rest = None} in
  let found path shown tooltip = ev.found <- (path, (shown, tooltip)) :: ev.found in
  (* What a let binds, each shown in its notations *)
  let show_bound sc pat env env' =
    let bound = List.filteri (fun i _ -> i < List.length env' - List.length env) env' in
    let types = Type.bound pat in
    let rec go = function
      | [] -> Runtime.Done []
      | (name, v) :: rest ->
        let ty = Option.value (List.assoc_opt name types) ~default:(Type.empty ()) in
        Runtime.after (Runtime.show ~literals:sc.literals ty v) (fun shown ->
            Runtime.after (go rest) (fun shown_rest -> Done ((name ^ " = " ^ shown) :: shown_rest)))
    in
    Runtime.after (go (List.rev bound)) (fun shown -> Done (String.concat ", " shown))
  in
  (* A chain's value, which has its type in its tooltip *)
  let result sc path ty value =
    Runtime.after (Runtime.show ~literals:sc.literals ty value) (fun shown ->
        found (sc.real path) shown (Printf.sprintf "the %s %s" (Type.show ty) shown);
        Done ())
  in
  (* [sc] with [node] in place of the one at [path], checked and its
     literals read, and the first problem in it that isn't one in the
     program edited *)
  let made sc path (node : expr) real =
    let doc = match update (E sc.source) path (fun _ -> E node) with E e -> e | _ -> invalid_arg "made" in
    let program, type_errors =
      match locate [] (E doc) with
      | E located -> check ~vars:prelude.vars located
      | _ -> invalid_arg "made"
    in
    let cache = cache doc program (List.map fst type_errors) in
    Runtime.after (Runtime.read ~cache prelude.vars prelude.env program) (fun (literals, unread) ->
        let problem =
          List.find_map (fun (p, problem) ->
              if is_prefix path p && not (List.mem (real p) errors || List.mem_assoc (real p) ev.problems)
              then Some (Type.describe problem)
              else None)
            (type_errors @ unread)
        in
        let node = match find typed (E program) path with Some (E e) -> e | _ -> invalid_arg "made" in
        Done ({source = doc; program; cache; literals; real}, node, problem))
  in
  let rec go sc env path (e : path Type.expr) ~ty =
    match e.expr with
    | Let {pat; defn; body} ->
      Runtime.after (Runtime.define ~cache:sc.cache ~literals:sc.literals env pat defn) (function
          | Some env' ->
            Runtime.after (show_bound sc pat env env') (fun shown ->
                found (sc.real (path @ [0])) shown shown;
                Runtime.after (call sc env path defn (path @ [0; 1]) (path @ [0])) (fun () ->
                    go sc env' (path @ [1]) body ~ty))
          | None -> result sc (final path e) ty Runtime.hole)
    | Abstract (_, body) -> go sc env (path @ [0]) body ~ty
    | Alias (_, _, body) -> go sc env (path @ [1]) body ~ty
    | _ ->
      Runtime.after (Runtime.eval ~cache:sc.cache ~literals:sc.literals env e) (fun value ->
          Runtime.after (result sc path ty value) (fun () -> call sc env path e path path))
  (* Calls the function [value], at [value_path], if the slot at [at] has
     arguments for it, with [whole], evaluated in [env], in place of it.
     A function written out is called by binding its parameters to the
     arguments and evaluating its body, as code outside any function, so its
     bindings' values are found too. Any other is applied to them. *)
  and call sc env whole (value : path Type.expr) value_path at =
    let at = sc.real at in
    match List.assoc_opt at ev.slots with
    | Some (Call {key; _}, _) when given key ->
      let fail msg = ev.calls <- (at, Error msg) :: ev.calls; Runtime.Done () in
      let report = Option.iter (fun msg -> ev.calls <- (at, Error msg) :: ev.calls) in
      let within prefix p = is_prefix prefix p in
      let moved prefix target p = sc.real (target @ List.drop (List.length prefix) p) in
      begin match arguments key, get untyped (E sc.source) value_path with
        | Error msg, _ -> fail msg
        | Ok args, E {expr = Function {params; deps; body}; _} ->
          let body_path = value_path @ [body_index params deps] in
          let probe : expr =
            {expr = Let {pat = {pat = Record {fields = params; rest = false}; loc = ()}; defn = args; body}; loc = ()}
          in
          let real p = if within (whole @ [1]) p then moved (whole @ [1]) body_path p else sc.real p in
          Runtime.after (made sc whole probe real) (fun (sc, node, problem) ->
              report problem;
              match node.expr with
              | Let {pat; defn; body} ->
                Runtime.after (Runtime.define ~cache:sc.cache ~literals:sc.literals env pat defn) (function
                    | Some env -> go sc env (whole @ [1]) body ~ty:body.ty
                    | None -> Done ())
              | _ -> invalid_arg "call")
        | Ok args, E f ->
          let applied : expr = {expr = Apply {f; args = (match args.expr with Record r -> r.fields | _ -> []); deps = None}; loc = ()} in
          let real p = if within (whole @ [0]) p then moved (whole @ [0]) value_path p else sc.real p in
          Runtime.after (made sc whole applied real) (fun (sc, node, problem) ->
              Runtime.after (Runtime.eval ~cache:sc.cache ~literals:sc.literals env node) (fun returned ->
                  Runtime.after (Runtime.show ~literals:sc.literals node.ty returned) (fun shown ->
                      ev.calls <- (at, match problem with Some msg -> Error msg | None -> Ok shown) :: ev.calls;
                      Done ())))
        | Ok _, _ -> fail "not a function"
      end
    | _ -> Done ()
  in
  (* The literals are read first, which is the first part of evaluating *)
  let cache = cache doc program errors in
  ev.rest <- Some (fun () ->
      Runtime.after (Runtime.read ~cache prelude.vars prelude.env program) (fun (literals, unread) ->
          ev.problems <- List.map (fun (path, problem) -> path, Type.describe problem) unread;
          let top = {source = doc; program; cache; literals; real = Fun.id} in
          Runtime.after (go top prelude.env [] program ~ty:program.ty) (fun () -> prune (); Done ())));
  ev

let now () = Js.to_float (new%js Js.date_now)##getTime

(* How long evaluation runs before the browser gets a turn, in milliseconds *)
let slice = 10.

(* Runs the evaluation for a slice of time, or until it's done. If it fails,
   why is shown in place of the value it was finding. *)
let run ev =
  let deadline = now () +. slice in
  let rec go : unit Runtime.result -> unit = function
    | Done () -> ev.rest <- None
    | Paused rest -> if now () >= deadline then ev.rest <- Some rest else go (rest ())
  in
  Option.iter (fun rest ->
      try go (rest ()) with e ->
        ev.rest <- None;
        let msg = "evaluation failed: " ^ Printexc.to_string e in
        Option.iter (fun (path, _) -> ev.found <- (path, (msg, msg)) :: ev.found)
          (List.find_opt (fun (path, _) -> not (List.mem_assoc path ev.found)) ev.slots))
    ev.rest

(* The elements values are shown in, by path, as last drawn, so they can be
   filled in as they're found: the slot, and what in it shows the value *)
let slot_elements : (path * (Dom_html.element Js.t * Dom_html.element Js.t)) list ref = ref []

(* The last expressions of the bodies of functions called that are on the
   same line as their calls, and so are shown in their calls' slots *)
let merged : path list ref = ref []

(* Shows the value for a slot, or that it's still being found. A call shows
   what it returns, after its arguments. *)
let fill_slot ev path ((_, el) : Dom_html.element Js.t * Dom_html.element Js.t) =
  let pending = ev.rest <> None in
  let value path =
    match List.assoc_opt path ev.found with
    | Some found -> `Found found
    | None when pending -> `Pending
    | None -> `Nothing
  in
  (* Pending values are drawn as dots, by the stylesheet *)
  let shown, tooltip, name =
    match List.assoc_opt path ev.slots with
    | Some (Call {key; returns}, _) ->
      let returned =
        match List.assoc_opt path ev.calls, returns with
        | Some (Error msg), _ -> `Wrong msg
        | Some (Ok shown), _ -> `Found (shown, shown)
        | None, Some r when List.mem r !merged ->
          (* A function returned shows its own input, after this call's *)
          (match List.assoc_opt r ev.slots with Some (Call _, _) -> `Nothing | _ -> value r)
        | None, Some _ -> `Nothing
        | None, None -> if given key && pending then `Pending else `Nothing
      in
      begin match returned with
        | `Found (shown, tooltip) -> " = " ^ shown, tooltip, "returned"
        | `Pending -> " = ", "evaluating", "returned pending"
        | `Nothing -> "", "", "returned"
        | `Wrong msg -> "  " ^ msg, msg, "returned wrong"
      end
    | _ when List.mem path !merged -> "", "", "value"
    | _ ->
      match value path with
      | `Found (shown, tooltip) -> shown, tooltip, "value"
      | `Pending -> "", "evaluating", "value pending"
      | `Nothing -> "", "", "value"
  in
  el##.className := Js.string name;
  el##.title := Js.string (arrows tooltip);
  el##.textContent := Js.some (Js.string (arrows shown))

(* Set below, to find the program's values again once arguments change *)
let arguments_changed = ref (fun () -> ())

(* The inputs for functions' arguments, by key, kept across redraws, so
   what's being typed in one isn't lost *)
let argument_inputs : (string list, Dom_html.inputElement Js.t) Hashtbl.t = Hashtbl.create 8

let argument_input st key =
  match Hashtbl.find_opt argument_inputs key with
  | Some input -> input
  | None ->
    let input = Dom_html.createInput doc in
    input##.className := Js.string "arguments";
    let fit () =
      input##.style##.width := Js.string (Printf.sprintf "%dch" (max 1 (String.length (Js.to_string input##.value))))
    in
    fit ();
    (* Keys and clicks are its own, not the editor's *)
    let own = Dom_html.handler (fun ev -> Dom_html.stopPropagation ev; Js._true) in
    input##.onclick := own;
    input##.ondblclick := own;
    input##.onkeydown := Dom_html.handler (fun ev ->
        Dom_html.stopPropagation ev;
        let key = Js.Optdef.case ev##.key (fun () -> "") Js.to_string in
        if key = "Enter" || key = "Escape" then input##blur;
        Js._true);
    input##.onfocus := Dom_html.handler (fun _ ->
        Option.iter (fun cell -> leave st cell; !redraw ()) st.editing;
        Js._true);
    input##.oninput := Dom_html.handler (fun _ ->
        fit ();
        Hashtbl.replace inputs key (Js.to_string input##.value);
        !arguments_changed ();
        Js._true);
    Hashtbl.replace argument_inputs key input;
    input

(* Each value is shown in the gutter, level with the line its node starts,
   and those within calls a little further in. A call's slot has an input
   for its arguments. *)
let slot st ev path =
  let el = Dom_html.createSpan doc in
  let shown =
    match List.assoc_opt path ev.slots with
    | Some (Call {key; _}, depth) ->
      el##.className := Js.string "value call";
      if depth > 0 then el##.style##.marginLeft := Js.string (Printf.sprintf "%dch" (4 + 2 * depth));
      let name = if List.mem path !merged then "" else List.nth key (List.length key - 1) in
      Dom.appendChild el (text (name ^ "("));
      Dom.appendChild el (argument_input st key);
      Dom.appendChild el (text ")");
      let returned = Dom_html.createSpan doc in
      Dom.appendChild el returned;
      returned
    | Some (Value, depth) ->
      if depth > 0 then el##.style##.marginLeft := Js.string (Printf.sprintf "%dch" (4 + 2 * depth));
      el
    | None -> el
  in
  fill_slot ev path (el, shown);
  slot_elements := (path, (el, shown)) :: !slot_elements;
  (el :> Dom.node Js.t)

(* Puts the cell in [parent], apart from the node it's before or after, as
   what's typed there is read *)
let append_cell st parent at =
  (match at with After _ -> Dom.appendChild parent (text " ") | _ -> ());
  Dom.appendChild parent st.area;
  (match at with Before _ -> Dom.appendChild parent (text " ") | _ -> ())

(* A problem's message, and whether it's only a warning *)
type notice = {message : string; warning : bool}

(* A problem, in a block under the line it's on *)
let problem_block indent notice =
  let el = Dom_html.createDiv doc in
  let classes = ["problem"] @ (if indent then ["indent"] else []) @ (if notice.warning then ["warning"] else []) in
  el##.className := Js.string (String.concat " " classes);
  Dom.appendChild el (code notice.message);
  (el :> Dom.node Js.t)

(* Problems that are only warnings: literals whose notations aren't inferred,
   which the rest of the program, as it's written, may yet pin down. They're
   only told when their node is selected. *)
let is_warning = function Type.No_notation _ | Type.Ambiguous_notation _ -> true | _ -> false

(* The values, type errors, and warnings to show by path, and whether the
   cell has been put in yet *)
type context = {
  evaluation : evaluation;
  problems : (path * string) list;
  warnings : (path * string) list;
  mutable placed : bool;
}

(* Draws a node, giving [report] its errors and those of the inline nodes
   within it, for the line they're on. A block shows those on each of its own
   lines under it. *)
let rec render st ctx ~report ?sugared path (node : checked) : Dom.node Js.t =
  match st.editing with
  | Some {at = Into p; _} when p = path ->
    ctx.placed <- true;
    (st.area :> Dom.node Js.t)
  | _ ->
    let block = is_block node in
    (* Inline, even for blocks, whose lines are divs within *)
    let el = Dom_html.createSpan doc in
    let classes = ["node"; "form-" ^ form typed node] in
    let classes = if path = st.cursor && st.editing = None then "selected" :: classes else classes in
    let here = List.filter_map (fun (p, msg) -> if p = path then Some msg else None) in
    let problems = here ctx.problems and warnings = here ctx.warnings in
    let classes =
      if problems <> [] then "error" :: classes
      else if warnings <> [] then "warning" :: classes
      else classes
    in
    el##.className := Js.string (String.concat " " classes);
    List.iter (fun message -> report {message; warning = false}) problems;
    if path = st.cursor && st.editing = None then
      List.iter (fun message -> report {message; warning = true}) warnings;
    let select ev =
      Dom_html.stopPropagation ev;
      Option.iter (leave st) st.editing;
      st.cursor <- path;
      st.message <- ""
    in
    el##.onclick := Dom_html.handler (fun ev -> select ev; !redraw (); Js._false);
    el##.ondblclick := Dom_html.handler (fun ev -> select ev; edit st; !redraw (); Js._false);
    let line = ref (el :> Dom.node Js.t) and indented = ref false in
    let pending = ref [] in
    let flush () =
      List.iter (fun notice -> Dom.appendChild el (problem_block !indented notice)) (List.rev !pending);
      pending := []
    in
    let report = if block then (fun notice -> pending := notice :: !pending) else report in
    let new_line indent =
      flush ();
      indented := indent;
      let div = Dom_html.createDiv doc in
      div##.className := Js.string (if indent then "line indent" else "line");
      Dom.appendChild el div;
      line := (div :> Dom.node Js.t)
    in
    (* The text before a break, which is put on one side of it. After a block,
       it's on a line of its own. *)
    let after_block = ref false in
    let put gap = function
      | Some (Ends_line indent) ->
        let gap = if !after_block then String.trim gap else trim_end gap in
        if gap <> "" then Dom.appendChild !line (code gap);
        new_line indent
      | Some (Starts_line indent) ->
        new_line indent;
        Dom.appendChild !line (code (String.trim gap ^ " "))
      | None -> if gap <> "" then Dom.appendChild !line (code gap)
    in
    let cell at =
      match st.editing with
      | Some cell when cell.at = at ->
        ctx.placed <- true;
        append_cell st !line at
      | _ -> ()
    in
    let breaks =
      List.mapi (fun i child -> if block then line_break node i child else None) (children typed node)
    in
    (* Brackets go on their own lines only when what's between them does *)
    let bracketed = List.exists Option.is_some breaks && closing_break node <> None in
    let gap = Buffer.create 16 in
    let take () = let g = Buffer.contents gap in Buffer.clear gap; g in
    ignore (List.fold_left (fun i -> function
        | Text t -> Buffer.add_string gap t; i
        | Part child ->
          let g = take () in
          (* Space after an opening bracket, to line up with the separators *)
          let g = if i = 0 && bracketed && String.trim g <> "" then String.trim g ^ " " else g in
          put g (List.nth breaks i);
          let p = path @ [i] in
          cell (Before p);
          if List.mem_assoc p ctx.evaluation.slots then Dom.appendChild !line (slot st ctx.evaluation p);
          Dom.appendChild !line (render st ctx ~report ~sugared:(shows_sugar typed node i) p child);
          cell (After p);
          after_block := is_block child;
          i + 1)
        0 (match inferred st path node with
            | Some _ -> List.map (fun n -> Text (write_literal n)) (Option.to_list (literal_at st path))
            | None -> parts ?sugared typed node));
    let g = take () in
    if bracketed then put (String.trim g) (closing_break node) else put g None;
    (* An inferred notation is shown only while it's selected, and apart from
       what's written *)
    if path = st.cursor && st.editing = None then
      Option.iter (fun (name, fields) ->
          let span = Dom_html.createSpan doc in
          span##.className := Js.string "inferred";
          Dom.appendChild span (text (" using " ^ String.concat "." (name :: fields)));
          Dom.appendChild !line span)
        (inferred st path node);
    flush ();
    (el :> Dom.node Js.t)

(* The cell's text and selection, as the browser has them *)
let read_cell st cell =
  let text = Js.Opt.case st.area##.textContent (fun () -> "") Js.to_string in
  let length = String.length text in
  let offset node offset =
    let node : Dom.node Js.t = Js.Opt.get node (fun () -> raise Not_found) in
    let is_text = Js.Opt.case st.area##.firstChild (fun () -> false) (fun child -> child == node) in
    if is_text then min offset length
    else if node == (st.area :> Dom.node Js.t) && offset = 0 then 0
    else length
  in
  let selection = Dom_html.window##getSelection in
  begin match offset selection##.anchorNode selection##.anchorOffset,
              offset selection##.focusNode selection##.focusOffset with
    | anchor, caret -> cell.anchor <- anchor; cell.caret <- caret
    | exception _ -> cell.anchor <- length; cell.caret <- length
  end;
  cell.text <- text

(* Puts the cell's text and selection in the browser, and focuses it *)
let show_cell st cell =
  let current = Js.Opt.case st.area##.textContent (fun () -> "") Js.to_string in
  if current <> cell.text then st.area##.textContent := Js.some (Js.string cell.text);
  st.area##focus;
  let range = doc##createRange in
  let length = String.length cell.text in
  let clamp n = max 0 (min length n) in
  let start = clamp (min cell.anchor cell.caret) and stop = clamp (max cell.anchor cell.caret) in
  begin match Js.Opt.to_option st.area##.firstChild with
    | Some child -> range##setStart child start; range##setEnd child stop
    | None ->
      range##setStart (st.area :> Dom.node Js.t) 0;
      range##setEnd (st.area :> Dom.node Js.t) 0
  end;
  let selection = Dom_html.window##getSelection in
  selection##removeAllRanges;
  selection##addRange range

(* The program as last checked, with its type errors, warnings, and
   evaluation, which are only found again when it changes *)
type analysis = {
  of_doc : expr;
  program : path Type.expr;
  problems : (path * string) list;
  warnings : (path * string) list;
  evaluation : evaluation;
}

let analysis = ref None

(* Calls [f] once the browser has had a turn. A message is used, since
   setTimeout waits at least 4ms once it's called repeatedly. *)
let soon =
  let waiting = Queue.create () in
  let channel = Js.Unsafe.new_obj Js.Unsafe.global##._MessageChannel [||] in
  channel##.port1##.onmessage := Js.wrap_callback (fun _ -> (Queue.pop waiting) ());
  fun f ->
    Queue.push f waiting;
    channel##.port2##postMessage 0

(* Runs the evaluation a slice at a time, while it's still the program's,
   filling in values as they're found, and drawing it all again if literals
   are found that their notations don't read *)
let rec continue_later ev =
  soon (fun () ->
      match !analysis with
      | Some a when a.evaluation == ev ->
        let problems = ev.problems in
        run ev;
        if ev.problems != problems then !redraw ()
        else if not !showing_types then List.iter (fun (path, el) -> fill_slot ev path el) !slot_elements;
        if ev.rest <> None then continue_later ev
      | _ -> ())

(* Checks the program and starts evaluating it, if it's changed. Its first
   slice runs now, so values found quickly are drawn straight away. *)
let analyse st =
  match !analysis with
  | Some a when a.of_doc == st.doc -> a
  | _ ->
    let program, errors =
      match locate [] (root st) with
      | E located -> check ~vars:prelude.vars located
      | _ -> invalid_arg "analyse"
    in
    let warnings, problems = List.partition (fun (_, problem) -> is_warning problem) errors in
    let described = List.map (fun (path, problem) -> path, Type.describe problem) in
    let a = {
      of_doc = st.doc; program; problems = described problems; warnings = described warnings;
      evaluation = evaluation st.doc program (List.map fst errors);
    } in
    analysis := Some a;
    run a.evaluation;
    if a.evaluation.rest <> None then continue_later a.evaluation;
    a

(* The menu of notations, under the literal it's for *)
let draw_menu st (editor : Dom_html.element Js.t) =
  match st.menu with
  | Some m when m.where = st.cursor && st.editing = None && literal_at st m.where <> None ->
    Js.Opt.iter (editor##querySelector (Js.string ".node.selected")) (fun node ->
        let box = node##getBoundingClientRect and outer = editor##getBoundingClientRect in
        let el = Dom_html.createDiv doc in
        el##.className := Js.string "menu";
        el##.style##.top := Js.string (Printf.sprintf "%gpx" (Js.to_float box##.bottom -. Js.to_float outer##.top));
        el##.style##.left := Js.string (Printf.sprintf "%gpx" (Js.to_float box##.left -. Js.to_float outer##.left));
        List.iteri (fun i choice ->
            let item = Dom_html.createDiv doc in
            item##.className := Js.string (if i = m.picked then "choice picked" else "choice");
            Dom.appendChild item (text (choice_label choice));
            item##.onclick := Dom_html.handler (fun ev ->
                Dom_html.stopPropagation ev;
                m.picked <- i;
                choose st m;
                !redraw ();
                Js._false);
            Dom.appendChild el item)
          m.choices;
        Dom.appendChild editor el)
  | _ -> st.menu <- None

let draw st =
  let {program; problems; warnings; evaluation = values; _} = analyse st in
  (* Beside the program: the values found, or the types, as if found *)
  let evaluation =
    if not !showing_types then values
    else types program
  in
  let root = E program in
  let editor = Dom_html.getElementById "editor" in
  (* An input for arguments being typed in stays focused *)
  let focused =
    Js.Opt.to_option doc##.activeElement
    |> Fun.flip Option.bind (fun active ->
        Hashtbl.fold (fun _ input found ->
            if (input :> Dom_html.element Js.t) == active then Some (input, input##.selectionStart, input##.selectionEnd)
            else found)
          argument_inputs None)
  in
  editor##.innerHTML := Js.string "";
  slot_elements := [];
  let ctx = {evaluation; problems = problems @ values.problems; warnings; placed = false} in
  let cell at =
    match st.editing with
    | Some cell when cell.at = at ->
      ctx.placed <- true;
      append_cell st editor at
    | _ -> ()
  in
  if List.mem_assoc [] evaluation.slots then Dom.appendChild editor (slot st evaluation []);
  cell (Before []);
  let pending = ref [] in
  Dom.appendChild editor (render st ctx ~report:(fun notice -> pending := notice :: !pending) [] root);
  cell (After []);
  if st.editing <> None && not ctx.placed then Dom.appendChild editor st.area;
  List.iter (fun notice -> Dom.appendChild editor (problem_block false notice)) (List.rev !pending);
  (* What a call returns is shown in its slot if its body's last expression
     is on the same line *)
  let top path = Option.map (fun (el, _) -> (el##getBoundingClientRect)##.top) (List.assoc_opt path !slot_elements) in
  merged := List.filter_map (fun (path, (slot, _)) ->
      match slot with
      | Call {returns = Some r; _} ->
        begin match top path, top r with
          | Some a, Some b when Float.abs (Js.to_float a -. Js.to_float b) < 1. -> Some r
          | _ -> None
        end
      | _ -> None)
      evaluation.slots;
  List.iter (fun r ->
      match List.assoc_opt r evaluation.slots, List.assoc_opt r !slot_elements with
      | Some (Call _, _), Some (el, _) ->
        let call = List.find_map (fun (path, (slot, _)) ->
            match slot with Call {returns = Some r'; _} when r' = r -> Some path | _ -> None)
            evaluation.slots
        in
        Option.iter (fun path ->
            Option.iter (fun (parent, _) -> el##.style##.marginLeft := Js.string ""; Dom.appendChild parent el)
              (List.assoc_opt path !slot_elements))
          call
      | _ -> ())
    !merged;
  List.iter (fun (path, els) -> fill_slot evaluation path els) !slot_elements;
  let set id s = (Dom_html.getElementById id)##.textContent := Js.some (Js.string s) in
  (* Why the prelude didn't load, and what's happened in the editor *)
  set "output" (String.concat "\n" (List.filter (( <> ) "") [prelude_error; st.message]));
  set "source" (print untyped (E st.doc));
  Option.iter (show_cell st) st.editing;
  draw_menu st editor;
  Option.iter (fun (input, start, stop) ->
      input##focus;
      input##.selectionStart := start;
      input##.selectionEnd := stop)
    focused

let move st path = if find untyped (root st) path <> None then st.cursor <- path

let normal_key st key =
  let last = List.length st.cursor - 1 in
  let sibling d =
    if last >= 0 && List.nth st.cursor last + d >= 0 then
      move st (List.mapi (fun i x -> if i = last then x + d else x) st.cursor)
  in
  match key with
  | "ArrowLeft" | "h" -> sibling (-1); true
  | "ArrowRight" | "l" -> sibling 1; true
  | "ArrowUp" | "k" ->
    if last >= 0 then st.cursor <- List.filteri (fun i _ -> i < last) st.cursor;
    true
  | "ArrowDown" | "j" -> move st (st.cursor @ [0]); true
  | "Enter" | "i" -> edit st; true
  | "I" -> insert st ~before:true; true
  | "A" -> insert st ~before:false; true
  | "d" | "Delete" | "Backspace" -> delete st; true
  | "K" -> move_row st true; true
  | "J" -> move_row st false; true
  | "o" -> insert_row st true; true
  | "O" -> insert_row st false; true
  | "n" -> open_menu st; true
  | "u" ->
    begin match st.undo with
      | previous :: rest ->
        st.doc <- previous;
        st.undo <- rest;
        st.cursor <- valid (root st) st.cursor;
        save st
      | [] -> st.message <- "nothing to undo"
    end;
    true
  | _ -> false

let () =
  let program =
    let source = Option.value (load ()) ~default:"let id(x) = x in id(#hello)" in
    try strip (Parsing.parse source) with Parsing.Syntax_error _ -> hole_expr
  in
  let area = Dom_html.createSpan doc in
  area##.className := Js.string "cell";
  area##setAttribute (Js.string "contenteditable") (Js.string "plaintext-only");
  area##setAttribute (Js.string "spellcheck") (Js.string "false");
  let st = {doc = program; cursor = []; editing = None; message = ""; undo = []; area; menu = None} in
  redraw := (fun () -> draw st);
  arguments_changed := (fun () -> analysis := None; draw st);
  let composing ev = Js.to_bool (Js.Unsafe.coerce ev)##.isComposing in
  (* Typing finishes tokens, but deleting doesn't, so they can be changed *)
  let changed ~typed =
    Option.iter (fun cell ->
        read_cell st cell;
        ignore (if typed then commit st cell ~all:false else settle st cell);
        st.message <- "";
        draw st)
      st.editing
  in
  let listen event f =
    ignore (Dom_html.addEventListener area (Dom_html.Event.make event) (Dom_html.handler f) Js._false)
  in
  listen "input" (fun ev ->
      if not (composing ev) then begin
        let kind = Js.Optdef.case (Js.Unsafe.coerce ev)##.inputType (fun () -> "") Js.to_string in
        changed ~typed:(String.starts_with ~prefix:"insert" kind)
      end;
      Js._true);
  listen "compositionend" (fun _ -> changed ~typed:true; Js._true);
  (* Values or types beside the program. A button clicked isn't kept
     focused, so keys go on to the editor. *)
  let buttons = doc##querySelectorAll (Js.string "#beside button") in
  let each f = for i = 0 to buttons##.length - 1 do Js.Opt.iter (buttons##item i) f done in
  let for_types b =
    Js.Opt.case (b##getAttribute (Js.string "data-beside")) (fun () -> false) (fun v -> Js.to_string v = "types")
  in
  let pressed () =
    each (fun b -> b##setAttribute (Js.string "aria-pressed") (Js.string (string_of_bool (for_types b = !showing_types))))
  in
  each (fun b ->
      b##.onmousedown := Dom_html.handler (fun _ -> Js._false);
      b##.onclick := Dom_html.handler (fun _ ->
          show_types (for_types b);
          pressed ();
          b##blur;
          draw st;
          Js._false));
  pressed ();
  let inside = Dom_html.handler (fun ev -> Dom_html.stopPropagation ev; Js._true) in
  area##.onclick := inside;
  area##.ondblclick := inside;
  doc##.onkeydown := Dom_html.handler (fun ev ->
      let key = Js.Optdef.case ev##.key (fun () -> "") Js.to_string in
      let modified = Js.to_bool ev##.ctrlKey || Js.to_bool ev##.metaKey || Js.to_bool ev##.altKey in
      let handled =
        match st.editing with
        | Some cell ->
          not (composing ev) && begin
            read_cell st cell;
            editing_key st cell key (Js.to_bool ev##.shiftKey)
          end
        | None when modified -> false
        | None ->
          match st.menu with
          | Some m when menu_key st m key -> true
          | _ -> normal_key st key
      in
      if handled then begin
        draw st;
        Js._false
      end else Js._true);
  draw st
