(* The workspace: a structure editor for Mu programs, in the browser.

   The program is a tree, which is checked and drawn from its shape. A
   cursor moves between nodes. A node is deleted, leaving a hole, or
   replaced: text is typed in place of it, and once it's done, it's read
   there, framed by what the place needs, with `?` in it standing for the
   node it replaces. *)
open Js_of_ocaml
open Bootstrap

let doc = Dom_html.document

(* How long each part of checking and drawing takes, by what it is, while
   the page sets window.muProfile, which window.muTimings gives as text and
   window.muTimingsReset clears *)
let profiling = Js.Optdef.test (Js.Unsafe.get Dom_html.window "muProfile")
let clock () = Js.to_float (Js.Unsafe.meth_call (Js.Unsafe.get Dom_html.window "performance") "now" [||])
let timings : (string, float * int) Hashtbl.t = Hashtbl.create 16
let timed name f =
  if not profiling then f ()
  else begin
    let start = clock () in
    Fun.protect f ~finally:(fun () ->
        let t, n = Option.value (Hashtbl.find_opt timings name) ~default:(0., 0) in
        Hashtbl.replace timings name (t +. clock () -. start, n + 1))
  end
let () =
  Js.Unsafe.set Dom_html.window "muTimingsReset" (Js.wrap_callback (fun () -> Hashtbl.reset timings));
  Js.Unsafe.set Dom_html.window "muTimings" (Js.wrap_callback (fun () ->
      Js.string (String.concat "\n" (List.map (fun (name, (t, n)) -> Printf.sprintf "%8.0f ms %5d  %s" t n name)
                                       (List.sort (fun (_, (a, _)) (_, (b, _)) -> Float.compare b a)
                                          (List.of_seq (Hashtbl.to_seq timings)))))))

(* The prelude, or if it doesn't load, an empty one and why *)
let prelude, prelude_error =
  match load_prelude Prelude.source with
  | Ok prelude -> prelude, ""
  | Error msg -> {vars = []; env = []; bindings = Runtime.no_bindings}, msg

let ( let* ) = Option.bind

type path = int list

(* Tables by path. The standard hash only sees a list's first few items,
   which deep paths share, like those down a long chain of lets, so it's
   of the whole path. *)
module Paths = Hashtbl.Make (struct
    type t = path
    let equal = ( = )
    let hash path = List.fold_left (fun h i -> (h * 31) + i) 17 path land max_int
  end)

(* A list by path, looked up through a table of it, which is made again
   only when the list isn't the one it was made of. The first of a path's
   entries is the one found, as with List.assoc. *)
let index () =
  let made = ref (None, Paths.create 1) in
  fun list ->
    match !made with
    | Some l, table when l == list -> table
    | _ ->
      let table = Paths.create 256 in
      List.iter (fun (path, x) -> if not (Paths.mem table path) then Paths.add table path x) list;
      made := (Some list, table);
      table

let assoc index path list = Paths.find_opt (index list) path
let mem_assoc index path list = Paths.mem (index list) path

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
  | Entry of string * ('e, 'p) node (* a record's field *)
  | Rest of ('e, 'p) node option (* `..r` in a record, and `..` in a record pattern *)
  | Clause of 'p * 'e
  | Binding of 'p * 'e (* a let's `p = e`, without the body *)
  | Bound of 'p * 'e (* a bind's `p <- e`, without the body *)
  | Declaration of string * Annot.t option (* an abstract type's name, or an alias's `t = ty` *)
  | Acc of 'p * 'e (* a recur's accumulator, `p = init` *)

(* How to see the shapes of a tree's nodes, checked or not, and the
   comments on its expressions *)
type ('e, 'p) shapes = {of_expr : 'e -> ('e, 'p) Expr.t; of_pat : 'p -> 'p Pat.t; comment_of : 'e -> string option}

let untyped = {
  of_expr = (fun (e : _ Expr.untyped) -> e.expr);
  of_pat = (fun (p : _ Pat.untyped) -> p.pat);
  comment_of = (fun (e : _ Expr.untyped) -> e.comment);
}
let typed = {
  of_expr = (fun (e : _ Type.expr) -> e.expr);
  of_pat = (fun (p : _ Type.pat) -> p.pat);
  comment_of = (fun (e : _ Type.expr) -> e.comment);
}

(* The program, which has no locations *)
type expr = unit Expr.untyped
type pat = unit Pat.untyped
type tree = (expr, pat) node

(* The program checked, located by path *)
type checked = (path Type.expr, path Type.pat) node

(* What's read from text, located in it *)
type fragment = (Parsing.span Expr.untyped, Parsing.span Pat.untyped) node

let hole_expr : expr = {expr = Hole; loc = (); comment = None}
let wildcard : pat = {pat = Wildcard; loc = ()}

let rec strip (e : _ Expr.untyped) : expr = {expr = Expr.map strip strip_pat e.expr; loc = (); comment = e.comment}
and strip_pat (p : _ Pat.untyped) : pat = {pat = Pat.map strip_pat p.pat; loc = ()}

let rec strip_node : fragment -> tree = function
  | E e -> E (strip e)
  | P p -> P (strip_pat p)
  | T ann -> T ann
  | Entry (name, x) -> Entry (name, strip_node x)
  | Rest x -> Rest (Option.map strip_node x)
  | Clause (p, e) -> Clause (strip_pat p, strip e)
  | Binding (p, e) -> Binding (strip_pat p, strip e)
  | Bound (p, e) -> Bound (strip_pat p, strip e)
  | Declaration (name, ann) -> Declaration (name, ann)
  | Acc (p, e) -> Acc (strip_pat p, strip e)

(* A let or an entry whose value is a function, which is written
   `let f x = e` or `{.f x = e}` *)
(* Whether an entry's value is the variable it's named after, which is
   written as the name alone *)
let punned s name = function
  | E e -> (match s.of_expr e with Var v -> v = name && s.comment_of e = None | _ -> false)
  | P q -> (match s.of_pat q with Var v -> v = name | _ -> false)
  | _ -> false

let sugar s = function
  | Binding (p, e) ->
    begin match s.of_pat p, s.of_expr e with
      | Var _, Function _ -> true
      | _ -> false
    end
  | Entry (_, E e) -> (match s.of_expr e with Function _ -> true | _ -> false)
  | _ -> false

(* Whether a node's [i]th child is a function written `x = e` *)
let shows_sugar s node i =
  match node with
  | Binding _ -> i = 1 && sugar s node
  | Entry _ -> i = 0 && sugar s node
  | _ -> false

let rec annotation : Annot.t -> string = function
  | Var name -> "'" ^ name
  | Name name -> name
  | Tuple items -> "(" ^ String.concat ", " (List.map annotation items) ^ ")"
  | Record {fields; rest} ->
    let field (name, field) =
      match field with
      | Annot.Present ty -> name ^ " : " ^ annotation ty
      | field -> flag name field
    in
    let rest = match rest with Some r -> [".." ^ annotation r] | None -> [] in
    "{" ^ String.concat ", " (List.map field fields @ rest) ^ "}"
  | Variant {fields; rest} ->
    let tag (name, field) =
      match field with
      | Annot.Present (Tuple []) -> "#" ^ name
      | Present ty -> "#" ^ name ^ " " ^ atomic_annotation ty
      | field -> flag ("#" ^ name) field
    in
    let rest = match rest with Some r -> [".." ^ annotation r] | None -> [] in
    "[" ^ String.concat ", " (List.map tag fields @ rest) ^ "]"
  | Function (input, output) -> atomic_annotation input ^ " -> " ^ annotation output
  | Rec (name, body) -> "rec '" ^ name ^ ". " ^ annotation body
  | Corec (name, body) -> "corec '" ^ name ^ ". " ^ annotation body

(* A field that's absent, `-name`, or a flag, `name?` or `name?'p` *)
and flag name : Annot.field -> string = function
  | Absent -> "-" ^ name
  | Flag None -> name ^ "?"
  | Flag (Some p) -> name ^ "?'" ^ p
  | Present ty -> name ^ " : " ^ annotation ty

(* A type where it's a part of what's around it, in parentheses if it would
   go on past its end *)
and atomic_annotation = function
  | Function _ | Rec _ | Corec _ as ty -> "(" ^ annotation ty ^ ")"
  | ty -> annotation ty

(* A node's concrete syntax: its text, and the nodes within it. A function
   can be [sugared], written `(x) = e`. An expression's comment is a line
   before it for each of its lines, unless [comments] is false. *)
type ('e, 'p) part = Text of string | Part of ('e, 'p) node

(* How what's imported is shown: as it's written, or, in a file, which
   imports only hashes and can't change, by the names of the files *)
let import_shown : (string -> string) ref = ref Fun.id

let parts ?(sugared = false) ?(comments = true) ?(imports = Fun.id) s node =
  let sep_by sep groups =
    List.concat (List.mapi (fun i group -> if i = 0 then group else Text sep :: group) groups)
  in
  let parens cond node = if cond then [Text "("; Part node; Text ")"] else [Part node] in
  (* A comment before an expression is read with it, except before an
     argument, or what a postfix follows, where it would be on the postfix *)
  let commented x = comments && s.comment_of x <> None in
  (* What can be an argument, a payload, or have a field taken, as it is. A
     literal's notation is in parentheses there, to be clear. *)
  let atomic x =
    not (commented x)
    && match s.of_expr x with
    | Var _ | Hole | Import _ | Tuple _ | Record _ | Variant (_, None) | Field _ -> true
    | Literal n -> n.notation = None || n.inferred
    | _ -> false
  in
  (* What would take in what's after it *)
  let open_ended x =
    match s.of_expr x with
    | Let _ | Function _ | Abstract _ | Alias _ | Recur _ | Corecur _ | With _ | Bind _ -> true
    | _ -> false
  in
  let postfixed x = match s.of_expr x with Match _ | Notated _ -> true | _ -> false in
  (* The operand of `&`, `~`, `^`, `forget`, `the T` and `pure`, which takes
     no postfix *)
  let operand x = parens (open_ended x || postfixed x) (E x) in
  (* What a match or `using` follows. A literal before `using` would be its
     notation. *)
  let postfix_base x =
    let literal = match s.of_expr x with Literal _ -> true | _ -> false in
    parens (open_ended x || commented x || literal) (E x)
  in
  let atomic_pattern q =
    match s.of_pat q with
    | Var _ | Wildcard | Tuple _ | Record _ | Variant (_, None) -> true
    | Literal n -> n.notation = None || n.inferred
    | _ -> false
  in
  let rec open_pattern q =
    match s.of_pat q with
    | The _ -> true
    | Roll r | Unfold r -> (match s.of_pat r with Or _ | As _ -> false | _ -> open_pattern r)
    | _ -> false
  in
  let params ps = sep_by " " (List.map (fun q -> parens (not (atomic_pattern q)) (P q)) ps) in
  let function_parts arrow f =
    match s.of_expr f with
    | Function {params = ps; body} -> params ps @ [Text (" " ^ arrow ^ " "); Part (E body)]
    | _ -> invalid_arg "function_parts"
  in
  match node with
  | E x ->
    let comment =
      match s.comment_of x with
      | Some c when comments -> List.map (fun line -> Text ("; " ^ line ^ "\n")) (String.split_on_char '\n' c)
      | _ -> []
    in
    comment @ begin match s.of_expr x with
      | Var name -> [Text name]
      | Hole -> [Text "_"]
      | Literal n -> [Text (write_literal n)]
      | Import target -> [Text ("import " ^ imports target)]
      | Tuple items -> Text "(" :: sep_by ", " (List.map (fun x -> [Part (E x)]) items) @ [Text ")"]
      | Record {fields; rest} ->
        let entries = List.map (fun (name, x) -> [Part (Entry (name, E x))]) fields in
        let rest = match rest with Some r -> [[Part (Rest (Some (E r)))]] | None -> [] in
        Text "{" :: sep_by ", " (entries @ rest) @ [Text "}"]
      | Field (l, name) -> parens (not (atomic l)) (E l) @ [Text ("." ^ name)]
      | Variant (tag, None) -> [Text ("#" ^ tag)]
      | Variant (tag, Some x) -> Text ("#" ^ tag ^ " ") :: parens (not (atomic x)) (E x)
      | Match (l, clauses) ->
        postfix_base l
        @ Text " [" :: sep_by ", " (List.map (fun (q, b) -> [Part (Clause (q, b))]) clauses) @ [Text "]"]
      | Function _ when sugared -> Text " " :: function_parts "=" x
      | Function _ -> Text "fun " :: function_parts "->" x
      | Apply {f; args} ->
        (* A tag before arguments would take the first as its payload *)
        let bare = atomic f && (match s.of_expr f with Variant _ -> false | _ -> true) in
        parens (not bare) (E f) @ List.concat_map (fun x -> Text " " :: parens (not (atomic x)) (E x)) args
      | Let {pat; defn; body} -> [Text "let "; Part (Binding (pat, defn)); Text " in "; Part (E body)]
      | Roll r -> Text "&" :: operand r
      | Recur {name; root; input; accs; body} ->
        [Text ("recur " ^ name ^ "("); Part (P root); Text " <- "; Part (E input)]
        @ List.concat_map (fun (q, init) -> [Text ", "; Part (Acc (q, init))]) accs
        @ [Text ") do "; Part (E body)]
      | Forget r -> Text "forget " :: operand r
      | Fold r -> Text "~" :: operand r
      | Corecur {name; seeds; body} ->
        [Text ("corecur " ^ name ^ "(")]
        @ sep_by ", " (List.map (fun (q, init) -> [Part (Acc (q, init))]) seeds)
        @ [Text ") do "; Part (E body)]
      | Finished r -> Text "^" :: operand r
      | The (ann, r) -> [Text "the "; Part (T ann); Text " "] @ operand r
      | Notated (r, (name, fields)) -> postfix_base r @ [Text (" using " ^ String.concat "." (name :: fields))]
      | With {builder; body} -> [Text "with "; Part (E builder); Text " do "; Part (E body)]
      | Bind {pat; defn; body} -> [Text "let "; Part (Bound (pat, defn)); Text " in "; Part (E body)]
      | Pure r -> Text "pure " :: operand r
      | Abstract (name, body) -> [Text "abstract "; Part (Declaration (name, None)); Text " in "; Part (E body)]
      | Alias (name, ann, body) -> [Text "type "; Part (Declaration (name, Some ann)); Text " in "; Part (E body)]
    end
  | P q ->
    begin match s.of_pat q with
      | Var name -> [Text name]
      | Wildcard -> [Text "_"]
      | Literal n -> [Text (write_literal n)]
      | Tuple items -> Text "(" :: sep_by ", " (List.map (fun x -> [Part (P x)]) items) @ [Text ")"]
      | Record {fields; rest} ->
        let entries = List.map (fun (name, x) -> [Part (Entry (name, P x))]) fields in
        let rest = if rest then [[Part (Rest None)]] else [] in
        Text "{" :: sep_by ", " (entries @ rest) @ [Text "}"]
      | Variant (tag, None) -> [Text ("#" ^ tag)]
      | Variant (tag, Some r) -> Text ("#" ^ tag ^ " ") :: parens (not (atomic_pattern r)) (P r)
      | Roll r -> Text "&" :: parens (match s.of_pat r with Or _ | As _ -> true | _ -> false) (P r)
      | Unfold r -> Text "~" :: parens (match s.of_pat r with Or _ | As _ -> true | _ -> false) (P r)
      | The (ann, r) -> [Text "the "; Part (T ann); Text " "; Part (P r)]
      | Or (l, r) ->
        parens (match s.of_pat l with Or _ | As _ -> true | _ -> open_pattern l) (P l)
        @ Text " or " :: parens (match s.of_pat r with As _ -> true | _ -> false) (P r)
      | As (l, name) -> parens (open_pattern l) (P l) @ [Text (" as " ^ name)]
    end
  | T ann -> [Text (annotation ann)]
  | Entry (name, x) when sugar s node -> [Text name; Part x]
  (* Punned, for what's named after it, which is the whole of the text *)
  | Entry (name, x) when punned s name x -> [Part x]
  | Entry (name, x) -> [Text (name ^ " = "); Part x]
  | Rest (Some x) -> [Text ".."; Part x]
  | Rest None -> [Text ".."]
  | Clause (q, b) -> [Part (P q); Text " -> "; Part (E b)]
  | Binding (q, d) when sugar s node -> [Part (P q); Part (E d)]
  | Binding (q, d) | Acc (q, d) -> [Part (P q); Text " = "; Part (E d)]
  | Bound (q, d) -> [Part (P q); Text " <- "; Part (E d)]
  | Declaration (name, None) -> [Text name]
  | Declaration (name, Some ann) -> [Text (name ^ " = "); Part (T ann)]

let children s node = List.filter_map (function Part n -> Some n | Text _ -> None) (parts s node)

let form s = function
  | E x ->
    begin match s.of_expr x with
      | Tuple _ -> "tuple" | Record _ -> "record" | Field _ -> "field" | Variant _ -> "variant" | Match _ -> "match"
      | Function _ -> "fun" | Apply _ -> "apply" | Import _ -> "import" | Var _ -> "var" | Let _ -> "let"
      | Roll _ -> "roll" | Recur _ -> "recur" | Forget _ -> "forget" | Fold _ -> "fold"
      | Corecur _ -> "corecur" | Finished _ -> "finished" | The _ -> "the" | Abstract _ -> "abstract"
      | Alias _ -> "alias" | Literal _ -> "literal" | With _ -> "with" | Bind _ -> "bind"
      | Pure _ -> "pure" | Notated _ -> "notated" | Hole -> "hole"
    end
  | P q ->
    begin match s.of_pat q with
      | Var _ -> "var" | Wildcard -> "wildcard" | Tuple _ -> "tuple" | Record _ -> "record" | Variant _ -> "variant"
      | Roll _ -> "roll" | Unfold _ -> "unfold" | The _ -> "the" | Or _ -> "or" | As _ -> "as" | Literal _ -> "literal"
    end
  | T _ -> "type"
  | Entry _ -> "entry"
  | Rest _ -> "rest"
  | Clause _ -> "clause"
  | Binding _ -> "binding"
  | Bound _ -> "bound"
  | Declaration _ -> "declaration"
  | Acc _ -> "accumulator"

(* Holes, and wildcards, which are what's missing from a pattern *)
let is_hole s = function
  | E x -> (match s.of_expr x with Hole -> true | _ -> false)
  | P q -> (match s.of_pat q with Wildcard -> true | _ -> false)
  | _ -> false

let hole node = is_hole untyped node

(* Constructs that bind names for what follows them, a line each, ending in
   `in`: lets, binds, abstract types and aliases. Their first child is the
   line, and their second, what follows. *)
let chained s node = List.mem (form s node) ["let"; "bind"; "abstract"; "alias"]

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
let print_spans ?sugared ?comments ?imports s node =
  let buf = Buffer.create 64 and spans = ref [] in
  let rec go ?sugared path node =
    let start = Buffer.length buf in
    ignore (List.fold_left (fun i -> function
        | Text t -> Buffer.add_string buf t; i
        | Part child -> go ~sugared:(shows_sugar s node i) (path @ [i]) child; i + 1)
        0 (parts ?sugared ?comments ?imports s node));
    spans := (path, (start, Buffer.length buf)) :: !spans
  in
  go ?sugared [] node;
  Buffer.contents buf, !spans

let print ?sugared s node = fst (print_spans ?sugared s node)

(* Whether the node at a path in the program is a function written
   `x = e`, and that node's syntax and text *)
let sugared root path =
  match split path with
  | Some (parent, i) -> shows_sugar untyped (get untyped root parent) i
  | None -> false

let print_spans_at ?comments root path =
  print_spans ~sugared:(sugared root path) ?comments ~imports:!import_shown untyped (get untyped root path)
let print_at ?comments root path = fst (print_spans_at ?comments root path)

(* A node with new children, which must be the kinds of node it can hold, and
the location [loc], if it has one *)
let rebuild_at (type a l) (loc : l) (node : (a Expr.untyped, a Pat.untyped) node)
    (children : (l Expr.untyped, l Pat.untyped) node list) : (l Expr.untyped, l Pat.untyped) node =
  let bad () = invalid_arg "rebuild" in
  let e = function E x -> x | _ -> bad () in
  let p = function P x -> x | _ -> bad () in
  let entries get cs = List.map (function Entry (name, x) -> name, get x | _ -> bad ()) cs in
  match node, children with
  | E x, cs ->
    let shape : (l Expr.untyped, l Pat.untyped) Expr.t =
      match x.expr, cs with
      | Tuple _, cs -> Tuple (List.map e cs)
      | Record _, cs ->
        let cs, rest =
          match List.rev cs with
          | Rest (Some r) :: rest -> List.rev rest, Some (e r)
          | _ -> cs, None
        in
        Record {fields = entries e cs; rest}
      | Field (_, name), [l] -> Field (e l, name)
      | Variant (tag, _), [] -> Variant (tag, None)
      | Variant (tag, _), [x] -> Variant (tag, Some (e x))
      | Match _, l :: cs ->
        Match (e l, List.map (function Clause (q, b) -> q, b | _ -> bad ()) cs)
      | Function _, cs ->
        begin match List.rev cs with
          | E body :: (_ :: _ as params) -> Function {params = List.rev_map p params; body}
          | _ -> bad ()
        end
      | Apply _, f :: (_ :: _ as args) -> Apply {f = e f; args = List.map e args}
      | Let _, [Binding (pat, defn); body] -> Let {pat; defn; body = e body}
      | Roll _, [r] -> Roll (e r)
      | Recur r, P root :: E input :: cs ->
        begin match List.rev cs with
          | E body :: accs ->
            let accs = List.rev_map (function Acc (q, init) -> q, init | _ -> bad ()) accs in
            Recur {name = r.name; root; input; accs; body}
          | _ -> bad ()
        end
      | Forget _, [r] -> Forget (e r)
      | Fold _, [r] -> Fold (e r)
      | Corecur r, cs ->
        begin match List.rev cs with
          | E body :: seeds ->
            let seeds = List.rev_map (function Acc (q, init) -> q, init | _ -> bad ()) seeds in
            Corecur {name = r.name; seeds; body}
          | _ -> bad ()
        end
      | Finished _, [r] -> Finished (e r)
      | The _, [T ann; r] -> The (ann, e r)
      | Notated (_, notation), [r] -> Notated (e r, notation)
      | With _, [builder; body] -> With {builder = e builder; body = e body}
      | Bind _, [Bound (pat, defn); body] -> Bind {pat; defn; body = e body}
      | Pure _, [r] -> Pure (e r)
      | Abstract _, [Declaration (name, None); body] -> Abstract (name, e body)
      | Alias _, [Declaration (name, Some ann); body] -> Alias (name, ann, e body)
      | Var name, [] -> Var name
      | Import hash, [] -> Import hash
      | Literal n, [] -> Literal n
      | Hole, [] -> Hole
      | _ -> bad ()
    in
    E {expr = shape; loc; comment = x.comment}
  | P x, cs ->
    let shape : l Pat.untyped Pat.t =
      match x.pat, cs with
      | Tuple _, cs -> Tuple (List.map p cs)
      | Record _, cs ->
        let cs, rest =
          match List.rev cs with
          | Rest None :: rest -> List.rev rest, true
          | _ -> cs, false
        in
        Record {fields = entries p cs; rest}
      | Variant (tag, _), [] -> Variant (tag, None)
      | Variant (tag, _), [q] -> Variant (tag, Some (p q))
      | Roll _, [r] -> Roll (p r)
      | Unfold _, [r] -> Unfold (p r)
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
  | Rest (Some _), [x] -> Rest (Some x)
  | Rest None, [] -> Rest None
  | Clause _, [P q; E b] -> Clause (q, b)
  | Binding _, [P q; E d] -> Binding (q, d)
  | Bound _, [P q; E d] -> Bound (q, d)
  | Declaration (name, None), [] -> Declaration (name, None)
  | Declaration (name, Some _), [T ann] -> Declaration (name, Some ann)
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

let record_frame = list_frame "{" "}" parse_expr "name = _" (fun read ->
    match shape_of read with Some (Record _) -> Some (Some ([], 0), children untyped read) | _ -> None)

(* A tuple's items, after one more, so that one item is read as one *)
let tuple_frame = list_frame "(_, " ")" parse_expr "_" (fun read ->
    match shape_of read with Some (Tuple _) -> Some (Some ([], 1), List.tl (children untyped read)) | _ -> None)

let clauses_frame = list_frame "_ [" "]" parse_expr "_ -> _" (fun read ->
    match shape_of read with
    | Some (Match (l, _)) when hole (E l) -> Some (Some ([], 1), List.tl (children untyped read))
    | _ -> None)

let accs_frame = list_frame "recur f(_ <- _, " ") do _" parse_expr "_ = _" (fun read ->
    match shape_of read with
    | Some (Recur {root; input; body; _}) when hole (P root) && hole (E input) && hole (E body) ->
      Some (Some ([], 2), all_but_last (List.drop 2 (children untyped read)))
    | _ -> None)

let seeds_frame = list_frame "corecur f(" ") do _" parse_expr "_ = _" (fun read ->
    match shape_of read with
    | Some (Corecur {body; _}) when hole (E body) -> Some (Some ([], 0), all_but_last (children untyped read))
    | _ -> None)

let pat_record_frame = list_frame "{" "}" parse_pat "name = _" (fun read ->
    match pat_shape_of read with Some (Record _) -> Some (Some ([], 0), children untyped read) | _ -> None)

let pat_tuple_frame = list_frame "(_, " ")" parse_pat "_" (fun read ->
    match pat_shape_of read with Some (Tuple _) -> Some (Some ([], 1), List.tl (children untyped read)) | _ -> None)

(* A function written `x = e`, as a let's *)
let lambda_frame = list_frame "let f " " in _" parse_expr "_ = _" (fun read ->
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
      | Tuple _ -> Some (tuple_frame, 0, 0)
      | Record _ -> Some (record_frame, 0, 0)
      (* What's typed for an argument or a parameter is one, as it's
         written by itself, without the parentheses around it *)
      | Function _ -> Some (pat_frame, 0, 1)
      | Apply _ -> Some (expr_frame, 1, 0)
      | Match _ -> Some (clauses_frame, 1, 0)
      | Recur _ -> Some (accs_frame, 2, 1)
      | Corecur _ -> Some (seeds_frame, 0, 1)
      | _ -> None
    end
  | P p ->
    begin match p.pat with
      | Tuple _ -> Some (pat_tuple_frame, 0, 0)
      | Record _ -> Some (pat_record_frame, 0, 0)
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

(* Reads [src] in a frame, with whatever it's missing filled in at its end.
   What's filled in must finish with the frame's suffix, rather than the
   suffix being taken into what's read. Returns the text with what was
   filled in, and what's read. *)
let read frame src =
  let token_list text = List.map (fun (token, _, _) -> token) (tokens text) in
  let suffix = token_list frame.suffix in
  let rec go src added n =
    match frame.parse src with
    | read ->
      let added = token_list added in
      let extra = List.length added - List.length suffix in
      if extra >= 0 && List.drop extra added = suffix then Some (src, read) else None
    | exception Parsing.Syntax_error {pos; expected = Some token; _} when n < 100 && pos >= String.length src ->
      let token = " " ^ token in
      go (src ^ token) (added ^ token) (n + 1)
    | exception Parsing.Syntax_error _ -> None
  in
  go src "" 0

(* The program with [items] in place of the node at a path *)
let replace root path list items =
  match list, items with
  | Some (parent_path, i), items ->
    update root parent_path (fun parent ->
        let cs = children untyped parent in
        rebuild parent (List.take i cs @ items @ List.drop (i + 1) cs))
  | None, [item] -> update root path (fun _ -> item)
  | None, _ -> invalid_arg "replace"

(* Replacing *)

(* What can be chosen to type in place of a node: a variable in scope, or a
   form, with holes for what goes in it. Choosing one puts [insert] in place
   of the word being typed, with [select] selected in it, or else the caret
   after it. *)
type completion = {label : string; insert : string; select : string option; kind : string}

(* Where what's being typed goes in the program as it's typed: all of the
   text in place of the node it replaces, or else the word being typed, from
   [start] to [stop] in the text, with the rest read around it, in place of a
   hole it stands for, or after the node that ends where it starts *)
type position = Into of path | After of path
type view = Whole | Word of {start : int; stop : int; at : position}

(* Text being typed, in place of a node, for a comment, or for a call's
   arguments, with what can be chosen to type in it *)
type prompt = {
  mutable text : string;
  mutable anchor : int; (* the selection in the text, from anchor to caret *)
  mutable caret : int;
  mutable completions : completion list; (* what can be chosen to type *)
  mutable scope : (string * Type.t) list; (* the variables in scope, with their types *)
  own : Type.t option; (* the type of what `?` stands for, if anything *)
  mutable choice : int; (* the one of the completions matching what's typed that's picked out *)
}

let prompt ?own text = {text; anchor = 0; caret = String.length text; completions = []; scope = []; own; choice = 0}

(* A node being replaced, with what's typed in place of it, or the comment
   on an expression being written *)
type replacing = {
  path : path; (* where the text goes *)
  origin : path; (* the node replacing began at *)
  comment : bool; (* whether it's a comment *)
  before : expr; (* the program before, which what's typed is read into as it's typed *)
  mutable view : view; (* where what's typed goes, as it's read so far *)
  mutable naming : bool; (* whether the word being typed names a field, where nothing's offered *)
  (* The nodes in what's typed in parentheses not closed yet, which are
     drawn in them, once for each, though they might not be needed *)
  mutable grouped : path list;
  prompt : prompt;
}

(* Arguments being typed in for a call: the function's path and its type, in
   the program as it was when they were focused, which they're read in
   where the function's defined *)
type arguments = {fn : path; fn_type : Type.t option; index : int; source : expr; typed : prompt}

(* The notations a literal can be chosen to be in, as a menu under it, with
   one picked out *)
type menu = {
  where : path;
  choices : (string * string list) option list; (* with None for the naturals' own *)
  mutable picked : int;
}

type state = {
  mutable doc : expr;
  mutable cursor : path; (* the selected node, the end of the selected rows that moves *)
  mutable anchor : path option; (* the end of the selected rows that stays put, if there are several *)
  mutable active : bool; (* whether anything is selected, which nothing is after clicking away *)
  mutable replacing : replacing option;
  mutable message : string;
  mutable undo : expr list;
  area : Dom_html.element Js.t; (* where the text is typed, kept across redraws *)
  mutable menu : menu option;
  (* The part of what's shown beside the program that's selected, if one is,
     in place of a node in it: the slot it's in, and its path there *)
  mutable picked : (path * int list) option;
  mutable arguments : (string list * arguments) option; (* being typed for a call, by its key *)
  (* Whether the editor's being drawn, which takes inputs out and puts them
     back, and focuses the one that was, which isn't typing moving to it *)
  mutable drawing : bool;
}

let root st = E st.doc

(* The program as last checked, typed, to look types up in *)
let last_checked : (expr * path Type.expr) option ref = ref None

(* The paths of the parts shown in each slot, as last drawn *)
let slot_parts : int list list Paths.t = Paths.create 256

(* Whether the cursor is shown in the program, which it isn't with nothing
   selected, a node being replaced, or a part picked beside it *)
let shows_cursor st = st.active && st.replacing = None && st.picked = None

let set st = function
  | E e -> st.doc <- e
  | _ -> invalid_arg "set"

(* Saved in the browser, so a reload doesn't lose anything *)
let storage () = try Js.Optdef.to_option Dom_html.window##.localStorage with _ -> None

let get_item key =
  Option.bind (storage ()) (fun s ->
      try Option.map Js.to_string (Js.Opt.to_option (s##getItem (Js.string key))) with _ -> None)

let set_item key value = Option.iter (fun s -> try s##setItem (Js.string key) (Js.string value) with _ -> ()) (storage ())

let remove_item key = Option.iter (fun s -> try s##removeItem (Js.string key) with _ -> ()) (storage ())

(* Lists of records of strings, as JSON, where a field can be missing, in
   the order they're given *)
let decode json =
  try
    let entries : Js.Unsafe.any Js.js_array Js.t = Js._JSON##parse (Js.string json) in
    List.map (fun entry name ->
        let v : Js.js_string Js.t Js.Opt.t Js.Optdef.t = Js.Unsafe.get entry name in
        Option.map Js.to_string (Option.bind (Js.Optdef.to_option v) Js.Opt.to_option))
      (Array.to_list (Js.to_array entries))
  with _ -> []

let encode entries =
  let entry fields =
    Js.Unsafe.obj (Array.of_list (List.filter_map (fun (name, v) ->
        Option.map (fun v -> name, Js.Unsafe.inject (Js.string v)) v) fields))
  in
  Js.to_string (Js._JSON##stringify (Js.array (Array.of_list (List.map entry entries))))

let read_entries key = Option.fold ~none:[] ~some:decode (get_item key)
let write_entries key entries = set_item key (encode entries)

(* Files: programs saved for good, by the hash of their text, so a file
   can't change, and what it is is known by its hash *)
let file_key hash = "mu-file-" ^ hash
let short hash = String.sub hash 0 8

(* Files imported so far, which can't change, so they're kept *)
let imported = files ()

let now () = Js.to_float (new%js Js.date_now)##getTime

(* A new program's id, which no other has *)
let fresh_id () =
  Random.self_init ();
  Printf.sprintf "%.0f-%06x" (now ()) (Random.bits () land 0xffffff)

(* When something was done, like "Dec 9 10:40" *)
let when_of at =
  let d = new%js Js.date_fromTimeValue (Js.float at) in
  let months = [|"Jan"; "Feb"; "Mar"; "Apr"; "May"; "Jun"; "Jul"; "Aug"; "Sep"; "Oct"; "Nov"; "Dec"|] in
  Printf.sprintf "%s %d %02d:%02d" months.(d##getMonth) d##getDate d##getHours d##getMinutes

(* A name, which a program imports a file of the project by, is a symbol,
   like a variable's *)
let is_symbol name = name <> "" && String.for_all Parsing.is_symbol_char name
let not_symbol = "a name is letters, digits, - and _"

(* A name for a new program, [name] or like it, unlike those [taken] *)
let fresh_name ?(name = "untitled") taken =
  let rec go n = let numbered = Printf.sprintf "%s-%d" name n in if List.mem numbered taken then go (n + 1) else numbered in
  if List.mem name taken then go 2 else name

(* Commits: snapshots of the project, each with its files, by id and name,
   when it was made, the commit before it, and what it's for, if that's
   said, kept by the hash of all that, so a commit can't change either. The
   head is the latest. *)
type commit = {
  hash : string;
  parent : string option;
  at : float;
  summary : string option;
  files : (string * string * string) list; (* each file's id, name, and hash *)
}

let commit_key hash = "mu-commit-" ^ hash
let head_key = "mu-head"

let read_commit hash =
  match Option.map decode (get_item (commit_key hash)) with
  | Some (header :: files) ->
    Some {hash; parent = header "parent"; summary = header "message";
          at = Option.value (Option.bind (header "at") float_of_string_opt) ~default:0.;
          files = List.filter_map (fun get ->
              match get "id", get "label", get "file" with
              | Some id, Some label, Some file -> Some (id, label, file)
              | _ -> None)
              files}
  | _ -> None

let head () = Option.bind (get_item head_key) read_commit
let head_files () = Option.fold ~none:[] ~some:(fun c -> c.files) (head ())

(* The commits, newest first, kept until the head changes *)
let logged = ref (None, [])
let log () =
  let head = get_item head_key in
  if fst !logged <> head || head = None then begin
    let rec go acc hash =
      match Option.bind hash read_commit with
      | Some c -> go (c :: acc) c.parent
      | None -> List.rev acc
    in
    logged := head, go [] head
  end;
  snd !logged

(* A commit after the head, of [files], which becomes the head *)
let add_commit ?(at = now ()) ?message files =
  let header = ["parent", get_item head_key; "at", Some (Printf.sprintf "%.0f" at); "message", message] in
  let json = encode (header :: List.map (fun (id, label, file) -> ["id", Some id; "label", Some label; "file", Some file]) files) in
  let hash = hash_of json in
  set_item (commit_key hash) json;
  set_item head_key hash

(* The project as it is now: its files, which can change, like a working
   tree. Each has an id, which its history follows, a name, which programs
   import it by, and the file it was at the head, if it was there. One
   that's changed since has its text kept apart, so changing one doesn't
   write the others. *)
type project_file = {file_id : string; called : string; base : string option}

let tree_key = "mu-tree"
let work_key id = "mu-work-" ^ id

let tree () =
  List.filter_map (fun get ->
      match get "id", get "label" with
      | Some file_id, Some called -> Some {file_id; called; base = get "base"}
      | _ -> None)
    (read_entries tree_key)
  |> List.sort (fun a b -> compare a.called b.called)

let save_tree entries =
  write_entries tree_key (List.map (fun e -> ["id", Some e.file_id; "label", Some e.called; "base", e.base]) entries)

let entry id = List.find_opt (fun e -> e.file_id = id) (tree ())
let changed e = get_item (work_key e.file_id) <> None

(* Scratch: programs being tried out, in the order they were made, which
   aren't in the project, so they aren't committed, though they can import
   its files. They were all the programs once, buffers, which their keys
   still say. *)
type scratch = {scratch_id : string; scratch_name : string}

let scratch_key = "mu-programs"
let scratch_text_key id = "mu-program-" ^ id

let scratches () =
  List.filter_map (fun get ->
      match get "id", get "name" with
      | Some scratch_id, Some scratch_name -> Some {scratch_id; scratch_name}
      | _ -> None)
    (read_entries scratch_key)

let save_scratches all =
  write_entries scratch_key (List.map (fun s -> ["id", Some s.scratch_id; "name", Some s.scratch_name]) all)

(* The program that's open, and its key, which is saved too. A file, which
   can't change, can be opened too, as can the prelude, like a file. *)
type opened = In_tree of string | In_scratch of string | In_file of string | In_prelude

let opened = ref (In_scratch "")
let open_key = "mu-program-open"
let key_of = function
  | In_tree id -> "tree:" ^ id
  | In_scratch id -> "buffer:" ^ id
  | In_file hash -> "file:" ^ hash
  | In_prelude -> "prelude"

(* A project file's versions, newest first: each file it's been, with the
   commit it was first in *)
let versions id =
  List.fold_left (fun acc (c : commit) ->
      match List.find_opt (fun (i, _, _) -> i = id) c.files with
      | Some (_, _, file) when (match acc with (f, _) :: _ -> f <> file | [] -> true) -> (file, c) :: acc
      | _ -> acc)
    [] (List.rev (log ()))

(* Each project file a file is a version of, with which, numbered from the
   first, and how many it has *)
let versions_of hash =
  List.filter_map (fun e ->
      let all = versions e.file_id in
      Option.map (fun i -> e, List.length all - i, List.length all) (List.find_index (fun (f, _) -> f = hash) all))
    (tree ())

let rec map_imports f (e : expr) : expr =
  {e with expr = match e.expr with Import target -> Import (f target) | x -> Expr.map (map_imports f) Fun.id x}

let program_of text = try Some (strip (Parsing.parse text)) with Parsing.Syntax_error _ -> None

(* A file's text as it's edited in the project: what it imports of [files],
   a commit's, by name, so it imports what the project's file of that name
   is now, as it is while the file's changed. A file that's left the
   project is imported by the name it had. *)
let view files hash =
  let text = Option.value (get_item (file_key hash)) ~default:"_" in
  let entries = tree () in
  let named target =
    match List.find_opt (fun (_, _, file) -> file = target) files with
    | Some (id, called, _) ->
      Option.fold ~none:called ~some:(fun e -> e.called) (List.find_opt (fun e -> e.file_id = id) entries)
    | None -> target
  in
  Option.fold ~none:text ~some:(fun program -> print untyped (E (map_imports named program))) (program_of text)

(* A project file's text, as it is now *)
let text_of e =
  match get_item (work_key e.file_id) with
  | Some text -> text
  | None -> Option.fold ~none:"_" ~some:(view (head_files ())) e.base

(* Projects were names once, each with its own history, which become a
   commit for each version, in the order they were made, and before that,
   references, a version each. Buffers that were drafts of names are their
   files, changed, if they have been, and the rest are scratch. *)
let migrate () =
  if get_item tree_key = None then begin
    let named =
      List.filter_map (fun get ->
          match get "id", get "label" with
          | Some id, Some label ->
            Some (id, label, List.filter_map (fun get ->
                Option.map (fun at -> at, get "file") (Option.bind (get "at") float_of_string_opt))
                (read_entries ("mu-name-" ^ id)))
          | _ -> None)
        (read_entries "mu-names")
      @ List.filter_map (fun get ->
          match get "label", get "hash" with
          | Some label, Some hash -> Some (fresh_id (), label, [0., Some hash])
          | _ -> None)
          (read_entries "mu-refs")
    in
    let events =
      List.concat_map (fun (id, label, versions) -> List.map (fun (at, file) -> at, id, label, file) versions) named
      |> List.sort (fun (a, _, _, _) (b, _, _, _) -> Float.compare a b)
    in
    let snapshot =
      List.fold_left (fun snapshot (at, id, label, file) ->
          let snapshot = List.filter (fun (i, _, _) -> i <> id) snapshot in
          let snapshot = match file with Some f -> (id, label, f) :: snapshot | None -> snapshot in
          let snapshot = List.sort (fun (_, a, _) (_, b, _) -> compare a b) snapshot in
          add_commit ~at snapshot;
          snapshot)
        [] events
    in
    save_tree (List.map (fun (file_id, called, file) -> {file_id; called; base = Some file}) snapshot);
    let kept =
      List.filter_map (fun get ->
          match get "id", get "name", get "drafts" with
          | Some id, Some _, Some drafts when List.exists (fun (i, _, _) -> i = drafts) snapshot ->
            let base = List.find_map (fun (i, _, f) -> if i = drafts then Some f else None) snapshot in
            Option.iter (fun text ->
                if Some text <> Option.map (view snapshot) base then set_item (work_key drafts) text)
              (get_item (scratch_text_key id));
            remove_item (scratch_text_key id);
            None
          | Some scratch_id, Some scratch_name, _ -> Some {scratch_id; scratch_name}
          | _ -> None)
        (read_entries scratch_key)
    in
    save_scratches kept
  end

(* A file in the project is checked as the file it would be committed as:
   with what it imports by name as hashes, those of the files of those names
   as they'd be committed in turn. Each is kept by its hash while the page
   is open, so the files it imports are checked and run once too. *)
let frozen : (string, string) Hashtbl.t = Hashtbl.create 8

let store hash = match Hashtbl.find_opt frozen hash with Some text -> Some text | None -> get_item (file_key hash)

(* What's imported where in a program *)
let imports_in (e : 'loc Expr.untyped) =
  let found = ref [] in
  ignore (Expr.free (fun (e : 'loc Expr.untyped) -> e.expr) (fun (p : 'loc Pat.untyped) -> p.pat) e
            ~each:(fun (e : 'loc Expr.untyped) _ ->
                match e.expr with Import target -> found := (e.loc, target) :: !found | _ -> ()));
  List.rev !found

(* Why what a name refers to can't be imported: nothing has the name, what
   has it doesn't read, or importing it is a cycle, of files importing each
   other by name *)
type unresolved = Nothing | Unreadable of string | Cycle of string list

let describe_unresolved = function
  | Nothing -> "nothing in the project's named that"
  | Unreadable name -> name ^ " doesn't read"
  (* Like "it's a cycle: a imports b, which imports a" *)
  | Cycle (first :: rest) ->
    "it's a cycle: " ^ first
    ^ String.concat "," (List.mapi (fun i name -> (if i = 0 then " imports " else " which imports ") ^ name) rest)
  | Cycle [] -> "it's a cycle"

(* The hash of the file [e] would be committed as, which is kept, with what
   it imports by name as the hashes they [resolve] to. [through] is the
   files being frozen, outermost first, which [e] importing one of would be
   a cycle. What isn't named is left as it is, an error in [e]. *)
let rec freeze through e =
  match program_of (text_of e) with
  | None -> Error (Unreadable e.called)
  | Some program ->
    let through = through @ [e.called] in
    let failed = ref None in
    let program =
      map_imports (fun target ->
          if Expr.is_hash target then target
          else match resolve through target with
            | Ok hash -> hash
            | Error Nothing -> target
            | Error why -> if !failed = None then failed := Some why; target)
        program
    in
    match !failed with
    | Some why -> Error why
    | None ->
      let text = print untyped (E program) in
      let hash = hash_of text in
      Hashtbl.replace frozen hash text;
      Ok hash

(* The hash of the file the project's file named [target] would be
   committed as *)
and resolve through target =
  if List.mem target through then Error (Cycle (through @ [target]))
  else match List.find_opt (fun e -> e.called = target) (tree ()) with
    | Some e -> freeze through e
    | None -> Error Nothing

(* The project's file open's name, which it importing would be a cycle *)
let open_names () =
  match !opened with
  | In_tree id -> Option.fold ~none:[] ~some:(fun e -> [e.called]) (entry id)
  | In_scratch _ | In_file _ | In_prelude -> []

(* The prelude, with what a program imports in scope too, by hash, or by
   name, as what that resolves to. A file of the project is imported even if
   it has errors, with what it can. *)
let linked (located : path Expr.untyped) =
  let through = open_names () in
  link prelude store imported located ~lenient:(Hashtbl.mem frozen)
    ~resolve:(fun target ->
        if Expr.is_hash target then Ok target
        else Result.map_error describe_unresolved (resolve through target))

(* Where a program imports what has errors, which it imports anyway, and,
   in one that can change, older versions of the project's files *)
let import_warnings (located : path Expr.untyped) =
  let through = open_names () in
  let changes = match !opened with In_tree _ | In_scratch _ -> true | In_file _ | In_prelude -> false in
  List.filter_map (fun (path, target) ->
      if Expr.is_hash target then
        match versions_of target with
        | (e, v, count) :: _ when changes && v < count ->
          Some (path, Printf.sprintf "%s v%d, which isn't its newest, v%d" e.called v count)
        | _ -> None
      else
        match resolve through target with
        | Ok hash ->
          begin match Hashtbl.find_opt imported hash with
            | Some (Ok {errors = Some _; _}) -> Some (path, Type.describe (Has_errors target))
            | _ -> None
          end
        | Error _ -> None)
    (imports_in located)

(* An import as a file shows it: by the name of the project's file it's a
   version of *)
let import_label target =
  if not (Expr.is_hash target) then target
  else match versions_of target with
    | (e, v, count) :: _ -> if v = count then e.called else Printf.sprintf "%s v%d" e.called v
    | [] -> short target ^ "…"

(* The project as it would be committed: each file, by id and name, frozen,
   or why it can't be *)
let snapshot () =
  let rec go acc = function
    | [] -> Ok (List.rev acc)
    | e :: rest ->
      match freeze [] e with
      | Error why -> Error (e.called ^ " can't be committed: " ^ describe_unresolved why)
      | Ok hash ->
        let unnamed =
          Option.bind (program_of (Hashtbl.find frozen hash)) (fun program ->
              List.find_map (fun (_, target) -> if Expr.is_hash target then None else Some target) (imports_in program))
        in
        match unnamed with
        | Some target -> Error (e.called ^ " imports " ^ target ^ ", but nothing in the project's named that")
        | None -> go ((e.file_id, e.called, hash) :: acc) rest
  in
  go [] (tree ())

(* Whether the project's changed since the head, found again only once the
   files, the head, or what's changed is *)
let uncommitted =
  let last = ref None in
  fun () ->
    let key = get_item tree_key, get_item head_key, List.map (fun e -> get_item (work_key e.file_id)) (tree ()) in
    match !last with
    | Some (k, answer) when k = key -> answer
    | _ ->
      let answer =
        match snapshot () with
        | Ok files -> files <> head_files () || (head () = None && files <> [])
        | Error _ -> true
      in
      last := Some (key, answer);
      answer

(* Commits the project as it is: each file as it'd be committed, with what
   it imports by name as hashes, which is each that's changed, and each that
   imports one, which imports it as it is now *)
let commit ?message () =
  match snapshot () with
  | Error why -> Error why
  | Ok files when files = head_files () && head () <> None -> Error "nothing's changed since the last commit"
  | Ok files ->
    List.iter (fun (_, _, hash) ->
        if get_item (file_key hash) = None then set_item (file_key hash) (Hashtbl.find frozen hash))
      files;
    add_commit ?message files;
    let entries = tree () in
    save_tree (List.map (fun e -> {e with base = List.find_map (fun (id, _, h) -> if id = e.file_id then Some h else None) files})
                 entries);
    List.iter (fun e -> remove_item (work_key e.file_id)) entries;
    Ok ()

(* Which tab is shown: the program's source, with the types and values of
   what's in it beside it, or the type and value of the whole program, as
   it's seen from outside. It's saved in the browser too, where the type of
   the whole program had a tab of its own once. *)
type tab = Source_tab | Value_tab

let tab_key = "mu-workspace-tab"
let tab_name = function Source_tab -> "source" | Value_tab -> "value"
let tab = ref (match get_item tab_key with Some ("type" | "value") -> Value_tab | _ -> Source_tab)

let show_tab t =
  tab := t;
  set_item tab_key (tab_name t)

(* Keeps the program open as it is. A project file that's as it was at the
   last commit isn't kept apart. *)
let save st =
  let text = print untyped (root st) in
  match !opened with
  | In_tree id ->
    begin match entry id with
      | Some e when Option.map (view (head_files ())) e.base = Some text -> remove_item (work_key id)
      | Some _ -> set_item (work_key id) text
      | None -> ()
    end
  | In_scratch id -> set_item (scratch_text_key id) text
  | In_file _ | In_prelude -> ()

(* Whether the program open can change, which a file can't, and if it
   can't, saying so *)
let editable st =
  match !opened with
  | In_tree _ | In_scratch _ -> true
  | In_file _ -> st.message <- "a file can't change, but e restores it, or edits a copy of it"; false
  | In_prelude -> st.message <- "the prelude can't change, but e edits a copy of it"; false

(* [text], with each `?` in it, outside literals and comments, as the
   variable [name] *)
let splice text name =
  let buf = Buffer.create (String.length text) in
  let rec go pos =
    let rest () = Buffer.add_string buf (String.sub text pos (String.length text - pos)) in
    match Parsing.tokenize text pos with
    | Parsing.EOF, _ -> rest ()
    | _, next -> Buffer.add_string buf (String.sub text pos (next - pos)); go next
    | exception Parsing.Syntax_error _ ->
      let at = Parsing.skip text pos in
      if at < String.length text && text.[at] = '?' then begin
        Buffer.add_string buf (String.sub text pos (at - pos) ^ " " ^ name ^ " ");
        go (at + 1)
      end
      else rest ()
  in
  go 0;
  Buffer.contents buf

(* A variable that isn't in [text] *)
let unused text =
  let rec contains name i =
    i + String.length name <= String.length text
    && (String.sub text i (String.length name) = name || contains name (i + 1))
  in
  let rec go n =
    let name = "replaced" ^ if n = 0 then "" else string_of_int n in
    if contains name 0 then go (n + 1) else name
  in
  go 0

(* [node], with [old] in place of the variable [name] where it fits *)
let rec substitute name old (node : tree) =
  match node, old with
  | E {expr = Var v; _}, E _ | P {pat = Var v; _}, P _ when v = name -> old
  | _ -> rebuild node (List.map (substitute name old) (children untyped node))

let rec mentions name (node : tree) =
  match node with
  | E {expr = Var v; _} | P {pat = Var v; _} when v = name -> true
  | _ -> List.exists (mentions name) (children untyped node)

(* The comment on an expression, or on an entry's value *)
let rec comment_on : tree -> string option = function
  | E e -> e.comment
  | Entry (_, x) -> comment_on x
  | _ -> None

let rec set_comment comment : tree -> tree = function
  | E e -> E {e with comment}
  | Entry (name, x) -> Entry (name, set_comment comment x)
  | node -> node

(* [node], with [comment] on it if it has none of its own *)
let keep_comment comment node = if comment_on node = None then set_comment comment node else node

(* The nodes of what's read, each with its path, from [path], and its span,
   less [shift], if it's an expression or a pattern *)
let rec spans path shift (node : fragment) =
  let here =
    match node with
    | E e -> [path, (fst e.loc - shift, snd e.loc - shift)]
    | P p -> [path, (fst p.loc - shift, snd p.loc - shift)]
    | _ -> []
  in
  here @ List.concat (List.mapi (fun i child -> spans (path @ [i]) shift child) (children untyped node))

(* What [text] reads as in place of the node at a path, if it does, with any
   closing tokens and holes it's missing filled in at its end: the program
   with it there, the paths of what's put there, and the spans in [text] of
   the nodes in what's read, by their paths, once each `?` in [text] is
   spliced as the variable [name]. In a list, it can be several items, and
   for a chain's line, it can be several lines, which go before what
   followed it. Each `?` stands for the node, or an entry's value. The
   node's comment stays in its place, on the first of what's put there. *)
let rec read_in root path ~name text =
  match read_here root path ~name text with
  | Ok _ as read -> read
  | Error _ as failed ->
    (* What doesn't read in place of the node might in place of the item of
       a list it's in, like a clause, with the rest of the item's text
       around it: after a clause's body, a comma starts another clause *)
    let rec item p =
      match split p with
      | Some (parent, _) -> if snd (slot root parent) <> None then Some parent else item parent
      | None -> None
    in
    match item path with
    | None -> failed
    | Some at ->
      let within = List.drop (List.length at) path in
      let whole, spans = print_spans_at ~comments:false root at in
      let start, stop = List.assoc within spans in
      let prefix = String.sub whole 0 start and suffix = String.sub whole stop (String.length whole - stop) in
      match read_here root at ~name ~instead:(path, within) (prefix ^ text ^ suffix) with
      | Ok (root, paths, found) ->
        let shift = String.length prefix in
        Ok (root, paths, List.map (fun (p, (a, b)) -> p, (a - shift, b - shift)) found)
      | Error _ -> failed

(* As [read_in], but only in place of the node at [path], or else of the
   item it's in, if it's [instead], the path of the node and of it within
   the item: then each `?` stands for that node, whose comment stays in its
   place in the first item *)
and read_here ?instead root path ~name text =
  let text = splice text name in
  let node = get untyped root path in
  match node with
  | Binding _ | Bound _ | Declaration _ ->
    let parent, _ = Option.get (split path) in
    let rest = get untyped root (parent @ [1]) in
    (* The lines read, with what followed in place of the hole after them,
       their paths, and the spans of what's in them *)
    let rec lines k (node : fragment) =
      let at = parent @ List.init k (fun _ -> 1) in
      if chained untyped node then
        match children untyped node with
        | [line; after] ->
          let* after, paths, found = lines (k + 1) after in
          Some (rebuild (strip_node node) [strip_node line; after], (at @ [0]) :: paths,
                spans (at @ [0]) 0 line @ found)
        | _ -> None
      else if hole node then Some (rest, [], [])
      else None
    in
    begin match Option.bind (read expr_frame text) (fun (_, read) -> lines 0 read) with
      | Some (chain, (_ :: _ as paths), found) when not (mentions name chain) ->
        let chain = keep_comment (comment_on (get untyped root parent)) chain in
        Ok (update root parent (fun _ -> chain), paths, found)
      | _ -> Error "this doesn't fit here"
    end
  | node ->
    let node = match instead with Some (original, _) -> get untyped root original | None -> node in
    let old = match node with Entry (_, value) -> value | node -> node in
    let comment = comment_on node and old = set_comment None old in
    let keep_comment comment item =
      match instead with
      | Some (_, within) -> (try update item within (keep_comment comment) with Invalid_argument _ -> item)
      | None -> keep_comment comment item
    in
    let frame, list = slot root path in
    let shift = String.length frame.prefix in
    match Option.bind (read frame (frame.prefix ^ text)) (fun (_, read) -> frame.items read) with
    | Some (_, read) when read <> [] && (list <> None || List.length read = 1) ->
      let items = List.map (fun item -> substitute name old (strip_node item)) read in
      let items = match items with first :: rest -> keep_comment comment first :: rest | [] -> [] in
      if List.exists (mentions name) items then Error "`?` can't stand for this there"
      else
        let paths =
          match list with
          | Some (parent, i) -> List.mapi (fun k _ -> parent @ [i + k]) items
          | None -> [path]
        in
        Ok (replace root path list items, paths, List.concat (List.map2 (fun p item -> spans p shift item) paths read))
    | _ -> Error "this doesn't fit here"

(* The program with [text] in place of the node at a path, as [read_in]
   reads it, and the paths of what's put there *)
let fill root path text =
  Result.map (fun (root, paths, _) -> root, paths) (read_in root path ~name:(unused text) text)

let attempt f = try f () with Invalid_argument _ | Failure _ | Not_found -> None

(* Changes to the program in normal mode *)

let change st root cursor =
  st.undo <- st.doc :: st.undo;
  set st root;
  st.cursor <- valid root cursor;
  st.anchor <- None;
  st.message <- "";
  save st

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

(* What the checker finds at the node at a path, in place of which there's
   a hole or a wildcard: the variables in scope there, those of them known
   before running, and the type expected of it *)
let at_hole root path =
  let blank = update root path (function E _ -> E hole_expr | P _ -> P wildcard | node -> node) in
  let found = ref None in
  begin match locate [] blank with
    | E located ->
      ignore (check ~vars:(linked located).vars located ~holes:(fun loc vars known expected ->
          if loc = path then found := Some (vars, known, expected)))
    | _ -> ()
  end;
  !found

(* The forms that can go in each kind of place, each with what to type for
   it, a word it's known by, and what in that's selected to type over *)
let snippet ?select key insert = {label = insert; insert; select; kind = key}

let expression_forms = [
  snippet "let" "let _ = _ in _" ~select:"_";
  snippet "fun" "fun _ -> _" ~select:"_";
  snippet "match" "_ [_ -> _]" ~select:"_";
  snippet "tuple" "(_, _)" ~select:"_";
  snippet "record" "{name = _}" ~select:"name";
  snippet "tag" "#tag" ~select:"tag";
  snippet "tag" "#tag _" ~select:"tag";
  snippet "roll" "&_" ~select:"_";
  snippet "recur" "recur go(_ <- _) do _" ~select:"go";
  snippet "the" "the () _" ~select:"()";
  snippet "abstract" "abstract T in _" ~select:"T";
  snippet "type" "type T = () in _" ~select:"T";
  snippet "with" "with _ do _" ~select:"_";
  snippet "pure" "pure _" ~select:"_";
  snippet "using" "_ using notation" ~select:"notation";
]

let pattern_forms = [
  snippet "tuple" "(_, _)" ~select:"_";
  snippet "record" "{name = _}" ~select:"name";
  snippet "tag" "#tag" ~select:"tag";
  snippet "tag" "#tag _" ~select:"tag";
  snippet "roll" "&_" ~select:"_";
  snippet "or" "_ or _" ~select:"_";
  snippet "as" "_ as name" ~select:"_";
  snippet "the" "the () _" ~select:"()";
]

let type_forms = [
  snippet "tuple" "()";
  snippet "record" "{}";
  snippet "variant" "[#tag]" ~select:"tag";
  snippet "fun" "() -> ()" ~select:"()";
  snippet "rec" "rec 'r. [#tag 'r]" ~select:"tag";
]

let line_forms = [
  snippet "let" "let _ = _" ~select:"_";
  snippet "bind" "let _ <- _" ~select:"_";
  snippet "abstract" "abstract T" ~select:"T";
  snippet "type" "type T = ()" ~select:"T";
]

(* The expression or pattern at a path, or an entry's or item's value, if
   there's one *)
let expression_at root path =
  match get untyped root path with
  | E _ | P _ -> Some path
  | Entry (_, (E _ | P _)) -> Some (path @ [0])
  | _ -> None

(* The type expected of what goes somewhere, if it's known: not if it's
   only a variable, or an error *)
let known_type expected =
  match (Type.prune expected).shape with Var _ | Error _ -> None | _ -> Some expected

(* The type of the expression at a path in [doc], as it was last checked *)
let type_at doc path =
  match expression_at (E doc) path, !last_checked with
  | Some path, Some (checked, program) when checked == doc ->
    (match find typed (E program) path with Some (E e) -> Some e.ty | _ -> None)
  | _ -> None

(* The fields of a record type, or the tags of a variant type, present,
   each once *)
let members kind ty =
  match Type.row_of kind ty with
  | Some row -> Type.members kind row
  | None -> []

let fields_of = members `Record

(* A hole for a value of a type, a tuple's or a record's with holes for its
   parts, so it can be filled in a part at a time *)
let hole_for ty =
  match (Type.prune ty).shape with
  | Tuple [] -> "()"
  | Tuple items -> "(" ^ String.concat ", " (List.map (fun _ -> "_") items) ^ ")"
  | Record _ -> "{" ^ String.concat ", " (List.map (fun (name, _) -> name ^ " = _") (fields_of ty)) ^ "}"
  | _ -> "_"

(* The inputs of a function type, one after another, as long as each gives
   a function *)
let rec inputs_of ty =
  match (Type.prune ty).shape with
  | Function fn -> fn.input :: inputs_of fn.output
  | _ -> []

(* The forms of the type [expected]: a tuple or a record with its parts,
   each of a variant's tags with its payload, a function taking as many
   inputs as it does, unless it's a pattern, and a recursive type's
   rolled *)
let rec forms_of ~pattern expected =
  let ty = Type.prune expected in
  match ty.shape with
  | Tuple _ -> [snippet "tuple" (hole_for ty) ~select:"_"]
  | Record _ -> [snippet "record" (hole_for ty) ~select:"_"]
  | Variant _ ->
    List.map (fun (tag, payload) ->
        match (Type.prune payload).shape with
        | Tuple [] -> snippet "tag" ("#" ^ tag)
        | _ -> snippet "tag" ("#" ^ tag ^ " " ^ hole_for payload) ~select:"_")
      (members `Variant ty)
  | Function _ when not pattern ->
    [snippet "fun" ("fun " ^ String.concat " " (List.map hole_for (inputs_of ty)) ^ " -> _") ~select:"_"]
  | Recurs r ->
    List.map (fun c -> {c with insert = "&" ^ c.insert; label = "&" ^ c.label}) (forms_of ~pattern r.body)
  | _ -> []

(* What can be chosen to type in place of the node at a path: the forms that
   can go there, and where an expression goes, the variables in scope [vars],
   the program's before the forms, innermost first, and the prelude's after.
   If the type [expected] of what goes there is known, what fits it comes
   first: the forms of its type, the variables of its type, and calls of
   functions that give it. A type that's only a variable, which fits
   anything, doesn't count. *)
let completions root path vars expected =
  let fits ty =
    match expected, (Type.prune ty).shape with
    | _, Var _ | None, _ -> false
    | Some e, _ -> Type.fits ty e
  in
  let rec gives ty = match (Type.prune ty).shape with Function fn -> fits fn.output || gives fn.output | _ -> false in
  let vars = List.map (fun (name, ty) -> name, Type.instantiate ty) vars in
  let typed ~pattern = Option.fold ~none:[] ~some:(forms_of ~pattern) expected in
  let with_variables forms =
    let variable kind (name, _) = {label = name; insert = name; select = None; kind} in
    let call (name, ty) =
      snippet "call" (String.concat " " (name :: List.map hole_for (inputs_of ty))) ~select:"_"
    in
    let from_prelude (name, _) = List.mem_assoc name prelude.vars in
    let kind var = if from_prelude var then "prelude" else "variable" in
    let fitting, others = List.partition (fun (_, ty) -> fits ty) vars in
    typed ~pattern:false
    @ List.map (fun var -> variable (kind var) var) fitting
    @ List.map call (List.filter (fun (_, ty) -> gives ty) vars)
    @ List.map (variable "variable") (List.filter (fun var -> not (from_prelude var)) others)
    @ forms
    @ List.map (variable "prelude") (List.filter from_prelude others)
  in
  let named = snippet "entry" "name = _" ~select:"name" in
  match get untyped root path with
  | E _ -> with_variables expression_forms
  | Entry (_, E _) -> with_variables (named :: expression_forms)
  | P _ | Entry (_, P _) -> typed ~pattern:true @ pattern_forms
  | T _ -> type_forms
  | Binding _ | Bound _ | Declaration _ -> line_forms
  | Clause _ -> [snippet "clause" "_ -> _" ~select:"_"]
  | Acc _ -> [snippet "accumulator" "_ = _" ~select:"_"]
  | _ -> []

(* Typing *)

(* The tokens of what's typed, with where they start and stop: the
   language's, `?`, which stands for what's replaced, the start of one
   that's being typed, like a tag's `#` before its name, and characters
   that start none, like the quote of a string that hasn't ended yet *)
type kind = Token of Parsing.token | Question | Partial | Stray
type lexeme = {kind : kind; start : int; stop : int}

let lex text =
  let rec go pos found =
    let start = Parsing.skip text pos in
    if start >= String.length text then List.rev found
    else
      match Parsing.tokenize text pos with
      | Parsing.EOF, _ -> List.rev found
      | token, stop -> go stop ({kind = Token token; start; stop} :: found)
      | exception Parsing.Syntax_error _ ->
        let kind = match text.[start] with '?' -> Question | '#' | '\'' | '@' -> Partial | _ -> Stray in
        go (start + 1) ({kind; start; stop = start + 1} :: found)
  in
  go 0 []

let keyword : Parsing.token -> bool = function
  | Let | In | Fun | Using | Abstract | Type | The | Rec | Recur | Forget | Corec | Corecur | Do | With | Pure | Or | As ->
    true
  | _ -> false

(* Whether a token can be part of a word being typed: as much of a name, a
   path of fields, a tag, a numeral or a keyword as has been typed *)
let wordy = function
  | Question | Partial -> true
  | Stray -> false
  | Token (Ident _ | Field _ | Tag _ | TypeVar _ | Import _ | Underscore | Ampersand | Dot | Literal (Number _ | Char _)) -> true
  | Token token -> keyword token

(* The word in [text] around [lo] to [hi]: the run of wordy tokens, each
   right after the one before, that they're in, from where it starts to
   where it stops, if all of what's between them is in it *)
let word_around text lo hi =
  let wordy = List.filter (fun l -> wordy l.kind) (lex text) in
  let rec back s = match List.find_opt (fun l -> l.start < s && s <= l.stop) wordy with Some l -> back l.start | None -> s in
  let rec forth e = match List.find_opt (fun l -> l.start <= e && e < l.stop) wordy with Some l -> forth l.stop | None -> e in
  if forth lo < hi then None else Some (back lo, forth hi)

(* Where the placeholders are in [text]: each `_` *)
let placeholders text = List.filter_map (fun l -> if l.kind = Token Underscore then Some l.start else None) (lex text)

(* Where what's chosen goes in what's typed: in place of what's selected, or
   else of the word before the caret, and what to match it against, which is
   nothing for what's selected *)
let typing (p : prompt) =
  let start = min p.anchor p.caret and stop = max p.anchor p.caret in
  if start < stop then start, stop, ""
  else
    let start = match word_around p.text stop stop with Some (start, _) -> start | None -> stop in
    start, stop, String.sub p.text start (stop - start)

(* How many of the completions matching what's typed are shown *)
let shown_completions = 12

(* The type of [base], a variable, or `?` for what's replaced, and then
   fields of it, each of the one before *)
let type_of_path (p : prompt) base =
  match String.split_on_char '.' base with
  | first :: fields ->
    let start = if first = "?" then p.own else List.assoc_opt first p.scope in
    List.fold_left (fun ty field -> Option.bind ty (fun ty -> List.assoc_opt field (fields_of ty))) start fields
  | [] -> None

(* The completions matching what's typed: after a variable, or `?`, and a
   field or more, and then a dot, the fields of what's before the dot that
   start with what's after it, each with its type, or else a variable
   starting with what's typed, or a form whose word or text does. After a
   node, where what's typed can't be what goes in a hole, there are none. *)
let matching (p : prompt) =
  let _, _, word = typing p in
  match String.rindex_opt word '.' with
  | Some i when i > 0 ->
    let base = String.sub word 0 i and partial = String.sub word (i + 1) (String.length word - i - 1) in
    let fields = Option.fold ~none:[] ~some:fields_of (type_of_path p base) in
    List.filter_map (fun (name, ty) ->
        if String.starts_with ~prefix:partial name then
          Some {label = "." ^ name; insert = base ^ "." ^ name; select = None; kind = Type.show ty}
        else None)
      fields
  | _ ->
    List.filter (fun c ->
        String.starts_with ~prefix:word c.insert
        || (c.kind <> "variable" && c.kind <> "prelude" && String.starts_with ~prefix:word c.kind))
      p.completions

(* The completions offered for what's typed in place of a node: none after
   a node, where what's typed can't be what goes in a hole *)
let options (r : replacing) =
  match r.view with
  | Word {at = After _; _} -> []
  | _ when r.naming -> []
  | _ -> matching r.prompt

(* Puts what's chosen in what's typed *)
let choose_completion (p : prompt) c =
  let start, stop, _ = typing p in
  p.text <- String.sub p.text 0 start ^ c.insert ^ String.sub p.text stop (String.length p.text - stop);
  let first, last =
    match c.select with
    | Some s ->
      let rec find i =
        if i + String.length s > String.length c.insert then None
        else if String.sub c.insert i (String.length s) = s then Some i
        else find (i + 1)
      in
      (match find 0 with Some i -> start + i, start + i + String.length s | None -> start + String.length c.insert, start + String.length c.insert)
    | None -> start + String.length c.insert, start + String.length c.insert
  in
  p.anchor <- first;
  p.caret <- last;
  p.choice <- 0

(* A variable's path, as an expression or a pattern *)
let rec find_var name path (node : tree) =
  match node with
  | E {expr = Var v; _} | P {pat = Var v; _} when v = name -> Some path
  | _ -> List.find_map Fun.id (List.mapi (fun i child -> find_var name (path @ [i]) child) (children untyped node))

(* The nodes [text] has in grouping parentheses it doesn't close, once for
   each, given the spans in it of what it's read as: what starts after each,
   as far as it goes. Parentheses a node starts with, like a tuple's, and a
   `recur`'s or `corecur`'s, aren't grouping ones. *)
let unclosed text found =
  let tokens = Array.of_list (lex text) in
  let opens = ref [] in
  Array.iteri (fun i l ->
      match l.kind with
      | Token LeftParen ->
        let recur = i >= 2 && (tokens.(i - 2).kind = Token Recur || tokens.(i - 2).kind = Token Corecur) in
        if not recur then opens := i :: !opens
      | Token RightParen -> (match !opens with _ :: rest -> opens := rest | [] -> ())
      | _ -> ())
    tokens;
  List.filter_map (fun i ->
      let o = tokens.(i).start in
      let rec first j = if j < Array.length tokens && tokens.(j).kind = Token LeftParen then first (j + 1) else j in
      let j = first (i + 1) in
      if j >= Array.length tokens || List.exists (fun (_, (a, _)) -> a = o) found then None
      else
        let a = tokens.(j).start in
        List.fold_left (fun best (path, (a', b)) ->
            match best with
            | _ when a' <> a -> best
            | Some (path', b') when b' > b || b' = b && List.compare_lengths path' path <= 0 -> best
            | _ -> Some (path, b))
          None found
        |> Option.map fst)
    !opens

(* The program as what's typed in place of the node at [r.path] makes it so
   far, and where what's being typed goes in it. The word being typed,
   around the selection, stands for a hole, if what's typed reads with one
   there, or else goes after the node that ends where it starts. If what's
   typed doesn't read either way, or the selection isn't within a word, it's
   the program before, with all the text in place of the node. *)
let live (r : replacing) =
  let root = E r.before and length = String.length r.prompt.text in
  let lo = min r.prompt.anchor r.prompt.caret and hi = max r.prompt.anchor r.prompt.caret in
  let word = word_around r.prompt.text lo hi in
  let start, stop = Option.value word ~default:(lo, hi) in
  let before = String.sub r.prompt.text 0 start and after = String.sub r.prompt.text stop (length - stop) in
  let name = unused r.prompt.text in
  let mark = unused (r.prompt.text ^ " " ^ name) in
  let read text = try read_in root r.path ~name text with Invalid_argument _ | Failure _ | Not_found -> Error "" in
  let naming = ref false and grouped = ref [] in
  let into () =
    let text = before ^ " " ^ mark ^ " " ^ after in
    match read text with
    | Ok (root, _, found) ->
      grouped := unclosed text found;
      let* at = find_var mark [] root in
      (* Not where it names a field, punned, which is no hole *)
      let* () =
        match Option.map (fun (parent, _) -> get untyped root parent) (split at) with
        | Some (Entry (name, _)) when name = mark -> naming := true; None
        | _ -> Some ()
      in
      let blank = function E _ -> E hole_expr | P _ -> P wildcard | node -> node in
      Some (update root at blank, Into at)
    | Error _ -> None
  in
  let after_node () =
    let rec ending i = if i > 0 && before.[i - 1] = ' ' then ending (i - 1) else i in
    let ended = String.sub before 0 (ending (String.length before)) in
    if ended = "" then None
    else
      match read (before ^ after) with
      | Ok (root, _, found) ->
        grouped := unclosed (before ^ after) found;
        let stop = String.length (splice ended name) in
        let* at, _ = List.find_opt (fun (_, (_, s)) -> s = stop) found in
        Some (root, After at)
      | Error _ -> None
  in
  let found = if word = None then None else match into () with Some found -> Some found | None -> after_node () in
  match found, expression_at root r.path with
  | Some (E doc, at), _ -> doc, Word {start; stop; at}, false, !grouped
  | _, Some at ->
    let blank = function E _ -> E hole_expr | P _ -> P wildcard | node -> node in
    (match update root at blank with E doc -> doc | _ -> r.before), Whole, !naming, []
  | _ -> r.before, Whole, !naming, []

(* Where the hole is that what's typed stands for, if there's one: the word
   being typed's, or what's in place of the node being replaced *)
let input_hole (r : replacing) =
  match r.view with
  | Word {at = Into at; _} -> Some at
  | Word {at = After _; _} -> None
  | Whole -> expression_at (E r.before) r.path

(* Reads what's typed in place of a node into the program so far, which is
   checked with a hole where the input is *)
let relive st r =
  let doc, view, naming, grouped = live r in
  r.view <- view;
  r.naming <- naming;
  r.grouped <- grouped;
  (* The same program, as when replacing starts, is kept, with what's
     found of it *)
  if doc <> st.doc then st.doc <- doc

(* Starts replacing the selected node, with its text all selected, so typing
   replaces it. A hole's is empty. *)
let start_replace st =
  match st.anchor with
  | _ when not (editable st) -> ()
  | Some _ -> st.message <- "only one row can be replaced at a time"
  | _ ->
    let path = st.cursor in
    let text =
      match get untyped (root st) path with
      | Binding _ | Bound _ | Declaration _ ->
        (* A chain's line, as it's written, from its keyword *)
        let parent, _ = Option.get (split path) in
        let text, spans = print_spans_at ~comments:false (root st) parent in
        String.sub text 0 (snd (List.assoc [0] spans))
      | node -> if hole node then "" else print_at ~comments:false (root st) path
    in
    let prompt = prompt ?own:(type_at st.doc path) text in
    prompt.completions <- completions (root st) path [] None;
    let r = {path; origin = st.cursor; comment = false; before = st.doc; view = Whole; naming = false; grouped = []; prompt} in
    st.replacing <- Some r;
    relive st r;
    st.message <- ""

(* The expression the comment on the node at a path is on: an expression's
   own, an entry's, item's or clause's value, or a chain's line's construct *)
let comment_target root path =
  match get untyped root path with
  | E _ -> Some path
  | Entry (_, E _) -> Some (path @ [0])
  | Clause _ | Acc _ -> Some (path @ [1])
  | Binding _ | Bound _ | Declaration _ -> Option.map fst (split path)
  | _ -> None

(* Starts writing the comment on the selected node *)
let start_comment st =
  match st.anchor, comment_target (root st) st.cursor with
  | Some _, _ -> st.message <- "only one row can be commented at a time"
  | _, None -> st.message <- "only expressions have comments"
  | _, Some path ->
    let text = Option.value (comment_on (get untyped (root st) path)) ~default:"" in
    st.replacing <- Some {path; origin = st.cursor; comment = true; before = st.doc; view = Whole; naming = false; grouped = []; prompt = prompt text};
    st.message <- ""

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
  match at_hole (root st) path, literal_at st path with
  | Some (_, known, expected), Some n -> Type.notations_for known n.written expected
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
   and the lines of a chain of constructs like lets, which can be
   rearranged, and the expression that ends the chain *)
let is_row = function Entry _ | Clause _ | Binding _ | Bound _ | Declaration _ | Acc _ -> true | _ -> false

(* Whether the node at a path is an item of a list that's an expression or
   a pattern itself, which is a row too: a tuple's, an argument or a
   parameter *)
let is_item root path =
  match split path with
  | Some (parent, i) ->
    let node = get untyped root parent in
    begin match node, list_of node with
      | (E {expr = Tuple _ | Apply _ | Function _; _} | P {pat = Tuple _; _}), Some (_, first, trailing) ->
        first <= i && i < List.length (children untyped node) - trailing
      | _ -> false
    end
  | None -> false

(* Whether the node at a path is a chain's last expression, a row that stays
   last *)
let last_of_chain root path =
  match split path with
  | Some (parent, 1) -> chained untyped (get untyped root parent) && not (chained untyped (get untyped root path))
  | _ -> false

(* Whether the node at a path is the rest of a chain, after its first line,
   which is drawn as its rows, and isn't a node that can be selected *)
let continues_chain root path =
  match split path with
  | Some (parent, 1) -> chained untyped (get untyped root parent) && chained untyped (get untyped root path)
  | _ -> false

(* The innermost row at or around the cursor *)
let enclosing_row st =
  let rec go path =
    if is_row (get untyped (root st) path) || last_of_chain (root st) path || is_item (root st) path then Some path
    else Option.bind (split path) (fun (parent, _) -> go parent)
  in
  go st.cursor

(* A chain of constructs like lets, each what follows the one before, is
   drawn as rows: their lines, and then the last expression. If the node at a
   path is in one, the path of the outermost construct, and of each row. *)
let chain root path =
  let is_chained path = chained untyped (get untyped root path) in
  let rec top path =
    match split path with
    | Some (parent, 1) when is_chained parent -> top parent
    | _ -> path
  in
  let rec rows path = if is_chained path then (path @ [0]) :: rows (path @ [1]) else [path] in
  match split path with
  | Some (parent, _) when is_chained parent -> let top = top parent in Some (top, rows top)
  | _ -> None

(* The rows a row is one of, in order: the items of its list of its form, or
   the rows of the chain it's in *)
let rows_of root path =
  match chain root path with
  | Some (_, rows) -> rows
  | None when is_item root path ->
    let parent, _ = Option.get (split path) in
    List.filter_map (fun j -> if is_item root (parent @ [j]) then Some (parent @ [j]) else None)
      (List.init (List.length (children untyped (get untyped root parent))) Fun.id)
  | None ->
    let node = get untyped root path in
    let parent, _ = Option.get (split path) in
    List.concat (List.mapi (fun j child -> if form untyped child = form untyped node then [parent @ [j]] else [])
                   (children untyped (get untyped root parent)))

(* The selected rows, in order: those from the anchor to the cursor, or else
   only the cursor's *)
let selection st =
  match st.anchor with
  | Some anchor ->
    let rows = rows_of (root st) st.cursor in
    let index path = Option.get (List.find_index (( = ) path) rows) in
    let i = index anchor and j = index st.cursor in
    List.filteri (fun k _ -> min i j <= k && k <= max i j) rows
  | None -> [st.cursor]

(* The rows that changes to rows are made to: those selected, if there are
   several, or else the row around the cursor *)
let selected_rows st =
  match selection st with
  | [_] -> Option.to_list (enclosing_row st)
  | rows -> rows

(* Moves the cursor to the row after it, or before it if [d] is negative,
   keeping the anchor where it is, so the selection grows or shrinks at the
   cursor's end. It starts from the row around the cursor. *)
let extend st d =
  match enclosing_row st with
  | None -> st.message <- "not in a row"
  | Some path ->
    let rows = rows_of (root st) path in
    let anchor = Option.value st.anchor ~default:path in
    let i = Option.get (List.find_index (( = ) path) rows) + d in
    let cursor = if 0 <= i && i < List.length rows then List.nth rows i else path in
    st.cursor <- cursor;
    st.anchor <- if cursor = anchor then None else Some anchor

(* Moves the rows changes are made to past the row before or after them *)
let move_rows st earlier =
  match selected_rows st with
  | [] -> st.message <- "not in a row"
  | selected ->
    let rows = rows_of (root st) (List.hd selected) in
    let index path = Option.get (List.find_index (( = ) path) rows) in
    let lo = index (List.hd selected) and hi = index (List.nth selected (List.length selected - 1)) in
    let d = if earlier then -1 else 1 in
    let last = List.length rows - 1 in
    (* A chain's last expression stays last *)
    let ends_chain = chain (root st) (List.hd selected) <> None && (hi = last || hi + d = last) in
    if 0 <= lo + d && hi + d <= last && not ends_chain then begin
      let moved_rows () =
        match chain (root st) (List.hd selected) with
        | Some (top, _) ->
          (* The lines, rebuilt in their new order, around the last expression *)
          let rec lines node =
            if chained untyped node then
              let rest, body = lines (List.nth (children untyped node) 1) in
              node :: rest, body
            else [], node
          in
          let lines, body = lines (get untyped (root st) top) in
          let source j =
            if earlier then (if lo - 1 <= j && j < hi then j + 1 else if j = hi then lo - 1 else j)
            else if lo < j && j <= hi + 1 then j - 1 else if j = lo then hi + 1 else j
          in
          let lines = List.init (List.length lines) (fun j -> List.nth lines (source j)) in
          let rebuilt = List.fold_right (fun line body -> rebuild line [List.hd (children untyped line); body]) lines body in
          update (root st) top (fun _ -> rebuilt)
        | None ->
          (* The row next to them swaps places with each in turn, to the other side *)
          let order = List.init (hi - lo + 1) (fun k -> if earlier then lo + k else hi - k) in
          let swap root j =
            let a = List.nth rows j and b = List.nth rows (j + d) in
            let x = get untyped root a and y = get untyped root b in
            update (update root a (fun _ -> y)) b (fun _ -> x)
          in
          List.fold_left swap (root st) order
      in
      match moved_rows () with
      | root ->
        (* The cursor goes with its row, and so does the selection *)
        let moved path =
          match List.find_opt (fun row -> is_prefix row path) selected with
          | Some row -> List.nth rows (index row + d) @ List.drop (List.length row) path
          | None -> path
        in
        let anchor = Option.map moved st.anchor in
        change st root (moved st.cursor);
        st.anchor <- anchor
      | exception Invalid_argument _ -> st.message <- "can't move this here"
    end

let expr_of = function E e -> e | _ -> invalid_arg "expr_of"

(* The program without a row. A chain's line goes with the rest of its
   construct, leaving what follows it, and its last expression leaves a
   hole. *)
let without_row root path =
  let parent, i = Option.get (split path) in
  match get untyped root path with
  | Binding _ | Bound _ | Declaration _ -> update root parent (fun _ -> get untyped root (parent @ [1]))
  | E _ -> update root path (fun _ -> E hole_expr)
  | _ -> remove root parent i

(* Deletes rows, in order, from the last, so the paths of those before stay
   the same *)
let delete_rows st paths =
  let first = List.hd paths in
  let parent, i = Option.get (split first) in
  let node = get untyped (root st) first in
  match List.fold_left without_row (root st) (List.rev paths) with
  | exception Invalid_argument _ -> st.message <- "can't delete this"
  | after ->
    (* The next row, which takes their place, or else the one before *)
    let is_row path = Option.map (form untyped) (find untyped after path) = Some (form untyped node) in
    let cursor =
      match node with
      | Binding _ | Bound _ | Declaration _ -> Some parent
      | _ -> List.find_opt is_row (first :: if i > 0 then [parent @ [i - 1]] else [])
    in
    change st after (Option.value cursor ~default:parent)

(* An item of holes, for a list read in a frame *)
let template frame =
  let* _, read = read frame (frame.prefix ^ frame.standin) in
  let* _, items = frame.items read in
  match items with [item] -> Some (strip_node item) | _ -> None

(* Inserts a row of holes before or after the rows changes are made to, and
   replaces its first hole *)
let insert_row st after =
  match selected_rows st with
  | [] -> st.message <- "not in a row"
  | rows ->
    let path = if after then List.nth rows (List.length rows - 1) else List.hd rows in
    if after && last_of_chain (root st) path then st.message <- "nothing can go after the last expression"
    else
      let root = root st in
      let parent, i = Option.get (split path) in
      let fresh body = E {Expr.expr = Let {pat = wildcard; defn = hole_expr; body = expr_of body}; loc = (); comment = None} in
      let inserted =
        attempt (fun () ->
            match get untyped root path with
            | Binding _ | Bound _ | Declaration _ ->
              if after then Some (update root (parent @ [1]) fresh, parent @ [1; 0])
              else Some (update root parent fresh, parent @ [0])
            | E _ when not (is_item root path) -> Some (update root path fresh, path @ [0])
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
        (* An entry's typed whole, so it can be named *)
        if form untyped (get untyped root row) <> "entry" then
          Option.iter (fun h -> st.cursor <- h)
            (List.find_opt (is_prefix row) (holes (E st.doc)));
        start_replace st

(* Replaces the selected node with a hole, or removes it from its list if
   it's a row, a named item, or already a hole *)
let delete st =
  let root = root st in
  let path = st.cursor in
  match get untyped root path with
  | _ when List.length (selection st) > 1 -> delete_rows st (selection st)
  | node when is_row node -> delete_rows st [path]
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
  | Rest _ ->
    let parent, i = Option.get (split path) in
    begin match remove root parent i with
      | root -> change st root parent
      | exception Invalid_argument _ -> st.message <- "can't delete this"
    end
  | _ -> st.message <- "can't delete this"

(* Puts what's typed in place of the node being replaced, and selects the
   first hole in it, if it has one. Nothing typed deletes the node. Returns
   whether it fit. *)
let finish st r =
  st.replacing <- None;
  st.doc <- r.before;
  st.cursor <- r.origin;
  if r.comment then begin
    let comment = if String.trim r.prompt.text = "" then None else Some r.prompt.text in
    change st (update (root st) r.path (set_comment comment)) r.origin;
    true
  end
  else if String.trim r.prompt.text = "" then (delete st; true)
  else
    match attempt (fun () -> Some (fill (root st) r.path r.prompt.text)) with
    | Some (Ok (root, paths)) ->
      let hole = List.find_opt (fun h -> List.exists (fun p -> is_prefix p h) paths) (holes root) in
      change st root (Option.value hole ~default:(List.hd paths));
      true
    | Some (Error message) -> st.replacing <- Some r; relive st r; st.message <- message; false
    | None -> st.replacing <- Some r; relive st r; st.message <- "this doesn't fit here"; false

(* Stops replacing, leaving the node as it was *)
let cancel st r =
  st.replacing <- None;
  st.doc <- r.before;
  st.cursor <- r.origin;
  st.message <- ""

(* Stops replacing to go elsewhere. What's typed is put in place if it fits,
   or else dropped. *)
let leave st r =
  if not (finish st r) then begin
    st.replacing <- None;
    st.message <- "what was typed didn't fit, so it was dropped"
  end

(* Leaves nothing selected, until a key or a click selects something again *)
let deselect st =
  Option.iter (leave st) st.replacing;
  st.picked <- None;
  st.active <- false;
  st.anchor <- None;
  st.menu <- None

(* Keys while replacing, other than typing. Returns whether the key was used.
   A comment can have several lines: Shift+Enter is left to the browser,
   which starts one. *)
(* Typing [c], which isn't part of a word, where it's next already, maybe
   after spaces, in punctuation, moves past it rather than putting it there
   again, as does typing a keyword before the same keyword, once [c] ends
   it. A space is only moved past before what isn't a word, or is a
   placeholder, so a word typed after it doesn't run into the one there.
   Then a placeholder next is selected, to type over. Returns whether it
   moved past anything. *)
let step_over (p : prompt) c =
  let next text i = List.find_opt (fun l -> l.start >= i) (lex text) in
  (* A keyword typed before the same one goes, and the one there's moved past *)
  let text, caret =
    match List.find_opt (fun l -> l.stop = p.caret) (lex p.text), next p.text p.caret with
    | Some ({kind = Token t; _} as typed), Some ahead when keyword t && ahead.kind = typed.kind ->
      String.sub p.text 0 typed.start ^ String.sub p.text p.caret (String.length p.text - p.caret),
      ahead.stop - (p.caret - typed.start)
    | _ -> p.text, p.caret
  in
  let length = String.length text in
  let rec past i = if i < length && text.[i] = ' ' then past (i + 1) else i in
  let ahead = next text caret in
  let caret' =
    if c = ' ' then
      if caret < length && text.[caret] = ' '
         && (match ahead with Some l -> not (wordy l.kind) || l.kind = Token Underscore | None -> true)
      then caret + 1 else caret
    else
      let i = past caret in
      let punctuation = match List.find_opt (fun l -> l.start <= i && i < l.stop) (lex text) with Some l -> not (wordy l.kind) | None -> false in
      if i < length && text.[i] = c && punctuation then i + 1 else caret
  in
  let stepped = text <> p.text || caret' <> caret in
  if stepped then begin
    p.text <- text;
    match next text caret' with
    | Some {kind = Token Underscore; start; stop} when past caret' = start -> p.anchor <- start; p.caret <- stop
    | _ -> p.anchor <- caret'; p.caret <- caret'
  end;
  stepped

let replacing_key st (r : replacing) key ~shift =
  let at caret = r.prompt.anchor <- caret; r.prompt.caret <- caret; relive st r in
  let delete a b =
    r.prompt.text <- String.sub r.prompt.text 0 a ^ String.sub r.prompt.text b (String.length r.prompt.text - b);
    at a
  in
  let length = String.length r.prompt.text in
  match r.view with
  (* Past the ends of the word being typed, keys edit and move in the text
     around it *)
  | Word {start; stop; _} when r.prompt.anchor = r.prompt.caret && not r.comment
                              && (match key with
                                  | "Backspace" | "ArrowLeft" -> r.prompt.caret = start && start > 0
                                  | "Delete" | "ArrowRight" -> r.prompt.caret = stop && stop < length
                                  | "Home" -> start > 0
                                  | "End" -> stop < length
                                  | _ -> false) ->
    begin match key with
      | "Backspace" -> delete (start - 1) start
      | "Delete" -> delete stop (stop + 1)
      | "ArrowLeft" -> at (start - 1)
      | "ArrowRight" -> at (stop + 1)
      | "Home" -> at 0
      | _ -> at length
    end;
    true
  | _ ->
  let _, _, word = typing r.prompt in
  match key with
  | "Enter" when shift && r.comment -> false
  | _ when String.length key = 1 && not r.comment && r.prompt.anchor = r.prompt.caret
           && not (wordy (match lex key with [l] -> l.kind | _ -> Stray)) && step_over r.prompt key.[0] ->
    relive st r;
    true
  | "ArrowDown" | "ArrowUp" when options r <> [] ->
    let count = min shown_completions (List.length (options r)) in
    r.prompt.choice <- (r.prompt.choice + (if key = "ArrowDown" then 1 else count - 1)) mod count;
    true
  (* Tab completes what's typed, or what's picked in the menu, and with
     neither, goes to the next placeholder, or with Shift, the one before *)
  | "Tab" when options r <> [] && (word <> "" || r.prompt.choice <> 0) ->
    let options = options r in
    choose_completion r.prompt (List.nth options (min r.prompt.choice (List.length options - 1)));
    relive st r;
    true
  | "Tab" when not r.comment ->
    let holes = placeholders r.prompt.text in
    let target =
      if shift then List.fold_left (fun found p -> if p < min r.prompt.anchor r.prompt.caret then Some p else found) None holes
      else List.find_opt (fun p -> p >= max r.prompt.anchor r.prompt.caret) holes
    in
    Option.iter (fun p -> r.prompt.anchor <- p; r.prompt.caret <- p + 1; relive st r) target;
    true
  | "Enter" -> ignore (finish st r); true
  | "Escape" -> cancel st r; true
  | _ -> false

(* Drawing *)

(* Layout. Blocks span several lines, as do expressions with comments, which
   are a line before them; everything else is inline. *)
let rec is_block node =
  match node, form typed node with
  | E (e : _ Type.expr), _ when e.comment <> None -> true
  | _, ("let" | "bind" | "abstract" | "alias" | "recur") -> true
  | _, "match" -> List.length (children typed node) > 2 || List.exists is_block (children typed node)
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
  | "let" | "bind" | "abstract" | "alias" -> when_ last (Ends_line false)
  | "recur" -> when_ last (Ends_line true)
  | "match" -> when_ (i > 0) (Starts_line true)
  | "record" | "tuple" -> when_ (i > 0) (Starts_line false)
  (* Other blocks can start on the same line, and break within *)
  | _ -> when_ (last && List.mem (form typed child) ["let"; "bind"; "abstract"; "alias"]) (Ends_line true)

(* Whether a node is drawn ending with a line of its own, so what's after it
   starts a line: a block whose lines break, or that ends with one that does.
   An expression with a comment may not. *)
let rec ends_block node =
  let cs = children typed node in
  is_block node
  && (List.exists Option.is_some (List.mapi (line_break node) cs)
      || match List.rev cs with last :: _ -> ends_block last | [] -> false)

let closing_break node =
  match form typed node with
  | "match" -> Some (Starts_line true)
  | "record" | "tuple" -> Some (Starts_line false)
  | _ -> None

let text s = (doc##createTextNode (Js.string s) :> Dom.node Js.t)

(* Text as it's shown, with arrows drawn as arrows rather than as they're
   typed. Text being typed is as typed. *)
(* How many columns text takes up, with its arrows shown as one, and each
   character as one, however many bytes it is in UTF-8 *)
let columns s =
  let n = String.length s in
  let rec go i k =
    if i >= n then k
    else match s.[i], if i + 1 < n then s.[i + 1] else ' ' with
      | '-', '>' | '<', '-' -> go (i + 2) (k + 1)
      | '\000', _ -> go (i + 1) k
      | c, _ when Char.code c land 0xC0 = 0x80 -> go (i + 1) k
      | _ -> go (i + 1) (k + 1)
  in
  go 0 0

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

let trim_start s =
  let n = ref 0 in
  while !n < String.length s && s.[!n] = ' ' do incr n done;
  String.sub s !n (String.length s - !n)

(* Set below, once drawing the whole workspace is defined *)
let redraw = ref (fun () -> ())

(* What's drawn around the editor, which changes as the program does *)
let after_draw = ref (fun () -> ())

(* What a slot shows: a value, or for a function, an input for arguments
   to call it with, and what it returns. If the function's body is shown,
   with its bindings' values, it returns its last expression's, at
   [returns]. *)
type slot =
  | Value
  (* A function's, which can be called with arguments typed in, by [key],
     and what its body returns, if it's written out and called with one
     for each of its parameters *)
  | Call of {key : string list; returns : path option; ty : Type.t; arity : int}

(* Evaluating the program. Its values are found in order: those bound by
   its top-level lets, then the whole program's, each shown by the path of
   its binding, or of the final body, and within the functions called. It
   runs a slice of time at a time, so the browser can take input in
   between. *)
(* Where a function whose arguments can be typed in is: a call beside the
   program, or one within a value, where its arguments are read, in the
   program or outside it, and its type *)
type argument_site = Call_at of path | Within of path * Type.t | Outside of Type.t

(* Text shown beside the program, with the spans of its parts, by path: the
   values or types within it, within each other, numbered in order, and the
   parts that are documents, which are drawn rather than their text *)
type shown = {
  text : string;
  parts : (int list * (int * int)) list;
  docs : (int list * Doc.block list) list;
  fns : (int list * fn) list;
  groups : int list list; (* the parts that are tuples or records *)
}

(* A function shown, which has an input for each of its [arity] arguments,
   by [key], read at [site], of type [ty], and what it returns, after them,
   once that's found *)
and fn = {
  key : string list;
  site : argument_site;
  ty : Type.t;
  arity : int;
  returned : [`Not_called | `Pending | `Returned | `Wrong];
}

let plain text = {text; parts = []; docs = []; fns = []; groups = []}

(* Parts at [p] within one shown, which is part [k] of another *)
let within k = List.map (fun (p, x) -> k :: p, x)

(* [s] after [prefix] *)
let after_text prefix s =
  let n = String.length prefix in
  {s with text = prefix ^ s.text; parts = List.map (fun (p, (a, b)) -> p, (a + n, b + n)) s.parts}

(* Several, after their names if they have them, each a part. One by itself
   without a name is shown as itself. *)
let listed ~sep = function
  | [None, s] -> s
  | items ->
    let buf = Buffer.create 32 in
    let parts =
      List.mapi (fun k (name, s) ->
          if k > 0 then Buffer.add_string buf ", ";
          Option.iter (fun name -> Buffer.add_string buf (name ^ sep)) name;
          let n = Buffer.length buf in
          Buffer.add_string buf s.text;
          List.map (fun (p, (a, b)) -> k :: p, (a + n, b + n)) s.parts)
        items
    in
    let docs = List.mapi (fun k (_, s) -> within k s.docs) items in
    let fns = List.mapi (fun k (_, s) -> within k s.fns) items in
    let groups = List.mapi (fun k (_, s) -> List.map (fun p -> k :: p) s.groups) items in
    {text = Buffer.contents buf; parts = List.concat parts; docs = List.concat docs; fns = List.concat fns;
     groups = List.concat groups}

type evaluation = {
  slots : (path * (slot * int)) list; (* where values and types go, and how many calls in *)
  static : path list; (* the slots with only types, within functions not called *)
  mutable types : (path * (string option * shown) list) list; (* each slot's, by the names bound there *)
  mutable found : (path * (string option * shown) list) list; (* each slot's values, by the names bound *)
  mutable calls : (path * (shown, string) result) list; (* what each call returns, or what's wrong *)
  mutable applied : (string list * (shown, string) result) list; (* the same, by the key of the call's input *)
  mutable outside : shown option; (* the program's value, seen from outside it, once it's found *)
  mutable problems : (path * string) list; (* literals their notations don't read *)
  mutable rest : (unit -> unit Runtime.result) option; (* what's left, unless it's done *)
}

(* Indexes of an evaluation's lists, for looking them up by path *)
let slots_index = index ()
let found_index = index ()
let types_index = index ()
let calls_index = index ()
let static_index =
  let made = ref (None, Paths.create 1) in
  fun (list : path list) ->
    match !made with
    | Some l, table when l == list -> table
    | _ ->
      let table = Paths.create 256 in
      List.iter (fun path -> Paths.replace table path ()) list;
      made := (Some list, table);
      table
let is_static ev path = Paths.mem (static_index ev.static) path

(* The arguments given to functions, one for each parameter, by the key of
   the parameter's input: the names of the bindings the function's in,
   within those of the functions called, with "" for a final value, and
   then which parameter it is *)
let inputs : (string list, string) Hashtbl.t = Hashtbl.create 8

let param_key key i = key @ ["#" ^ string_of_int i]

let is_function ty = match (Type.prune ty).shape with Function _ -> true | _ -> false

(* How many arguments a function of type [ty] takes: one for each of its
   type's parameters, unless it's written out, with fewer, when it takes
   one for each of its own, and what it returns takes the rest *)
let arity ?params ty =
  match params with
  | Some params -> List.length params
  | None -> List.length (inputs_of ty)

(* The arguments given to a function, by its key, once there's one for
   each of its [n] parameters, each typed as an expression, or what's
   wrong with one *)
let arguments key n : (expr list, string) result option =
  let texts = List.init n (fun i -> Option.value (Hashtbl.find_opt inputs (param_key key i)) ~default:"") in
  if texts = [] || List.exists (fun text -> String.trim text = "") texts then None
  else
    Some (List.fold_right (fun text args ->
        Result.bind args (fun args ->
            match strip (Parsing.parse text) with
            | arg -> Ok (arg :: args)
            | exception Parsing.Syntax_error {msg; _} -> Error msg))
        texts (Ok []))

let given key n = arguments key n <> None

(* Whether a function written out is called with an argument for each of
   its parameters, so its body is shown, and where it is among its parts *)
let called key params = given key (List.length params)
let body_index params = List.length params

(* The last expression of a chain of lets *)
let rec final path (e : path Type.expr) =
  match e.expr with
  | Let {body; _} | Abstract (_, body) | Alias (_, _, body) -> final (path @ [1]) body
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
      | Function {params; body} when called key params ->
        let body_path = value_path @ [body_index params] in
        (at, (Call {key; returns = Some (final body_path body); ty; arity = arity ~params ty}, depth))
        :: layout key (depth + 1) body_path body
      | Function {params; _} -> [at, (Call {key; returns = None; ty; arity = arity ~params ty}, depth)]
      | _ -> [at, (Call {key; returns = None; ty; arity = arity ty}, depth)]
  in
  match e.expr with
  | Let {pat; defn; body} ->
    let here =
      match pat.pat with
      | Var name -> slot (path @ [0]) name pat.ty defn (path @ [0; 1])
      | _ -> [path @ [0], (Value, depth)]
    in
    here @ layout key depth (path @ [1]) body
  | Abstract (_, body) | Alias (_, _, body) -> layout key depth (path @ [1]) body
  | _ -> slot path "" e.ty e path

(* The types beside a chain of lets at [path], [depth] functions in: what
   each let binds, and the chain's last expression, and within the functions
   written out in it, the same for their bodies. Each slot has its names,
   if any, with their types. *)
let rec type_layout depth path (e : path Type.expr) =
  let within (value : path Type.expr) value_path =
    match value.expr with
    | Function {params; body} -> type_layout (depth + 1) (value_path @ [body_index params]) body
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
  | Abstract (_, body) | Alias (_, _, body) -> type_layout depth (path @ [1]) body
  | _ -> ((path, (Value, depth)), [None, e.ty]) :: within e path

(* The types beside the program, by slot, with the names bound there. Each
   slot outside any function is shown together with those within it, so a
   type variable has the same name in each. A type that's an error isn't
   shown, and nor are the [hidden] slots', which have none, so a variable
   that appears once in those shown is shown as one. A type too long for
   the columns [width] gives its slot, by its path and depth, after its
   name, is laid out on more than one line. *)
let type_items ?(hidden = []) ?(width = fun _ _ -> max_int) program =
  let rec groups = function
    | [] -> []
    | slot :: rest ->
      let inner = List.take_while (fun ((_, (_, depth)), _) -> depth > 0) rest in
      (slot :: inner) :: groups (List.drop (List.length inner) rest)
  in
  let show group =
    let shown_at path ty = not (List.mem path hidden || Type.is_error (Type.prune ty)) in
    let tys = List.concat_map (fun ((path, (_, depth)), bound) -> List.filter_map (fun (name, ty) ->
        let named = match name with Some n -> String.length n + 3 | None -> 2 in
        if shown_at path ty then Some (ty, width path depth - named) else None) bound) group in
    let shown = ref (Type.show_all_spans ~measure:columns ~widths:(List.map snd tys) (List.map fst tys)) in
    List.map (fun ((path, (_, depth)), bound) ->
        let each (name, ty) =
          if not (shown_at path ty) then None
          else match !shown with
            | (text, parts) :: rest -> shown := rest; Some (name, {(plain text) with parts})
            | [] -> None
        in
        path, (depth, List.filter_map each bound))
      group
  in
  List.concat_map show (groups (type_layout 0 [] program))

(* [s], with each of its lines after the first [col] columns further in *)
let further col s =
  if col = 0 || not (String.contains s.text '\n') then s
  else
    (* How many lines start before each offset *)
    let n = String.length s.text in
    let before = Array.make (n + 1) 0 in
    String.iteri (fun i c -> before.(i + 1) <- before.(i) + if c = '\n' then 1 else 0) s.text;
    let shift o = o + col * before.(max 0 (min o n)) in
    {s with text = String.concat ("\n" ^ String.make col ' ') (String.split_on_char '\n' s.text);
            parts = List.map (fun (p, (a, b)) -> p, (shift a, shift b)) s.parts}

(* Pieces of text one after another, where those shown are each a part,
   numbered in order, and the whole is one too. One shown alone is itself.
   One shown on more than one line has its lines lined up with its first. *)
let concat = function
  | [`Shown s] -> s
  | pieces ->
    let buf = Buffer.create 32 in
    let parts = ref [] and docs = ref [] and fns = ref [] and groups = ref [] and k = ref 0 in
    List.iter (function
        | `Text t -> Buffer.add_string buf t
        | `Shown s ->
          let line = Buffer.contents buf in
          let line = match String.rindex_opt line '\n' with Some i -> String.sub line (i + 1) (String.length line - i - 1) | None -> line in
          let s = further (columns line) s in
          let n = Buffer.length buf in
          Buffer.add_string buf s.text;
          let whole = if List.mem_assoc [] s.parts then [] else [[], (0, String.length s.text)] in
          parts := !parts @ List.map (fun (p, (a, b)) -> !k :: p, (a + n, b + n)) (whole @ s.parts);
          docs := !docs @ within !k s.docs;
          fns := !fns @ within !k s.fns;
          groups := !groups @ List.map (fun p -> !k :: p) s.groups;
          incr k)
      pieces;
    let text = Buffer.contents buf in
    {text; parts = ([], (0, String.length text)) :: !parts; docs = !docs; fns = !fns; groups = !groups}

(* What a slot shows: for each name bound there, or the expression it's
   beside, its type and its value, so far as they're known, as in
   `x : T = v`, or `: T = v` *)
let combined types values =
  let items =
    match types with
    | [] -> List.map (fun (name, v) -> name, None, Some v) values
    | _ -> List.map (fun (name, ty) -> name, Some ty, List.assoc_opt name values) types
  in
  (* A type on more than one line has the value on a line after it, with
     the `=` under the `:` *)
  let item (name, ty, value) =
    let named = name <> None in
    let equals =
      match ty with
      | Some t when String.contains t.text '\n' ->
        "\n" ^ String.make (Option.fold ~none:0 ~some:(fun n -> columns n + 1) name) ' ' ^ "= "
      | _ -> " = "
    in
    concat (Option.to_list (Option.map (fun n -> `Text n) name)
            @ (match ty with Some t -> [`Text (if named then " : " else ": "); `Shown t] | None -> [])
            @ (match value with
                | Some v -> (if named || ty <> None then [`Text equals] else []) @ [`Shown v]
                | None -> []))
  in
  listed ~sep:"" (List.map (fun i -> None, item i) items)

(* The key of the input for a function within a value shown with [key], at
   [part] of it: the value's own if it's the value, and if not, told apart
   by where it is *)
let fn_key key part = if part = [] then key else key @ ["@" ^ String.concat "." (List.map string_of_int part)]

(* The key of the program's value seen from outside it, which no name is *)
let outside_key = ["the program"]

(* A variable no one can write, for a function found within a value *)
let found_name = "found function"

(* [base] applied to [args], or the function within it that [steps] go to,
   found by matching it *)
let applied_within (base : expr) steps args : expr =
  let e expr : expr = {expr; loc = (); comment = None} and p pat : pat = {pat; loc = ()} in
  let rec pattern : Runtime.step list -> pat = function
    | [] -> p (Var found_name)
    | Item (i, n) :: rest -> p (Tuple (List.init n (fun j -> if j = i then pattern rest else p Wildcard)))
    | Field_of name :: rest -> p (Record {fields = [name, pattern rest]; rest = true})
    | Payload tag :: rest -> p (Variant (tag, Some (pattern rest)))
    | Unrolled :: rest -> p (Roll (pattern rest))
    | Unfolded :: rest -> p (Unfold (pattern rest))
  in
  match steps with
  | [] -> e (Apply {f = base; args})
  | steps -> e (Match (base, [pattern steps, e (Apply {f = e (Var found_name); args}); p Wildcard, e Hole]))

(* A function type's parameters' types, and what it returns once it's given
   them all, as text, with the same names for the same variables. A
   parameter that's a function is in parentheses, as it is in the type. *)
let signature ?(n = max_int) ty =
  let text, spans = List.hd (Type.show_all_spans [ty]) in
  let at path = match List.assoc_opt path spans with Some (a, b) -> String.sub text a (b - a) | None -> "" in
  let rec go path = function
    | param :: rest when List.length path < n ->
      let params, result = go (path @ [1]) rest in
      let shown = at (path @ [0]) in
      (if is_function param then "(" ^ shown ^ ")" else shown) :: params, result
    | _ -> [], at path
  in
  go [] (inputs_of ty)

(* Where the input for an argument goes in the text of a function shown,
   which takes up no columns of its own *)
let input_mark = "\000"

(* A function shown: a mark for the input for each of its arguments, an
   arrow after each, and then [r], what it returns, as its part *)
let function_shown (fn : fn) r =
  let inputs = String.concat "" (List.init fn.arity (fun _ -> input_mark ^ " -> ")) in
  let n = String.length inputs in
  let r = if List.mem_assoc [] r.parts then r else {r with parts = ([], (0, String.length r.text)) :: r.parts} in
  {text = inputs ^ r.text;
   parts = ([], (0, n + String.length r.text)) :: List.map (fun (p, (a, b)) -> 0 :: p, (a + n, b + n)) r.parts;
   docs = within 0 r.docs;
   fns = ([], fn) :: within 0 r.fns;
   groups = List.map (fun p -> 0 :: p) r.groups}

(* [s] with [c] in place of its part [part], at [a] to [b] *)
let splice s part (a, b) c =
  let n = String.length c.text in
  let shift x = if x >= b then x + n - (b - a) else x in
  let inner l = List.map (fun (p, x) -> part @ p, x) l in
  {text = String.sub s.text 0 a ^ c.text ^ String.sub s.text b (String.length s.text - b);
   parts = List.filter_map (fun (p, (x, y)) -> if p = part then None else Some (p, (shift x, shift y))) s.parts
           @ List.map (fun (p, (x, y)) -> part @ p, (x + a, y + a)) c.parts;
   docs = s.docs @ inner c.docs;
   fns = List.filter (fun (p, _) -> p <> part) s.fns @ inner c.fns;
   groups = s.groups @ List.map (fun p -> part @ p) c.groups}

(* [s] with each function in it shown with its inputs, and then what it
   returns, as far as it's found, if it's called, or else the type of what
   it would, and in turn, the functions in that *)
let rec called ev s =
  let pending = ev.rest <> None in
  (* From the last, so where those before are stays the same *)
  let fns = List.sort (fun (p, _) (q, _) -> compare (List.assoc_opt q s.parts) (List.assoc_opt p s.parts)) s.fns in
  List.fold_left (fun s (part, (fn : fn)) ->
      match List.assoc_opt part s.parts with
      | None -> s
      | Some span ->
        let returned, r =
          match List.assoc_opt fn.key ev.applied with
          | Some (Ok r) -> `Returned, called ev r
          | Some (Error msg) -> `Wrong, plain msg
          | None when given fn.key fn.arity && pending -> `Pending, plain ""
          | None -> `Not_called, plain (snd (signature ~n:fn.arity fn.ty))
        in
        splice s part span (function_shown {fn with returned} r))
    s fns

(* A part of what's shown, by its path and span, and the parts within it,
   last first, as they're found *)
type part_tree = Part_tree of int list * int * int * part_tree list ref

(* [s] laid out in [width] columns: each tuple or record in it that doesn't
   fit on a line has its items a line to each, after their commas, lined
   up under its bracket, and each function, its inputs and what it
   returns, before their arrows, lined up under its first input, as types
   are. An input takes up the room of what's typed in it, or of its
   parameter's type. *)
let lay_out width s =
  if s.groups = [] && s.fns = [] || width = max_int then s
  else begin
    let items = ref [] in
    let emit item = items := item :: !items in
    let text a b = if a < b then emit (Type.Text (String.sub s.text a (b - a))) in
    (* The parts as a tree, by their spans, those with the same span
       within the one with the shorter path *)
    let sorted =
      List.sort (fun (p, (a, b)) (q, (c, d)) -> compare (a, -b, List.length p) (c, -d, List.length q)) s.parts
    in
    let top = ref [] and open_ = ref [] in
    List.iter (fun (path, (a, b)) ->
        let rec close () =
          match !open_ with
          | Part_tree (_, c, d, _) :: rest when not (c <= a && b <= d) -> open_ := rest; close ()
          | _ -> ()
        in
        close ();
        let node = Part_tree (path, a, b, ref []) in
        (match !open_ with Part_tree (_, _, _, kids) :: _ -> kids := node :: !kids | [] -> top := node :: !top);
        open_ := node :: !open_)
      sorted;
    let room (fn : fn) i expected =
      let typed = Option.value (Hashtbl.find_opt inputs (param_key fn.key i)) ~default:"" in
      max 1 (if typed <> "" then String.length typed else columns expected)
    in
    let rec range a b kids =
      let pos = List.fold_left (fun pos (Part_tree (_, c, d, _) as kid) -> text pos c; node kid; d) a kids in
      text pos b
    and node (Part_tree (path, a, b, kids)) =
      let kids = List.rev !kids in
      emit (Start path);
      begin match kids, List.assoc_opt path s.fns with
        | _, Some fn ->
          emit Open;
          List.iteri (fun i expected ->
              let mark = a + i * (String.length input_mark + 4) in
              emit (Room (room fn i expected));
              text mark (mark + String.length input_mark);
              emit (Sep {flat = " -> "; broken = "-> "; newline = true}))
            (fst (signature ~n:fn.arity fn.ty));
          range (a + fn.arity * (String.length input_mark + 4)) b kids;
          emit Close
        | Part_tree (_, first, _, _) :: _, None when List.mem path s.groups && (s.text.[a] = '{' || s.text.[a] = '(') ->
          emit Open;
          text a (a + 1);
          emit (Sep {flat = ""; broken = " "; newline = false});
          text (a + 1) first;
          let last = List.fold_left (fun pos (Part_tree (_, c, d, _) as kid) ->
              if pos > a + 1 then begin
                let between = String.sub s.text pos (c - pos) in
                if String.starts_with ~prefix:", " between then begin
                  emit (Sep {flat = ", "; broken = ", "; newline = true});
                  text (pos + 2) c
                end
                else text pos c
              end;
              node kid;
              d)
              (a + 1) kids
          in
          emit (Sep {flat = ""; broken = ""; newline = true});
          text last b;
          emit Close
        | _ -> range a b kids
      end;
      emit (Stop path)
    in
    range 0 (String.length s.text) (List.rev !top);
    let text, parts = Type.lay_out ~measure:columns width (List.rev !items) in
    {s with text; parts}
  end

(* The free variables of each node, by path *)
let free_variables (program : path Type.expr) =
  let table = Paths.create 256 in
  ignore (Expr.free typed.of_expr typed.of_pat program
            ~each:(fun (e : path Type.expr) vars -> Paths.replace table e.loc vars));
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
      let inputs = List.map (fun name -> name, List.assoc_opt name env) (Paths.find free node.loc) in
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

let evaluation doc (program : path Type.expr) errors =
  (* The program's imports are the same in whatever's made from it *)
  let scope = match locate [] (E doc) with E located -> linked located | _ -> prelude in
  let values = layout [] 0 [] program and types = type_items program in
  let static = List.filter_map (fun (path, _) -> if List.mem_assoc path values then None else Some path) types in
  let ev = {
    slots = values @ List.map (fun path -> path, (Value, fst (List.assoc path types))) static;
    static; types = List.map (fun (path, (_, items)) -> path, items) types;
    found = []; calls = []; applied = []; outside = None; problems = []; rest = None;
  } in
  let found path items = ev.found <- (path, items) :: ev.found in
  let applied key r = ev.applied <- (key, r) :: ev.applied in
  (* [r] as it's shown, with [key] for the functions in it, whose arguments
     are read where [scope] is, if it's in the program *)
  let shown key scope (r : Runtime.shown) =
    let fns = List.map (fun (part, (_, ty)) ->
        let site = match scope with Some scope -> Within (scope, ty) | None -> Outside ty in
        part, {key = fn_key key part; site; ty; arity = arity ty; returned = `Not_called})
        r.fns
    in
    {text = r.text; parts = r.spans; docs = r.docs; fns; groups = r.groups}
  in
  (* What a let binds, each shown in its notations *)
  let show_bound sc pat env env' =
    let bound = List.filteri (fun i _ -> i < List.length env' - List.length env) env' in
    let types = Type.bound pat in
    let rec go = function
      | [] -> Runtime.Done []
      | (name, v) :: rest ->
        let ty = Option.value (List.assoc_opt name types) ~default:(Type.unit ()) in
        Runtime.after (Runtime.show_spans ~literals:sc.literals ty v) (fun r ->
            Runtime.after (go rest) (fun shown_rest -> Done ((name, r) :: shown_rest)))
    in
    go (List.rev bound)
  in
  (* The program's value, as it's shown *)
  let last = ref None in
  (* A chain's value, with [key], and the functions within it. The
     program's own, outside any function, is seen from outside it too. *)
  let result sc key path ty value =
    Runtime.after (Runtime.show_spans ~literals:sc.literals ty value) (fun r ->
        found (sc.real path) [None, shown key (Some (sc.real path)) r];
        if key = [""] then begin
          last := Some r;
          ev.outside <- Some (shown outside_key None r)
        end;
        Done r.fns)
  in
  (* [sc] with [node] in place of the one at [path], checked and its
     literals read, and the first problem in it that isn't one in the
     program edited *)
  let made sc path (node : expr) real =
    let doc = match update (E sc.source) path (fun _ -> E node) with E e -> e | _ -> invalid_arg "made" in
    let program, type_errors =
      match locate [] (E doc) with
      | E located -> check ~vars:scope.vars located
      | _ -> invalid_arg "made"
    in
    let cache = cache doc program (List.map fst type_errors) in
    Runtime.after (Runtime.read ~cache ~bindings:scope.bindings scope.vars scope.env program) (fun (literals, unread) ->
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
  (* Each in turn *)
  let rec each f = function
    | [] -> Runtime.Done ()
    | x :: rest -> Runtime.after (f x) (fun () -> each f rest)
  in
  (* The values of a chain, within the functions named [key] *)
  let rec go sc env path (e : path Type.expr) ~ty ~key =
    match e.expr with
    | Let {pat; defn; body} ->
      Runtime.after (Runtime.define ~cache:sc.cache ~literals:sc.literals env pat defn) (function
          | Some env' ->
            Runtime.after (show_bound sc pat env env') (fun bound ->
                let scope = Some (sc.real (path @ [1])) in
                found (sc.real (path @ [0])) (List.map (fun (name, r) -> Some name, shown (key @ [name]) scope r) bound);
                Runtime.after (call sc env path defn (path @ [0; 1]) (path @ [0])) (fun () ->
                    (* The functions within what's bound are called in what
                       follows the let, in place of it *)
                    let var name : expr = {expr = Var name; loc = (); comment = None} in
                    Runtime.after
                      (each (fun (name, (r : Runtime.shown)) ->
                           apply_within sc env' (path @ [1]) (var name) (key @ [name]) scope (Some (path @ [0])) r.fns)
                          bound)
                      (fun () -> go sc env' (path @ [1]) body ~ty ~key)))
          | None -> Runtime.after (result sc (key @ [""]) (final path e) ty Runtime.hole) (fun _ -> Done ()))
    | Abstract (_, body) | Alias (_, _, body) -> go sc env (path @ [1]) body ~ty ~key
    | _ ->
      Runtime.after (Runtime.eval ~cache:sc.cache ~literals:sc.literals env e) (fun value ->
          Runtime.after (result sc (key @ [""]) path ty value) (fun fns ->
              Runtime.after (call sc env path e path path) (fun () ->
                  match get untyped (E sc.source) path with
                  | E base -> apply_within sc env path base (key @ [""]) (Some (sc.real path)) (Some path) fns
                  | _ -> Done ())))
  (* Calls the function [value], at [value_path], if the slot at [at] has
     arguments for it, with [whole], evaluated in [env], in place of it.
     A function written out is called by binding its parameters to the
     arguments and evaluating its body, as code outside any function, so its
     bindings' values are found too. Any other is applied to them. *)
  and call sc env whole (value : path Type.expr) value_path at =
    let at = sc.real at in
    match assoc slots_index at ev.slots with
    | Some (Call {key; returns; arity; _}, _) when given key arity ->
      let fail msg = ev.calls <- (at, Error msg) :: ev.calls; applied key (Error msg); Runtime.Done () in
      let report = Option.iter (fun msg -> ev.calls <- (at, Error msg) :: ev.calls; applied key (Error msg)) in
      let within prefix p = is_prefix prefix p in
      let moved prefix target p = sc.real (target @ List.drop (List.length prefix) p) in
      begin match Option.get (arguments key arity), get untyped (E sc.source) value_path with
        | Error msg, _ -> fail msg
        | Ok args, E {expr = Function {params; body}; _} when List.compare_lengths args params = 0 ->
          let body_path = value_path @ [body_index params] in
          let ((pat, defn) : pat * expr) =
            match params, args with
            | [p], [a] -> p, a
            | _ -> {pat = Tuple params; loc = ()}, {expr = Tuple args; loc = (); comment = None}
          in
          let probe : expr = {expr = Let {pat; defn; body}; loc = (); comment = None} in
          let real p = if within (whole @ [1]) p then moved (whole @ [1]) body_path p else sc.real p in
          Runtime.after (made sc whole probe real) (fun (sc, node, problem) ->
              report problem;
              match node.expr with
              | Let {pat; defn; body} ->
                Runtime.after (Runtime.define ~cache:sc.cache ~literals:sc.literals env pat defn) (function
                    | Some env ->
                      Runtime.after (go sc env (whole @ [1]) body ~ty:body.ty ~key) (fun () ->
                          (* What it returns is its body's last value *)
                          if problem = None then
                            Option.iter (fun r ->
                                match assoc found_index r ev.found with
                                | Some [None, s] -> applied key (Ok s)
                                | _ -> ())
                              returns;
                          Done ())
                    | None -> Done ())
              | _ -> invalid_arg "call")
        | Ok args, E f ->
          (* Applied to the arguments, and what it returns shown *)
          let applied_to : expr = {expr = Apply {f; args}; loc = (); comment = None} in
          let at_f = whole @ [0] in
          let real p = if within at_f p then moved at_f value_path p else sc.real p in
          let scope = Some (sc.real whole) in
          Runtime.after (made sc whole applied_to real) (fun (sc, node, problem) ->
              Runtime.after (Runtime.eval ~cache:sc.cache ~literals:sc.literals env node) (fun returned ->
                  Runtime.after (Runtime.show_spans ~literals:sc.literals node.ty returned) (fun r ->
                      let returned = match problem with Some msg -> Error msg | None -> Ok (shown (key @ ["="]) scope r) in
                      ev.calls <- (at, returned) :: ev.calls;
                      applied key returned;
                      if problem <> None then Done ()
                      else apply_within sc env whole applied_to (key @ ["="]) scope (Some whole) r.fns)))
        | Ok _, _ -> fail "not a function"
      end
    | _ -> Done ()
  (* Calls each of the functions [fns] within a value, shown with [key], that
     have arguments, other than one the slot at [at], if there is one, calls
     itself. The value is [base]'s, which is at [whole], and evaluated in
     [env], and the function's found within it by matching it. *)
  and apply_within sc env whole (base : expr) key scope at fns =
    let own =
      match Option.bind at (fun at -> assoc slots_index (sc.real at) ev.slots) with
      | Some (Call {key; _}, _) -> Some key
      | _ -> None
    in
    fns |> each (fun (part, (steps, ty)) ->
        let key = fn_key key part in
        if own = Some key then Runtime.Done ()
        else match arguments key (arity ty) with
          | None -> Done ()
          | Some (Error msg) -> applied key (Error msg); Done ()
          | Some (Ok args) ->
            let probe = applied_within base steps args in
            (* The value's where the probe's first part is, and the rest of
               the probe isn't anywhere in the program *)
            let real p =
              if is_prefix (whole @ [0]) p then sc.real (whole @ List.drop (List.length whole + 1) p)
              else if is_prefix whole p then [-1]
              else sc.real p
            in
            Runtime.after (made sc whole probe real) (fun (sc, node, problem) ->
                Runtime.after (Runtime.eval ~cache:sc.cache ~literals:sc.literals env node) (fun returned ->
                    Runtime.after (Runtime.show_spans ~literals:sc.literals node.ty returned) (fun r ->
                        match problem with
                        | Some msg -> applied key (Error msg); Done ()
                        | None ->
                          applied key (Ok (shown (key @ ["="]) scope r));
                          apply_within sc env whole probe (key @ ["="]) scope at r.fns))))
  in
  (* The literals are read first, which is the first part of evaluating *)
  let cache = cache doc program errors in
  ev.rest <- Some (fun () ->
      Runtime.after (Runtime.read ~cache ~bindings:scope.bindings scope.vars scope.env program) (fun (literals, unread) ->
          ev.problems <- List.map (fun (path, problem) -> path, Type.describe problem) unread;
          let top = {source = doc; program; cache; literals; real = Fun.id} in
          Runtime.after (go top scope.env [] program ~ty:program.ty ~key:[]) (fun () ->
              (* Then the functions in its value are called from outside it,
                 with the whole program in place of the value *)
              let outside =
                match !last with
                | Some (r : Runtime.shown) -> apply_within top scope.env [] doc outside_key None None r.fns
                | None -> Done ()
              in
              Runtime.after outside (fun () -> prune (); Done ()))));
  ev

let now () = Js.to_float (new%js Js.date_now)##getTime

(* How long evaluation runs before the browser gets a turn, in milliseconds *)
let slice = 10.

(* Runs the evaluation for a slice of time, or until it's done. If it fails,
   why is shown in place of the value it was finding. *)
let run ev = timed "evaluate (slices)" @@ fun () ->
  let deadline = now () +. slice in
  let rec go : unit Runtime.result -> unit = function
    | Done () -> ev.rest <- None
    | Paused rest -> if now () >= deadline then ev.rest <- Some rest else go (rest ())
  in
  Option.iter (fun rest ->
      try go (rest ()) with e ->
        ev.rest <- None;
        let msg = "evaluation failed: " ^ Printexc.to_string e in
        Option.iter (fun (path, _) -> ev.found <- (path, [None, plain msg]) :: ev.found)
          (List.find_opt (fun (path, _) -> not (List.mem_assoc path ev.found || List.mem path ev.static)) ev.slots))
    ev.rest

(* The elements values are shown in, by path, as last drawn, so they can be
   filled in as they're found: the slot, and what in it shows the value *)
let slot_elements : (path * (Dom_html.element Js.t * Dom_html.element Js.t)) list ref = ref []
let elements_index = index ()

(* Where each slot's value goes, by its path, if it's too wide to be beside
   the program: under the line it's on *)
let slot_unders : (path * Dom_html.element Js.t) list ref = ref []

(* What each slot shows, by its path, as it was last drawn *)
let slot_shown : shown Paths.t = Paths.create 256

(* The last expressions of the bodies of functions called that are on the
   same line as their calls, and so are shown in their calls' slots *)
let merged : path list ref = ref []

(* A document, drawn. Links go only to the web or mail, and open apart from
   the workspace. *)
let draw_document blocks =
  let element tag children =
    let el = doc##createElement (Js.string tag) in
    List.iter (Dom.appendChild el) children;
    (el :> Dom.node Js.t)
  in
  let linkable url = List.exists (fun scheme -> String.starts_with ~prefix:scheme url) ["https://"; "http://"; "mailto:"] in
  let rec inline : Doc.inline -> Dom.node Js.t = function
    | Text s -> text s
    | Emph xs -> element "em" (List.map inline xs)
    | Strong xs -> element "strong" (List.map inline xs)
    | Code s -> element "code" [text s]
    | Link (url, xs) ->
      let a = Dom_html.createA doc in
      List.iter (fun x -> Dom.appendChild a (inline x)) xs;
      if linkable url then begin
        a##.href := Js.string url;
        a##setAttribute (Js.string "target") (Js.string "_blank");
        a##setAttribute (Js.string "rel") (Js.string "noopener noreferrer")
      end;
      (a :> Dom.node Js.t)
  in
  let rec block : Doc.block -> Dom.node Js.t = function
    | Para xs -> element "p" (List.map inline xs)
    | Heading (level, xs) -> element ("h" ^ string_of_int level) (List.map inline xs)
    | Items blocks -> element "ul" (List.map (fun b -> element "li" [block b]) blocks)
    | Code_block s -> element "pre" [element "code" [text s]]
  in
  let div = Dom_html.createDiv doc in
  div##.className := Js.string "doc";
  List.iter (fun b -> Dom.appendChild div (block b)) blocks;
  div

(* Values beside the program that are too wide for the room there go under
   the lines they're on, which is as wide as the program. Those in another's
   slot, or covered by one, stay where they are. Values only move under, as
   they're found; drawing again starts them beside the program again. *)
(* Where the room for the program and what's beside it ends *)
let program_right () =
  let program = Dom_html.getElementById "program" in
  let padding = Js.to_float (Js.parseFloat (Dom_html.window##getComputedStyle program)##.paddingRight) in
  Js.to_float (program##getBoundingClientRect)##.left +. float program##.clientLeft
  +. float program##.clientWidth -. padding

(* How many columns a type has beside the program, after a slot's margin
   at a depth, and under a line, in the program's characters. With too few
   beside it, a value goes under, so it has those. *)
let slot_widths () =
  let editor = Dom_html.getElementById "editor" in
  let probe = Dom_html.createSpan doc in
  Dom.appendChild probe (text (String.make 10 '0'));
  Dom.appendChild editor probe;
  let ch = Js.to_float (probe##getBoundingClientRect)##.width /. 10. in
  Dom.removeChild editor probe;
  let box = editor##getBoundingClientRect and right = program_right () in
  let columns px = if ch > 0. then int_of_float (px /. ch) else max_int in
  let under = columns (right -. Js.to_float box##.left) - 4 in
  let room = columns (right -. Js.to_float box##.right) in
  (fun depth -> let beside = room - 5 - 2 * depth in if beside < 30 then under else beside), under

(* Moves values beside the program that don't fit there under their lines:
   those too wide, and those on more than one line that run into the next
   one down. Returns where they are. The program is made as tall as those
   left beside it, which can go on past its last line. *)
let place_values () =
  let editor = Dom_html.getElementById "editor" in
  editor##.style##.minHeight := Js.string "";
  let right = program_right () in
  let room = right -. Js.to_float (editor##getBoundingClientRect)##.right in
  ignore (editor##.style##setProperty (Js.string "--room") (Js.string (Printf.sprintf "%gpx" room)) Js.undefined);
  let has (el : Dom_html.element Js.t) name = Js.to_bool (el##.classList##contains (Js.string name)) in
  let beside (outer : Dom_html.element Js.t) =
    Js.Opt.case (Js.Opt.bind outer##.parentNode Dom_html.CoerceTo.element)
      (fun () -> false) (fun parent -> not (has parent "value" || has parent "under"))
    && not (has outer "covered")
  in
  let besides =
    List.filter_map (fun (path, ((outer : Dom_html.element Js.t), _)) ->
        if beside outer then Some (path, outer, outer##getBoundingClientRect) else None)
      !slot_elements
    |> List.sort (fun (_, _, a) (_, _, b) -> Float.compare (Js.to_float a##.top) (Js.to_float b##.top))
  in
  let rec moved = function
    | (path, _, box) :: rest ->
      let wide = Js.to_float box##.right > right +. 0.5 in
      (* By more than an input sticking out of its line *)
      let runs_into = List.exists (fun (_, _, below) ->
          Js.to_float below##.top > Js.to_float box##.top +. 0.5
          && Js.to_float below##.top < Js.to_float box##.bottom -. 4.) rest in
      (if wide || runs_into then [path] else []) @ moved rest
    | [] -> []
  in
  let moved = moved besides in
  List.iter (fun path ->
      Option.iter (fun under ->
          Option.iter (fun (outer, _) -> Dom.appendChild under outer) (assoc elements_index path !slot_elements))
        (List.assoc_opt path !slot_unders))
    moved;
  let top = Js.to_float (editor##getBoundingClientRect)##.top in
  let bottom = List.fold_left (fun bottom (path, (outer : Dom_html.element Js.t), _) ->
      if List.mem path moved then bottom else Float.max bottom (Js.to_float (outer##getBoundingClientRect)##.bottom))
      top besides
  in
  editor##.style##.minHeight := Js.string (Printf.sprintf "%gpx" (bottom -. top));
  moved

(* Set below, to find the program's values again once arguments change *)
let arguments_changed = ref (fun () -> ())

(* The inputs for functions' arguments, by key, kept across redraws, so
   what's being typed in one isn't lost *)
let argument_inputs : (string list, Dom_html.inputElement Js.t) Hashtbl.t = Hashtbl.create 8


(* Where each function is, by its key, as last drawn *)
let argument_paths : (string list, argument_site) Hashtbl.t = Hashtbl.create 8

(* What can be chosen to type for an argument, ranked by the type of the
   function's parameter for it *)
let argument_completions a =
  let inputs = Option.fold ~none:[] ~some:inputs_of a.fn_type in
  let expected = List.nth_opt inputs a.index in
  a.typed.completions <- completions (E a.source) a.fn a.typed.scope (Option.bind expected known_type)

(* A prompt for the argument for the [index]th parameter of the function at
   [site]: the variables in scope where it's read, and the type of the
   function called *)
let argument_prompt_for st site index text =
  let root = E st.doc in
  let in_scope scope = match at_hole root scope with Some (vars, _, _) -> vars | None -> [] in
  let fn, vars, fn_type =
    match site with
    | Call_at at ->
      let fn, scope =
        match get untyped root at with
        | Binding _ -> at @ [1], fst (Option.get (split at))
        | _ -> at, at
      in
      fn, in_scope scope, Option.map Type.instantiate (type_at st.doc fn)
    | Within (scope, ty) -> scope, in_scope scope, Some ty
    | Outside ty -> [], prelude.vars, Some ty
  in
  let typed = prompt text in
  typed.anchor <- String.length text;
  typed.scope <- vars;
  let a = {fn; fn_type; index; source = st.doc; typed} in
  argument_completions a;
  a

(* The input for the argument for the [index]th parameter of the function
   with [fn] as its key, which shows the parameter's type, [expected],
   until it's typed in *)
let argument_input st fn index expected =
  let key = param_key fn index in
  let fit (input : Dom_html.inputElement Js.t) =
    let typed = String.length (Js.to_string input##.value) in
    input##.style##.width := Js.string (Printf.sprintf "%dch" (max 1 (if typed > 0 then typed else columns expected)))
  in
  match Hashtbl.find_opt argument_inputs key with
  | Some input ->
    input##.placeholder := Js.string (arrows expected);
    fit input;
    input
  | None ->
    let input = Dom_html.createInput doc in
    input##.className := Js.string "arguments";
    input##.placeholder := Js.string (arrows expected);
    let fit () = fit input in
    fit ();
    (* Keys and clicks are its own, not the editor's *)
    let own = Dom_html.handler (fun ev -> Dom_html.stopPropagation ev; Js._true) in
    input##.onclick := own;
    input##.ondblclick := own;
    (* What's typed, and where the caret is, for the prompt *)
    let read a =
      a.typed.text <- Js.to_string input##.value;
      a.typed.anchor <- input##.selectionStart;
      a.typed.caret <- input##.selectionEnd;
      argument_completions a
    in
    (* The prompt for these arguments, made when they're focused, or else
       once they're typed in, if focusing them hasn't, and again once the
       program's changed *)
    let prompt () =
      match st.arguments with
      | Some (k, a) when k = key && a.source == st.doc -> Some a
      | _ ->
        Option.map (fun at ->
            let a = argument_prompt_for st at index (Js.to_string input##.value) in
            st.arguments <- Some (key, a);
            a)
          (Hashtbl.find_opt argument_paths fn)
    in
    input##.onkeydown := Dom_html.handler (fun ev ->
        Dom_html.stopPropagation ev;
        let name = Js.Optdef.case ev##.key (fun () -> "") Js.to_string in
        let prompt = prompt () in
        match prompt, name with
        | Some a, ("ArrowDown" | "ArrowUp" | "Tab") when matching a.typed <> [] ->
          let p = a.typed in
          let options = matching p in
          if name = "Tab" then begin
            choose_completion p (List.nth options (min p.choice (List.length options - 1)));
            input##.value := Js.string p.text;
            input##setSelectionRange p.anchor p.caret;
            fit ();
            read a;
            Hashtbl.replace inputs key p.text;
            !arguments_changed ()
          end
          else begin
            let count = min shown_completions (List.length options) in
            p.choice <- (p.choice + (if name = "ArrowDown" then 1 else count - 1)) mod count;
            !redraw ()
          end;
          Js._false
        | _ ->
          if name = "Enter" || name = "Escape" then input##blur;
          Js._true);
    (* Moving the caret changes the word completed *)
    input##.onkeyup := Dom_html.handler (fun ev ->
        let name = Js.Optdef.case ev##.key (fun () -> "") Js.to_string in
        (match prompt () with
         | Some a when List.mem name ["ArrowLeft"; "ArrowRight"; "Home"; "End"] ->
           read a;
           !redraw ()
         | _ -> ());
        Js._true);
    input##.onfocus := Dom_html.handler (fun _ ->
        if not st.drawing then begin
          Option.iter (fun r -> leave st r) st.replacing;
          ignore (prompt ());
          !redraw ()
        end;
        Js._true);
    input##.onblur := Dom_html.handler (fun _ ->
        if not st.drawing then begin
          st.arguments <- None;
          !redraw ()
        end;
        Js._true);
    input##.oninput := Dom_html.handler (fun _ ->
        fit ();
        Option.iter (fun a -> read a; a.typed.choice <- 0) (prompt ());
        Hashtbl.replace inputs key (Js.to_string input##.value);
        !arguments_changed ();
        Js._true);
    Hashtbl.replace argument_inputs key input;
    input

(* Draws [s] in [el], each part in a span of its own, given to [each] with
   the part, and a function with an input for its arguments, and then what
   it returns. A document is drawn in place of its text, with no parts
   within it. Gives the parts drawn. *)
let draw_parts ?(each = fun _ _ -> ()) st (el : Dom_html.element Js.t) s =
  el##.innerHTML := Js.string "";
  let add parent a b = if a < b then Dom.appendChild parent (text (arrows (String.sub s.text a (b - a)))) in
  (* The parts from [pos] to [stop] in [parent], which are next in order of
     where they start, the longest first. Returns those after them. *)
  let rec build parent pos stop = function
    | (part, (a, b)) :: rest when pos <= a && b <= stop ->
      add parent pos a;
      let span = Dom_html.createSpan doc in
      span##.className := Js.string "part";
      each part span;
      let rest =
        match List.assoc_opt part s.docs, List.assoc_opt part s.fns with
        | Some blocks, _ ->
          Dom.appendChild span (draw_document blocks);
          List.filter (fun (_, (c, d)) -> not (a <= c && d <= b)) rest
        (* An input at each of its marks, and then what it returns *)
        | None, Some fn ->
          Hashtbl.replace argument_paths fn.key fn.site;
          let params = Array.of_list (fst (signature ~n:fn.arity fn.ty)) in
          let r = match List.assoc_opt (part @ [0]) s.parts with Some (r, _) -> r | None -> b in
          List.iteri (fun i piece ->
              if i > 0 then Dom.appendChild span (argument_input st fn.key (i - 1) params.(i - 1));
              if piece <> "" then Dom.appendChild span (code piece))
            (String.split_on_char input_mark.[0] (String.sub s.text a (r - a)));
          let returned = Dom_html.createSpan doc in
          returned##.className := Js.string (match fn.returned with
              | `Pending -> "returned pending" | `Wrong -> "returned wrong"
              | `Not_called -> "returned type" | `Returned -> "returned");
          Dom.appendChild span returned;
          build returned r b rest
        | None, None -> build span a b rest
      in
      Dom.appendChild parent span;
      build parent b stop rest
    | parts -> add parent pos stop; parts
  in
  let parts =
    List.filter (fun (part, (a, b)) ->
        (part <> [] || List.mem_assoc part s.docs || List.mem_assoc part s.fns)
        && (a < b || List.mem_assoc part s.fns))
      s.parts
    |> List.sort (fun (_, (a, b)) (_, (c, d)) -> compare (a, -b) (c, -d))
  in
  ignore (build el 0 (String.length s.text) parts);
  parts

(* Draws [s] in [el], the slot at [path], each part of which is selected if
   it's picked, and picks it when it's clicked *)
let draw_shown st path (el : Dom_html.element Js.t) s =
  let pick part (el : Dom_html.element Js.t) =
    if st.picked = Some (path, part) then el##.classList##add (Js.string "selected");
    el##.onclick := Dom_html.handler (fun ev ->
        Dom_html.stopPropagation ev;
        (* Picking a part stops replacing, and selecting rows *)
        Option.iter (leave st) st.replacing;
        st.anchor <- None;
        st.menu <- None;
        st.picked <- Some (path, part);
        !redraw ();
        Js._false)
  in
  let parts = draw_parts ~each:pick st el s in
  el##.classList##add (Js.string "part");
  pick [] el;
  Paths.replace slot_parts path ([] :: List.map fst parts)

(* The columns a slot has, by its path and depth, as last drawn *)
let slot_width = ref (fun _ _ -> max_int)

let fill_slot st ev path ((outer, el) : Dom_html.element Js.t * Dom_html.element Js.t) =
  let pending = ev.rest <> None in
  let value path =
    match assoc found_index path ev.found with
    | Some found -> `Found (combined [] found, "")
    | None when pending && not (is_static ev path) -> `Pending
    | None -> `Nothing
  in
  (* Pending values are drawn as dots, by the stylesheet. A call shows an
     input for each argument, and then what it returns once it's found,
     and until then, the type of what it would. *)
  let shown, tooltip, name =
    match assoc slots_index path ev.slots with
    | Some (Call {key; returns; ty; arity}, _) ->
      let not_called = `Not_called, plain (snd (signature ~n:arity ty)), "" in
      let returned, r, tooltip =
        match assoc calls_index path ev.calls, returns with
        | Some (Error msg), _ -> `Wrong, plain msg, msg
        | Some (Ok shown), _ -> `Returned, called ev shown, shown.text
        (* What its body returns, unless that's a function, which shows its
           own inputs, after this call's *)
        | None, Some r ->
          begin match assoc slots_index r ev.slots, value r with
            | Some (Call _, _), _ -> `Returned, plain "", ""
            | _, `Found (shown, _) -> `Returned, called ev shown, ""
            | _, `Pending -> `Pending, plain "", "evaluating"
            | _, `Nothing -> not_called
          end
        | None, None -> if given key arity && pending then `Pending, plain "", "evaluating" else not_called
      in
      let name = List.nth key (List.length key - 1) in
      let prefix = if List.mem path !merged then "" else if name = "" then ": " else name ^ " : " in
      after_text prefix (function_shown {key; site = Call_at path; ty; arity; returned} r), tooltip, ""
    | _ when List.mem path !merged -> plain "", "", "value"
    | _ ->
      let types = Option.value (assoc types_index path ev.types) ~default:[] in
      match assoc found_index path ev.found, value path with
      (* A value is shown alone, after `=` if it has no name *)
      | Some found, _ ->
        let shown = called ev (combined [] found) in
        (if List.for_all (fun (name, _) -> name = None) found then after_text "= " shown else shown), "", "value"
      | None, `Pending ->
        let shown = combined types [] in
        (if shown.text = "" then shown else concat [`Shown shown; `Text " = "]), "evaluating", "value pending"
      | None, _ -> combined types [], "", "value"
  in
  let depth = Option.fold ~none:0 ~some:snd (assoc slots_index path ev.slots) in
  let width = !slot_width path depth in
  let shown = lay_out width shown in
  el##.className := Js.string name;
  el##.title := Js.string (arrows tooltip);
  Paths.replace slot_shown path shown;
  (* It's drawn again only if it's changed: what it shows, where it is, or
     whether what's picked is in it *)
  let whole = match st.picked with Some (p, _) -> p = path | None -> false in
  let summary =
    path, shown.text, shown.parts, shown.groups, shown.docs,
    List.map (fun (part, fn) -> part, fn.key, fn.arity, fn.returned) shown.fns
  in
  let before : (_ * int list list) Js.Optdef.t = Js.Unsafe.get el "muShown" in
  begin match Js.Optdef.to_option before with
    | Some (drawn, parts) when not whole && drawn = summary ->
      List.iter (fun (_, fn) -> Hashtbl.replace argument_paths fn.key fn.site) shown.fns;
      Paths.replace slot_parts path parts
    | _ ->
      draw_shown st path el shown;
      Js.Unsafe.set el "muShown"
        (if whole then Js.Unsafe.inject Js.undefined
         else Js.Unsafe.inject (summary, Option.value (Paths.find_opt slot_parts path) ~default:[]))
  end;
  (* What's selected is shown whole, rather than cut off *)
  if whole then outer##.classList##add (Js.string "picked") else outer##.classList##remove (Js.string "picked")

(* The input for arguments that's focused, if one is, and what's selected
   in it, so it can be focused again once it's drawn again *)
let focused_arguments () =
  Js.Opt.to_option doc##.activeElement
  |> Fun.flip Option.bind (fun active ->
      Hashtbl.fold (fun _ input found ->
          if (input :> Dom_html.element Js.t) == active then Some (input, input##.selectionStart, input##.selectionEnd)
          else found)
        argument_inputs None)

let refocus =
  Option.iter (fun ((input : Dom_html.inputElement Js.t), start, stop) ->
      input##focus;
      input##.selectionStart := start;
      input##.selectionEnd := stop)

(* Each value is shown in the gutter, level with the line its node starts,
   and those within calls a little further in, or if it's too wide for
   that, under the line, in the block returned with it. A call's
   slot has an input for its arguments. *)
let slot st ev path =
  let el = Dom_html.createSpan doc in
  let depth d = ignore (el##.style##setProperty (Js.string "--depth") (Js.string (string_of_int d)) Js.undefined) in
  let shown =
    match assoc slots_index path ev.slots with
    (* Drawn within, so a function its body returns, called right after,
       can go after it *)
    | Some (Call _, d) ->
      el##.className := Js.string "value call";
      depth d;
      let content = Dom_html.createSpan doc in
      Dom.appendChild el content;
      content
    | Some (Value, d) ->
      depth d;
      el
    | None -> el
  in
  fill_slot st ev path (el, shown);
  slot_elements := (path, (el, shown)) :: !slot_elements;
  let under = Dom_html.createDiv doc in
  under##.className := Js.string "under";
  slot_unders := (path, under) :: !slot_unders;
  el, shown, under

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
   text typed in place of a node has been put in yet *)
type context = {
  evaluation : evaluation;
  problems : (path * string) list;
  warnings : (path * string) list;
  selected : path list;
  mutable placed : bool;
  (* The rows drawn, by path: each one's element, and whether it's laid
     out down, on a line of its own, or across, or is the last expression
     of a chain, which nothing goes after *)
  mutable rows : (path * (Dom_html.element Js.t * [`Down | `Across | `Last])) list;
  mutable line_comments : (path * Dom_html.element Js.t) list; (* on chains' rows, by the row's path *)
  (* Where the values on the line being drawn go if they're too wide to be
     beside it, which go under it, wherever it ends *)
  mutable unders : Dom_html.element Js.t list;
}

(* Draws a node, giving [report] its errors and those of the inline nodes
   within it, for the line they're on. A block shows those on each of its own
   lines under it. *)
(* Whether what's being typed goes after the node at [path] *)
let typed_after st path =
  match st.replacing with
  | Some {comment = false; view = Word {at = After at; _}; _} -> at = path
  | _ -> false

(* The comment on the expression at [path], on a line of its own before it,
   or in its place, the text typed for it while it's being written *)
let comment_part st ctx path (node : checked) : Dom_html.element Js.t option =
  let writing = match st.replacing with Some r -> r.comment && r.path = path | None -> false in
  match node with
  | E e when writing || e.comment <> None ->
    let el = Dom_html.createDiv doc in
    el##.className := Js.string "comment";
    if writing then begin
      ctx.placed <- true;
      Dom.appendChild el (text "; ");
      Dom.appendChild el st.area
    end
    else begin
      let lines = String.split_on_char '\n' (Option.value e.comment ~default:"") in
      Dom.appendChild el (text (String.concat "\n" (List.map (( ^ ) "; ") lines)))
    end;
    Some el
  | _ -> None

(* Notes the comment on a chain's line, by its row's path *)
let note_line_comment ctx path (node : checked) comment =
  Option.iter (fun el -> if chained typed node then ctx.line_comments <- (path @ [0], el) :: ctx.line_comments) comment

(* A node's element knows its path, as last drawn, rather than its handlers,
   since an element can be drawn again at another path *)
let set_path (el : Dom_html.element Js.t) (path : path) = Js.Unsafe.set el "muPath" (Js.Unsafe.inject path)
let path_of (el : Dom_html.element Js.t) : path = Js.Unsafe.get el "muPath"

(* Clicking a node's element selects the node, and double-clicking it
   replaces it *)
let on_click st (el : Dom_html.element Js.t) =
  let select ev =
    Dom_html.stopPropagation ev;
    Option.iter (leave st) st.replacing;
    st.cursor <- path_of el;
    st.anchor <- None;
    st.active <- true;
    st.picked <- None;
    st.message <- ""
  in
  el##.onclick := Dom_html.handler (fun ev -> select ev; !redraw (); Js._false);
  el##.ondblclick := Dom_html.handler (fun ev -> select ev; start_replace st; !redraw (); Js._false)

(* How many times the node at [path] is in parentheses typed and not
   closed yet *)
let grouped st path =
  match st.replacing with
  | Some r -> List.length (List.filter (( = ) path) r.grouped)
  | None -> 0

(* A node's [drawn] parts, with its parts in parentheses typed and not
   closed yet in them, unless they're in them anyway *)
let parenthesized st path drawn =
  let rec go i before = function
    | Part child :: rest ->
      let anyway =
        String.ends_with ~suffix:"(" before
        && match rest with Text t :: _ -> String.starts_with ~prefix:")" t | _ -> false
      in
      let n = grouped st (path @ [i]) - if anyway then 1 else 0 in
      List.init (max 0 n) (fun _ -> Text "(") @ Part child :: List.init (max 0 n) (fun _ -> Text ")")
      @ go (i + 1) "" rest
    | (Text t as x) :: rest -> x :: go i t rest
    | [] -> []
  in
  go 0 "" drawn

(* Draws a node. A chain's line is drawn with its [keywords], before and
   after it, so they're the row's, and the rest of a chain, which [continues]
   it, is drawn as its rows alone, rather than as a node of its own, which
   can't be picked out from the rows. *)
(* Each node's element, by path, as last drawn *)
let node_elements : Dom_html.element Js.t Paths.t = Paths.create 256

(* Each node a node's drawn with, as it's drawn: the node, with its slot,
   if it has one, beside it, kept so that if it's drawn again from the same
   node, with the same problems and slots within it, its elements can be
   used again rather than made anew. What drawing it noted, by path
   relative to it, is noted again at its new path. *)
type flags = bool option * (string * string) option * bool * bool * bool * bool * bool

type item = Problem of string | Warning of string | Slot_of of bool * int

type drawn_node = {
  fragment : tree; (* the node, unchecked, whose identity is what it's drawn from *)
  flags : flags;
  within : (path * item) list; (* the problems, warnings, and slots within it, by relative path *)
  dom : Dom.node Js.t;
  slot_of : (Dom_html.element Js.t * Dom_html.element Js.t * Dom_html.element Js.t) option; (* outer, shown, under *)
  rows_of : (path * (Dom_html.element Js.t * [`Down | `Across | `Last])) list;
  comments_of : (path * Dom_html.element Js.t) list;
  element : Dom_html.element Js.t option;
  reported : notice list; (* problems told to what's around it, oldest first *)
  pending : Dom_html.element Js.t list; (* places for values under its lines, for what's around it *)
  parts_of : (int * drawn_node) list;
  reusable : bool; (* drawn with nothing being typed in it, nor a decorated cursor, nor values from around it *)
}

(* What's noted as a node's drawn *)
type noting = {
  at : path;
  mutable rows_in : (path * (Dom_html.element Js.t * [`Down | `Across | `Last])) list;
  mutable comments_in : (path * Dom_html.element Js.t) list;
  mutable element_in : Dom_html.element Js.t option;
  mutable parts_in : (int * drawn_node) list;
}

let frames : noting list ref = ref []
let relative at path = List.drop (List.length at) path

let note_row ctx path el kind =
  ctx.rows <- (path, (el, kind)) :: ctx.rows;
  match !frames with f :: _ -> f.rows_in <- (relative f.at path, (el, kind)) :: f.rows_in | [] -> ()

let note_comment ctx path el =
  ctx.line_comments <- (path, el) :: ctx.line_comments;
  match !frames with f :: _ -> f.comments_in <- (relative f.at path, el) :: f.comments_in | [] -> ()

(* The nodes drawn last, by what's unchecked of them: an expression or
   pattern of it, in a JavaScript map, which goes by identity *)
let drawn_before : Js.Unsafe.any ref = ref (Js.Unsafe.new_obj Js.Unsafe.global##._Map [||])
let forget_drawn () = drawn_before := Js.Unsafe.new_obj Js.Unsafe.global##._Map [||]

let rec identity (t : tree) =
  match t with
  | E e -> Some (Js.Unsafe.inject e)
  | P p -> Some (Js.Unsafe.inject p)
  | Entry (_, n) | Rest (Some n) -> identity n
  | Clause (_, e) | Binding (_, e) | Bound (_, e) | Acc (_, e) -> Some (Js.Unsafe.inject e)
  | T _ | Rest None | Declaration _ -> None

let rec same_fragment (a : tree) (b : tree) =
  match a, b with
  | E x, E y -> x == y
  | P x, P y -> x == y
  | Entry (m, x), Entry (n, y) -> m = n && same_fragment x y
  | Rest (Some x), Rest (Some y) -> same_fragment x y
  | (Clause (p, e), Clause (q, f) | Binding (p, e), Binding (q, f) | Bound (p, e), Bound (q, f) | Acc (p, e), Acc (q, f)) ->
    p == q && e == f
  | _ -> false

let candidates map key : drawn_node list =
  Js.Optdef.case (Js.Unsafe.meth_call map "get" [|key|]) (fun () -> []) (fun found -> Obj.magic found)

(* Every node drawn, by identity, for the next drawing *)
let keep_drawn (all : (int * drawn_node) list) =
  let map = Js.Unsafe.new_obj Js.Unsafe.global##._Map [||] in
  let rec go (d : drawn_node) =
    Option.iter (fun key ->
        ignore (Js.Unsafe.meth_call map "set" [|key; Js.Unsafe.inject (d :: candidates map key)|]))
      (identity d.fragment);
    List.iter (fun (_, d) -> go d) d.parts_of
  in
  List.iter (fun (_, d) -> go d) all;
  drawn_before := map

(* The problems, warnings and slots of the program being drawn, in a tree
   by path, to find those within a node *)
type within_tree = {mutable items : item list; next : (int, within_tree) Hashtbl.t}

let within_tree () = {items = []; next = Hashtbl.create 4}
let items_tree = ref (within_tree ())

let note_item path item =
  let rec go t = function
    | [] -> t.items <- item :: t.items
    | i :: rest ->
      let t' = match Hashtbl.find_opt t.next i with Some t' -> t' | None -> let t' = within_tree () in Hashtbl.add t.next i t'; t' in
      go t' rest
  in
  go !items_tree path

let items_within path =
  let rec down t = function
    | [] -> Some t
    | i :: rest -> Option.bind (Hashtbl.find_opt t.next i) (fun t -> down t rest)
  in
  let rec all rel t =
    List.rev_map (fun item -> rel, item) t.items
    @ List.concat_map (fun i -> all (rel @ [i]) (Hashtbl.find t.next i))
        (List.sort compare (List.of_seq (Hashtbl.to_seq_keys t.next)))
  in
  Option.fold ~none:[] ~some:(all []) (down !items_tree path)

(* Where drawing again what was drawn won't do: where text is being typed,
   and the cursor, if what's drawn there depends on it *)
let unsettled : path list ref = ref []

let rec render st ctx ~report ?sugared ?keywords ?(continues = false) ?(down = false) ?(last = false) ?(item = false)
    ?(comment_drawn = false) path (node : checked) (unchecked : tree) : Dom.node Js.t =
  match st.replacing with
  | Some r when not r.comment && (match r.view with Whole -> r.path = path | Word {at = Into at; _} -> at = path | _ -> false) ->
    ctx.placed <- true;
    begin match keywords with
      (* A line's text is from its keyword, and what's after it is still shown *)
      | Some (_, after) ->
        let span = Dom_html.createSpan doc in
        Dom.appendChild span st.area;
        Dom.appendChild span (code after);
        (span :> Dom.node Js.t)
      | None -> (st.area :> Dom.node Js.t)
    end
  | _ ->
    let block = is_block node in
    (* Inline, even for blocks, whose lines are divs within *)
    let el = Dom_html.createSpan doc in
    (* What's selected is marked once the program's drawn *)
    let classes = if continues then [] else ["node"; "form-" ^ form typed node] in
    (* A row is laid out down, on a line of its own, or across. A chain's
       last expression is a row that stays last. *)
    begin match node with
      | Entry _ | Clause _ | Binding _ | Bound _ | Declaration _ | Acc _ -> note_row ctx path el (if down then `Down else `Across)
      | _ when last -> note_row ctx path el `Last
      | _ when item -> note_row ctx path el `Across
      | _ -> ()
    end;
    let here = List.filter_map (fun (p, msg) -> if p = path then Some msg else None) in
    let problems = here ctx.problems and warnings = here ctx.warnings in
    let classes =
      if problems <> [] then "error" :: classes
      else if warnings <> [] then "warning" :: classes
      else classes
    in
    el##.className := Js.string (String.concat " " classes);
    if not continues then begin
      Paths.replace node_elements path el;
      set_path el path;
      (match !frames with f :: _ when f.at = path -> f.element_in <- Some el | _ -> ())
    end;
    List.iter (fun message -> report {message; warning = false}) problems;
    if path = st.cursor && shows_cursor st then
      List.iter (fun message -> report {message; warning = true}) warnings;
    if not continues then on_click st el;
    let line = ref (el :> Dom.node Js.t) and indented = ref false in
    let pending = ref [] in
    let flush () =
      List.iter (fun (under : Dom_html.element Js.t) ->
          if !indented then under##.classList##add (Js.string "indent");
          Dom.appendChild el under)
        (List.rev ctx.unders);
      ctx.unders <- [];
      List.iter (fun notice -> Dom.appendChild el (problem_block !indented notice)) (List.rev !pending);
      pending := []
    in
    let report = if block then (fun notice -> pending := notice :: !pending) else report in
    (* Whether the last thing drawn is a block, so what's after it is on a
       line of its own *)
    let after_block = ref false in
    (* A line, after [lead], like a comment, which is a line before it, so
       the line's text is what it starts with, which is what a line that's
       too long wraps from *)
    let new_line ?lead indent =
      flush ();
      indented := indent;
      after_block := false;
      Option.iter (fun (lead : Dom_html.element Js.t) ->
          if indent then lead##.classList##add (Js.string "indent");
          Dom.appendChild el lead)
        lead;
      let div = Dom_html.createDiv doc in
      div##.className := Js.string (if indent then "line indent" else "line");
      Dom.appendChild el div;
      line := (div :> Dom.node Js.t)
    in
    (* What's after a block starts a line, as the block's lines do, where
       it would be drawn anyway, with this one's indent if it's on a line of
       this node's *)
    let resume () = if !after_block then new_line (!line != (el :> Dom.node Js.t) && !indented) in
    (* The text before a break, which is put on one side of it *)
    let put ?lead gap break =
      match break with
      | Some (Ends_line indent) ->
        let gap = if !after_block then String.trim gap else trim_end gap in
        if gap <> "" then begin resume (); Dom.appendChild !line (code gap) end;
        new_line ?lead indent
      | Some (Starts_line indent) ->
        new_line ?lead indent;
        Dom.appendChild !line (code (String.trim gap ^ " "))
      | None ->
        let gap = if !after_block then trim_start gap else gap in
        if gap <> "" then begin resume (); Dom.appendChild !line (code gap) end;
        (* A comment within a line is a line, and what's after it starts
           one, both where they'd be drawn anyway *)
        if lead <> None then new_line ?lead (!line != (el :> Dom.node Js.t) && !indented)
    in
    let breaks =
      List.mapi (fun i child -> if block then line_break node i child else None) (children typed node)
    in
    (* Brackets go on their own lines only when what's between them does *)
    let bracketed = List.exists Option.is_some breaks && closing_break node <> None in
    let gap = Buffer.create 16 in
    let take () = let g = Buffer.contents gap in Buffer.clear gap; g in
    let drawn =
      match inferred st path node with
      | Some _ -> List.map (fun n -> Text (write_literal n)) (Option.to_list (literal_at st path))
      | None -> parts ?sugared ~comments:false ~imports:!import_shown typed node
    in
    (* A line's keywords, which are drawn with it *)
    let drawn = match keywords with Some (before, after) -> Text before :: drawn @ [Text after] | None -> drawn in
    let drawn, keywords_of_line =
      match drawn with
      | [Text before; Part line; Text after; Part rest] when chained typed node -> [Part line; Part rest], Some (before, trim_end after)
      | drawn -> drawn, None
    in
    let drawn = parenthesized st path drawn in
    let unchecked_parts = Array.of_list (children untyped unchecked) in
    ignore (List.fold_left (fun i -> function
        | Text t -> Buffer.add_string gap t; i
        | Part child ->
          let g = take () in
          (* Space after an opening bracket, to line up with the separators *)
          let g = if i = 0 && bracketed && String.trim g <> "" then String.trim g ^ " " else g in
          let p = path @ [i] in
          (* A comment goes before the separator of a line it starts, and
             before the value shown beside the line it's on. An entry's or
             item's value's comment goes before it, and the name with it. *)
          let last = i = 1 && chained typed node && not (chained typed child) in
          let continues = i = 1 && chained typed node && chained typed child in
          let keywords = if i = 0 then keywords_of_line else None in
          let lead, comment_drawn =
            match child with
            | Entry (_, x) -> comment_part st ctx (p @ [0]) x, true
            | _ when comment_drawn && i = 0 -> None, false
            | _ -> comment_part st ctx p child, false
          in
          Option.iter (fun el -> if chained typed child then note_comment ctx (p @ [0]) el) lead;
          if last then Option.iter (note_comment ctx p) lead;
          put ?lead g (List.nth breaks i);
          let down = match child with Binding _ | Bound _ | Declaration _ -> true | Acc _ -> false | _ -> block in
          resume ();
          let item =
            match form typed node with
            | "tuple" -> true
            | "apply" -> i > 0
            | "fun" -> i < List.length (children typed node) - 1
            | _ -> false
          in
          let flags = Some (shows_sugar typed node i), keywords, continues, down, last, item, comment_drawn in
          let beside, dom = draw_part st ctx ~report flags i p child unchecked_parts.(i) in
          Option.iter (Dom.appendChild !line) beside;
          Dom.appendChild !line dom;
          (* What's being typed after what it ends *)
          if typed_after st p then begin
            ctx.placed <- true;
            Dom.appendChild !line (text " ");
            Dom.appendChild !line st.area
          end;
          after_block := ends_block child;
          i + 1)
        0 drawn);
    let g = take () in
    if bracketed then put (String.trim g) (closing_break node) else put g None;
    (* An inferred notation is shown only while it's selected, and apart from
       what's written *)
    if path = st.cursor && shows_cursor st then
      Option.iter (fun (name, fields) ->
          let span = Dom_html.createSpan doc in
          span##.className := Js.string "inferred";
          Dom.appendChild span (text (" using " ^ String.concat "." (name :: fields)));
          Dom.appendChild !line span)
        (inferred st path node);
    (* A block's last line ends with it *)
    if block then flush ();
    (el :> Dom.node Js.t)

(* A node's part, at [p], with its slot, if it has one: drawn again from
   what was drawn of the same part before, if it can be, or else anew. What
   was drawn where text is being typed, or the cursor's decorated, or of
   values under lines from around it, can't be used again. *)
and draw_part st ctx ~report flags i p child unchecked =
  let within = items_within p in
  let settled = not (List.exists (fun u -> is_prefix p u) !unsettled) in
  let clean = ctx.unders = [] in
  let key = identity unchecked in
  let usable (d : drawn_node) = d.reusable && same_fragment d.fragment unchecked && d.flags = flags && d.within = within in
  let found =
    if not (settled && clean) then None
    else Option.bind key (fun key -> List.find_opt usable (candidates !drawn_before key))
  in
  let d =
    match found with
    | Some d ->
      (* Each is used once *)
      Option.iter (fun key ->
          ignore (Js.Unsafe.meth_call !drawn_before "set"
                    [|key; Js.Unsafe.inject (List.filter (fun c -> c != d) (candidates !drawn_before key))|]))
        key;
      replay ctx p d;
      List.iter report d.reported;
      ctx.unders <- d.pending;
      d
    | None ->
      let frame = {at = p; rows_in = []; comments_in = []; element_in = None; parts_in = []} in
      frames := frame :: !frames;
      let slot_of =
        if mem_assoc slots_index p ctx.evaluation.slots then begin
          let outer, shown, under = slot st ctx.evaluation p in
          ctx.unders <- under :: ctx.unders;
          Some (outer, shown, under)
        end
        else None
      in
      let told = ref [] in
      let sugared, keywords, continues, down, last, item, comment_drawn = flags in
      let dom =
        render st ctx ~report:(fun n -> told := n :: !told; report n) ?sugared ?keywords ~continues ~down ~last ~item
          ~comment_drawn p child unchecked
      in
      frames := List.tl !frames;
      {fragment = unchecked; flags; within; dom; slot_of; rows_of = frame.rows_in; comments_of = frame.comments_in;
       element = frame.element_in; reported = List.rev !told; pending = (if clean then ctx.unders else []);
       parts_of = List.rev frame.parts_in; reusable = settled && clean}
  in
  (match !frames with f :: _ -> f.parts_in <- (i, d) :: f.parts_in | [] -> ());
  Option.map (fun (outer, _, _) -> (outer :> Dom.node Js.t)) d.slot_of, d.dom

(* Notes again what drawing a node noted, at its path now, and puts its
   slot back beside its line, wherever values were moved to *)
and replay ctx p (d : drawn_node) =
  Option.iter (fun ((outer : Dom_html.element Js.t), shown, under) ->
      slot_elements := (p, (outer, shown)) :: !slot_elements;
      slot_unders := (p, under) :: !slot_unders;
      outer##.classList##remove (Js.string "covered");
      Js.Opt.iter d.dom##.parentNode (fun line -> Dom.insertBefore line outer (Js.some d.dom)))
    d.slot_of;
  List.iter (fun (rel, row) -> ctx.rows <- (p @ rel, row) :: ctx.rows) d.rows_of;
  List.iter (fun (rel, el) -> ctx.line_comments <- (p @ rel, el) :: ctx.line_comments) d.comments_of;
  Option.iter (fun el -> Paths.replace node_elements p el; set_path el p) d.element;
  List.iter (fun (i, part) -> replay ctx (p @ [i]) part) d.parts_of

(* The text typed in place of the node being replaced, and its selection,
   as the browser has them *)
let read_text st (r : replacing) =
  (* The text and selection in the browser, of the word being typed, or all
     of the text *)
  let start, stop = match r.view with Word {start; stop; _} when not r.comment -> start, stop | _ -> 0, String.length r.prompt.text in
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
    | anchor, caret -> r.prompt.anchor <- start + anchor; r.prompt.caret <- start + caret
    | exception _ -> r.prompt.anchor <- start + length; r.prompt.caret <- start + length
  end;
  r.prompt.text <- String.sub r.prompt.text 0 start ^ text ^ String.sub r.prompt.text stop (String.length r.prompt.text - stop)

(* Puts the text and selection in the browser, of the word being typed, or
   all of the text, and focuses it *)
let show_text st (r : replacing) =
  let first, last = match r.view with Word {start; stop; _} when not r.comment -> start, stop | _ -> 0, String.length r.prompt.text in
  let text = String.sub r.prompt.text first (last - first) in
  let current = Js.Opt.case st.area##.textContent (fun () -> "") Js.to_string in
  if current <> text then st.area##.textContent := Js.some (Js.string text);
  st.area##focus;
  let range = doc##createRange in
  let length = String.length text in
  let clamp n = max 0 (min length n) in
  let start = clamp (min r.prompt.anchor r.prompt.caret - first) and stop = clamp (max r.prompt.anchor r.prompt.caret - first) in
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
  holes : (path * ((string * Type.t) list * Type.t)) list; (* the variables in scope at each hole, and its type *)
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

(* The whole program's type and value, in the tab for them, as far as
   they're found, as `: T`, and under it, `= v`. The value's seen from
   outside the program, so arguments typed in for the functions in it can
   only use the prelude. A program with type errors may not have either. *)
let draw_result st (a : analysis) =
  let pane = Dom_html.getElementById "result" in
  pane##.innerHTML := Js.string "";
  let add classes =
    let el = Dom_html.createDiv doc in
    el##.className := Js.string classes;
    Dom.appendChild pane el;
    el
  in
  let note s = Dom.appendChild (add "note") (text s) in
  (* How many characters wide [el] is *)
  let width el =
    let probe = Dom_html.createSpan doc in
    Dom.appendChild probe (text "0000000000");
    Dom.appendChild el probe;
    let ch = Js.to_float (probe##getBoundingClientRect)##.width /. 10. in
    Dom.removeChild el probe;
    if ch > 0. then int_of_float (float el##.clientWidth /. ch) else max_int
  in
  match !tab with
  | Source_tab -> ()
  | Value_tab ->
    let ev = a.evaluation in
    (* The value, or until there's one, the type, laid out in the pane *)
    let typed () =
      if Type.is_error (Type.prune a.program.ty) then note "The program's type isn't known."
      else begin
        (* After the `: ` *)
        let el = add "type" in
        let shown, _ = List.hd (Type.show_all_spans ~measure:columns ~widths:[width el - 2] [a.program.ty]) in
        Dom.appendChild el (text (arrows (": " ^ String.concat "\n  " (String.split_on_char '\n' shown))))
      end
    in
    begin match ev.outside with
      | Some shown -> let el = add "shown" in ignore (draw_parts st el (lay_out (width el) (called ev shown)))
      | None when ev.rest <> None -> typed (); Dom.appendChild (add "note pending") (text "Evaluating")
      | None -> typed (); note "The program has no value."
    end;
    match List.length a.problems with
    | 0 -> ()
    | 1 -> note "The program has a type error, which the source shows."
    | n -> note (Printf.sprintf "The program has %d type errors, which the source shows." n)

(* Runs the evaluation a slice at a time, while it's still the program's,
   filling in values as they're found, and drawing it all again if literals
   are found that their notations don't read *)
let rec continue_later st ev =
  soon (fun () ->
      match !analysis with
      | Some a when a.evaluation == ev ->
        let problems = ev.problems and found = ev.found and calls = ev.calls and applied = ev.applied in
        run ev;
        if ev.problems != problems then !redraw ()
        else begin
          (* The slots with values found or calls returned since, and calls,
             which show what their bodies give, or once it's all done, every
             one, since those pending aren't any more *)
          let since now before =
            let rec go acc l = if l == before then acc else match l with (p, _) :: rest -> go (p :: acc) rest | [] -> acc in
            go [] now
          in
          let changed = Paths.create 16 in
          List.iter (fun p -> Paths.replace changed p ()) (since ev.found found @ since ev.calls calls);
          let all = ev.rest = None || ev.applied != applied in
          let refill (path, _) =
            all || Paths.mem changed path
            || match assoc slots_index path ev.slots with Some (Call _, _) -> true | _ -> false
          in
          let slots = List.filter refill !slot_elements in
          if slots <> [] then begin
            (* Inputs for arguments in values are taken out and put back *)
            let focused = focused_arguments () in
            st.drawing <- true;
            Fun.protect ~finally:(fun () -> st.drawing <- false) (fun () ->
                List.iter (fun (path, el) -> fill_slot st ev path el) slots;
                ignore (place_values ());
                if !tab = Value_tab then draw_result st a;
                refocus focused)
          end
        end;
        if ev.rest <> None then continue_later st ev
      | _ -> ())

(* Checks the program and starts evaluating it, if it's changed. Its first
   slice runs now, so values found quickly are drawn straight away. *)
let analyse st = timed "analyse" @@ fun () ->
  match !analysis with
  | Some a when a.of_doc == st.doc -> a
  | _ ->
    let holes = ref [] in
    let program, errors, imported =
      match locate [] (root st) with
      | E located ->
        let program, errors =
          let scope = linked located in
          timed "check" (fun () -> check ~vars:scope.vars located ~holes:(fun path vars _ expected -> holes := (path, (vars, expected)) :: !holes))
        in
        program, errors, import_warnings located
      | _ -> invalid_arg "analyse"
    in
    last_checked := Some (st.doc, program);
    let warnings, problems = List.partition (fun (_, problem) -> is_warning problem) errors in
    let described = List.map (fun (path, problem) -> path, Type.describe problem) in
    let a = {
      of_doc = st.doc; program; holes = !holes; problems = described problems; warnings = described warnings @ imported;
      evaluation = timed "evaluation setup" (fun () -> evaluation st.doc program (List.map fst errors));
    } in
    analysis := Some a;
    run a.evaluation;
    if a.evaluation.rest <> None then continue_later st a.evaluation;
    a

(* The menu of notations, under the literal it's for *)
let draw_menu st (editor : Dom_html.element Js.t) =
  match st.menu with
  | Some m when m.where = st.cursor && shows_cursor st && literal_at st m.where <> None ->
    Js.Opt.iter (editor##querySelector (Js.string ".node.selected")) (fun node ->
        let box = node##getBoundingClientRect in
        let el = Dom_html.createDiv doc in
        el##.className := Js.string "menu";
        el##.style##.top := Js.string (Printf.sprintf "%gpx" (Js.to_float box##.bottom));
        el##.style##.left := Js.string (Printf.sprintf "%gpx" (Js.to_float box##.left));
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

(* A chain's line's comment, on a line before it, is the row's, so it's
   picked out with it, as it's selected or the pointer's over either, and
   clicking it selects the row *)
let rows_index = index ()
let comments_index = index ()

let link_line_comments st ctx =
  List.iter (fun (path, (comment : Dom_html.element Js.t)) ->
      Option.iter (fun ((row : Dom_html.element Js.t), _) ->
          comment##.classList##add (Js.string "node");
          set_path comment path;
          on_click st comment;
          let hover (el : Dom_html.element Js.t) (other : Dom_html.element Js.t) =
            el##.onmouseover := Dom_html.handler (fun _ -> other##.classList##add (Js.string "hover"); Js._true);
            el##.onmouseout := Dom_html.handler (fun _ -> other##.classList##remove (Js.string "hover"); Js._true)
          in
          hover comment row;
          hover row comment)
        (assoc rows_index path ctx.rows))
    ctx.line_comments

(* Lines where `o` and `O` insert rows, before and after the selected rows:
   on either side of them if rows go across, or above and below them if they
   go down. Nothing goes after a chain's last expression. A chain's row
   starts at the comment on its line, which goes with it. *)
let draw_row_marks ctx (editor : Dom_html.element Js.t) =
  let rows = List.filter_map (fun path -> Option.map (fun row -> path, row) (assoc rows_index path ctx.rows)) ctx.selected in
  if rows <> [] then begin
    let outer = editor##getBoundingClientRect in
    let boxes =
      List.map (fun (path, ((el : Dom_html.element Js.t), _)) ->
          let box = el##getBoundingClientRect in
          let top =
            match assoc comments_index path ctx.line_comments with
            | Some comment -> (comment##getBoundingClientRect)##.top
            | None -> box##.top
          in
          Js.to_float box##.left -. Js.to_float outer##.left, Js.to_float box##.right -. Js.to_float outer##.left,
          Js.to_float top -. Js.to_float outer##.top, Js.to_float box##.bottom -. Js.to_float outer##.top)
        rows
    in
    let fold f pick = List.fold_left (fun acc box -> f acc (pick box)) (pick (List.hd boxes)) boxes in
    let left = fold Float.min (fun (l, _, _, _) -> l) and right = fold Float.max (fun (_, r, _, _) -> r)
    and top = fold Float.min (fun (_, _, t, _) -> t) and bottom = fold Float.max (fun (_, _, _, b) -> b) in
    let mark left top width height =
      let el = Dom_html.createDiv doc in
      el##.className := Js.string "row-mark";
      let px n = Js.string (Printf.sprintf "%gpx" n) in
      el##.style##.left := px left;
      el##.style##.top := px top;
      el##.style##.width := px width;
      el##.style##.height := px height;
      Dom.appendChild editor el
    in
    let kind (_, (_, kind)) = kind in
    if kind (List.hd rows) <> `Across then begin
      mark left (top -. 1.) (right -. left) 2.;
      if kind (List.nth rows (List.length rows - 1)) <> `Last then mark left (bottom -. 1.) (right -. left) 2.
    end
    else begin
      mark (left -. 2.) top 2. (bottom -. top);
      mark right top 2. (bottom -. top)
    end
  end

(* The completions matching what's typed in place of a node, as a menu under
   it, with the one picked out highlighted, and how many more there are *)
let draw_completions (editor : Dom_html.element Js.t) (p : prompt) options (under : Dom_html.element Js.t) choose =
  match options with
  | [] -> ()
  | options ->
    let box = under##getBoundingClientRect in
    let el = Dom_html.createDiv doc in
    el##.className := Js.string "menu completions";
    el##.style##.top := Js.string (Printf.sprintf "%gpx" (Js.to_float box##.bottom));
    el##.style##.left := Js.string (Printf.sprintf "%gpx" (Js.to_float box##.left));
    List.iteri (fun i c ->
        let item = Dom_html.createDiv doc in
        item##.className := Js.string (if i = p.choice then "choice picked" else "choice");
        Dom.appendChild item (text (arrows c.label));
        let kind = Dom_html.createSpan doc in
        kind##.className := Js.string "kind";
        Dom.appendChild kind (text c.kind);
        Dom.appendChild item kind;
        (* Choosing one keeps what's typed focused *)
        item##.onmousedown := Dom_html.handler (fun _ -> Js._false);
        item##.onclick := Dom_html.handler (fun ev ->
            Dom_html.stopPropagation ev;
            choose c;
            Js._false);
        Dom.appendChild el item)
      (List.take shown_completions options);
    let more = List.length options - shown_completions in
    if more > 0 then begin
      let item = Dom_html.createDiv doc in
      item##.className := Js.string "choice more";
      Dom.appendChild item (text (Printf.sprintf "%d more, which typing narrows down" more));
      Dom.appendChild el item
    end;
    Dom.appendChild editor el

(* What can be chosen to type where the input is, from what the program's
   checked finds at its hole *)
let refresh_completions st holes r =
  match input_hole r with
  | Some at when not r.comment ->
    Option.iter (fun (vars, expected) ->
        let root, path = match r.view with Whole -> E r.before, r.path | Word _ -> E st.doc, at in
        r.prompt.scope <- vars;
        r.prompt.completions <- completions root path vars (known_type expected))
      (List.assoc_opt at holes)
  | _ -> ()

(* Where the text typed in place of a node is drawn: in its place, or a
   word's, or after one *)
let placement (r : replacing) = match r.view with Whole -> `Whole r.path | Word {at; _} -> `Word at

(* The elements marked selected, as last drawn *)
let marked : Dom_html.element Js.t list ref = ref []

(* Marks the rows selected, and the comments on their lines, and the
   cursor's row the most *)
let mark_selection st ctx =
  List.iter (fun (el : Dom_html.element Js.t) ->
      el##.classList##remove (Js.string "selected");
      el##.classList##remove (Js.string "with-cursor"))
    !marked;
  marked := [];
  List.iter (fun path ->
      let mark (el : Dom_html.element Js.t) =
        el##.classList##add (Js.string "selected");
        if path <> st.cursor then el##.classList##add (Js.string "with-cursor");
        marked := el :: !marked
      in
      Option.iter mark (Paths.find_opt node_elements path);
      Option.iter mark (assoc comments_index path ctx.line_comments))
    ctx.selected

(* What the program was last drawn whole with, and where the cursor was,
   as last drawn *)
type drawn = {
  analysed : analysis;
  ctx : context;
  was_cursor : path;
  found_problems : (path * string) list;
  was_tab : tab;
  was_arguments : (string list * arguments) option;
  was_picked : (path * int list) option;
  plain : bool; (* with nothing being typed, nor a menu *)
  (* Where the text typed was, and the parentheses typed and not closed *)
  was_typed : ([`Whole of path | `Word of position] * path list) option;
}

let last_drawn : drawn option ref = ref None

(* The whole program drawn again once typing pauses, which is waiting *)
let typing_pause = ref None

let rec draw st =
  if st.drawing then () else begin
    st.drawing <- true;
    Fun.protect ~finally:(fun () -> st.drawing <- false) (fun () -> draw_now st)
  end

(* Drawing again only what's selected, if that's all that's changed since
   the program was last drawn whole: not the program, nor its analysis, nor
   anything else that's drawn with it. What's drawn only at the cursor, its
   warnings and a literal's inferred notation, isn't drawn again either, so
   if they're at the cursor, before or after, it's drawn whole. *)
and draw_now st =
  if continues_chain (E st.doc) st.cursor then begin
    st.cursor <- st.cursor @ [0];
    st.anchor <- None
  end;
  let decorated (d : drawn) path =
    List.mem_assoc path d.ctx.warnings
    || match find typed (E d.analysed.program) path with
    | Some node -> inferred st path node <> None
    | None -> false
  in
  match !last_drawn, !analysis with
  | Some d, Some a
    when a == d.analysed && a.of_doc == st.doc && a.evaluation.problems == d.found_problems
         && d.plain && st.replacing = None && st.menu = None && st.arguments == d.was_arguments
         && st.picked = d.was_picked && !tab = d.was_tab
         && not (decorated d d.was_cursor) && not (decorated d st.cursor) ->
    timed "draw selection" (fun () -> draw_selection st d)
  | _ -> draw_whole st

and draw_selection st d =
  let editor = Dom_html.getElementById "editor" in
  let selected = if shows_cursor st then selection st else [] in
  let ctx = {d.ctx with selected} in
  mark_selection st ctx;
  let marks = editor##querySelectorAll (Js.string ".row-mark") in
  for i = 0 to marks##.length - 1 do
    Js.Opt.iter (marks##item i) (fun m -> Js.Opt.iter m##.parentNode (fun parent -> Dom.removeChild parent m))
  done;
  draw_row_marks ctx editor;
  last_drawn := Some {d with ctx; was_cursor = st.cursor};
  (Dom_html.getElementById "output")##.textContent :=
    Js.some (Js.string (String.concat "\n" (List.filter (( <> ) "") [prelude_error; st.message])));
  !after_draw ()

and draw_whole st = timed "draw" @@ fun () ->
  Option.iter Dom_html.clearTimeout !typing_pause;
  typing_pause := None;
  Paths.reset node_elements;
  let a = analyse st in
  let {program; problems; warnings; evaluation = values; holes; _} = a in
  (* The tab shown: the source, or the whole program's type or value *)
  let source = !tab = Source_tab in
  (Dom_html.getElementById "program")##.hidden := Js.bool (not source);
  (Dom_html.getElementById "result")##.hidden := Js.bool source;
  (* What can be chosen to type where the input is, from what the program's
     checked finds at its hole *)
  Option.iter (refresh_completions st holes) st.replacing;
  let evaluation = values in
  let root = E program in
  let editor = Dom_html.getElementById "editor" in
  (* An input for arguments being typed in stays focused *)
  let focused = focused_arguments () in
  editor##.innerHTML := Js.string "";
  (Dom_html.getElementById "result-menu")##.innerHTML := Js.string "";
  slot_elements := [];
  slot_unders := [];
  Paths.reset slot_shown;
  (* The rest of a chain can't be selected, so its first line is *)
  if continues_chain (E st.doc) st.cursor then begin
    st.cursor <- st.cursor @ [0];
    st.anchor <- None
  end;
  let selected = if shows_cursor st then selection st else [] in
  let ctx = {evaluation; problems = problems @ values.problems; warnings; selected; placed = false; rows = []; line_comments = []; unders = []} in
  let comment = comment_part st ctx [] root in
  note_line_comment ctx [] root comment;
  Option.iter (Dom.appendChild editor) comment;
  (* The program's first line, which its other lines are within *)
  let first = Dom_html.createDiv doc in
  first##.className := Js.string "line";
  Dom.appendChild editor first;
  if mem_assoc slots_index [] evaluation.slots then begin
    let beside, _, under = slot st evaluation [] in
    Dom.appendChild first beside;
    ctx.unders <- [under]
  end;
  let pending = ref [] in
  let around c = if grouped st [] > 0 then Dom.appendChild first (code (String.make (grouped st []) c)) in
  around '(';
  (* Where what was drawn before can't be used again: where text is typed,
     and the cursor, if there's a warning or an inferred notation there,
     which are drawn only there *)
  unsettled :=
    (match st.replacing with
     | Some r -> r.path :: r.grouped @ (match r.view with Word {at = Into at | After at; _} -> [at] | Whole -> [])
     | None -> [])
    @ (if shows_cursor st
       && (List.mem_assoc st.cursor warnings
           || match find typed root st.cursor with Some n -> inferred st st.cursor n <> None | None -> false)
       then [st.cursor] else []);
  items_tree := within_tree ();
  List.iter (fun (path, m) -> note_item path (Problem m)) ctx.problems;
  List.iter (fun (path, m) -> note_item path (Warning m)) warnings;
  List.iter (fun (path, (slot, d)) -> note_item path (Slot_of ((match slot with Call _ -> true | Value -> false), d)))
    evaluation.slots;
  let drawing = {at = []; rows_in = []; comments_in = []; element_in = None; parts_in = []} in
  frames := [drawing];
  Dom.appendChild first (timed "render" (fun () ->
      render st ctx ~report:(fun notice -> pending := notice :: !pending) [] root (E st.doc)));
  frames := [];
  keep_drawn drawing.parts_in;
  mark_selection st ctx;
  around ')';
  if typed_after st [] then begin
    ctx.placed <- true;
    Dom.appendChild first (text " ");
    Dom.appendChild first st.area
  end;
  if st.replacing <> None && not ctx.placed then Dom.appendChild first st.area;
  List.iter (Dom.appendChild editor) (List.rev ctx.unders);
  List.iter (fun notice -> Dom.appendChild editor (problem_block false notice)) (List.rev !pending);
  (* What a call returns is shown in its slot if its body's last expression
     is on the same line *)
  let top path = Option.map (fun (el, _) -> (el##getBoundingClientRect)##.top) (assoc elements_index path !slot_elements) in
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
      match assoc slots_index r evaluation.slots, assoc elements_index r !slot_elements with
      | Some (Call _, _), Some (el, _) ->
        let call = List.find_map (fun (path, (slot, _)) ->
            match slot with Call {returns = Some r'; _} when r' = r -> Some path | _ -> None)
            evaluation.slots
        in
        Option.iter (fun path ->
            Option.iter (fun (parent, _) -> Dom.appendChild parent el)
              (assoc elements_index path !slot_elements))
          call
      | _ -> ())
    !merged;
  (* The type of a function's body not called, on the line its type is on,
     is the output of that type, so it isn't shown again over it *)
  let covered = ref [] in
  (* Where they all are is found first, and then those covered are hidden,
     so the page isn't laid out again after each *)
  let tops = List.map (fun (path, ((el : Dom_html.element Js.t), _)) ->
      path, el, Js.to_float (el##getBoundingClientRect)##.top)
      (List.rev !slot_elements)
  in
  ignore (List.fold_left (fun shown (path, (el : Dom_html.element Js.t), top) ->
      if is_static evaluation path && List.exists (fun t -> Float.abs (t -. top) < 1.) shown then begin
        el##.classList##add (Js.string "covered");
        covered := path :: !covered;
        shown
      end
      else top :: shown)
      [] tops);
  (* The types are named by those shown, and laid out in the room beside
     the program, or under it, for those that go there *)
  let beside, under = slot_widths () in
  let types moved =
    slot_width := (fun path depth -> if List.mem path moved then under else beside depth);
    evaluation.types <-
      List.map (fun (path, (_, items)) -> path, items)
        (type_items ~hidden:(!covered @ !merged) program ~width:!slot_width)
  in
  types [];
  List.iter (fun (path, els) -> fill_slot st evaluation path els) !slot_elements;
  let moved = place_values () in
  if moved <> [] then begin
    types moved;
    List.iter (fun path -> Option.iter (fill_slot st evaluation path) (assoc elements_index path !slot_elements)) moved
  end;
  (* The document picked beside the program, or that the part picked is in
     or has in it, drawn whole under the program, since beside it there's
     only a line *)
  let pane = Dom_html.getElementById "document" in
  pane##.innerHTML := Js.string "";
  Option.iter (fun (path, part) ->
      Option.iter (fun shown ->
          List.rev shown.docs
          |> List.find_opt (fun (at, _) -> is_prefix at part || is_prefix part at)
          |> Option.iter (fun (_, blocks) -> Dom.appendChild pane (draw_document blocks)))
        (Paths.find_opt slot_shown path))
    st.picked;
  let set id s = (Dom_html.getElementById id)##.textContent := Js.some (Js.string s) in
  (* Why the prelude didn't load, and what's happened in the editor *)
  set "output" (String.concat "\n" (List.filter (( <> ) "") [prelude_error; st.message]));
  set "source" (print untyped (E st.doc));
  Option.iter (show_text st) st.replacing;
  link_line_comments st ctx;
  !after_draw ();
  draw_result st a;
  draw_row_marks ctx editor;
  last_drawn := Some {analysed = a; ctx; was_cursor = st.cursor; found_problems = values.problems; was_tab = !tab;
                      was_arguments = st.arguments; was_picked = st.picked;
                      plain = st.replacing = None && st.menu = None;
                      was_typed = Option.map (fun r -> placement r, r.grouped) st.replacing};
  draw_menu st editor;
  (* What can be chosen to type in place of a node, or for a call's arguments *)
  begin match st.replacing, st.arguments with
    | Some r, _ when not r.comment ->
      draw_completions editor r.prompt (options r) st.area (fun c ->
          read_text st r;
          choose_completion r.prompt c;
          relive st r;
          !redraw ())
    | _, Some (key, a) ->
      Option.iter (fun (input : Dom_html.inputElement Js.t) ->
          (* Under an input in a tab other than the source, in that tab's
             pane, which values filling in don't draw again *)
          let pane = if !tab = Source_tab then editor else Dom_html.getElementById "result-menu" in
          draw_completions pane a.typed (matching a.typed) (input :> Dom_html.element Js.t) (fun c ->
              choose_completion a.typed c;
              input##.value := Js.string a.typed.text;
              input##setSelectionRange a.typed.anchor a.typed.caret;
              argument_completions a;
              Hashtbl.replace inputs key a.typed.text;
              !arguments_changed ()))
        (Hashtbl.find_opt argument_inputs key)
    | _ -> ()
  end;
  refocus focused

(* What's typed, drawn as it's typed: only its completions, at once, and
   the rest, the program read with it, checked and run, once typing pauses,
   since doing that for each character is slow. The text's drawn already,
   where it's typed, unless it's moved, as when a space makes it a word. *)
let draw_typed st (r : replacing) =
  match !last_drawn, !analysis with
  | Some {was_typed = Some (where, grouped); _}, Some a when where = placement r && grouped = r.grouped && not r.comment ->
    refresh_completions st a.holes r;
    let editor = Dom_html.getElementById "editor" in
    let menus = editor##querySelectorAll (Js.string ".menu.completions") in
    for i = 0 to menus##.length - 1 do
      Js.Opt.iter (menus##item i) (fun m -> Js.Opt.iter m##.parentNode (fun parent -> Dom.removeChild parent m))
    done;
    draw_completions editor r.prompt (options r) st.area (fun c ->
        read_text st r;
        choose_completion r.prompt c;
        relive st r;
        !redraw ());
    Option.iter Dom_html.clearTimeout !typing_pause;
    typing_pause := Some (Dom_html.setTimeout (fun () -> typing_pause := None; draw st) 150.)
  | _ -> draw st

let move st path = if find untyped (root st) path <> None then st.cursor <- path

(* Keys while a part of what's shown beside the program is picked, which only
   move between parts: into and out of them, and between them, or at the
   top, between slots, in the order they're drawn in. Up from the top goes
   to the node the slot's beside. *)
let picked_key st key =
  match st.picked with
  | None -> false
  | Some (path, part) ->
    let parts = Option.value (Paths.find_opt slot_parts path) ~default:[] in
    let go part = if List.mem part parts then st.picked <- Some (path, part) in
    let last = List.length part - 1 in
    let sibling d =
      if part = [] then begin
        let shown (_, ((outer : Dom_html.element Js.t), (el : Dom_html.element Js.t))) =
          not (Js.to_bool (outer##.classList##contains (Js.string "covered")))
          && Js.Opt.case el##.textContent (fun () -> false) (fun t -> Js.to_string t <> "")
        in
        let slots = List.rev_map fst (List.filter shown !slot_elements) in
        match List.find_index (( = ) path) slots with
        | Some i when 0 <= i + d && i + d < List.length slots -> st.picked <- Some (List.nth slots (i + d), [])
        | _ -> ()
      end
      else
        let i = List.nth part last + d in
        if i >= 0 then go (List.take last part @ [i])
    in
    match key with
    | "ArrowLeft" | "h" -> sibling (-1); true
    | "ArrowRight" | "l" -> sibling 1; true
    | "ArrowDown" | "j" -> go (part @ [0]); true
    | "ArrowUp" | "k" ->
      if part = [] then begin
        st.picked <- None;
        st.cursor <- path;
        st.anchor <- None;
        st.active <- true
      end
      else go (List.take last part);
      true
    | "Escape" -> deselect st; true
    | _ -> false

(* Picks what's shown beside the selected node, or the nearest one around it *)
let pick_beside (st : state) =
  let rec up path =
    if Paths.mem slot_parts path then st.picked <- Some (path, [])
    else match split path with
      | Some (parent, _) -> up parent
      | None -> st.message <- "nothing's shown beside this"
  in
  up st.cursor;
  if st.picked <> None then st.anchor <- None

let normal_key st key ~shift =
  let last = List.length st.cursor - 1 in
  let sibling d =
    match chain (root st) st.cursor with
    | Some (_, rows) when List.mem st.cursor rows ->
      let i = Option.get (List.find_index (( = ) st.cursor) rows) + d in
      if 0 <= i && i < List.length rows then st.cursor <- List.nth rows i
    | _ ->
      if last >= 0 && List.nth st.cursor last + d >= 0 then
        move st (List.mapi (fun i x -> if i = last then x + d else x) st.cursor)
  in
  (* Moving the cursor by itself leaves only its row selected *)
  let collapse () = st.anchor <- None in
  match key with
  (* What changes the program, which a file can't *)
  | "Enter" | "r" | "c" | "d" | "Delete" | "Backspace" | "H" | "L" | "o" | "O" | "n" | "u" when not (editable st) -> true
  | "ArrowLeft" | "ArrowRight" when shift && not (editable st) -> true
  | "ArrowLeft" when shift -> move_rows st true; true
  | "ArrowRight" when shift -> move_rows st false; true
  | "ArrowLeft" | "h" -> collapse (); sibling (-1); true
  | "ArrowRight" | "l" -> collapse (); sibling 1; true
  | "ArrowUp" | "k" ->
    collapse ();
    begin match chain (root st) st.cursor with
      | Some (top, _) -> st.cursor <- top
      | None -> if last >= 0 then st.cursor <- List.filteri (fun i _ -> i < last) st.cursor
    end;
    true
  | "ArrowDown" | "j" -> collapse (); move st (st.cursor @ [0]); true
  | "Enter" | "r" -> start_replace st; true
  | "Escape" -> deselect st; true
  | "v" -> pick_beside st; true
  | "c" -> start_comment st; true
  | "d" | "Delete" | "Backspace" -> delete st; true
  | "H" -> move_rows st true; true
  | "L" -> move_rows st false; true
  | "o" -> insert_row st true; true
  | "O" -> insert_row st false; true
  | "n" -> open_menu st; true
  | "u" ->
    begin match st.undo with
      | previous :: rest ->
        st.doc <- previous;
        st.undo <- rest;
        st.cursor <- valid (root st) st.cursor;
        st.anchor <- None;
        save st
      | [] -> st.message <- "nothing to undo"
    end;
    true
  | _ -> false

(* Programs: the project's files, which can change, scratch, which can
   too, and files, which can't *)

let source_of = function
  | In_tree id -> Option.fold ~none:"_" ~some:text_of (entry id)
  | In_scratch id -> Option.value (get_item (scratch_text_key id)) ~default:"_"
  | In_file hash -> Option.value (get_item (file_key hash)) ~default:"_"
  | In_prelude -> String.trim Prelude.source

(* A program saved, read, or if it doesn't read, as in an older syntax, a
   hole, with its text kept in the message, so it isn't lost *)
let read_program target = timed "read program" @@ fun () ->
  let source = source_of target in
  try strip (Parsing.parse source), ""
  with Parsing.Syntax_error {pos; msg; _} ->
    hole_expr, "The program saved before doesn't read (" ^ Parsing.describe source pos msg ^ "), so here it is:\n" ^ source

(* Each program opened, as it was left, while the page is open, so going
   back to one keeps its undo, and where it was selected *)
let sessions : (string, expr * expr list * path) Hashtbl.t = Hashtbl.create 8

(* Opens a program, leaving the one that's open *)
let switch st target =
  deselect st;
  Hashtbl.replace sessions (key_of !opened) (st.doc, st.undo, st.cursor);
  let doc, undo, cursor, message =
    match Hashtbl.find_opt sessions (key_of target) with
    | Some (doc, undo, cursor) -> doc, undo, cursor, ""
    | None -> let doc, message = read_program target in doc, [], [], message
  in
  opened := target;
  forget_drawn ();
  set_item open_key (key_of target);
  import_shown := (match target with In_file _ -> import_label | In_tree _ | In_scratch _ | In_prelude -> Fun.id);
  st.doc <- doc;
  st.undo <- undo;
  st.cursor <- cursor;
  st.anchor <- None;
  st.picked <- None;
  st.arguments <- None;
  st.menu <- None;
  st.message <- message;
  Hashtbl.reset inputs;
  Hashtbl.reset argument_inputs;
  Hashtbl.reset argument_paths;
  analysis := None

(* A program's name being typed: a project file's, by its id, or
   scratch's *)
let renaming : [`Tree of string | `Scratch of string] option ref = ref None

(* A new file in the project, not committed yet, which is opened *)
let new_file st ?name source =
  let all = tree () in
  let file_id = fresh_id () in
  save_tree ({file_id; called = fresh_name ?name (List.map (fun e -> e.called) all); base = None} :: all);
  set_item (work_key file_id) source;
  switch st (In_tree file_id);
  file_id

(* A new scratch program, made after the others, which is opened *)
let new_scratch st ?name source =
  let all = scratches () in
  let scratch_id = fresh_id () in
  save_scratches (all @ [{scratch_id; scratch_name = fresh_name ?name (List.map (fun s -> s.scratch_name) all)}]);
  set_item (scratch_text_key scratch_id) source;
  switch st (In_scratch scratch_id);
  scratch_id

let confirm question = Js.to_bool (Dom_html.window##confirm (Js.string question))

(* The file open, made the project's file it's a version of again, as it's
   edited, importing what the files it imported are in the project now, or
   if it's not a version of one, a copy of it in scratch. The prelude's
   copied too. *)
let restore st =
  match !opened with
  | In_file hash ->
    (* As of the newest commit it's in, whose files it imports *)
    let files = Option.fold ~none:[] ~some:(fun c -> c.files)
        (List.find_opt (fun (c : commit) -> List.exists (fun (_, _, f) -> f = hash) c.files) (log ()))
    in
    begin match versions_of hash with
      | (e, v, count) :: _ ->
        set_item (work_key e.file_id) (view files hash);
        Hashtbl.remove sessions (key_of (In_tree e.file_id));
        switch st (In_tree e.file_id);
        if v < count then st.message <- Printf.sprintf "%s is as it was at v%d, until it's committed" e.called v
      | [] -> ignore (new_scratch st ~name:"copy" (view files hash))
    end
  | In_prelude -> ignore (new_scratch st ~name:"prelude" (source_of !opened))
  | In_tree _ | In_scratch _ -> ()

(* Commits the project, with what it's for, if that's given *)
let commit_project st =
  Option.iter (leave st) st.replacing;
  save st;
  if not (uncommitted ()) then st.message <- "nothing's changed since the last commit"
  else
    Js.Opt.iter (Dom_html.window##prompt (Js.string "Commit the project. What's changed? (This can be left empty.)")
                   (Js.string ""))
      (fun message ->
         let message = String.trim (Js.to_string message) in
         match commit ?message:(if message = "" then None else Some message) () with
         | Ok () -> st.message <- "committed"
         | Error why -> st.message <- "can't commit: " ^ why)

(* What's imported by one name imported by another instead, in each
   program, as it's changed, or kept while the page is open, where it's
   written by name *)
let rename_imports st before after =
  let fix target = if target = before then after else target in
  let rewrite key =
    Option.iter (fun text ->
        Option.iter (fun program -> set_item key (print untyped (E (map_imports fix program)))) (program_of text))
      (get_item key)
  in
  List.iter (fun e -> rewrite (work_key e.file_id)) (tree ());
  List.iter (fun s -> rewrite (scratch_text_key s.scratch_id)) (scratches ());
  Hashtbl.filter_map_inplace (fun _ (doc, undo, cursor) -> Some (map_imports fix doc, undo, cursor)) sessions;
  st.doc <- map_imports fix st.doc;
  save st

(* After the program open is gone, another, or a new scratch one *)
let open_another st =
  match tree (), scratches () with
  | e :: _, _ -> switch st (In_tree e.file_id)
  | [], s :: _ -> switch st (In_scratch s.scratch_id)
  | [], [] -> ignore (new_scratch st "_")

(* Removes a file from the project, as it'll be in the next commit. Its
   versions are still saved, in the commits before. *)
let delete_file st id =
  save_tree (List.filter (fun e -> e.file_id <> id) (tree ()));
  remove_item (work_key id);
  Hashtbl.remove sessions (key_of (In_tree id));
  if !opened = In_tree id then open_another st

let delete_scratch st id =
  save_scratches (List.filter (fun s -> s.scratch_id <> id) (scratches ()));
  remove_item (scratch_text_key id);
  Hashtbl.remove sessions (key_of (In_scratch id));
  if !opened = In_scratch id then open_another st

(* Moves the scratch program open into the project, as a new file *)
let add_to_project st =
  match !opened with
  | In_scratch id ->
    save st;
    let name = Option.fold ~none:"untitled" ~some:(fun s -> s.scratch_name)
        (List.find_opt (fun s -> s.scratch_id = id) (scratches ())) in
    let source = source_of !opened in
    let name = if is_symbol name then name else "untitled" in
    ignore (new_file st ~name source);
    save_scratches (List.filter (fun s -> s.scratch_id <> id) (scratches ()));
    remove_item (scratch_text_key id);
    Hashtbl.remove sessions (key_of (In_scratch id))
  | _ -> ()

(* A file's title: the project's file it's a version of, and which *)
let file_title hash =
  match versions_of hash with
  | (e, v, count) :: _ -> if v = count then e.called else Printf.sprintf "%s v%d" e.called v
  | [] -> "File"

let button ?(classes = "") label =
  let b = Dom_html.createButton ~_type:(Js.string "button") doc in
  b##.className := Js.string classes;
  Dom.appendChild b (text label);
  (* Clicking it doesn't focus it, so keys go on to the editor *)
  b##.onmousedown := Dom_html.handler (fun _ -> Js._false);
  b

let span classes s =
  let el = Dom_html.createSpan doc in
  el##.className := Js.string classes;
  Dom.appendChild el (text s);
  el

(* The commit whose files are listed, in the history *)
let expanded : string option ref = ref None

(* The programs, beside the editor: the one open picked out, each opened by
   clicking it, renamed by double-clicking it, or deleted *)
let rec draw_programs (st : state) =
  let item (list : Dom_html.element Js.t) ?(classes = "") ?(hint = "Double-click to rename") ~is_open ~name ?detail ~renamed
      ~on_open ~on_rename ?delete ?restore () =
    let item = Dom_html.createLi doc in
    item##.className := Js.string ("program " ^ classes ^ if is_open then " open" else "");
    if renamed then begin
      let input = Dom_html.createInput doc in
      input##.className := Js.string "rename";
      input##.value := Js.string name;
      input##setAttribute (Js.string "aria-label") (Js.string "Name");
      (* Once only, as it's left, as it is when the list's drawn again *)
      let finish keep =
        if !renaming <> None then begin
          renaming := None;
          let name = String.trim (Js.to_string input##.value) in
          if keep && name <> "" then on_rename name;
          draw_programs st;
          !redraw ()
        end
      in
      input##.onkeydown := Dom_html.handler (fun ev ->
          match Js.Optdef.case ev##.key (fun () -> "") Js.to_string with
          | "Enter" -> finish true; Js._false
          | "Escape" -> finish false; Js._false
          | _ -> Js._true);
      input##.onblur := Dom_html.handler (fun _ -> finish true; Js._true);
      input##.onclick := Dom_html.handler (fun ev -> Dom_html.stopPropagation ev; Js._true);
      Dom.appendChild item input;
      Dom.appendChild list item;
      input##focus;
      input##select
    end
    else begin
      let open_button = button ~classes:"name" "" in
      Dom.appendChild open_button (span "label" name);
      Option.iter (fun d -> Dom.appendChild open_button (span "detail" d)) detail;
      open_button##.title := Js.string hint;
      if is_open then open_button##setAttribute (Js.string "aria-current") (Js.string "true");
      open_button##.onclick := Dom_html.handler (fun _ ->
          if not is_open then begin
            on_open ();
            draw_programs st;
            !redraw ()
          end;
          Js._true);
      open_button##.ondblclick := Dom_html.handler (fun _ -> on_open (); draw_programs st; Js._true);
      Dom.appendChild item open_button;
      let action classes glyph (label, act) =
        let b = button ~classes glyph in
        b##.title := Js.string label;
        b##setAttribute (Js.string "aria-label") (Js.string label);
        b##.onclick := Dom_html.handler (fun _ ->
            if act () then begin
              draw_programs st;
              !redraw ()
            end;
            Js._true);
        Dom.appendChild item b
      in
      Option.iter (action "delete" "×") delete;
      Option.iter (action "restore" "↶") restore;
      Dom.appendChild list item
    end
  in
  let entries = tree () in
  let taken name e = List.exists (fun f -> f.called = name && f.file_id <> e.file_id) entries in
  (* A project file's renamed, and what imports it by name imports it by
     the new one *)
  let rename e name =
    if name = e.called then ()
    else if not (is_symbol name) then st.message <- not_symbol
    else if taken name e then st.message <- "another file's named " ^ name
    else begin
      save_tree (List.map (fun f -> if f.file_id = e.file_id then {f with called = name} else f) entries);
      rename_imports st e.called name
    end
  in
  let project_list = Dom_html.getElementById "project-list"
  and scratch_list = Dom_html.getElementById "scratch-list"
  and history_list = Dom_html.getElementById "history-list" in
  project_list##.innerHTML := Js.string "";
  scratch_list##.innerHTML := Js.string "";
  history_list##.innerHTML := Js.string "";
  List.iter (fun e ->
      let state = if e.base = None then Some "new" else if changed e then Some "changed" else None in
      item project_list ~is_open:(!opened = In_tree e.file_id) ~name:e.called ?detail:state
        ~renamed:(!renaming = Some (`Tree e.file_id))
        ~on_open:(fun () ->
            if !opened = In_tree e.file_id then renaming := Some (`Tree e.file_id) else switch st (In_tree e.file_id))
        ~on_rename:(rename e)
        ~delete:("Delete " ^ e.called, fun () ->
            confirm ("Delete \"" ^ e.called ^ "\" from the project? Its versions are still in the commits before.")
            && (delete_file st e.file_id; true))
        ();
      (* Its versions, while it or one of them is open *)
      let all = versions e.file_id in
      let showing = !opened = In_tree e.file_id || List.exists (fun (f, _) -> !opened = In_file f) all in
      if showing && all <> [] then
        List.iteri (fun i (file, (c : commit)) ->
            item project_list ~classes:"version" ~hint:("File " ^ short file) ~is_open:(!opened = In_file file)
              ~name:(Printf.sprintf "v%d" (List.length all - i)) ~detail:(when_of c.at) ~renamed:false
              ~on_open:(fun () -> switch st (In_file file)) ~on_rename:ignore ())
          all)
    entries;
  (Dom_html.getElementById "no-files")##.hidden := Js.bool (entries <> []);
  List.iter (fun s ->
      item scratch_list ~is_open:(!opened = In_scratch s.scratch_id) ~name:s.scratch_name
        ~renamed:(!renaming = Some (`Scratch s.scratch_id))
        ~on_open:(fun () ->
            if !opened = In_scratch s.scratch_id then renaming := Some (`Scratch s.scratch_id)
            else switch st (In_scratch s.scratch_id))
        ~on_rename:(fun name ->
            if name <> "" then
              save_scratches (List.map (fun t -> if t.scratch_id = s.scratch_id then {t with scratch_name = name} else t)
                                (scratches ())))
        ~delete:("Delete " ^ s.scratch_name, fun () ->
            confirm ("Delete \"" ^ s.scratch_name ^ "\"? It isn't committed, so this can't be undone.")
            && (delete_scratch st s.scratch_id; true))
        ())
    (scratches ());
  List.iter (fun (c : commit) ->
      let title = Option.value c.summary ~default:"Commit" in
      item history_list ~classes:"commit" ~hint:("Commit " ^ short c.hash) ~is_open:false ~name:title
        ~detail:(when_of c.at) ~renamed:false
        ~on_open:(fun () -> expanded := if !expanded = Some c.hash then None else Some c.hash)
        ~on_rename:ignore ();
      if !expanded = Some c.hash then
        List.iter (fun (_, called, file) ->
            item history_list ~classes:"version" ~hint:("File " ^ short file) ~is_open:(!opened = In_file file)
              ~name:called ~detail:(short file) ~renamed:false ~on_open:(fun () -> switch st (In_file file))
              ~on_rename:ignore ())
          c.files)
    (log ());
  (Dom_html.getElementById "no-commits")##.hidden := Js.bool (head () <> None);
  let built_in = Dom_html.getElementById "built-in-list" in
  built_in##.innerHTML := Js.string "";
  item built_in ~is_open:(!opened = In_prelude) ~name:"Prelude" ~renamed:false
    ~on_open:(fun () -> if !opened <> In_prelude then switch st In_prelude) ~on_rename:ignore ()

(* Above the program: what it is, and whether it can change, and the
   project's commit *)
let draw_bar st =
  let bar = Dom_html.getElementById "program-bar" in
  bar##.innerHTML := Js.string "";
  let add el = Dom.appendChild bar el in
  let action label ?(title = "") ?(disabled = false) act =
    let b = button ~classes:"action" label in
    b##.title := Js.string title;
    b##.disabled := Js.bool disabled;
    b##.onclick := Dom_html.handler (fun _ -> act (); draw_programs st; !redraw (); Js._true);
    add b
  in
  let commit_action () =
    action "Commit" ~title:"Ctrl+S" ~disabled:(not (uncommitted ())) (fun () -> commit_project st)
  in
  let title =
    match !opened with
    | In_tree id ->
      let e = entry id in
      let name = Option.fold ~none:"" ~some:(fun e -> e.called) e in
      add (span "title" name);
      add (span "state" (match e with
          | Some {base = None; _} -> "New, not committed yet"
          | Some e when changed e -> "Changed since the last commit"
          | _ -> "As it was at the last commit"));
      commit_action ();
      name
    | In_scratch id ->
      let name = Option.fold ~none:"" ~some:(fun s -> s.scratch_name)
          (List.find_opt (fun s -> s.scratch_id = id) (scratches ())) in
      add (span "title" name);
      add (span "state" "Scratch, which isn't committed");
      action "Add to the project" (fun () -> add_to_project st);
      name
    | In_file hash ->
      let name = file_title hash in
      add (span "title" name);
      add (span "hash" (short hash));
      add (span "state" "File, which can't change");
      begin match versions_of hash with
        | (e, v, count) :: _ ->
          if v < count then add (span "state" (Printf.sprintf "v%d of %d" v count));
          action ("Restore it to " ^ e.called) ~title:"e" (fun () -> restore st)
        | [] -> action "Edit a copy" ~title:"e" (fun () -> restore st)
      end;
      name
    | In_prelude ->
      add (span "title" "Prelude");
      add (span "state" "Built in, and in scope in every program, which can't change");
      action "Edit a copy" ~title:"e" (fun () -> restore st);
      "Prelude"
  in
  let program = Dom_html.getElementById "program" in
  begin match !opened with
    | In_file _ | In_prelude -> program##.classList##add (Js.string "read-only")
    | In_tree _ | In_scratch _ -> program##.classList##remove (Js.string "read-only")
  end;
  doc##.title := Js.string (if title = "" then "Mu" else title ^ " · Mu")

(* The program to open: the one open before, or if there's none, the
   project's first file, or scratch, or one to start with *)
let start_programs () =
  migrate ();
  let exists = function
    | In_tree id -> entry id <> None
    | In_scratch id -> List.exists (fun s -> s.scratch_id = id) (scratches ())
    | In_file hash -> get_item (file_key hash) <> None
    | In_prelude -> true
  in
  let before =
    Option.map (fun key ->
        let after i = String.sub key (i + 1) (String.length key - i - 1) in
        match String.index_opt key ':' with
        | Some i when String.sub key 0 i = "tree" -> In_tree (after i)
        | Some i when String.sub key 0 i = "file" -> In_file (after i)
        | Some i when String.sub key 0 i = "buffer" -> In_scratch (after i)
        | None when key = "prelude" -> In_prelude
        | _ -> In_scratch key)
      (get_item open_key)
  in
  match before, tree (), scratches () with
  | Some target, _, _ when exists target -> target
  | _, e :: _, _ -> In_tree e.file_id
  | _, [], s :: _ -> In_scratch s.scratch_id
  | _, [], [] ->
    let scratch_id = fresh_id () in
    set_item (scratch_text_key scratch_id) (Option.value (get_item "mu-workspace") ~default:"let id x = x in id #hello");
    save_scratches [{scratch_id; scratch_name = "untitled"}];
    remove_item "mu-workspace";
    In_scratch scratch_id

let () =
  opened := start_programs ();
  import_shown := (match !opened with In_file _ -> import_label | In_tree _ | In_scratch _ | In_prelude -> Fun.id);
  let program, message = read_program !opened in
  let area = Dom_html.createSpan doc in
  area##.className := Js.string "cell";
  area##setAttribute (Js.string "contenteditable") (Js.string "plaintext-only");
  area##setAttribute (Js.string "spellcheck") (Js.string "false");
  let st = {doc = program; cursor = []; anchor = None; active = true; picked = None; arguments = None; drawing = false; replacing = None; message; undo = []; area; menu = None} in
  redraw := (fun () -> draw st);
  arguments_changed := (fun () -> analysis := None; draw st);
  let composing ev = Js.to_bool (Js.Unsafe.coerce ev)##.isComposing in
  (* What's typed is kept as it changes, so redrawing doesn't lose it, and
     the completions matching it are drawn again *)
  let listen event f =
    ignore (Dom_html.addEventListener area (Dom_html.Event.make event) (Dom_html.handler f) Js._false)
  in
  let typed () =
    Option.iter (fun r ->
        read_text st r;
        r.prompt.choice <- 0;
        if not r.comment then begin
          relive st r;
          draw_typed st r
        end)
      st.replacing
  in
  listen "input" (fun ev -> if not (composing ev) then typed (); Js._true);
  listen "compositionend" (fun _ -> typed (); Js._true);
  (* The tabs: the source, and the whole program's type and value. A tab
     clicked isn't kept focused, so keys go on to the editor. Leaving the
     source leaves what's being typed there, and what's picked. *)
  let buttons = doc##querySelectorAll (Js.string "#tabs button") in
  let each f = for i = 0 to buttons##.length - 1 do Js.Opt.iter (buttons##item i) f done in
  let tab_of b =
    match Js.Opt.case (b##getAttribute (Js.string "data-tab")) (fun () -> "") Js.to_string with
    | "value" -> Value_tab
    | _ -> Source_tab
  in
  let pressed () =
    each (fun b -> b##setAttribute (Js.string "aria-selected") (Js.string (string_of_bool (tab_of b = !tab))))
  in
  each (fun b ->
      b##.onmousedown := Dom_html.handler (fun _ -> Js._false);
      b##.onclick := Dom_html.handler (fun ev ->
          (* Which isn't clicking away from the program *)
          Dom_html.stopPropagation ev;
          if tab_of b <> !tab then begin
            if tab_of b <> Source_tab then deselect st;
            st.picked <- None;
            show_tab (tab_of b)
          end;
          pressed ();
          b##blur;
          draw st;
          Js._false));
  pressed ();
  (* The programs saved, and keys there, which aren't the editor's *)
  after_draw := (fun () -> draw_bar st);
  draw_programs st;
  let programs_pane = Dom_html.getElementById "programs" in
  programs_pane##.onkeydown := Dom_html.handler (fun ev -> Dom_html.stopPropagation ev; Js._true);
  let new_button id make =
    let b = Dom_html.getElementById id in
    b##.onclick := Dom_html.handler (fun _ ->
        renaming := Some (make ());
        draw_programs st;
        draw st;
        Js._true);
    b##.onmousedown := Dom_html.handler (fun _ -> Js._false)
  in
  new_button "new-file" (fun () -> `Tree (new_file st "_"));
  new_button "new-scratch" (fun () -> `Scratch (new_scratch st "_"));
  (* Programs made, renamed or deleted in another window *)
  ignore (Dom_html.addEventListener Dom_html.window (Dom_html.Event.make "storage")
            (Dom_html.handler (fun (ev : Dom_html.event Js.t) ->
                 (* A key of none is everything cleared *)
                 let key : Js.js_string Js.t Js.opt = Js.Unsafe.get ev "key" in
                 if Js.Opt.case key (fun () -> true) (fun k ->
                     let k = Js.to_string k in
                     List.mem k [scratch_key; tree_key; head_key] || String.starts_with ~prefix:(work_key "") k)
                 && !renaming = None then
                   draw_programs st;
                 Js._true))
            Js._false);
  (* Which values fit beside the program depends on how wide it is *)
  Dom_html.window##.onresize := Dom_html.handler (fun _ -> last_drawn := None; forget_drawn (); draw st; Js._true);
  let inside = Dom_html.handler (fun ev -> Dom_html.stopPropagation ev; Js._true) in
  area##.onclick := inside;
  area##.ondblclick := inside;
  (* Clicking anywhere but the program's nodes, and what's typed, and the
     inputs and buttons by it, which keep their clicks, selects nothing *)
  doc##.onclick := Dom_html.handler (fun _ ->
      if st.active || st.replacing <> None || st.picked <> None then begin
        deselect st;
        draw st
      end;
      Js._true);
  doc##.onkeydown := Dom_html.handler (fun ev ->
      let key = Js.Optdef.case ev##.key (fun () -> "") Js.to_string in
      let modified = Js.to_bool ev##.ctrlKey || Js.to_bool ev##.metaKey || Js.to_bool ev##.altKey in
      let handled =
        match st.replacing with
        (* Committing the project, rather than saving the page, even while
           typing *)
        | _ when (Js.to_bool ev##.ctrlKey || Js.to_bool ev##.metaKey) && String.lowercase_ascii key = "s" ->
          commit_project st;
          draw_programs st;
          true
        | Some r ->
          not (composing ev) && begin
            read_text st r;
            replacing_key st r key ~shift:(Js.to_bool ev##.shiftKey)
          end
        (* Alt with h or l, wherever they are, whatever character it makes *)
        | None when st.picked <> None -> picked_key st key
        | None when key = "e" && not modified && (match !opened with In_file _ | In_prelude -> true | _ -> false) ->
          restore st;
          draw_programs st;
          true
        (* Only the source is edited *)
        | None when !tab <> Source_tab -> false
        (* With nothing selected, a key that moves the cursor only selects
           where it was again, and undo still undoes *)
        | None when not st.active ->
          if key = "u" then normal_key st key ~shift:false
          else if List.mem key ["ArrowLeft"; "ArrowRight"; "ArrowUp"; "ArrowDown"; "h"; "j"; "k"; "l"; "Enter"] then
            (st.active <- true; true)
          else false
        | None when Js.to_bool ev##.altKey && not (Js.to_bool ev##.ctrlKey || Js.to_bool ev##.metaKey) ->
          begin match Js.Optdef.case ev##.code (fun () -> "") Js.to_string with
            | "KeyH" -> extend st (-1); true
            | "KeyL" -> extend st 1; true
            | _ -> false
          end
        | None when modified -> false
        | None ->
          match st.menu with
          | Some m when menu_key st m key -> true
          | _ -> normal_key st key ~shift:(Js.to_bool ev##.shiftKey)
      in
      if handled then begin
        draw st;
        Js._false
      end else Js._true);
  draw st
