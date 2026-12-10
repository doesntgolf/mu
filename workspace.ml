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

(* Paths compared as what they are, which is quicker than comparing them
   as any value *)
let same_path = List.equal Int.equal

(* Tables by path. The standard hash only sees a list's first few items,
   which deep paths share, like those down a long chain of lets, so it's
   of the whole path. *)
module Paths = Hashtbl.Make (struct
    type t = path
    let equal = same_path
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

(* Each expression and pattern in the program has an id, which it keeps as
   the program's edited around it *)
type id = int

let last_id = ref 0
let new_id () = incr last_id; !last_id

type expr = id Expr.untyped
type pat = id Pat.untyped
type tree = (expr, pat) node

(* The program checked *)
type checked = (id Type.expr, id Type.pat) node

(* What's read from text, located in it *)
type fragment = (Parsing.span Expr.untyped, Parsing.span Pat.untyped) node

let hole_expr () : expr = {expr = Hole; loc = new_id (); comment = None}
let wildcard () : pat = {pat = Wildcard; loc = new_id ()}

(* An expression's hole, or a pattern's wildcard, in place of it *)
let blank = function E _ -> E (hole_expr ()) | P _ -> P (wildcard ()) | node -> node

(* What's read, with new ids in place of its locations *)
let rec strip (e : _ Expr.untyped) : expr = {expr = Expr.map strip strip_pat e.expr; loc = new_id (); comment = e.comment}
and strip_pat (p : _ Pat.untyped) : pat = {pat = Pat.map strip_pat p.pat; loc = new_id ()}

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

(* Whether an entry's value is the variable it's named after, which is
   written as the name alone *)
let punned s name = function
  | E e -> (match s.of_expr e with Var v -> v = name && s.comment_of e = None | _ -> false)
  | P q -> (match s.of_pat q with Var v -> v = name | _ -> false)
  | _ -> false

(* A let or an entry whose value is a function, written `let f x = e` or
   `{f x = e}` *)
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

(* How a construct's children are laid out on lines, when it spans several *)
type lines =
  | Inline (* within its line, unless it ends with a chain, which starts one *)
  | Chain (* a line, and then what follows it, on lines of their own *)
  | Body (* its last child, its body, on lines of its own, further in *)
  | Items (* each item after the first starting a line, as does the closing bracket *)
  | Clauses (* as items, further in, and on lines of their own if there's more than one *)

(* Where a child's written, which decides whether it's in parentheses: as
   it is, or as an argument, a payload, or what a field's taken of, what's
   applied, the operand of a prefix, what a postfix follows, a parameter or
   a pattern's payload, a pattern after `&` or `~`, or either side of `or`,
   or before `as` *)
type place = Bare | Argument | Applied | Operand | Postfixed | Parameter | Rolled | Or_left | Or_right | As_left

(* A construct's concrete syntax: its text, and its children, by index *)
type syntax = Write of string | Child of int * place

(* What a construct is rebuilt as from new children *)
type ('e, 'p) rebuilt = Expr_shape of ('e, 'p) Expr.t | Pat_shape of 'p Pat.t | Wrapper of ('e, 'p) node

(* Everything about a node of the program that depends on what construct it
   is: its form's name, its children, its syntax, how it's laid out, and
   how it's rebuilt from new children *)
type ('e, 'p) construct = {
  form : string;
  children : ('e, 'p) node list;
  syntax : syntax list Lazy.t;
  lines : lines;
  rebuild : ('e, 'p) node list -> ('e, 'p) rebuilt;
}

(* A function can be [sugared], written `(x) = e`, and an import's shown as
   [imports] says *)
let construct ?(sugared = false) ?(imports = Fun.id) s node =
  let bad () = invalid_arg "rebuild" in
  let e = function E x -> x | _ -> bad () and p = function P x -> x | _ -> bad () in
  let entries get cs = List.map (function Entry (name, x) -> name, get x | _ -> bad ()) cs in
  let accs = List.map (function Acc (q, init) -> q, init | _ -> bad ()) in
  let make ?(lines = Inline) form children syntax rebuild = {form; children; syntax; lines; rebuild} in
  let expr ?lines form children syntax rebuild = make ?lines form children syntax (fun cs -> Expr_shape (rebuild cs)) in
  let pat ?lines form children syntax rebuild = make ?lines form children syntax (fun cs -> Pat_shape (rebuild cs)) in
  let wrapper form children syntax rebuild = make form children syntax (fun cs -> Wrapper (rebuild cs)) in
  (* [n] children from [first], with [sep] between them *)
  let each ?(place = Bare) ?(sep = ", ") first n =
    List.concat (List.init n (fun i -> (if i = 0 then [] else [Write sep]) @ [Child (first + i, place)]))
  in
  let bracketed opening closing n = lazy (Write opening :: each 0 n @ [Write closing]) in
  let one f = function [x] -> f x | _ -> bad () in
  let none x = function [] -> x | _ -> bad () in
  match node with
  | E x ->
    let open Expr in
    begin match s.of_expr x with
      | Var name -> expr "var" [] (lazy [Write name]) (none (Var name))
      | Hole -> expr "hole" [] (lazy [Write "_"]) (none Hole)
      | Literal n -> expr "literal" [] (lazy [Write (write_literal n)]) (none (Literal n))
      | Import target -> expr "import" [] (lazy [Write ("import " ^ imports target)]) (none (Import target))
      | Tuple items ->
        expr ~lines:Items "tuple" (List.map (fun x -> E x) items) (bracketed "(" ")" (List.length items))
          (fun cs -> Tuple (List.map e cs))
      | Record {fields; rest} ->
        let children = List.map (fun (name, x) -> Entry (name, E x)) fields @ Option.to_list (Option.map (fun r -> Rest (Some (E r))) rest) in
        expr ~lines:Items "record" children (bracketed "{" "}" (List.length children)) (fun cs ->
            let cs, rest = match List.rev cs with Rest (Some r) :: rest -> List.rev rest, Some (e r) | _ -> cs, None in
            Record {fields = entries e cs; rest})
      | Field (l, name) ->
        expr "field" [E l] (lazy [Child (0, Argument); Write ("." ^ name)]) (one (fun l -> Field (e l, name)))
      | Variant (tag, payload) ->
        let variant = function [] -> Variant (tag, None) | [x] -> Variant (tag, Some (e x)) | _ -> bad () in
        begin match payload with
          | None -> expr "variant" [] (lazy [Write ("#" ^ tag)]) variant
          | Some x -> expr "variant" [E x] (lazy [Write ("#" ^ tag ^ " "); Child (0, Argument)]) variant
        end
      | Match (l, clauses) ->
        expr ~lines:Clauses "match" (E l :: List.map (fun (q, b) -> Clause (q, b)) clauses)
          (lazy (Child (0, Postfixed) :: Write " [" :: each 1 (List.length clauses) @ [Write "]"]))
          (function l :: cs -> Match (e l, List.map (function Clause (q, b) -> q, b | _ -> bad ()) cs) | [] -> bad ())
      | Function {params; body} ->
        let n = List.length params in
        let arrow, start = if sugared then " = ", " " else " -> ", "fun " in
        expr "fun" (List.map (fun q -> P q) params @ [E body])
          (lazy (Write start :: each ~place:Parameter ~sep:" " 0 n @ [Write arrow; Child (n, Bare)]))
          (fun cs ->
             match List.rev cs with
             | E body :: (_ :: _ as params) -> Function {params = List.rev_map p params; body}
             | _ -> bad ())
      | Apply {f; args} ->
        expr "apply" (List.map (fun x -> E x) (f :: args))
          (lazy (Child (0, Applied) :: List.concat (List.mapi (fun i _ -> [Write " "; Child (i + 1, Argument)]) args)))
          (function f :: (_ :: _ as args) -> Apply {f = e f; args = List.map e args} | _ -> bad ())
      | Let {pat; defn; body} ->
        expr ~lines:Chain "let" [Binding (pat, defn); E body] (lazy [Write "let "; Child (0, Bare); Write " in "; Child (1, Bare)])
          (function [Binding (pat, defn); body] -> Let {pat; defn; body = e body} | _ -> bad ())
      | Bind {pat; defn; body} ->
        expr ~lines:Chain "bind" [Bound (pat, defn); E body] (lazy [Write "let "; Child (0, Bare); Write " in "; Child (1, Bare)])
          (function [Bound (pat, defn); body] -> Bind {pat; defn; body = e body} | _ -> bad ())
      | Abstract (name, body) ->
        expr ~lines:Chain "abstract" [Declaration (name, None); E body]
          (lazy [Write "abstract "; Child (0, Bare); Write " in "; Child (1, Bare)])
          (function [Declaration (name, None); body] -> Abstract (name, e body) | _ -> bad ())
      | Alias (name, ann, body) ->
        expr ~lines:Chain "alias" [Declaration (name, Some ann); E body]
          (lazy [Write "type "; Child (0, Bare); Write " in "; Child (1, Bare)])
          (function [Declaration (name, Some ann); body] -> Alias (name, ann, e body) | _ -> bad ())
      | Recur {name; root; input; accs = a; body} ->
        let n = List.length a in
        expr ~lines:Body "recur" (P root :: E input :: List.map (fun (q, init) -> Acc (q, init)) a @ [E body])
          (lazy ([Write ("recur " ^ name ^ "("); Child (0, Bare); Write " <- "; Child (1, Bare)]
                 @ List.concat (List.init n (fun i -> [Write ", "; Child (i + 2, Bare)]))
                 @ [Write ") do "; Child (n + 2, Bare)]))
          (function
            | P root :: E input :: cs ->
              begin match List.rev cs with
                | E body :: a -> Recur {name; root; input; accs = accs (List.rev a); body}
                | _ -> bad ()
              end
            | _ -> bad ())
      | Corecur {name; seeds; body} ->
        let n = List.length seeds in
        expr ~lines:Body "corecur" (List.map (fun (q, init) -> Acc (q, init)) seeds @ [E body])
          (lazy (Write ("corecur " ^ name ^ "(") :: each 0 n @ [Write ") do "; Child (n, Bare)]))
          (fun cs ->
             match List.rev cs with
             | E body :: seeds -> Corecur {name; seeds = accs (List.rev seeds); body}
             | _ -> bad ())
      | The (ann, r) ->
        expr "the" [T ann; E r] (lazy [Write "the "; Child (0, Bare); Write " "; Child (1, Operand)])
          (function [T ann; r] -> The (ann, e r) | _ -> bad ())
      | Notated (r, notation) ->
        expr "notated" [E r] (lazy [Child (0, Postfixed); Write (" using " ^ String.concat "." (fst notation :: snd notation))])
          (one (fun r -> Notated (e r, notation)))
      | With {builder; body} ->
        expr "with" [E builder; E body] (lazy [Write "with "; Child (0, Bare); Write " do "; Child (1, Bare)])
          (function [builder; body] -> With {builder = e builder; body = e body} | _ -> bad ())
      | Roll r -> expr "roll" [E r] (lazy [Write "&"; Child (0, Operand)]) (one (fun r -> Roll (e r)))
      | Forget r -> expr "forget" [E r] (lazy [Write "forget "; Child (0, Operand)]) (one (fun r -> Forget (e r)))
      | Fold r -> expr "fold" [E r] (lazy [Write "~"; Child (0, Operand)]) (one (fun r -> Fold (e r)))
      | Finished r -> expr "finished" [E r] (lazy [Write "^"; Child (0, Operand)]) (one (fun r -> Finished (e r)))
      | Pure r -> expr "pure" [E r] (lazy [Write "pure "; Child (0, Operand)]) (one (fun r -> Pure (e r)))
    end
  | P q ->
    let open Pat in
    begin match s.of_pat q with
      | Var name -> pat "var" [] (lazy [Write name]) (none (Var name))
      | Wildcard -> pat "wildcard" [] (lazy [Write "_"]) (none Wildcard)
      | Literal n -> pat "literal" [] (lazy [Write (write_literal n)]) (none (Literal n))
      | Tuple items ->
        pat ~lines:Items "tuple" (List.map (fun q -> P q) items) (bracketed "(" ")" (List.length items))
          (fun cs -> Tuple (List.map p cs))
      | Record {fields; rest} ->
        let children = List.map (fun (name, q) -> Entry (name, P q)) fields @ (if rest then [Rest None] else []) in
        pat ~lines:Items "record" children (bracketed "{" "}" (List.length children)) (fun cs ->
            let cs, rest = match List.rev cs with Rest None :: rest -> List.rev rest, true | _ -> cs, false in
            Record {fields = entries p cs; rest})
      | Variant (tag, payload) ->
        let variant = function [] -> Variant (tag, None) | [q] -> Variant (tag, Some (p q)) | _ -> bad () in
        begin match payload with
          | None -> pat "variant" [] (lazy [Write ("#" ^ tag)]) variant
          | Some q -> pat "variant" [P q] (lazy [Write ("#" ^ tag ^ " "); Child (0, Parameter)]) variant
        end
      | Roll r -> pat "roll" [P r] (lazy [Write "&"; Child (0, Rolled)]) (one (fun r -> Roll (p r)))
      | Unfold r -> pat "unfold" [P r] (lazy [Write "~"; Child (0, Rolled)]) (one (fun r -> Unfold (p r)))
      | The (ann, r) ->
        pat "the" [T ann; P r] (lazy [Write "the "; Child (0, Bare); Write " "; Child (1, Bare)])
          (function [T ann; r] -> The (ann, p r) | _ -> bad ())
      | Or (l, r) ->
        pat "or" [P l; P r] (lazy [Child (0, Or_left); Write " or "; Child (1, Or_right)])
          (function [l; r] -> Or (p l, p r) | _ -> bad ())
      | As (l, name) -> pat "as" [P l] (lazy [Child (0, As_left); Write (" as " ^ name)]) (one (fun l -> As (p l, name)))
    end
  | T ann -> wrapper "type" [] (lazy [Write (annotation ann)]) (none (T ann))
  | Entry (name, x) ->
    let syntax =
      if sugar s node then [Write name; Child (0, Bare)]
      (* Punned, for what's named after it, which is the whole of the text *)
      else if punned s name x then [Child (0, Bare)]
      else [Write (name ^ " = "); Child (0, Bare)]
    in
    wrapper "entry" [x] (lazy syntax) (one (fun x -> Entry (name, x)))
  | Rest (Some x) -> wrapper "rest" [x] (lazy [Write ".."; Child (0, Bare)]) (one (fun x -> Rest (Some x)))
  | Rest None -> wrapper "rest" [] (lazy [Write ".."]) (none (Rest None))
  | Clause (q, b) ->
    wrapper "clause" [P q; E b] (lazy [Child (0, Bare); Write " -> "; Child (1, Bare)])
      (function [P q; E b] -> Clause (q, b) | _ -> bad ())
  | Binding (q, d) ->
    let syntax = if sugar s node then [Child (0, Bare); Child (1, Bare)] else [Child (0, Bare); Write " = "; Child (1, Bare)] in
    wrapper "binding" [P q; E d] (lazy syntax) (function [P q; E d] -> Binding (q, d) | _ -> bad ())
  | Bound (q, d) ->
    wrapper "bound" [P q; E d] (lazy [Child (0, Bare); Write " <- "; Child (1, Bare)])
      (function [P q; E d] -> Bound (q, d) | _ -> bad ())
  | Acc (q, d) ->
    wrapper "accumulator" [P q; E d] (lazy [Child (0, Bare); Write " = "; Child (1, Bare)])
      (function [P q; E init] -> Acc (q, init) | _ -> bad ())
  | Declaration (name, None) -> wrapper "declaration" [] (lazy [Write name]) (none (Declaration (name, None)))
  | Declaration (name, Some ann) ->
    wrapper "declaration" [T ann] (lazy [Write (name ^ " = "); Child (0, Bare)])
      (one (function T ann -> Declaration (name, Some ann) | _ -> bad ()))

let children s node = (construct s node).children
let form s node = (construct s node).form

(* A node's concrete syntax: its text, and the nodes within it. An
   expression's comment is a line before it for each of its lines, unless
   [comments] is false. *)
type ('e, 'p) part = Text of string | Part of ('e, 'p) node

let parts ?sugared ?(comments = true) ?imports s node =
  let c = construct ?sugared ?imports s node in
  let children = Array.of_list c.children in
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
  let alternatives q = match s.of_pat q with Or _ | As _ -> true | _ -> false in
  let in_parentheses place child =
    match place, child with
    | Argument, E x -> not (atomic x)
    (* A tag before arguments would take the first as its payload *)
    | Applied, E x -> not (atomic x) || (match s.of_expr x with Variant _ -> true | _ -> false)
    (* A prefix takes no postfix *)
    | Operand, E x -> open_ended x || (match s.of_expr x with Match _ | Notated _ -> true | _ -> false)
    (* A literal before `using` would be its notation *)
    | Postfixed, E x -> open_ended x || commented x || (match s.of_expr x with Literal _ -> true | _ -> false)
    | Parameter, P q -> not (atomic_pattern q)
    | Rolled, P q -> alternatives q
    | Or_left, P q -> alternatives q || open_pattern q
    | Or_right, P q -> (match s.of_pat q with As _ -> true | _ -> false)
    | As_left, P q -> open_pattern q
    | _ -> false
  in
  let comment =
    match node with
    | E x when comments ->
      Option.fold ~none:[] ~some:(fun c -> List.map (fun line -> Text ("; " ^ line ^ "\n")) (String.split_on_char '\n' c))
        (s.comment_of x)
    | _ -> []
  in
  comment @ List.concat_map (function
      | Write t -> [Text t]
      | Child (i, place) ->
        let child = children.(i) in
        if in_parentheses place child then [Text "("; Part child; Text ")"] else [Part child])
    (Lazy.force c.syntax)

(* Holes, and wildcards, which are what's missing from a pattern *)
let is_hole s = function
  | E x -> (match s.of_expr x with Hole -> true | _ -> false)
  | P q -> (match s.of_pat q with Wildcard -> true | _ -> false)
  | _ -> false

let hole node = is_hole untyped node

(* Constructs that bind names for what follows them, a line each, ending in
   `in`: lets, binds, abstract types and aliases. Their first child is the
   line, and their second, what follows. *)
let chained s node = (construct s node).lines = Chain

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

(* A program's text, as [print] writes it, kept for each expression, written
   one way or the other, so writing it again after an edit writes only
   what's changed *)
let print_text =
  let kept = Array.init 2 (fun _ -> Js.Unsafe.new_obj Js.Unsafe.global##._WeakMap [||]) in
  let rec go ?(sugared = false) (node : tree) =
    let write () =
      let buf = Buffer.create 64 in
      ignore (List.fold_left (fun i -> function
          | Text t -> Buffer.add_string buf t; i
          | Part child -> Buffer.add_string buf (go ~sugared:(shows_sugar untyped node i) child); i + 1)
          0 (parts ~sugared untyped node));
      Buffer.contents buf
    in
    match node with
    | E e ->
      let table = kept.(Bool.to_int sugared) in
      let found : Js.js_string Js.t Js.Optdef.t = Js.Unsafe.meth_call table "get" [|Js.Unsafe.inject e|] in
      Js.Optdef.case found
        (fun () ->
           let text = write () in
           ignore (Js.Unsafe.meth_call table "set" [|Js.Unsafe.inject e; Js.Unsafe.inject (Js.string text)|]);
           text)
        Js.to_string
    | _ -> write ()
  in
  fun node -> go node

(* Whether two trees print the same, found without printing what they
   share, which is quick for a tree and one made from it by an edit *)
let rec prints_same ?sugared a b =
  match a, b with
  | E x, E y when x == y -> true
  | P x, P y when x == y -> true
  | _ ->
    let rec go i = function
      | [], [] -> true
      | Text t :: rest, Text u :: rest' -> String.equal t u && go i (rest, rest')
      | Part x :: rest, Part y :: rest' ->
        let sugared = shows_sugar untyped a i in
        sugared = shows_sugar untyped b i && prints_same ~sugared x y && go (i + 1) (rest, rest')
      | _ -> false
    in
    go 0 (parts ?sugared untyped a, parts ?sugared untyped b)

(* Whether the node at a path in the program is a function written
   `x = e`, and that node's syntax and text *)
let sugared root path =
  match split path with
  | Some (parent, i) -> shows_sugar untyped (get untyped root parent) i
  | None -> false

let print_spans_at ?comments root path =
  print_spans ~sugared:(sugared root path) ?comments untyped (get untyped root path)
let print_at ?comments root path = fst (print_spans_at ?comments root path)

(* [node] with new children, which must be the kinds of node it can hold,
   and the id [id], if it has one *)
let rebuild_with id (node : tree) children : tree =
  match node, (construct untyped node).rebuild children with
  | E x, Expr_shape expr -> E {x with expr; loc = id}
  | P x, Pat_shape pat -> P {pat; loc = id}
  | _, Wrapper node -> node
  | _ -> invalid_arg "rebuild"

(* A copy of [node], with new ids *)
let rec renumber (node : tree) = rebuild_with (new_id ()) node (List.map renumber (children untyped node))

(* [node] with new children, keeping its id *)
let rebuild (node : tree) (children : tree list) : tree =
  rebuild_with (match node with E e -> e.loc | P p -> p.loc | _ -> 0) node children

(* Each expression and pattern in a program, by id, and where it is *)
type tree_index = {paths : (id, path) Hashtbl.t; nodes : (id, tree) Hashtbl.t}

let index_tree root =
  let paths = Hashtbl.create 256 and nodes = Hashtbl.create 256 in
  let rec go path (node : tree) =
    (match node with
     | E {loc; _} | P {loc; _} -> Hashtbl.replace paths loc path; Hashtbl.replace nodes loc node
     | _ -> ());
    List.iteri (fun i child -> go (path @ [i]) child) (children untyped node)
  in
  go [] root;
  {paths; nodes}

(* What's found by id, placed by path in a program, as far as it's there *)
let placed (index : tree_index) found =
  List.filter_map (fun (id, x) -> Option.map (fun path -> path, x) (Hashtbl.find_opt index.paths id)) found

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

(* What the editor's doing *)
type mode =
  | Idle (* nothing selected, after clicking away, until a key selects the cursor's node again *)
  | Selecting of {anchor : path option} (* the cursor's row, or the rows from [anchor] to it *)
  | Replacing of replacing
  | Picking of {slot : path; part : int list} (* a part of what's shown beside the program *)
  | Choosing of menu (* the selected literal's notation *)

type state = {
  mutable doc : expr;
  mutable cursor : path; (* the selected node, the end of the selected rows that moves *)
  mutable mode : mode;
  mutable message : string;
  mutable undo : expr list;
  area : Dom_html.element Js.t; (* where the text is typed, kept across redraws *)
  typing : Dom_html.element Js.t; (* the area, with what can be chosen to type under it *)
  mutable arguments : (string list * arguments) option; (* being typed for a call, by its key *)
  (* Whether the editor's being drawn, which takes inputs out and puts them
     back, and focuses the one that was, which isn't typing moving to it *)
  mutable drawing : bool;
}

let root st = E st.doc

let select ?anchor st = st.mode <- Selecting {anchor}
let anchor_of st = match st.mode with Selecting {anchor} -> anchor | _ -> None
let replacing st = match st.mode with Replacing r -> Some r | _ -> None
let picked st = match st.mode with Picking {slot; part} -> Some (slot, part) | _ -> None
let menu_of st = match st.mode with Choosing m -> Some m | _ -> None


(* Whether the cursor is shown in the program, which it isn't with nothing
   selected, a node being replaced, or a part picked beside it *)
let shows_cursor st = match st.mode with Selecting _ | Choosing _ -> true | Idle | Replacing _ | Picking _ -> false

let set st = function
  | E e -> st.doc <- e
  | _ -> invalid_arg "set"

(* Saved in the browser, so a reload doesn't lose anything *)
let storage () = try Js.Optdef.to_option Dom_html.window##.localStorage with _ -> None

let get_item key =
  Option.bind (storage ()) (fun s ->
      try Option.map Js.to_string (Js.Opt.to_option (s##getItem (Js.string key))) with _ -> None)

(* Bumped by every write, here or in another window, so what's read from
   storage is read again once it's changed *)
let revision = ref 0

(* A table of what's found by key, until storage changes *)
let memo () =
  let table = Hashtbl.create 8 and seen = ref (-1) in
  fun key find ->
    if !seen <> !revision then begin Hashtbl.reset table; seen := !revision end;
    match Hashtbl.find_opt table key with
    | Some v -> v
    | None -> let v = find () in Hashtbl.replace table key v; v

let cached_by f = let m = memo () in fun x -> m x (fun () -> f x)

let cached f = let g = cached_by f in fun () -> g ()

let set_item key value =
  incr revision;
  Option.iter (fun s -> try s##setItem (Js.string key) (Js.string value) with _ -> ()) (storage ())

let remove_item key =
  incr revision;
  Option.iter (fun s -> try s##removeItem (Js.string key) with _ -> ()) (storage ())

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
type committed = {id : string; name : string; file : string}

type commit = {
  hash : string;
  parent : string option;
  at : float;
  summary : string option;
  files : committed list;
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
              | Some id, Some name, Some file -> Some {id; name; file}
              | _ -> None)
              files}
  | _ -> None

let head = cached (fun () -> Option.bind (get_item head_key) read_commit)
let head_files () = Option.fold ~none:[] ~some:(fun c -> c.files) (head ())

(* The commits, newest first *)
let log =
  cached (fun () ->
      let rec go acc = function
        | Some c -> go (c :: acc) (Option.bind c.parent read_commit)
        | None -> List.rev acc
      in
      go [] (head ()))

(* A commit after the head, of [files], which becomes the head *)
let add_commit ?(at = now ()) ?message files =
  let header = ["parent", get_item head_key; "at", Some (Printf.sprintf "%.0f" at); "message", message] in
  let json = encode (header :: List.map (fun f -> ["id", Some f.id; "label", Some f.name; "file", Some f.file]) files) in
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

let tree =
  cached @@ fun () ->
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
   its files *)
type scratch = {scratch_id : string; scratch_name : string}

let scratch_key = "mu-programs"
let scratch_text_key id = "mu-program-" ^ id

let scratches =
  cached @@ fun () ->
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
let versions =
  cached_by @@ fun id ->
  List.fold_left (fun acc (c : commit) ->
      match List.find_opt (fun f -> f.id = id) c.files with
      | Some {file; _} when (match acc with (f, _) :: _ -> f <> file | [] -> true) -> (file, c) :: acc
      | _ -> acc)
    [] (List.rev (log ()))

(* A project file a file is a version of, with which, numbered from the
   first, and how many it has *)
type version = {of_file : project_file; number : int; count : int}

let versions_of =
  cached_by @@ fun hash ->
  List.filter_map (fun e ->
      let all = versions e.file_id in
      Option.map (fun i -> {of_file = e; number = List.length all - i; count = List.length all})
        (List.find_index (fun (f, _) -> f = hash) all))
    (tree ())

let version_name v =
  if v.number = v.count then v.of_file.called else Printf.sprintf "%s v%d" v.of_file.called v.number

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
    match List.find_opt (fun f -> f.file = target) files with
    | Some {id; name; _} ->
      Option.fold ~none:name ~some:(fun e -> e.called) (List.find_opt (fun e -> e.file_id = id) entries)
    | None -> target
  in
  Option.fold ~none:text ~some:(fun program -> print untyped (E (map_imports named program))) (program_of text)

(* A project file's text, as it is now *)
let text_of e =
  match get_item (work_key e.file_id) with
  | Some text -> text
  | None -> Option.fold ~none:"_" ~some:(view (head_files ())) e.base

(* A file in the project is checked as the file it would be committed as:
   with what it imports by name as hashes, those of the files of those names
   as they'd be committed in turn. Each is kept by its hash while the page
   is open, so the files it imports are checked and run once too. *)
let frozen : (string, string) Hashtbl.t = Hashtbl.create 8

let store hash = match Hashtbl.find_opt frozen hash with Some text -> Some text | None -> get_item (file_key hash)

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
let freezes = memo ()

let rec freeze through e =
  freezes (through, e.file_id) @@ fun () ->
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
let linked (located : _ Expr.untyped) =
  let through = open_names () in
  link prelude store imported located ~lenient:(Hashtbl.mem frozen)
    ~resolve:(fun target ->
        if Expr.is_hash target then Ok target
        else Result.map_error describe_unresolved (resolve through target))

(* Where a program imports what has errors, which it imports anyway, and,
   in one that can change, older versions of the project's files *)
let import_warnings (located : _ Expr.untyped) =
  let through = open_names () in
  let changes = match !opened with In_tree _ | In_scratch _ -> true | In_file _ | In_prelude -> false in
  List.filter_map (fun (path, target) ->
      if Expr.is_hash target then
        match versions_of target with
        | v :: _ when changes && v.number < v.count ->
          Some (path, Printf.sprintf "%s, which isn't its newest, v%d" (version_name v) v.count)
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
    | v :: _ -> version_name v
    | [] -> short target ^ "…"

(* How the program open shows its imports: a file, which can't change and
   imports only hashes, by the names of the files *)
let imports_shown () = match !opened with In_file _ -> import_label | In_tree _ | In_scratch _ | In_prelude -> Fun.id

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
        | None -> go ({id = e.file_id; name = e.called; file = hash} :: acc) rest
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
    List.iter (fun {file; _} ->
        if get_item (file_key file) = None then set_item (file_key file) (Hashtbl.find frozen file))
      files;
    add_commit ?message files;
    let entries = tree () in
    save_tree (List.map (fun e -> {e with base = List.find_map (fun f -> if f.id = e.file_id then Some f.file else None) files})
                 entries);
    List.iter (fun e -> remove_item (work_key e.file_id)) entries;
    Ok ()

(* Which tab is shown: the program's source, with the types and values of
   what's in it beside it, or the type and value of the whole program, as
   it's seen from outside *)
type tab = Source_tab | Value_tab

let tab_key = "mu-workspace-tab"
let tab_name = function Source_tab -> "source" | Value_tab -> "value"
let tab = ref (match get_item tab_key with Some "value" -> Value_tab | _ -> Source_tab)

let show_tab t =
  tab := t;
  set_item tab_key (tab_name t)

(* Keeps the program open as it is. A project file that's as it was at the
   last commit isn't kept apart. *)
let save st =
  let text = print_text (root st) in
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

(* [node], with [old] in place of the variable [name] where it fits, and
   copies of it, with new ids, wherever else *)
let substitute name old node =
  let placed = ref false in
  let rec go (node : tree) =
    match node, old with
    | E {expr = Var v; _}, E _ | P {pat = Var v; _}, P _ when v = name ->
      if !placed then renumber old else begin placed := true; old end
    | _ -> rebuild node (List.map go (children untyped node))
  in
  go node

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
  select st;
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
  let found = ref None in
  let blanked = update root path blank in
  begin match blanked, get untyped blanked path with
    | E doc, (E {loc = hole; _} | P {loc = hole; _}) ->
      ignore (check ~vars:(linked doc).vars doc ~holes:(fun loc vars known expected ->
          if loc = hole then found := Some (vars, known, expected)))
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
  static : unit Paths.t; (* the slots with only types, within functions not called *)
  unshown : path list; (* what's bound within functions not called, which has no slot *)
  mutable types : (path * (string option * shown) list) list; (* each slot's, by the names bound there *)
  mutable found : (path * (string option * shown) list) list; (* each slot's values, by the names bound *)
  mutable calls : (path * (shown, string) result) list; (* what each call returns, or what's wrong *)
  mutable applied : (string list * (shown, string) result) list; (* the same, by the key of the call's input *)
  mutable outside : shown option; (* the program's value, seen from outside it, once it's found *)
  mutable problems : (path * string) list; (* literals their notations don't read *)
  mutable rest : (unit -> unit Runtime.result) option; (* what's left, unless it's done *)
}

(* The program as last checked, with its type errors, warnings, and
   evaluation, which are only found again when it changes *)
type analysis = {
  of_doc : expr;
  index : tree_index;
  program : id Type.expr;
  holes : (path * ((string * Type.t) list * Type.t)) list; (* the variables in scope at each hole, and its type *)
  problems : (path * string) list;
  warnings : (path * string) list;
  evaluation : evaluation;
  evaluate : unit -> evaluation; (* evaluating it again, with the arguments as they are then *)
}

let analysis = ref None

(* The type of the expression at a path in [doc], as it was last checked *)
let type_at doc path =
  match expression_at (E doc) path, !analysis with
  | Some path, Some a when a.of_doc == doc ->
    (match find typed (E a.program) path with Some (E e) -> Some e.ty | _ -> None)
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
  if not (prints_same (E doc) (E st.doc)) then st.doc <- doc

(* Starts replacing the selected node, with its text all selected, so typing
   replaces it. A hole's is empty. *)
let start_replace st =
  match (anchor_of st) with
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
    st.mode <- Replacing r;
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
  match (anchor_of st), comment_target (root st) st.cursor with
  | Some _, _ -> st.message <- "only one row can be commented at a time"
  | _, None -> st.message <- "only expressions have comments"
  | _, Some path ->
    let text = Option.value (comment_on (get untyped (root st) path)) ~default:"" in
    st.mode <- Replacing {path; origin = st.cursor; comment = true; before = st.doc; view = Whole; naming = false; grouped = [];
                          prompt = prompt text};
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
    st.mode <- Choosing {where = st.cursor; choices; picked}
  | None -> st.message <- "only a literal has a notation to choose"

(* Puts the literal the menu is for in the notation picked *)
let choose st m =
  select st;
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
  | "Escape" | "n" -> select st; true
  | _ -> select st; false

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
  match (anchor_of st) with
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
    let anchor = Option.value (anchor_of st) ~default:path in
    let i = Option.get (List.find_index (( = ) path) rows) + d in
    let cursor = if 0 <= i && i < List.length rows then List.nth rows i else path in
    st.cursor <- cursor;
    select st ?anchor:(if cursor = anchor then None else Some anchor)

(* Moves the rows changes are made to past the row before or after them *)
let move_rows st direction =
  let earlier = direction = `Before in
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
        let anchor = Option.map moved (anchor_of st) in
        change st root (moved st.cursor);
        select st ?anchor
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
  | E _ -> update root path (fun _ -> E (hole_expr ()))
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
let insert_row st side =
  let after = side = `After in
  match selected_rows st with
  | [] -> st.message <- "not in a row"
  | rows ->
    let path = if after then List.nth rows (List.length rows - 1) else List.hd rows in
    if after && last_of_chain (root st) path then st.message <- "nothing can go after the last expression"
    else
      let root = root st in
      let parent, i = Option.get (split path) in
      let fresh body = E {Expr.expr = Let {pat = wildcard (); defn = hole_expr (); body = expr_of body}; loc = new_id (); comment = None} in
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
        (* An entry's typed whole, so it can be named, as is a chain's line,
           so it can be any construct's *)
        begin match get untyped root row with
          | Entry _ | Binding _ -> ()
          | _ -> Option.iter (fun h -> st.cursor <- h) (List.find_opt (is_prefix row) (holes (E st.doc)))
        end;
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
  | E _ | P _ as node -> change st (update root path (fun _ -> blank node)) path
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
  select st;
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
    | Some (Error message) -> st.mode <- Replacing r; relive st r; st.message <- message; false
    | None -> st.mode <- Replacing r; relive st r; st.message <- "this doesn't fit here"; false

(* Stops replacing, leaving the node as it was *)
let cancel st r =
  select st;
  st.doc <- r.before;
  st.cursor <- r.origin;
  st.message <- ""

(* Stops replacing to go elsewhere. What's typed is put in place if it fits,
   or else dropped. *)
let leave st r =
  if not (finish st r) then begin
    select st;
    st.message <- "what was typed didn't fit, so it was dropped"
  end

(* Leaves nothing selected, until a key or a click selects something again *)
let deselect st =
  Option.iter (leave st) (replacing st);
  st.mode <- Idle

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

(* Keys while replacing, other than typing. Returns whether the key was used.
   A comment can have several lines: Shift+Enter is left to the browser,
   which starts one. *)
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

(* What's found of an expression as it's drawn, kept with it, since it's
   asked of each node within it too *)
let kept_with_expressions () =
  let kept = Js.Unsafe.new_obj Js.Unsafe.global##._WeakMap [||] in
  fun (find : tree -> bool) (node : tree) ->
    match node with
    | E e ->
      let found : bool Js.t Js.Optdef.t = Js.Unsafe.meth_call kept "get" [|Js.Unsafe.inject e|] in
      Js.Optdef.case found
        (fun () ->
           let b = find node in
           ignore (Js.Unsafe.meth_call kept "set" [|Js.Unsafe.inject e; Js.Unsafe.inject (Js.bool b)|]);
           b)
        Js.to_bool
    | _ -> find node

(* Layout. Blocks span several lines, as do expressions with comments, which
   are a line before them; everything else is inline. *)
let blocks = kept_with_expressions ()

let rec is_block node =
  blocks (fun node ->
      match node with
      | E (e : expr) when e.comment <> None -> true
      | _ ->
        let c = construct untyped node in
        match c.lines with
        | Chain | Body -> true
        | Clauses -> List.length c.children > 2 || List.exists is_block c.children
        | Inline | Items -> List.exists is_block c.children)
    node

(* Where a block's lines break. Keywords like `in` and `->` end a line, and
   separators start one, so a list in brackets is laid out as
     { a
     , b
     }
   Each break is before a child, or before the closing bracket. *)
type break = Ends_line of {indented : bool} | Starts_line of {indented : bool}

let line_break node i child =
  let c = construct untyped node in
  let last = i = List.length c.children - 1 in
  let when_ cond break = if cond then Some break else None in
  match c.lines with
  | Chain -> when_ last (Ends_line {indented = false})
  | Body -> when_ last (Ends_line {indented = true})
  (* After the scrutinee and the opening bracket, and each comma *)
  | Clauses -> when_ (i > 0) (Ends_line {indented = true})
  | Items -> Some (Ends_line {indented = true})
  (* A chain, a recur or corecur, or a match that's a block, starts a line
     of its own *)
  | Inline ->
    let starts_lines =
      match (construct untyped child).lines with
      | Chain | Body -> true
      | Clauses -> is_block child
      | Inline | Items -> false
    in
    when_ (last && starts_lines) (Ends_line {indented = true})

(* Whether a node is drawn ending with a line of its own, so what's after it
   starts a line: a block whose lines break, or with one within it that does,
   since what's after that starts a line too. An expression with a comment
   may not. *)
let ends_blocks = kept_with_expressions ()

let rec ends_block node =
  ends_blocks (fun node ->
      let cs = children untyped node in
      is_block node && (List.exists Option.is_some (List.mapi (line_break node) cs) || List.exists ends_block cs))
    node

let closing_break node =
  match (construct untyped node).lines with
  | Clauses | Items -> Some (Starts_line {indented = false})
  | Inline | Chain | Body -> None

let text s = (doc##createTextNode (Js.string s) :> Dom.node Js.t)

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

(* Text as it's shown, with arrows drawn as arrows rather than as they're
   typed. Text being typed is as typed. *)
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

(* Code as it's shown, with its keywords in bold *)
let code s =
  let frag = doc##createDocumentFragment in
  let add i j = if j > i then Dom.appendChild frag (text (arrows (String.sub s i (j - i)))) in
  let last =
    List.fold_left (fun i l ->
        if not (match l.kind with Token t -> keyword t | _ -> false) then i
        else begin
          add i l.start;
          let b = Dom_html.createB doc in
          Dom.appendChild b (text (String.sub s l.start (l.stop - l.start)));
          Dom.appendChild frag b;
          l.stop
        end)
      0 (lex s)
  in
  add last (String.length s);
  (frag :> Dom.node Js.t)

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

(* The whole program drawn again once typing pauses, which is waiting *)
let typing_pause = ref None


(* Indexes of an evaluation's lists, for looking them up by path *)
let slots_index = index ()
let found_index = index ()
let types_index = index ()
let calls_index = index ()
let is_static ev path = Paths.mem ev.static path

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
let rec final path (e : id Type.expr) =
  match e.expr with
  | Let {body; _} | Abstract (_, body) | Alias (_, _, body) -> final (path @ [1]) body
  | _ -> path

(* The slots of a chain of lets at [path], [depth] calls in, within the
   functions named [key] *)
let rec layout key depth path (e : id Type.expr) =
  (* The slot at [at] for [value], at [value_path], which is a call if it's a
     function, showing its body if it's written out *)
  let slot at name ty (value : id Type.expr) value_path =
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
let rec type_layout depth path (e : id Type.expr) =
  let within (value : id Type.expr) value_path =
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
   that appears once in those shown is shown as one. They're kept, and
   found again only once the program or the slots hidden aren't those
   they were found for, a group a step, which are given to [k]. *)
let type_items =
  let last = ref None in
  fun ?(hidden = []) program k ->
  match !last with
  | Some (p, h, items) when p == program && List.equal same_path h hidden -> k items
  | _ ->
  let hidden_set = Paths.create 64 in
  List.iter (fun path -> Paths.replace hidden_set path ()) hidden;
  let rec groups = function
    | [] -> []
    | slot :: rest ->
      let inner = List.take_while (fun ((_, (_, depth)), _) -> depth > 0) rest in
      (slot :: inner) :: groups (List.drop (List.length inner) rest)
  in
  let show group =
    let shown_at path ty = not (Paths.mem hidden_set path || Type.is_error (Type.prune ty)) in
    let tys = List.concat_map (fun ((path, _), bound) ->
        List.filter_map (fun (_, ty) -> if shown_at path ty then Some ty else None) bound) group in
    (* On one line, with its groups, which are drawn a line to each item if
       they're blocks *)
    let shown = ref (Type.show_all_parts tys) in
    List.map (fun ((path, (_, depth)), bound) ->
        let each (name, ty) =
          if not (shown_at path ty) then None
          else match !shown with
            | (text, parts, groups) :: rest -> shown := rest; Some (name, {(plain text) with parts; groups})
            | [] -> None
        in
        path, (depth, List.filter_map each bound))
      group
  in
  let rec go found = function
    | [] ->
      let items = List.concat (List.rev found) in
      last := Some (program, hidden, items);
      k items
    | group :: rest -> Runtime.Paused (fun () -> go (show group :: found) rest)
  in
  go [] (groups (type_layout 0 [] program))

(* Pieces of text one after another, where those shown are each a part,
   numbered in order, and the whole is one too. One shown alone is itself. *)
let concat = function
  | [`Shown s] -> s
  | pieces ->
    let buf = Buffer.create 32 in
    let parts = ref [] and docs = ref [] and fns = ref [] and groups = ref [] and k = ref 0 in
    List.iter (function
        | `Text t -> Buffer.add_string buf t
        | `Shown s ->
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
  let item (name, ty, value) =
    let named = name <> None in
    concat (Option.to_list (Option.map (fun n -> `Text n) name)
            @ (match ty with Some t -> [`Text (if named then " : " else ": "); `Shown t] | None -> [])
            @ (match value with
                | Some v -> (if named || ty <> None then [`Text " = "] else []) @ [`Shown v]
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
  let e expr : expr = {expr; loc = new_id (); comment = None} and p pat : pat = {pat; loc = new_id ()} in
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

(* Each type's text and the spans of its parts, as it's shown, which is
   kept with the type, since it's shown again and again as it's drawn *)
let shown_types = Js.Unsafe.new_obj Js.Unsafe.global##._WeakMap [||]

let show_spans (ty : Type.t) =
  let found : (string * (int list * (int * int)) list) Js.Optdef.t =
    Js.Unsafe.meth_call shown_types "get" [|Js.Unsafe.inject ty|]
  in
  Js.Optdef.get found (fun () ->
      let shown = List.hd (Type.show_all_spans [ty]) in
      ignore (Js.Unsafe.meth_call shown_types "set" [|Js.Unsafe.inject ty; Js.Unsafe.inject shown|]);
      shown)

(* A function type's parameters' types, and what it returns once it's given
   them all, as text. A parameter that's a function is in parentheses. *)
let signature ?(n = max_int) ty =
  let text, spans = show_spans ty in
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
   parts = List.filter_map (fun (p, (x, y)) -> if same_path p part then None else Some (p, (shift x, shift y))) s.parts
           @ List.map (fun (p, (x, y)) -> part @ p, (x + a, y + a)) c.parts;
   docs = s.docs @ inner c.docs;
   fns = List.filter (fun (p, _) -> not (same_path p part)) s.fns @ inner c.fns;
   groups = s.groups @ List.map (fun p -> part @ p) c.groups}

(* [s] with each function in it shown with its inputs, and then what it
   returns, as far as it's found, if it's called, or else the type of what
   it would, and in turn, the functions in that *)
let rec called ev s =
  let pending = ev.rest <> None in
  let span s part = List.find_map (fun (p, span) -> if same_path p part then Some span else None) s.parts in
  (* From the last, so where those before are stays the same *)
  let fns =
    List.map (fun (part, fn) -> Option.value (span s part) ~default:(-1, -1), (part, fn)) s.fns
    |> List.stable_sort (fun ((a, b), _) ((c, d), _) -> if a <> c then Int.compare c a else Int.compare d b)
    |> List.map snd
  in
  List.fold_left (fun s (part, (fn : fn)) ->
      match span s part with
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

(* The free variables of each expression, by id *)
let free_variables (program : id Type.expr) =
  let table = Hashtbl.create 256 in
  ignore (Expr.free typed.of_expr typed.of_pat program
            ~each:(fun (e : id Type.expr) vars -> Hashtbl.replace table e.loc vars));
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

(* The cache for evaluating a program, [index]ed, which was checked as
   [program], with type errors at [errors] *)
let cache index (program : id Type.expr) errors : id Runtime.cache =
  let free = free_variables program in
  let errors = List.filter_map (Hashtbl.find_opt index.paths) errors in
  let same (m, x) (n, y) =
    String.equal m n
    && match x, y with Some x, Some y -> Runtime.same x y | None, None -> true | _ -> false
  in
  fun node env compute ->
    match Hashtbl.find_opt index.nodes node.loc, Hashtbl.find_opt index.paths node.loc with
    | Some (E e), Some at ->
      let inputs = List.map (fun name -> name, List.assoc_opt name env) (Hashtbl.find free node.loc) in
      let n = List.length at in
      let errors =
        List.filter_map (fun path ->
            if List.take n path = at then Some (List.drop n path) else None)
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
   function, which keeps the ids of the nodes it has of the one edited *)
type scope = {
  source : expr;
  index : tree_index;
  program : id Type.expr;
  cache : id Runtime.cache;
  literals : id Runtime.literals;
}

(* The last expression of a chain of lets *)
let rec final_of (e : id Type.expr) =
  match e.expr with
  | Let {body; _} | Abstract (_, body) | Alias (_, _, body) -> final_of body
  | _ -> e

(* Evaluating the program, [index]ed, with its imports in [scope], which are
   the same in whatever's made from it. Its values are found in order:
   those bound by its top-level lets, then the whole program's, each shown
   by the path of its binding, or of the final body, and within the
   functions called. It runs a slice of time at a time, so the browser can
   take input in between. *)
let evaluation scope doc index (program : id Type.expr) errors =
  (* The slots with types alone, which are given their text as they're drawn *)
  let values = layout [] 0 [] program in
  let valued = Paths.create 64 in
  List.iter (fun (path, _) -> Paths.replace valued path ()) values;
  let only_typed = List.filter (fun ((path, _), _) -> not (Paths.mem valued path)) (type_layout 0 [] program) in
  (* What's bound within functions not called depends on arguments they
     haven't been given, so only what they return is shown, and nothing
     within what's bound *)
  let bound path =
    match List.rev path with
    | 0 :: up -> (match find typed (E program) (List.rev up) with Some (E {expr = Let _; _}) -> true | _ -> false)
    | _ -> false
  in
  let unshown = ref [] in
  let only_typed =
    List.filter (fun ((path, _), _) ->
        let shown = not (bound path || List.exists (fun p -> is_prefix p path) !unshown) in
        if not shown then unshown := path :: !unshown;
        shown)
      only_typed
  in
  let ev = {
    slots = values @ List.map fst only_typed;
    static = (let t = Paths.create 64 in List.iter (fun ((path, _), _) -> Paths.replace t path ()) only_typed; t);
    unshown = !unshown;
    types = [];
    found = []; calls = []; applied = []; outside = None; problems = []; rest = None;
  } in
  (* Where a node is in the program edited, if it's there, and its binding's
     slot, if it's a let *)
  let here (e : id Type.expr) = Hashtbl.find_opt index.paths e.loc in
  let binding e = Option.map (fun path -> path @ [0]) (here e) in
  let found path items = Option.iter (fun path -> ev.found <- (path, items) :: ev.found) path in
  let applied key r = ev.applied <- (key, r) :: ev.applied in
  let unread = ref [] in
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
  (* A chain's value, at [path], with [key], and the functions within it.
     The program's own, outside any function, is seen from outside it too. *)
  let result sc key path ty value =
    Runtime.after (Runtime.show_spans ~literals:sc.literals ty value) (fun r ->
        found path [None, shown key path r];
        if key = [""] then begin
          last := Some r;
          ev.outside <- Some (shown outside_key None r)
        end;
        Done r.fns)
  in
  (* [sc] with [node] in place of the node [whole], checked and its literals
     read, and the first problem in what's put there that isn't one in the
     program edited *)
  let made sc (whole : id) (node : expr) =
    let at = Hashtbl.find sc.index.paths whole in
    let doc = match update (E sc.source) at (fun _ -> E node) with E e -> e | _ -> invalid_arg "made" in
    let index = index_tree (E doc) in
    let program, type_errors = check ~vars:scope.vars doc in
    let cache = cache index program (List.map fst type_errors) in
    Runtime.after (Runtime.read ~cache ~bindings:scope.bindings scope.vars scope.env program) (fun (literals, unread_here) ->
        let put = (index_tree (E node)).nodes in
        let problem =
          List.find_map (fun (id, problem) ->
              if Hashtbl.mem put id && not (List.mem id errors || List.mem id !unread)
              then Some (Type.describe problem)
              else None)
            (type_errors @ unread_here)
        in
        let node = match find typed (E program) at with Some (E e) -> e | _ -> invalid_arg "made" in
        Done ({source = doc; index; program; cache; literals}, node, problem))
  in
  (* Each in turn *)
  let rec each f = function
    | [] -> Runtime.Done ()
    | x :: rest -> Runtime.after (f x) (fun () -> each f rest)
  in
  (* The values of a chain, within the functions named [key] *)
  let rec go sc env (e : id Type.expr) ~ty ~key =
    match e.expr with
    | Let {pat; defn; body} ->
      Runtime.after (Runtime.define ~cache:sc.cache ~literals:sc.literals env pat defn) (function
          | Some env' ->
            Runtime.after (show_bound sc pat env env') (fun bound ->
                let scope = here body in
                found (binding e) (List.map (fun (name, r) -> Some name, shown (key @ [name]) scope r) bound);
                Runtime.after (call sc env e defn (binding e)) (fun () ->
                    (* The functions within what's bound are called in what
                       follows the let, in place of it *)
                    let var name : expr = {expr = Var name; loc = new_id (); comment = None} in
                    Runtime.after
                      (each (fun (name, (r : Runtime.shown)) ->
                           apply_within sc env' body.loc (var name) (key @ [name]) scope (binding e) r.fns)
                          bound)
                      (fun () -> go sc env' body ~ty ~key)))
          | None -> Runtime.after (result sc (key @ [""]) (here (final_of e)) ty Runtime.hole) (fun _ -> Done ()))
    | Abstract (_, body) | Alias (_, _, body) -> go sc env body ~ty ~key
    | _ ->
      Runtime.after (Runtime.eval ~cache:sc.cache ~literals:sc.literals env e) (fun value ->
          Runtime.after (result sc (key @ [""]) (here e) ty value) (fun fns ->
              Runtime.after (call sc env e e (here e)) (fun () ->
                  match Hashtbl.find_opt sc.index.nodes e.loc with
                  | Some (E base) -> apply_within sc env e.loc base (key @ [""]) (here e) (here e) fns
                  | _ -> Done ())))
  (* Calls the function [value] if the slot at [at] has arguments for it,
     with [whole], evaluated in [env], in place of it. A function written
     out is called by binding its parameters to the arguments and
     evaluating its body, as code outside any function, so its bindings'
     values are found too. Any other is applied to them. *)
  and call sc env (whole : id Type.expr) (value : id Type.expr) at =
    match Option.bind at (fun at -> Option.map (fun slot -> at, slot) (assoc slots_index at ev.slots)) with
    | Some (at, (Call {key; returns; arity; _}, _)) when given key arity ->
      let fail msg = ev.calls <- (at, Error msg) :: ev.calls; applied key (Error msg); Runtime.Done () in
      let report = Option.iter (fun msg -> ev.calls <- (at, Error msg) :: ev.calls; applied key (Error msg)) in
      begin match Option.get (arguments key arity), Hashtbl.find_opt sc.index.nodes value.loc with
        | Error msg, _ -> fail msg
        | Ok args, Some (E {expr = Function {params; body}; _}) when List.compare_lengths args params = 0 ->
          let ((pat, defn) : pat * expr) =
            match params, args with
            | [p], [a] -> p, a
            | _ -> {pat = Tuple params; loc = new_id ()}, {expr = Tuple args; loc = new_id (); comment = None}
          in
          let probe : expr = {expr = Let {pat; defn; body}; loc = new_id (); comment = None} in
          Runtime.after (made sc whole.loc probe) (fun (sc, node, problem) ->
              report problem;
              match node.expr with
              | Let {pat; defn; body} ->
                Runtime.after (Runtime.define ~cache:sc.cache ~literals:sc.literals env pat defn) (function
                    | Some env ->
                      Runtime.after (go sc env body ~ty:body.ty ~key) (fun () ->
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
        | Ok args, Some (E f) ->
          (* Applied to the arguments, and what it returns shown *)
          let applied_to : expr = {expr = Apply {f; args}; loc = new_id (); comment = None} in
          let scope = here whole in
          Runtime.after (made sc whole.loc applied_to) (fun (sc, node, problem) ->
              Runtime.after (Runtime.eval ~cache:sc.cache ~literals:sc.literals env node) (fun returned ->
                  Runtime.after (Runtime.show_spans ~literals:sc.literals node.ty returned) (fun r ->
                      let returned = match problem with Some msg -> Error msg | None -> Ok (shown (key @ ["="]) scope r) in
                      ev.calls <- (at, returned) :: ev.calls;
                      applied key returned;
                      if problem <> None then Done ()
                      else apply_within sc env applied_to.loc applied_to (key @ ["="]) scope (here whole) r.fns)))
        | Ok _, _ -> fail "not a function"
      end
    | _ -> Done ()
  (* Calls each of the functions [fns] within a value, shown with [key], that
     have arguments, other than one the slot at [at], if there is one, calls
     itself. The value is [base]'s, which is the node [whole], evaluated in
     [env], and the function's found within it by matching it. *)
  and apply_within sc env (whole : id) (base : expr) key scope at fns =
    let own =
      match Option.bind at (fun at -> assoc slots_index at ev.slots) with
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
            Runtime.after (made sc whole probe) (fun (sc, node, problem) ->
                Runtime.after (Runtime.eval ~cache:sc.cache ~literals:sc.literals env node) (fun returned ->
                    Runtime.after (Runtime.show_spans ~literals:sc.literals node.ty returned) (fun r ->
                        match problem with
                        | Some msg -> applied key (Error msg); Done ()
                        | None ->
                          applied key (Ok (shown (key @ ["="]) scope r));
                          apply_within sc env probe.loc probe (key @ ["="]) scope at r.fns))))
  in
  (* The literals are read first, which is the first part of evaluating *)
  let cache = cache index program errors in
  ev.rest <- Some (fun () ->
      Runtime.after (Runtime.read ~cache ~bindings:scope.bindings scope.vars scope.env program) (fun (literals, unread_top) ->
          unread := List.map fst unread_top;
          ev.problems <- placed index (List.map (fun (id, problem) -> id, Type.describe problem) unread_top);
          let top = {source = doc; index; program; cache; literals} in
          Runtime.after (go top scope.env program ~ty:program.ty ~key:[]) (fun () ->
              (* Then the functions in its value are called from outside it,
                 with the whole program in place of the value *)
              let outside =
                match !last with
                | Some (r : Runtime.shown) -> apply_within top scope.env doc.loc doc outside_key None None r.fns
                | None -> Done ()
              in
              Runtime.after outside (fun () -> prune (); Done ()))));
  ev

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
          (List.find_opt (fun (path, _) -> not (List.mem_assoc path ev.found || is_static ev path)) ev.slots))
    ev.rest


(* A problem's message, and whether it's only a warning *)
type notice = {message : string; warning : bool}

(* A slot's element, and what in it shows its value *)
type slot_view = {outer : Dom_html.element Js.t; showing : Dom_html.element Js.t}

(* How a node's drawn, given what it's drawn within *)
type drawing = {
  sugared : bool option; (* whether it's a function written `x = e` *)
  keywords : (string * string) option; (* a chain's row's, before and after it *)
  down : bool; (* a row on a line of its own *)
  last : bool; (* a chain's last expression *)
  item : bool; (* an item of a list across a line *)
  comment_drawn : bool; (* the comment on its first child drawn already, before it *)
  trailing : string option; (* what's after it, like a comma, on the line it ends on *)
}

let plainly = {sugared = None; keywords = None; down = false; last = false; item = false; comment_drawn = false;
               trailing = None}

type row_kind = [`Down | `Across | `Last]

(* Which node an element's drawn for: one with an id, or a part of it,
   [below] it, like a let's binding, which has none of its own *)
type at = {node : id; up : int; below : path}

(* Where what an element's drawn for is, given where each id is *)
let path_at (index : tree_index) at =
  Option.map (fun path -> List.take (List.length path - at.up) path @ at.below) (Hashtbl.find_opt index.paths at.node)

let set_at (el : Dom_html.element Js.t) (at : at) = Js.Unsafe.set el "muAt" (Js.Unsafe.inject at)

(* What's [i]th within what's drawn for [at], as [child]. A row without an
   id of its own is found by its first part's, so it can be moved. *)
let at_child at i (child : tree) =
  match child with
  | E e -> {node = e.loc; up = 0; below = []}
  | P p -> {node = p.loc; up = 0; below = []}
  | Entry (_, (E {loc; _} | P {loc; _})) | Rest (Some (E {loc; _} | P {loc; _})) -> {node = loc; up = 1; below = []}
  | Clause (q, _) | Binding (q, _) | Bound (q, _) | Acc (q, _) -> {node = q.loc; up = 1; below = []}
  | _ -> {at with below = at.below @ [i]}

(* What a node was drawn as, kept so that if it's drawn again from the same
   node, drawn the same way, its elements can be used again *)
(* A row of a chain, drawn as its line and the comment before it, which a
   drawing of the chain in place keeps where it is if its row's drawn as it
   was, so it isn't laid out again *)
type row_drawn = {
  row_el : Dom.node Js.t;
  row_comment : string option;
  row_typed : bool; (* with text typed in its line, or its comment *)
  row_nodes : Dom.node Js.t list;
  row_code : Dom.node Js.t; (* what's in its line *)
}

(* Makes [parent]'s children [wanted], moving as few as it can, as each one
   moved is laid out again: those not wanted go, and then each wanted is put
   where it goes, if it isn't there *)
let reconcile (parent : Dom.node Js.t) (wanted : Dom.node Js.t list) =
  let set = Js.Unsafe.new_obj Js.Unsafe.global##._Set [||] in
  List.iter (fun n -> ignore (Js.Unsafe.meth_call set "add" [|Js.Unsafe.inject n|])) wanted;
  let children = parent##.childNodes in
  for i = children##.length - 1 downto 0 do
    Js.Opt.iter (children##item i) (fun c ->
        if not (Js.to_bool (Js.Unsafe.meth_call set "has" [|Js.Unsafe.inject c|])) then Dom.removeChild parent c)
  done;
  List.iteri (fun i w ->
      let current = parent##.childNodes##item i in
      if not (Js.Opt.case current (fun () -> false) (fun c -> c == w)) then Dom.insertBefore parent w current)
    wanted

type drawn_node = {
  fragment : tree; (* the node, whose identity is what it's drawn from *)
  how : drawing;
  dom : Dom.node Js.t;
  parts_of : drawn_node list;
  reusable : bool; (* drawn with nothing being typed in it *)
}

(* A drawing of the whole program, and what's found as it's drawn, and then
   what's drawn on it once the program's checked and run *)
type context = {
  mutable selected : path list;
  (* Where what was drawn before can't be used again: where text is being
     typed *)
  unsettled : path list;
  mutable placed : bool; (* whether the text typed in place of a node has been put in *)
  mutable parts : drawn_node list; (* the parts drawn within the node being drawn *)
  (* What's drawn on it from checking and running the program, if it has
     been: the slots, the last first, with the values beside the line each
     is on, and what each shows *)
  mutable analysed : analysis option;
  mutable slot_views : (path * slot_view) list;
  slot_lines : Dom.node Js.t Paths.t;
  slot_shown : shown Paths.t;
  slot_parts : int list list Paths.t;
  (* The last expressions of bodies of functions called on the same line as
     their calls, which are shown in their calls' slots *)
  mutable merged : path list;
}

type drawn = {
  of_doc : expr; (* the program drawn *)
  ctx : context;
  was_cursor : path;
  was_tab : tab;
  was_picked : (path * int list) option;
  plain : bool; (* with nothing being typed, nor a menu *)
  (* Where the text typed was, and the parentheses typed and not closed *)
  was_typed : ([`Whole of path | `Word of position] * path list) option;
}

let last_drawn : drawn option ref = ref None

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

(* What a menu goes under, which it's drawn in, so CSS puts it there *)
let anchor () =
  let el = Dom_html.createSpan doc in
  el##.className := Js.string "anchor";
  el

(* The anchor [el] is in, which it's kept in from when it's made *)
let anchor_of (el : #Dom.node Js.t) : Dom_html.element Js.t =
  Js.Unsafe.coerce (Js.Opt.get el##.parentNode (fun () -> invalid_arg "anchor_of"))

(* Finds the program's values again, once arguments change *)
(* Whether the arguments typed in have changed since the program was last
   evaluated, which is all that's evaluated again *)
let arguments_stale = ref false
let arguments_changed () = arguments_stale := true; !redraw ()

(* Set below, once drawing what can be chosen is defined *)
let draw_argument_completions : (state -> unit) ref = ref ignore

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
    (* No wider than a few words, so what it's in can wrap around it *)
    input##.style##.width := Js.string (Printf.sprintf "%dch" (max 1 (min 40 (if typed > 0 then typed else columns expected))))
  in
  match Hashtbl.find_opt argument_inputs key with
  | Some input ->
    input##.placeholder := Js.string (arrows expected);
    fit input;
    anchor_of input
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
            arguments_changed ()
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
          Option.iter (fun r -> leave st r) (replacing st);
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
        (* What can be chosen is drawn at once, and the program's evaluated
           with what's typed, and drawn, once typing pauses, since doing
           that for each character is slow *)
        arguments_stale := true;
        !draw_argument_completions st;
        Option.iter Dom_html.clearTimeout !typing_pause;
        typing_pause := Some (Dom_html.setTimeout (fun () -> typing_pause := None; !redraw ()) 150.);
        Js._true);
    Hashtbl.replace argument_inputs key input;
    let around = anchor () in
    Dom.appendChild around input;
    around

(* Draws [s] in [el], each part in a span of its own, given to [each] with
   the part, and a function with an input for its arguments, and then what
   it returns. A document is drawn in place of its text, with no parts
   within it. Gives the parts drawn. *)
(* What's shown, as a tree to draw: its text, and its parts, each by its
   path, which can be picked, and of a kind: a document, a function with
   inputs for its arguments, then what it returns, or a group, whose items
   are a line to each if it's a block *)
type display = Shown_text of string | Piece of piece

and piece = {part : int list; form : piece_form; contents : display list}

and piece_form =
  | Plain
  | Document of Doc.block list
  (* The text before what it returns, between its inputs, and the types
     its parameters have, for the inputs *)
  | Inputs of {key : string list; texts : string list; params : string list;
               returned : [`Not_called | `Pending | `Returned | `Wrong]}
  | Group of {block : bool; opening : string; items : display list list; closing : string}

(* A part, by its path and span, with those within it, in order *)
type nested = Nested of int list * (int * int) * nested list ref

(* [s] as a tree, and whether it has a block in it. A group's a block if it
   has more than a few items, or a block within it, or it's a record with
   a function in it. *)
let display_of s =
  let table entries = let t = Paths.create 16 in List.iter (fun (k, v) -> Paths.replace t k v) entries; t in
  let docs = table s.docs and fns = table s.fns and groups = table (List.map (fun g -> g, ()) s.groups) in
  let spans = table (List.rev s.parts) in
  let drawn =
    List.filter (fun (part, (a, b)) ->
        (part <> [] || Paths.mem docs part || Paths.mem fns part || Paths.mem groups part)
        && (a < b || Paths.mem fns part))
      s.parts
    |> List.sort (fun (p, (a, b)) (q, (c, d)) -> compare (a, -b, List.length p) (c, -d, List.length q))
  in
  (* The parts nested, each with those within it, in order *)
  let top = ref [] and open_ = ref [] in
  List.iter (fun (part, (a, b)) ->
      let rec close () =
        match !open_ with
        | Nested (_, (c, d), _) :: rest when not (c <= a && b <= d) -> open_ := rest; close ()
        | _ -> ()
      in
      close ();
      let node = Nested (part, (a, b), ref []) in
      (match !open_ with Nested (_, _, kids) :: _ -> kids := node :: !kids | [] -> top := node :: !top);
      open_ := node :: !open_)
    drawn;
  let sub a b = String.sub s.text a (b - a) in
  let arrow a b = let rec go i = i + 1 < b && (s.text.[i] = '-' && s.text.[i + 1] = '>' || go (i + 1)) in go a in
  (* The text from [a] to [b], with [kids] in it, and whether it has a block
     or a function in it *)
  let rec span a b kids =
    let items, pos, block, fn =
      List.fold_left (fun (items, pos, block, fn) (Nested (_, (c, d), _) as kid) ->
          let p, kid_block, kid_fn = piece kid in
          let items = if pos < c then Shown_text (sub pos c) :: items else items in
          Piece p :: items, d, block || kid_block, fn || kid_fn || arrow pos c)
        ([], a, false, false) kids
    in
    let items = if pos < b then Shown_text (sub pos b) :: items else items in
    List.rev items, block, fn || arrow pos b
  and piece (Nested (part, (a, b), kids)) =
    let kids = List.rev !kids in
    match Paths.find_opt docs part, Paths.find_opt fns part with
    | Some blocks, _ -> {part; form = Document blocks; contents = []}, false, false
    | None, Some fn ->
      Hashtbl.replace argument_paths fn.key fn.site;
      let r = match Paths.find_opt spans (part @ [0]) with Some (r, _) -> r | None -> b in
      let contents, block, _ = span r b (List.filter (fun (Nested (_, (c, _), _)) -> c >= r) kids) in
      {part; contents;
       form = Inputs {key = fn.key; texts = String.split_on_char input_mark.[0] (sub a r);
                      params = fst (signature ~n:fn.arity fn.ty); returned = fn.returned}},
      block, true
    | None, None when Paths.mem groups part && b - a >= 2 ->
      (* Its items are between its brackets, and the commas that aren't
         within its parts *)
      let rec cut start i kids acc =
        match kids with
        | (Nested (_, (c, d), _) as kid) :: rest when c <= i -> cut start d rest (kid :: acc)
        | _ when i + 1 >= b - 1 -> [(start, b - 1, List.rev acc)]
        | _ when s.text.[i] = ',' && s.text.[i + 1] = ' ' -> (start, i, List.rev acc) :: cut (i + 2) (i + 2) kids []
        | _ -> cut start (i + 1) kids acc
      in
      let items = List.map (fun (c, d, kids) -> span c d kids) (cut (a + 1) (a + 1) kids []) in
      let inner = List.exists (fun (_, block, _) -> block) items in
      let fn = List.exists (fun (_, _, fn) -> fn) items in
      let block = List.length items > 4 || inner || s.text.[a] = '{' && fn in
      {part; contents = [];
       form = Group {block; opening = sub a (a + 1); items = List.map (fun (d, _, _) -> d) items; closing = sub (b - 1) b}},
      block, fn
    | None, None ->
      let contents, block, fn = span a b kids in
      {part; form = Plain; contents}, block, fn
  in
  let contents, block, _ = span 0 (String.length s.text) (List.rev !top) in
  contents, block

(* The pieces of [d], each with those within it, in order *)
let rec pieces d =
  List.concat_map (function
      | Shown_text _ -> []
      | Piece p ->
        let within = match p.form with Group g -> List.concat g.items | _ -> p.contents in
        p :: pieces within)
    d

(* Draws [d] in [el], each piece a span, with [each] given its part and
   span. A piece drawn before, in [before], the same as it is now, is drawn
   with the span it was, rather than a new one. Gives what's drawn, by
   part, for next time. *)
let draw_display ?(each = fun _ _ -> ()) ?(before = []) st (el : Dom_html.element Js.t) d =
  el##.innerHTML := Js.string "";
  let drawn = ref [] in
  let before =
    let t = Paths.create 16 in
    List.iter (fun (part, x) -> Paths.replace t part x) before;
    t
  in
  (* Whether it ends with a group that's a block, whose closing bracket
     what's after it follows *)
  let rec ends_block = function
    | Piece {form = Group {block; _}; _} -> block
    | Piece {form = Plain | Inputs _; contents; _} -> (match List.rev contents with d :: _ -> ends_block d | [] -> false)
    | Shown_text _ | Piece {form = Document _; _} -> false
  in
  (* With [after] at its end, like an item's comma *)
  let rec draw_in ?after (parent : Dom_html.element Js.t) d =
    let last = List.length d - 1 in
    List.iteri (fun i x ->
        match x with
        | Piece p when i = last && after <> None && ends_block x -> Dom.appendChild parent (piece ?after p)
        | Shown_text t -> Dom.appendChild parent (text (arrows t))
        | Piece p ->
          match Paths.find_opt before p.part with
          | Some (old, span) when old = p ->
            (* What's within it is as it was, too *)
            List.iter (fun (q : piece) ->
                Option.iter (fun x -> drawn := (q.part, x) :: !drawn) (Paths.find_opt before q.part))
              (pieces [Piece p]);
            Dom.appendChild parent span
          | _ -> Dom.appendChild parent (piece p))
      d;
    match List.rev d with
    | x :: _ when ends_block x -> ()
    | _ -> Option.iter (fun t -> Dom.appendChild parent (text t)) after
  and piece ?after p =
    let span = Dom_html.createSpan doc in
    span##.className := Js.string "part";
    each p.part span;
    drawn := (p.part, (p, span)) :: !drawn;
    begin match p.form with
      | Plain -> draw_in ?after span p.contents
      | Document blocks -> Dom.appendChild span (draw_document blocks)
      (* An input at each of its marks, and then what it returns *)
      | Inputs {key; texts; params; returned} ->
        let params = Array.of_list params in
        List.iteri (fun i piece ->
            if i > 0 then Dom.appendChild span (argument_input st key (i - 1) params.(i - 1));
            if piece <> "" then Dom.appendChild span (text (arrows piece)))
          texts;
        let r = Dom_html.createSpan doc in
        r##.className := Js.string (match returned with
            | `Pending -> "returned pending" | `Wrong -> "returned wrong"
            | `Not_called -> "returned type" | `Returned -> "returned");
        draw_in ?after r p.contents;
        Dom.appendChild span r
      (* Its items, each on a line of its own, before its comma, if it's a
         block, and its closing bracket too *)
      | Group {block; opening; items; closing} ->
        span##.className := Js.string (if block then "part group block" else "part group");
        Dom.appendChild span (text opening);
        let last = List.length items - 1 in
        List.iteri (fun i item ->
            let el = Dom_html.createSpan doc in
            el##.className := Js.string "item";
            if i > 0 && not block then Dom.appendChild el (text ", ");
            draw_in ?after:(if block && i < last then Some "," else None) el item;
            Dom.appendChild span el)
          items;
        let close = Dom_html.createSpan doc in
        if block then close##.className := Js.string "close";
        Dom.appendChild close (text (closing ^ Option.value after ~default:""));
        Dom.appendChild span close
    end;
    span
  in
  draw_in el d;
  !drawn

(* Draws [s] in [el], anew, and gives the parts drawn *)
let draw_parts ?each st el s = List.map fst (draw_display ?each st el (fst (display_of s)))

(* Draws [s], what the slot at [path] shows, in [el], each part of which is
   selected if it's picked, and picks it when it's clicked *)
let draw_shown st ctx path (el : Dom_html.element Js.t) s =
  let pick part (el : Dom_html.element Js.t) =
    if (picked st) = Some (path, part) then el##.classList##add (Js.string "selected");
    el##.onclick := Dom_html.handler (fun ev ->
        Dom_html.stopPropagation ev;
        (* Picking a part stops replacing, and selecting rows *)
        Option.iter (leave st) (replacing st);
        st.mode <- Picking {slot = path; part};
        !redraw ();
        Js._false)
  in
  (* What it showed before is drawn again only where it's changed, unless
     what's picked is in it, now or before *)
  let whole = match (picked st) with Some (p, _) -> p = path | None -> false in
  let before : (path * (display list * (int list * (piece * Dom_html.element Js.t)) list)) Js.Optdef.t =
    Js.Unsafe.get el "muShown"
  in
  let drawn =
    match Js.Optdef.to_option before with
    | Some (p, (shown, drawn)) when p = path && not whole && shown = s -> drawn
    | Some (p, (_, drawn)) when p = path && not whole -> draw_display ~each:pick ~before:drawn st el s
    | _ -> draw_display ~each:pick st el s
  in
  Js.Unsafe.set el "muShown" (if whole then Js.Unsafe.inject Js.undefined else Js.Unsafe.inject (path, (s, drawn)));
  el##.classList##add (Js.string "part");
  pick [] el;
  Paths.replace ctx.slot_parts path ([] :: List.map fst drawn)


(* Whether two shown are the same, with their functions' types the same
   ones, rather than equal, since comparing types could go on and on *)
let same_shown (a : shown) (b : shown) =
  a.text = b.text && a.parts = b.parts && a.docs = b.docs && a.groups = b.groups
  && List.equal (fun (p, (f : fn)) (q, (g : fn)) ->
      p = q && f.key = g.key && f.ty == g.ty && f.arity = g.arity && f.returned = g.returned
      && match f.site, g.site with
      | Call_at x, Call_at y -> same_path x y
      | Within (x, s), Within (y, t) -> same_path x y && s == t
      | Outside s, Outside t -> s == t
      | _ -> false)
    a.fns b.fns

let fill_slot st ctx ev path {outer; showing = el} =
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
      let prefix = if List.mem path ctx.merged then "" else if name = "" then ": " else name ^ " : " in
      after_text prefix (function_shown {key; site = Call_at path; ty; arity; returned} r), tooltip, ""
    | _ when List.mem path ctx.merged -> plain "", "", "value"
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
  (* Laid out again only if it's changed since it was last *)
  let display =
    let kept : (shown * display list) Js.Optdef.t = Js.Unsafe.get el "muDisplay" in
    match Js.Optdef.to_option kept with
    | Some (before, display) when same_shown before shown -> display
    | _ ->
      let display, _ = display_of shown in
      Js.Unsafe.set el "muDisplay" (shown, display);
      display
  in
  el##.className := Js.string name;
  outer##.classList##add (Js.string "slot");
  el##.title := Js.string (arrows tooltip);
  Paths.replace ctx.slot_shown path shown;
  draw_shown st ctx path el display;
  let whole = match (picked st) with Some (p, _) -> p = path | None -> false in
  (* What's selected is shown whole, rather than cut off *)
  if whole then outer##.classList##add (Js.string "picked") else outer##.classList##remove (Js.string "picked")

(* The program's source, printed only while it's shown *)
let show_source st =
  let pre = Dom_html.getElementById "source" in
  Js.Opt.iter pre##.parentNode (fun details ->
      if Js.to_bool (Js.Unsafe.get details "open") then
        pre##.textContent := Js.some (Js.string (print_text (E st.doc))))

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

(* Each value is shown with the line its node starts on, and those within
   calls a little further in, [depth] calls in. A call's slot has an input
   for its arguments. *)
let slot_element at (slot, depth) =
  let el = Dom_html.createSpan doc in
  ignore (el##.style##setProperty (Js.string "--depth") (Js.string (string_of_int depth)) Js.undefined);
  let shown =
    match slot with
    (* Drawn within, so a function its body returns, called right after,
       can go after it *)
    | Call _ ->
      el##.className := Js.string "value call";
      let content = Dom_html.createSpan doc in
      Dom.appendChild el content;
      content
    | Value -> el
  in
  (* It's filled once it's placed, and its types are known *)
  el##.classList##add (Js.string "slot");
  set_at el at;
  Js.Unsafe.set el "muShowing" shown;
  el


(* A problem, in a block under the line it's on, which is told only while
   its node's selected if it's [cursor]'s *)
let problem_block ?(cursor = false) ~indented notice =
  let el = Dom_html.createDiv doc in
  let classes =
    ["problem"] @ (if indented then ["indent"] else []) @ (if notice.warning then ["warning"] else [])
    @ (if cursor then ["cursor"] else [])
  in
  el##.className := Js.string (String.concat " " classes);
  Dom.appendChild el (text (arrows notice.message));
  (el :> Dom.node Js.t)

(* Problems that are only warnings: literals whose notations aren't inferred,
   which the rest of the program, as it's written, may yet pin down. They're
   only told when their node is selected. *)
let is_warning = function Type.No_notation _ | Type.Ambiguous_notation _ -> true | _ -> false


(* Whether what's being typed goes after the node at [path] *)
let typed_after st path =
  match (replacing st) with
  | Some {comment = false; view = Word {at = After at; _}; _} -> at = path
  | _ -> false

(* The comment on the expression at [path], on a line of its own before it,
   or in its place, the text typed for it while it's being written *)
let comment_part st ctx path (node : tree) : Dom_html.element Js.t option =
  let writing = match (replacing st) with Some r -> r.comment && r.path = path | None -> false in
  match node with
  | E e when writing || e.comment <> None ->
    let el = Dom_html.createDiv doc in
    el##.className := Js.string "comment";
    if writing then begin
      ctx.placed <- true;
      Dom.appendChild el (text "; ");
      Dom.appendChild el st.typing
    end
    else begin
      let lines = String.split_on_char '\n' (Option.value e.comment ~default:"") in
      let span = Dom_html.createSpan doc in
      Dom.appendChild span (text (String.concat "\n" (List.map (( ^ ) "; ") lines)));
      Dom.appendChild el span
    end;
    Some el
  | _ -> None

(* Where the node an element's drawn for is in the program open *)
let path_of st (el : Dom_html.element Js.t) =
  let at : at Js.Optdef.t = Js.Unsafe.get el "muAt" in
  Option.bind (Js.Optdef.to_option at) (path_at (index_tree (root st)))

(* Clicking a node's element selects the node, and double-clicking it
   replaces it *)
let on_click st (el : Dom_html.element Js.t) =
  let select ev =
    Dom_html.stopPropagation ev;
    Option.iter (leave st) (replacing st);
    Option.iter (fun path -> st.cursor <- path) (path_of st el);
    select st;
    st.message <- ""
  in
  el##.onclick := Dom_html.handler (fun ev -> select ev; !redraw (); Js._false);
  el##.ondblclick := Dom_html.handler (fun ev -> select ev; start_replace st; !redraw (); Js._false)

(* How many times the node at [path] is in parentheses typed and not
   closed yet *)
let grouped st path =
  match (replacing st) with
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


(* A line: its code, and its values, which CSS puts beside it if there's
   room, and above it if not *)
let make_line ~indented =
  let div = Dom_html.createDiv doc and code = Dom_html.createSpan doc and values = Dom_html.createSpan doc in
  div##.className := Js.string (if indented then "line indent" else "line");
  code##.className := Js.string "code";
  values##.className := Js.string "values";
  (* The values first, so they're level with its first line *)
  Dom.appendChild div values;
  Dom.appendChild div code;
  div, code, values




(* The nodes drawn last, by what's unchecked of them: an expression or
   pattern of it, in a JavaScript map, which goes by identity *)
let drawn_before : Js.Unsafe.any ref = ref (Js.Unsafe.new_obj Js.Unsafe.global##._Map [||])

(* Each node's element, by what it's drawn for, as it's drawn, so it's found
   without finding where every element is. One that isn't in the page any
   more isn't the node's. *)
let elements : Js.Unsafe.any ref = ref (Js.Unsafe.new_obj Js.Unsafe.global##._Map [||])
let at_key at = Js.string (Printf.sprintf "%d %d %s" at.node at.up (String.concat "." (List.map string_of_int at.below)))
let register (el : Dom_html.element Js.t) at = ignore (Js.Unsafe.meth_call !elements "set" [|Js.Unsafe.inject (at_key at); Js.Unsafe.inject el|])

(* And the comment on each chain's row, by what its row's drawn for *)
let comments : Js.Unsafe.any ref = ref (Js.Unsafe.new_obj Js.Unsafe.global##._Map [||])
let register_comment (el : Dom_html.element Js.t) at = ignore (Js.Unsafe.meth_call !comments "set" [|Js.Unsafe.inject (at_key at); Js.Unsafe.inject el|])

let forget_drawn () =
  drawn_before := Js.Unsafe.new_obj Js.Unsafe.global##._Map [||];
  elements := Js.Unsafe.new_obj Js.Unsafe.global##._Map [||];
  comments := Js.Unsafe.new_obj Js.Unsafe.global##._Map [||]

(* What the node at [path] in [doc] is drawn for *)
let at_of doc path =
  let rec go at node = function
    | [] -> Some at
    | i :: rest -> Option.bind (List.nth_opt (children untyped node) i) (fun child -> go (at_child at i child) child rest)
  in
  go {node = doc.Expr.loc; up = 0; below = []} (E doc) path

let registered map at : Dom_html.element Js.t option =
  Js.Optdef.to_option (Js.Unsafe.meth_call map "get" [|Js.Unsafe.inject (at_key at)|])

let drawn_for map at =
  match registered map at with
  | Some el when Js.to_bool (Js.Unsafe.get el "isConnected") -> Some el
  | _ -> None

(* The element of the node at [path] in [doc], as it's drawn, and the
   comment on its line, if it's a chain's row *)
let element_at doc path = Option.bind (at_of doc path) (drawn_for !elements)
let comment_at doc path = Option.bind (at_of doc path) (drawn_for !comments)

(* The row at [path] in [doc], as it's drawn, and how it's laid out *)
let row_at doc path =
  Option.bind (element_at doc path) (fun (el : Dom_html.element Js.t) ->
      let has name = Js.to_bool (el##.classList##contains (Js.string name)) in
      if has "row-down" then Some (el, `Down) else if has "row-across" then Some (el, `Across)
      else if has "row-last" then Some (el, `Last) else None)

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
let keep_drawn all =
  let map = Js.Unsafe.new_obj Js.Unsafe.global##._Map [||] in
  let rec go (d : drawn_node) =
    Option.iter (fun key ->
        ignore (Js.Unsafe.meth_call map "set" [|key; Js.Unsafe.inject (d :: candidates map key)|]))
      (identity d.fragment);
    List.iter go d.parts_of
  in
  List.iter go all;
  drawn_before := map


(* A chain's line's comment, on a line before it, is the row's, so it's
   picked out with it, as it's selected or the pointer's over either, and
   clicking it selects the row *)
let link_comment st (comment : Dom_html.element Js.t) (row : Dom_html.element Js.t) =
  comment##.classList##add (Js.string "node");
  on_click st comment;
  let hover (el : Dom_html.element Js.t) (other : Dom_html.element Js.t) =
    el##.onmouseover := Dom_html.handler (fun _ -> other##.classList##add (Js.string "hover"); Js._true);
    el##.onmouseout := Dom_html.handler (fun _ -> other##.classList##remove (Js.string "hover"); Js._true)
  in
  hover comment row;
  hover row comment

(* Draws a node as it's written: what checking and running the program find
   is drawn on it once they're found. A chain is drawn as its rows, a line
   each, and then its last expression, each row with its construct's
   keywords. *)
let rec render ?into st ctx how at path (node : tree) : Dom.node Js.t =
  match (replacing st) with
  | Some r when not r.comment && (match r.view with Whole -> r.path = path | Word {at = Into at; _} -> at = path | _ -> false) ->
    ctx.placed <- true;
    begin match how.keywords with
      (* A line's text is from its keyword, and what's after it is still shown *)
      | Some (_, after) ->
        let span = Dom_html.createSpan doc in
        Dom.appendChild span st.typing;
        Dom.appendChild span (code after);
        (span :> Dom.node Js.t)
      | None -> (st.typing :> Dom.node Js.t)
    end
  | _ ->
    let block = is_block node in
    (* Inline, even for blocks, whose lines are divs within. Drawn [into] the
       element it was drawn as before, if it's given. *)
    let el = match into with Some el -> el | None -> Dom_html.createSpan doc in
    (* What's selected is marked once the program's drawn *)
    (* A row is laid out down, on a line of its own, or across. A chain's
       last expression is a row that stays last. *)
    let row =
      match node with
      | Entry _ | Clause _ | Binding _ | Bound _ | Declaration _ | Acc _ -> [if how.down then "row-down" else "row-across"]
      | _ when how.last -> ["row-last"]
      | _ when how.item -> ["row-across"]
      | _ -> []
    in
    el##.className := Js.string (String.concat " " (["node"; "form-" ^ form untyped node] @ row));
    set_at el at;
    register el at;
    (* The problems on its lines are told under them *)
    if block then Js.Unsafe.set el "muBlock" Js._true;
    on_click st el;
    let line = ref (el :> Dom.node Js.t) and indented = ref false in
    (* Whether the last thing drawn is a block, so what's after it is on a
       line of its own *)
    let after_block = ref false in
    (* A line, after [lead], like a comment, which is a line before it, so
       the line's text is what it starts with, which is what a line that's
       too long wraps from *)
    let new_line ?lead indent =
      indented := indent;
      after_block := false;
      Option.iter (fun (lead : Dom_html.element Js.t) ->
          if indent then lead##.classList##add (Js.string "indent");
          Dom.appendChild el lead)
        lead;
      let div, code, _ = make_line ~indented:indent in
      Dom.appendChild el div;
      line := (code :> Dom.node Js.t)
    in
    (* What's after a block starts a line, as the block's lines do, where
       it would be drawn anyway, with this one's indent if it's on a line of
       this node's *)
    let resume () = if !after_block then new_line (!line != (el :> Dom.node Js.t) && !indented) in
    (* The text before a break, which is put on one side of it *)
    let put ?lead gap break =
      match break with
      | Some (Ends_line {indented = indent}) ->
        let gap = if !after_block then String.trim gap else trim_end gap in
        if gap <> "" then begin resume (); Dom.appendChild !line (code gap) end;
        new_line ?lead indent
      | Some (Starts_line {indented = indent}) ->
        new_line ?lead indent;
        Dom.appendChild !line (code (String.trim gap))
      | None ->
        let gap = if !after_block then trim_start gap else gap in
        if gap <> "" then begin resume (); Dom.appendChild !line (code gap) end;
        (* A comment within a line is a line, and what's after it starts
           one, both where they'd be drawn anyway *)
        if lead <> None then new_line ?lead (!line != (el :> Dom.node Js.t) && !indented)
    in
    let passed_on = ref false in
    if chained untyped node then begin
      (* Its rows, by path: the first child of each construct in it, with
         the construct's keywords, and then the second child of the last *)
      let rec rows rel (link : tree) =
        match children untyped link, parts ~comments:false untyped link with
        | [_; rest], [Text before; Part _; Text after; Part _] ->
          (rel @ [0], Some (before, trim_end after))
          :: if chained untyped rest then rows (rel @ [1]) rest else [rel @ [1], None]
        | _ -> invalid_arg "rows"
      in
      (* Each row's line, and the comment before it, kept from the drawing it's
         drawn into, if its row's drawn as it was *)
      let before : row_drawn list =
        match into with
        | Some old -> Js.Optdef.get (Js.Unsafe.get old "muRows") (fun () -> [])
        | None -> []
      in
      let rows =
        List.map (fun (rel, keywords) ->
            let p = path @ rel and last = keywords = None in
            let link = List.take (List.length rel - 1) rel in
            let child = get untyped node rel in
            let link_at = match get untyped node link with E e -> {node = e.loc; up = 0; below = []} | _ -> at in
            let child_at = at_child link_at (if last then 1 else 0) child in
            (* The comment on the rest of the chain is its first row's, and
               the chain's own is drawn with what it's in *)
            let commented =
              if last then Some (p, child)
              else if link = [] then None
              else Option.map (fun n -> path @ link, n) (find untyped node link)
            in
            let comment = match commented with Some (_, E e) -> e.comment | _ -> None in
            let writing = match commented, (replacing st) with Some (q, _), Some r -> r.comment && r.path = q | _ -> false in
            let trailing = if last && ends_block child then (passed_on := true; how.trailing) else None in
            let how = {plainly with sugared = Some false; keywords; down = true; last; trailing} in
            let row = draw_part st ctx how child_at p child in
            let typed = writing || typed_after st p || row == (st.typing :> Dom.node Js.t) in
            after_block := ends_block child;
            match List.find_opt (fun u -> u.row_el == row && u.row_comment = comment && not u.row_typed && not typed) before with
            | Some u -> line := u.row_code; u
            | None ->
              let lead = Option.bind commented (fun (q, n) -> comment_part st ctx q n) in
              Option.iter (fun el -> set_at el child_at; register_comment el child_at) lead;
              let div, code, _ = make_line ~indented:false in
              Dom.appendChild code row;
              Option.iter (fun lead -> Option.iter (link_comment st lead) (registered !elements child_at)) lead;
              if typed_after st p then begin
                ctx.placed <- true;
                Dom.appendChild code (text " ");
                Dom.appendChild code st.typing
              end;
              line := (code :> Dom.node Js.t);
              {row_el = row; row_comment = comment; row_typed = typed; row_code = (code :> Dom.node Js.t);
               row_nodes = List.map (fun (l : Dom_html.element Js.t) -> (l :> Dom.node Js.t)) (Option.to_list lead @ [div])})
          (rows [] node)
      in
      Js.Unsafe.set el "muRows" rows;
      let wanted = List.concat_map (fun u -> u.row_nodes) rows in
      match into with
      | Some _ -> reconcile (el :> Dom.node Js.t) wanted
      | None -> List.iter (Dom.appendChild el) wanted
    end
    else begin
      let breaks =
        List.mapi (fun i child -> if block then line_break node i child else None) (children untyped node)
      in
      (* Brackets go on their own lines only when what's between them does *)
      let bracketed = List.exists Option.is_some breaks && closing_break node <> None in
      let gap = Buffer.create 16 in
      let take () = let g = Buffer.contents gap in Buffer.clear gap; g in
      let drawn = parts ?sugared:how.sugared ~comments:false ~imports:(imports_shown ()) untyped node in
      (* A line's keywords, which are drawn with it *)
      let drawn = match how.keywords with Some (before, after) -> Text before :: drawn @ [Text after] | None -> drawn in
      let drawn = parenthesized st path drawn in
      let rec go i = function
        | [] -> ()
        | Text t :: rest -> Buffer.add_string gap t; go i rest
        | Part child :: rest ->
            let g = take () in
            let p = path @ [i] in
            (* What separates it from the next, like a comma, goes after its
               closing bracket, if it ends with one on a line of its own, as
               does what's after this node, if it ends with it *)
            let trailing, rest =
              match rest with
              | Text t :: (Part _ :: _ as rest) when block && ends_block child && not (typed_after st p) ->
                Some (trim_end t), rest
              | [] when how.trailing <> None && ends_block child && not (typed_after st p) ->
                passed_on := true;
                how.trailing, rest
              | _ -> None, rest
            in
            (* A comment goes before the separator of a line it starts, and
               before the value shown beside the line it's on. An entry's or
               item's value's comment goes before it, and the name with it. *)
            let lead, comment_drawn =
              match child with
              | Entry (_, x) -> comment_part st ctx (p @ [0]) x, true
              | _ when how.comment_drawn && i = 0 -> None, false
              | _ -> comment_part st ctx p child, false
            in
            let child_at = at_child at i child in
            (* The comment on a chain is its first row's *)
            let first_row = if chained untyped child then Some (at_child child_at 0 (List.hd (children untyped child))) else None in
            Option.iter (fun el -> Option.iter (fun at -> set_at el at; register_comment el at) first_row) lead;
            put ?lead g (List.nth breaks i);
            let down = match child with Binding _ | Bound _ | Declaration _ -> true | Acc _ -> false | _ -> block in
            resume ();
            let item =
              match form untyped node with
              | "tuple" -> true
              | "apply" -> i > 0
              | "fun" -> i < List.length (children untyped node) - 1
              | _ -> false
            in
            let how = {plainly with sugared = Some (shows_sugar untyped node i); down; item; comment_drawn; trailing} in
            Dom.appendChild !line (draw_part st ctx how child_at p child);
            Option.iter (fun lead -> Option.iter (fun at -> Option.iter (link_comment st lead) (registered !elements at)) first_row) lead;
            (* What's being typed after what it ends *)
            if typed_after st p then begin
              ctx.placed <- true;
              Dom.appendChild !line (text " ");
              Dom.appendChild !line st.typing
            end;
            after_block := ends_block child && trailing = None;
            go (i + 1) rest
      in
      go 0 drawn;
      let g = take () in
      if bracketed then put (String.trim g) (closing_break node)
      (* What's after a block it ends with, like `in`, is level with its start *)
      else if !after_block && String.trim g <> "" then begin new_line false; put (String.trim g) None end
      else put g None;
    end;
    if not !passed_on then Option.iter (fun t -> Dom.appendChild !line (code t)) how.trailing;
    (el :> Dom.node Js.t)

(* A node's part, at [p]: drawn again from what was drawn of the same part
   before, if it can be, or else anew. What was drawn where text is being
   typed can't be used again. *)
and draw_part st ctx how at p child =
  let settled = not (List.exists (fun u -> is_prefix p u) ctx.unsettled) in
  let key = identity child in
  let usable (d : drawn_node) = d.reusable && same_fragment d.fragment child && d.how = how in
  let found =
    if not settled then None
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
      d
    | None ->
      let parts = ctx.parts in
      ctx.parts <- [];
      let dom = render st ctx how at p child in
      let d = {fragment = child; how; dom; parts_of = ctx.parts; reusable = settled} in
      ctx.parts <- parts;
      d
  in
  ctx.parts <- d :: ctx.parts;
  d.dom

(* Where the text in the browser is within all the text typed, as it was
   last put there, which it's typed into until it's drawn again *)
let area_span = ref (0, 0)

let read_text st (r : replacing) =
  (* The text and selection in the browser, of the word being typed, or all
     of the text *)
  let start, stop = !area_span in
  let text = Js.Opt.case st.area##.textContent (fun () -> "") Js.to_string in
  let length = String.length text in
  area_span := (start, start + length);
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
  area_span := (first, last);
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
  match !tab with
  | Source_tab -> ()
  | Value_tab ->
    let ev = a.evaluation in
    (* The value, or until there's one, the type, laid out in the pane *)
    let typed () =
      if Type.is_error (Type.prune a.program.ty) then note "The program's type isn't known."
      else begin
        let text, parts, groups = List.hd (Type.show_all_parts [a.program.ty]) in
        ignore (draw_parts st (add "type") (after_text ": " {(plain text) with parts; groups}))
      end
    in
    begin match ev.outside with
      | Some shown -> let el = add "shown" in ignore (draw_parts st el (called ev shown))
      | None when ev.rest <> None -> typed (); Dom.appendChild (add "note pending") (text "Evaluating")
      | None -> typed (); note "The program has no value."
    end;
    match List.length a.problems with
    | 0 -> ()
    | 1 -> note "The program has a type error, which the source shows."
    | n -> note (Printf.sprintf "The program has %d type errors, which the source shows." n)

(* Work for the program as it is, done a slice at a time, so the browser
   takes input in between: what's left of it, if any, whose place other work
   started takes *)
let work : (unit -> unit Runtime.result) option ref = ref None
let started = ref 0
let scheduled = ref false

let rec work_on () =
  scheduled := false;
  match !work with
  | None -> ()
  | Some rest ->
    let mine = !started and deadline = now () +. slice in
    let rec go rest =
      match rest () with
      | Runtime.Done () -> if !started = mine then work := None
      | Paused _ when !started <> mine -> ()
      | Paused rest when now () >= deadline -> work := Some rest; schedule ()
      | Paused rest -> go rest
    in
    go rest

and schedule () = if not !scheduled then begin scheduled := true; soon work_on end

let start_work rest = incr started; work := Some rest; schedule ()

(* All of the work left, done now *)
let finish_work () =
  let rec go () =
    match !work with
    | None -> ()
    | Some rest ->
      let mine = !started in
      begin match rest () with
        | Runtime.Done () -> if !started = mine then work := None
        | Paused rest -> if !started = mine then work := Some rest
      end;
      go ()
  in
  go ()

(* Whether slots are the same, with their functions' types the same ones *)
let same_slots =
  List.equal (fun (p, (s, n)) (q, (t, m)) ->
      same_path p q && n = m
      && match s, t with
      | Value, Value -> true
      | Call c, Call c' -> c.key = c'.key && Option.equal same_path c.returns c'.returns && c.ty == c'.ty && c.arity = c'.arity
      | _ -> false)

(* The index of the program open, kept while it's the same *)
let index_of =
  let last = ref None in
  fun doc ->
    match !last with
    | Some (d, index) when d == doc -> index
    | _ -> let index = index_tree (E doc) in last := Some (doc, index); index

(* Checks [doc] a line at a time, and gives [k] what's found, with its
   evaluation set up to run *)
let checking doc k =
  Runtime.Paused (fun () ->
  let index = index_of doc in
  Paused (fun () ->
  let scope = linked doc in
  let holes = ref [] in
  let rec go = function
    | Type.Checking rest -> Runtime.Paused (fun () -> go (timed "check" rest))
    | Checked (program, errors) ->
      let warnings, problems = List.partition (fun (_, problem) -> is_warning problem) errors in
      let described problems = placed index (List.map (fun (id, problem) -> id, Type.describe problem) problems) in
      let evaluate () = timed "evaluation setup" (fun () -> evaluation scope doc index program (List.map fst errors)) in
      let holes = placed index !holes and problems = described problems in
      let warnings = described warnings @ placed index (import_warnings doc) in
      Paused (fun () -> k {of_doc = doc; index; program; holes; problems; warnings; evaluation = evaluate (); evaluate})
  in
  Paused (fun () ->
      go (timed "check" (fun () ->
          check_steps ~vars:scope.vars doc ~holes:(fun id vars _ expected -> holes := (id, (vars, expected)) :: !holes))))))

(* Takes away the menus drawn, and the anchors made for them alone, from
   elements that may be drawn again *)
let clear_menus () =
  let menus = doc##querySelectorAll (Js.string ".menu") in
  for i = 0 to menus##.length - 1 do
    Js.Opt.iter (menus##item i) (fun m ->
        Js.Opt.iter m##.parentNode (fun parent ->
            let parent : Dom_html.element Js.t = Js.Unsafe.coerce parent in
            if Js.to_bool (parent##.classList##contains (Js.string "for-menu")) then
              Js.Opt.iter parent##.parentNode (fun outer -> Dom.removeChild outer parent)
            else Dom.removeChild parent m))
  done

(* The menu of notations, under the literal it's for, from its start *)
let draw_menu st (editor : Dom_html.element Js.t) =
  match st.mode with
  | Choosing m when m.where = st.cursor && literal_at st m.where <> None ->
    Js.Opt.iter (editor##querySelector (Js.string ".node.selected")) (fun node ->
        let around = anchor () in
        around##.classList##add (Js.string "for-menu");
        Dom.insertBefore node around node##.firstChild;
        let el = Dom_html.createDiv doc in
        el##.className := Js.string "menu";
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
        Dom.appendChild around el)
  | Choosing _ -> select st
  | _ -> ()

(* The element [selector] finds nearest [el], [el] included *)
let closest (el : Dom_html.element Js.t) selector : Dom_html.element Js.t option =
  Js.Opt.to_option (Js.Unsafe.meth_call el "closest" [|Js.Unsafe.inject (Js.string selector)|])

(* Where the values of the line an element starts on go *)
let values_of (el : Dom_html.element Js.t) =
  Option.bind (closest el ".line") (fun line -> Js.Opt.to_option (Js.Opt.bind line##.firstChild Dom_html.CoerceTo.element))

(* Takes what [selector] finds in the editor out of it *)
let remove_all selector =
  let found = (Dom_html.getElementById "editor")##querySelectorAll (Js.string selector) in
  for i = 0 to found##.length - 1 do
    Js.Opt.iter (found##item i) (fun el -> Js.Opt.iter el##.parentNode (fun parent -> Dom.removeChild parent el))
  done

(* A problem with a node, drawn under the line the node's on: before the
   next line of the block it's in, or at the block's end, after those
   there already. The block's the nearest one around it, not itself, since
   a block's own lines are within it. *)
let tell ?cursor (el : Dom_html.element Js.t) notice =
  let editor = (Dom_html.getElementById "editor" :> Dom.node Js.t) in
  let is_block (n : Dom.node Js.t) = n == editor || Js.Optdef.test (Js.Unsafe.get n "muBlock") in
  (* The block, and what's in it that has [el] in it *)
  let rec up (child : Dom.node Js.t) =
    Js.Opt.case child##.parentNode (fun () -> None) (fun parent ->
        if is_block parent then Some (parent, child) else up parent)
  in
  Option.iter (fun ((block : Dom.node Js.t), (child : Dom.node Js.t)) ->
      let starts_line (n : Dom.node Js.t) =
        match Dom_html.CoerceTo.element n |> Js.Opt.to_option with
        | Some e -> Js.to_bool (e##.classList##contains (Js.string "line")) || Js.to_bool (e##.classList##contains (Js.string "comment"))
        | None -> false
      in
      let rec next (n : Dom.node Js.t Js.opt) =
        Js.Opt.case n (fun () -> None) (fun n -> if starts_line n then Some n else next n##.nextSibling)
      in
      let indented =
        match Dom_html.CoerceTo.element child |> Js.Opt.to_option with
        | Some e -> Js.to_bool (e##.classList##contains (Js.string "line")) && Js.to_bool (e##.classList##contains (Js.string "indent"))
        | None -> false
      in
      let problem = problem_block ?cursor ~indented notice in
      match next child##.nextSibling with
      | Some line -> Dom.insertBefore block problem (Js.some line)
      | None -> Dom.appendChild block problem)
    (up (el :> Dom.node Js.t))

(* Takes the classes [names] off what has them in the editor, of what
   [kind] selects *)
let unmark ?(kind = "") names =
  let marked = (Dom_html.getElementById "editor")##querySelectorAll
      (Js.string (String.concat ", " (List.map (fun name -> kind ^ "." ^ name) names))) in
  for i = 0 to marked##.length - 1 do
    Js.Opt.iter (marked##item i) (fun el -> List.iter (fun name -> el##.classList##remove (Js.string name)) names)
  done

(* Lines where `o` and `O` insert rows, before and after the selected rows:
   on either side of them if rows go across, or above and below them if they
   go down. Nothing goes after a chain's last expression. A chain's row
   starts at the comment on its line, which goes with it. They're classes,
   which CSS draws. *)

let draw_row_marks st ctx =
  unmark ["mark-above"; "mark-below"; "mark-start"; "mark-end"];
  let mark (el : Dom_html.element Js.t) name = el##.classList##add (Js.string name) in
  let rows = List.filter_map (fun path -> Option.map (fun row -> path, row) (row_at st.doc path)) ctx.selected in
  match rows, List.rev rows with
  | (_, (first, `Across)) :: _, (_, (last, _)) :: _ ->
    mark first "mark-start";
    mark last "mark-end"
  | (path, (first, _)) :: _, (_, (last, kind)) :: _ ->
    (* Above the line it starts, or the comment on that *)
    begin match comment_at st.doc path with
      | Some comment -> mark comment "mark-above"
      | None ->
        Js.Opt.iter (Js.Unsafe.meth_call first "closest" [|Js.Unsafe.inject (Js.string ".line")|])
          (fun line -> mark line "mark-above")
    end;
    if kind <> `Last then
      Js.Opt.iter (Js.Unsafe.meth_call last "closest" [|Js.Unsafe.inject (Js.string ".line")|])
        (fun line -> mark line "mark-below")
  | _ -> ()

(* The completions matching what's typed in place of a node, as a menu under
   it, in its [anchor], with the one picked out highlighted, and how many
   more there are *)
let draw_completions (anchor : Dom_html.element Js.t) (p : prompt) options choose =
  match options with
  | [] -> ()
  | options ->
    let el = Dom_html.createDiv doc in
    el##.className := Js.string "menu completions";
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
    Dom.appendChild anchor el

(* What can be chosen for a call's arguments, under the input they're typed
   in, in place of what was *)
let () =
  draw_argument_completions := fun st ->
    let old = doc##querySelectorAll (Js.string ".menu.completions") in
    for i = 0 to old##.length - 1 do
      Js.Opt.iter (old##item i) (fun m -> Js.Opt.iter m##.parentNode (fun parent -> Dom.removeChild parent m))
    done;
    Option.iter (fun (key, a) ->
        Option.iter (fun (input : Dom_html.inputElement Js.t) ->
            draw_completions (anchor_of input) a.typed (matching a.typed) (fun c ->
                choose_completion a.typed c;
                input##.value := Js.string a.typed.text;
                input##setSelectionRange a.typed.anchor a.typed.caret;
                argument_completions a;
                Hashtbl.replace inputs key a.typed.text;
                arguments_changed ()))
          (Hashtbl.find_opt argument_inputs key))
      st.arguments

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


(* Marks the rows selected, and the comments on their lines, and the
   cursor's row the most *)
let mark_selection st ctx =
  unmark ~kind:".node" ["selected"; "with-cursor"];
  List.iter (fun path ->
      let mark (el : Dom_html.element Js.t) =
        el##.classList##add (Js.string "selected");
        if path <> st.cursor then el##.classList##add (Js.string "with-cursor")
      in
      Option.iter mark (element_at st.doc path);
      Option.iter mark (comment_at st.doc path))
    ctx.selected

(* What the program was last drawn whole with, and where the cursor was,
   as last drawn *)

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
  (* The prelude's comments are a line each, which wraps as text does *)
  let rec unwrap (e : expr) : expr =
    {e with expr = Expr.map unwrap Fun.id e.expr; comment = Option.map (String.map (function '\n' -> ' ' | c -> c)) e.comment}
  in
  try (if target = In_prelude then unwrap else Fun.id) (strip (Parsing.parse source)), ""
  with Parsing.Syntax_error {pos; msg; _} ->
    hole_expr (), "The program saved before doesn't read (" ^ Parsing.describe source pos msg ^ "), so here it is:\n" ^ source

(* Each program opened, as it was left, while the page is open, so going
   back to one keeps its undo, and where it was selected *)
type session = {left_doc : expr; left_undo : expr list; left_cursor : path}

let sessions : (string, session) Hashtbl.t = Hashtbl.create 8

(* Opens a program, leaving the one that's open *)
let switch st target =
  deselect st;
  Hashtbl.replace sessions (key_of !opened) {left_doc = st.doc; left_undo = st.undo; left_cursor = st.cursor};
  let doc, undo, cursor, message =
    match Hashtbl.find_opt sessions (key_of target) with
    | Some {left_doc; left_undo; left_cursor} -> left_doc, left_undo, left_cursor, ""
    | None -> let doc, message = read_program target in doc, [], [], message
  in
  opened := target;
  forget_drawn ();
  set_item open_key (key_of target);
  st.doc <- doc;
  st.undo <- undo;
  st.cursor <- cursor;
  st.arguments <- None;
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
        (List.find_opt (fun (c : commit) -> List.exists (fun f -> f.file = hash) c.files) (log ()))
    in
    begin match versions_of hash with
      | ({of_file = e; _} as v) :: _ ->
        set_item (work_key e.file_id) (view files hash);
        Hashtbl.remove sessions (key_of (In_tree e.file_id));
        switch st (In_tree e.file_id);
        if v.number < v.count then
          st.message <- Printf.sprintf "%s is as it was at v%d, until it's committed" e.called v.number
      | [] -> ignore (new_scratch st ~name:"copy" (view files hash))
    end
  | In_prelude -> ignore (new_scratch st ~name:"prelude" (source_of !opened))
  | In_tree _ | In_scratch _ -> ()

(* Commits the project, with what it's for, if that's given *)
let commit_project st =
  Option.iter (leave st) (replacing st);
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
  Hashtbl.filter_map_inplace (fun _ s -> Some {s with left_doc = map_imports fix s.left_doc}) sessions;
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
            !redraw ()
          end;
          Js._true);
      open_button##.ondblclick := Dom_html.handler (fun _ -> on_open (); !redraw (); Js._true);
      Dom.appendChild item open_button;
      let action classes glyph (label, act) =
        let b = button ~classes glyph in
        b##.title := Js.string label;
        b##setAttribute (Js.string "aria-label") (Js.string label);
        b##.onclick := Dom_html.handler (fun _ ->
            if act () then !redraw ();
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
        List.iter (fun {name; file; _} ->
            item history_list ~classes:"version" ~hint:("File " ^ short file) ~is_open:(!opened = In_file file)
              ~name ~detail:(short file) ~renamed:false ~on_open:(fun () -> switch st (In_file file))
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
    b##.onclick := Dom_html.handler (fun _ -> act (); !redraw (); Js._true);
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
      let name = match versions_of hash with v :: _ -> version_name v | [] -> "File" in
      add (span "title" name);
      add (span "hash" (short hash));
      add (span "state" "File, which can't change");
      begin match versions_of hash with
        | v :: _ ->
          if v.number < v.count then add (span "state" (Printf.sprintf "v%d of %d" v.number v.count));
          action ("Restore it to " ^ v.of_file.called) ~title:"e" (fun () -> restore st)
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

(* The programs, drawn again only once what they show has changed *)
let sidebar_drawn = ref None

let draw_sidebar st =
  let shows = !revision, !opened, !renaming, !expanded in
  if !sidebar_drawn <> Some shows then begin
    sidebar_drawn := Some shows;
    draw_programs st
  end

(* Scrolls the selected node into view, as little as it takes, and then
   the comment on its line, which is above it *)
let show_cursor st =
  match !last_drawn with
  | Some {ctx; _} when shows_cursor st && !tab = Source_tab ->
    let show (el : Dom_html.element Js.t) =
      ignore (Js.Unsafe.meth_call el "scrollIntoView"
                [|Js.Unsafe.obj [|"block", Js.Unsafe.inject (Js.string "nearest");
                                  "inline", Js.Unsafe.inject (Js.string "nearest")|]|])
    in
    Option.iter show (element_at st.doc st.cursor);
    Option.iter show (comment_at st.doc st.cursor)
  | _ -> ()

(* Paths in the order of what they're of in the program *)
let compare_paths = List.compare Int.compare

(* The slots placed by the last drawing on the program of what's found of it *)
let slots_placed = ref 0

(* What's told only of the selected node, if the program's been checked as
   it's drawn: its warnings, under its line, and a literal's inferred
   notation, after it *)
let decorate_cursor st ctx =
  remove_all ".problem.cursor";
  remove_all ".inferred";
  match ctx.analysed with
  | Some a when a.of_doc == st.doc && shows_cursor st ->
    Option.iter (fun (el : Dom_html.element Js.t) ->
        List.iter (fun (path, message) -> if path = st.cursor then tell ~cursor:true el {message; warning = true})
          a.warnings;
        Option.iter (fun node ->
            Option.iter (fun (name, fields) ->
                let span = Dom_html.createSpan doc in
                span##.className := Js.string "inferred";
                Dom.appendChild span (text (" using " ^ String.concat "." (name :: fields)));
                Dom.appendChild el span)
              (inferred st st.cursor node))
          (find typed (E a.program) st.cursor))
      (element_at st.doc st.cursor)
  | _ -> ()

(* Fills the slots of [views] a step each, and then goes on to [next] *)
let rec filling st ctx ev views next () =
  match views with
  | [] -> next ()
  | (path, view) :: rest ->
    (* Inputs for arguments in values are taken out and put back *)
    let focused = focused_arguments () in
    st.drawing <- true;
    Fun.protect ~finally:(fun () -> st.drawing <- false) (fun () ->
        fill_slot st ctx ev path view;
        refocus focused);
    Runtime.Paused (filling st ctx ev rest next)

(* What checking and running the program find, drawn on it as it's drawn,
   in steps: its problems, on their nodes and under the lines they're on,
   and its slots, beside them, and then what's in them. What was drawn on it
   before goes. *)
let annotating st ctx (a : analysis) () =
  let ev = a.evaluation in
  ctx.analysed <- Some a;
  unmark ~kind:".node" ["error"; "warning"];
  remove_all ".problem";
  (* A node's element, or a link of a chain's row's, since what's wrong with
     a link, like an alias's annotation, is its line's, or if it has none,
     the nearest one it's within *)
  let row path =
    match find untyped (E a.of_doc) path with
    | Some node when chained untyped node -> path @ [0]
    | _ -> path
  in
  let rec element path =
    match element_at a.of_doc path, split path with
    | Some el, _ -> Some el
    | None, Some (up, _) -> element up
    | None, None -> None
  in
  let element path = element (row path) in
  let by_path l = List.stable_sort (fun (p, _) (q, _) -> compare_paths p q) l in
  (* Each once, as a node told the same twice, like an unknown type used
     twice in an alias, can't tell which is which *)
  let problems =
    List.fold_left (fun seen (path, message) ->
        if List.exists (fun (q, m) -> same_path q path && String.equal m message) seen then seen else (path, message) :: seen)
      [] (a.problems @ ev.problems)
    |> List.rev
  in
  let mark name (path, _) =
    Option.iter (fun (el : Dom_html.element Js.t) -> el##.classList##add (Js.string name)) (element_at a.of_doc (row path))
  in
  List.iter (mark "error") problems;
  List.iter (fun (path, _ as w) -> if not (List.mem_assoc path problems) then mark "warning" w) a.warnings;
  List.iter (fun (path, message) -> Option.iter (fun el -> tell el {message; warning = false}) (element path)) (by_path problems);
  (* Each slot goes with the line its node starts on, in order, and is the
     one it was if its node's drawn as it was, which stays where it is if
     it's there already, so an input for arguments in it stays focused *)
  let focused = focused_arguments () in
  incr slots_placed;
  ctx.slot_views <- [];
  Paths.reset ctx.slot_lines;
  Paths.reset ctx.slot_shown;
  Paths.reset ctx.slot_parts;
  List.iter (fun (path, ((slot, depth) as kind)) ->
      Option.iter (fun (node : Dom_html.element Js.t) ->
          Option.iter (fun (values : Dom_html.element Js.t) ->
              let call = match slot with Call _ -> true | Value -> false in
              let kept : (bool * int * Dom_html.element Js.t) Js.Optdef.t = Js.Unsafe.get node "muSlot" in
              let outer =
                match Js.Optdef.to_option kept with
                | Some (c, d, outer) when c = call && d = depth -> outer
                | _ ->
                  let outer = slot_element (Js.Unsafe.get node "muAt") kind in
                  Js.Unsafe.set node "muSlot" (call, depth, outer);
                  outer
              in
              Js.Unsafe.set outer "muPlaced" !slots_placed;
              let before : Dom.node Js.t Js.opt =
                if Js.Unsafe.get values "muPlaced" = !slots_placed then Js.Unsafe.get values "muLast" else Js.null
              in
              let next = Js.Opt.case before (fun () -> values##.firstChild) (fun b -> b##.nextSibling) in
              if not (Js.Opt.case next (fun () -> false) (fun n -> n == (outer :> Dom.node Js.t))) then
                Dom.insertBefore values outer next;
              Js.Unsafe.set values "muPlaced" !slots_placed;
              Js.Unsafe.set values "muLast" (Js.some (outer :> Dom.node Js.t));
              ctx.slot_views <- (path, {outer; showing = Js.Unsafe.get outer "muShowing"}) :: ctx.slot_views;
              Paths.replace ctx.slot_lines path (values :> Dom.node Js.t))
            (values_of node))
        (element_at a.of_doc path))
    (by_path ev.slots);
  let unplaced = (Dom_html.getElementById "editor")##querySelectorAll (Js.string ".slot") in
  for i = unplaced##.length - 1 downto 0 do
    Js.Opt.iter (unplaced##item i) (fun el ->
        if Js.Unsafe.get el "muPlaced" <> !slots_placed then
          Js.Opt.iter el##.parentNode (fun parent -> Dom.removeChild parent el))
  done;
  (* What a call returns is shown in its slot if its body's last expression
     is on the same line *)
  let line_of path = Paths.find_opt ctx.slot_lines path in
  let same_line p q = match line_of p, line_of q with Some a, Some b -> a == b | _ -> false in
  ctx.merged <- List.filter_map (fun (path, (slot, _)) ->
      match slot with
      | Call {returns = Some r; _} when same_line path r -> Some r
      | _ -> None)
      ev.slots;
  List.iter (fun r ->
      match assoc slots_index r ev.slots, List.assoc_opt r ctx.slot_views with
      | Some (Call _, _), Some view ->
        let call = List.find_map (fun (path, (slot, _)) ->
            match slot with Call {returns = Some r'; _} when r' = r -> Some path | _ -> None)
            ev.slots
        in
        Option.iter (fun path ->
            Option.iter (fun parent ->
                if not (Js.Opt.case view.outer##.parentNode (fun () -> false) (fun p -> p == (parent.outer :> Dom.node Js.t)))
                then Dom.appendChild parent.outer view.outer)
              (List.assoc_opt path ctx.slot_views))
          call
      | _ -> ())
    ctx.merged;
  refocus focused;
  (* The type of a function's body not called, on a line where something's
     shown already, is the output of that one's type, so it isn't shown
     again *)
  let covered = ref [] and shown_on = ref [] in
  List.iter (fun (path, {outer = el; _}) ->
      el##.classList##remove (Js.string "covered");
      match line_of path with
      | Some line when is_static ev path && List.exists (fun l -> l == line) !shown_on ->
        el##.classList##add (Js.string "covered");
        covered := path :: !covered
      | Some line -> shown_on := line :: !shown_on
      | None -> ())
    (List.rev ctx.slot_views);
  let hidden = !covered @ ctx.merged @ ev.unshown in
  (* The types are named by those shown *)
  type_items ~hidden a.program (fun items ->
  ev.types <- List.map (fun (path, (_, items)) -> path, items) items;
  Paused (filling st ctx ev ctx.slot_views (fun () ->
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
        (Paths.find_opt ctx.slot_shown path))
    (picked st);
  draw_result st a;
  (* What can be chosen to type, from what the program's checked to need
     at its hole *)
  begin match (replacing st) with
  | Some r when not r.comment ->
    refresh_completions st a.holes r;
    Js.Opt.iter (st.typing##querySelector (Js.string ".menu.completions")) (fun m ->
        Js.Opt.iter m##.parentNode (fun parent -> Dom.removeChild parent m));
    draw_completions st.typing r.prompt (options r) (fun c ->
        read_text st r;
        choose_completion r.prompt c;
        relive st r;
        !redraw ())
  | _ -> ()
  end;
  decorate_cursor st ctx;
  Done ())))

(* Until the program's checked as it is, the slots beside the nodes drawn as
   they were, with what was found before *)
let keep_slots () =
  let nodes = (Dom_html.getElementById "editor")##querySelectorAll (Js.string ".node") in
  for i = 0 to nodes##.length - 1 do
    Js.Opt.iter (nodes##item i) (fun node ->
        let kept : (bool * int * Dom_html.element Js.t) Js.Optdef.t = Js.Unsafe.get node "muSlot" in
        Js.Optdef.iter kept (fun (_, _, outer) ->
            if Js.Unsafe.get outer "muPlaced" = !slots_placed then
              Option.iter (fun (values : Dom_html.element Js.t) ->
                  (* Where it is already, it stays, as moving it lays it out again *)
                  if not (Js.Opt.case outer##.parentNode (fun () -> false) (fun p -> p == (values :> Dom.node Js.t))) then
                    Dom.appendChild values outer)
                (values_of node)))
  done

(* The drawing of the program [a]'s of, if it's the one drawn *)
let drawing_of (a : analysis) =
  match !last_drawn with
  | Some d when d.of_doc == a.of_doc -> Some d
  | _ -> None

(* Evaluates the program a slice at a time, filling in values as they're
   found, and drawing what's found on it again if literals are found that
   their notations don't read *)
let rec evaluating st (a : analysis) () =
  let ev = a.evaluation in
  let problems = ev.problems and found = ev.found and calls = ev.calls and applied = ev.applied in
  run ev;
  let next () = if ev.rest = None then Runtime.Done () else Paused (evaluating st a) in
  match drawing_of a with
  | Some d when (match d.ctx.analysed with Some a' -> a' == a | None -> false) ->
    if ev.problems != problems then Runtime.after (annotating st d.ctx a ()) next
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
      Paused (filling st d.ctx ev (List.filter refill d.ctx.slot_views) (fun () ->
          if !tab = Value_tab then draw_result st a;
          next ()))
    end
  | _ -> next ()

(* What [a] finds drawn on the program, if it's the one drawn, and then the
   rest of it evaluated *)
let annotate_then st (a : analysis) =
  let next () = if a.evaluation.rest = None then Runtime.Done () else Paused (evaluating st a) in
  match drawing_of a with
  | Some d -> Runtime.after (annotating st d.ctx a ()) next
  | None -> next ()

(* Checks the program open, and then evaluates it, drawing what's found on
   it once a slice of evaluating it's done, so values found quickly are
   drawn with the rest *)
let analyse st =
  let doc = st.doc in
  start_work (fun () ->
      checking doc (fun a ->
          analysis := Some a;
          arguments_stale := false;
          Paused (fun () -> run a.evaluation; annotate_then st a)))

(* Evaluates the program again, with the arguments as they are now. If it
   has the same slots, only what's in them is drawn again. *)
let reevaluate st (a : analysis) =
  start_work (fun () ->
      let a = {a with evaluation = a.evaluate ()} in
      let ev = a.evaluation in
      analysis := Some a;
      arguments_stale := false;
      run ev;
      match drawing_of a with
      | Some ({ctx = {analysed = Some before; _}; _} as d)
        when same_slots ev.slots before.evaluation.slots && ev.problems = before.evaluation.problems ->
        (* Of the same program, with the same slots hidden *)
        ev.types <- before.evaluation.types;
        d.ctx.analysed <- Some a;
        Paused (filling st d.ctx ev d.ctx.slot_views (fun () ->
            if !tab = Value_tab then draw_result st a;
            if ev.rest = None then Done () else Paused (evaluating st a)))
      | _ -> annotate_then st a)

let rec draw st =
  if st.drawing then () else begin
    st.drawing <- true;
    let moved = match !last_drawn with Some d -> d.was_cursor <> st.cursor | None -> true in
    Fun.protect ~finally:(fun () -> st.drawing <- false) (fun () -> draw_now st);
    if moved then show_cursor st
  end

(* Drawing again only what's selected, if that's all that's changed since
   the program was last drawn whole, and evaluating it again if the
   arguments typed in have changed *)
and draw_now st =
  if continues_chain (E st.doc) st.cursor then begin
    st.cursor <- st.cursor @ [0];
    match st.mode with Selecting _ -> select st | _ -> ()
  end;
  match !last_drawn with
  | Some d
    when d.of_doc == st.doc && d.plain && (match st.mode with Replacing _ | Choosing _ -> false | _ -> true)
         && (picked st) = d.was_picked && !tab = d.was_tab ->
    if !arguments_stale then begin
      match !analysis with
      | Some a when a.of_doc == st.doc -> reevaluate st a
      | _ -> analyse st
    end;
    timed "draw selection" (fun () -> draw_selection st d)
  | _ -> draw_whole st

(* What's drawn again with the selection includes what's told only of the
   selected node, and what can be chosen for arguments, which focusing an
   input for them, or leaving it, changes *)
and draw_selection st d =
  d.ctx.selected <- (if shows_cursor st then selection st else []);
  mark_selection st d.ctx;
  draw_row_marks st d.ctx;
  decorate_cursor st d.ctx;
  !draw_argument_completions st;
  last_drawn := Some {d with was_cursor = st.cursor};
  (Dom_html.getElementById "output")##.textContent :=
    Js.some (Js.string (String.concat "\n" (List.filter (( <> ) "") [prelude_error; st.message])));
  draw_bar st;
  draw_sidebar st

(* The program drawn as it's written, at once, and what checking and running
   it find drawn on it, now if it's been checked as it is, and if not, once
   it has, with what was found before drawn until then *)
and draw_whole st = timed "draw" @@ fun () ->
  Option.iter Dom_html.clearTimeout !typing_pause;
  typing_pause := None;
  (* The tab shown: the source, or the whole program's type or value *)
  let source = !tab = Source_tab in
  (Dom_html.getElementById "program")##.hidden := Js.bool (not source);
  (Dom_html.getElementById "result")##.hidden := Js.bool source;
  let current = match !analysis with Some a when a.of_doc == st.doc -> Some a | _ -> None in
  (* What can be chosen to type where the input is, from what the program's
     checked to need at its hole *)
  Option.iter (fun (a : analysis) -> Option.iter (refresh_completions st a.holes) (replacing st)) current;
  let editor = Dom_html.getElementById "editor" in
  (* An input for arguments being typed in stays focused *)
  let focused = focused_arguments () in
  (* While what's drawn again is still in the page, to be found *)
  clear_menus ();
  let selected = if shows_cursor st then selection st else [] in
  let unsettled =
    match (replacing st) with
    | Some r -> r.path :: r.grouped @ (match r.view with Word {at = Into at | After at; _} -> [at] | Whole -> [])
    | None -> []
  in
  let ctx = {selected; unsettled; placed = false; parts = []; analysed = None; slot_views = [];
             slot_lines = Paths.create 64; slot_shown = Paths.create 64; slot_parts = Paths.create 64; merged = []} in
  let root = E st.doc in
  let comment = comment_part st ctx [] root in
  let at = {node = st.doc.loc; up = 0; below = []} in
  (* The comment on a chain is its first row's *)
  let first_row = if chained untyped root then Some (at_child at 0 (List.hd (children untyped root))) else None in
  Option.iter (fun el -> Option.iter (fun at -> set_at el at; register_comment el at) first_row) comment;
  (* A chain's drawn into what it was drawn as before, if it's alone on the
     program's first line, so the lines of its rows drawn as they were stay
     where they are, and aren't laid out again *)
  let before =
    match registered !elements at with
    | Some old
      when Js.to_bool (Js.Unsafe.get old "isConnected") && Js.Optdef.test (Js.Unsafe.get old "muRows")
           && first_row <> None && grouped st [] = 0 && not (typed_after st [])
           && not (match (replacing st) with Some r -> not r.comment && r.path = [] | None -> false) ->
      Option.bind (closest old ".line") (fun line ->
          if Js.Opt.case line##.parentNode (fun () -> false) (fun p -> p == (editor :> Dom.node Js.t))
          then Js.Opt.to_option (Js.Opt.map old##.parentNode (fun code -> old, line, code))
          else None)
    | _ -> None
  in
  (* The program's first line, which its other lines are within *)
  let div, first =
    match before with
    | Some (_, line, code) -> (line :> Dom.node Js.t), code
    | None ->
      editor##.innerHTML := Js.string "";
      let div, first, _ = make_line ~indented:false in
      (div :> Dom.node Js.t), (first :> Dom.node Js.t)
  in
  let around c = if grouped st [] > 0 then [code (String.make (grouped st []) c)] else [] in
  let drawn =
    timed "render" (fun () -> render ?into:(Option.map (fun (old, _, _) -> old) before) st ctx plainly at [] root)
  in
  Option.iter (fun comment -> Option.iter (fun at -> Option.iter (link_comment st comment) (registered !elements at)) first_row)
    comment;
  keep_drawn ctx.parts;
  let typed_after_root = typed_after st [] in
  if typed_after_root then ctx.placed <- true;
  reconcile first
    (around '(' @ [drawn] @ around ')'
     @ (if typed_after_root then [text " "; (st.typing :> Dom.node Js.t)] else [])
     @ (if (replacing st) <> None && not ctx.placed then [(st.typing :> Dom.node Js.t)] else []));
  reconcile (editor :> Dom.node Js.t) (List.map (fun (c : Dom_html.element Js.t) -> (c :> Dom.node Js.t)) (Option.to_list comment) @ [div]);
  let set id s = (Dom_html.getElementById id)##.textContent := Js.some (Js.string s) in
  (* Why the prelude didn't load, and what's happened in the editor *)
  set "output" (String.concat "\n" (List.filter (( <> ) "") [prelude_error; st.message]));
  show_source st;
  Option.iter (show_text st) (replacing st);
  draw_bar st;
  draw_sidebar st;
  last_drawn := Some {of_doc = st.doc; ctx; was_cursor = st.cursor; was_tab = !tab; was_picked = (picked st);
                      plain = (match st.mode with Replacing _ | Choosing _ -> false | _ -> true);
                      was_typed = Option.map (fun r -> placement r, r.grouped) (replacing st)};
  begin match current with
    | Some a when not !arguments_stale -> keep_slots (); start_work (fun () -> annotate_then st a)
    | Some a -> keep_slots (); reevaluate st a
    | None -> keep_slots (); analyse st
  end;
  mark_selection st ctx;
  draw_row_marks st ctx;
  decorate_cursor st ctx;
  draw_menu st editor;
  (* What can be chosen to type in place of a node, or for a call's arguments *)
  begin match (replacing st), st.arguments with
    | Some r, _ when not r.comment ->
      draw_completions st.typing r.prompt (options r) (fun c ->
          read_text st r;
          choose_completion r.prompt c;
          relive st r;
          !redraw ())
    | _, Some _ -> !draw_argument_completions st
    | _ -> ()
  end;
  refocus focused

(* What's typed, drawn as it's typed: only its completions, at once, and
   the rest, the program read with it, checked and run, once typing pauses,
   since doing that for each character is slow. The text's drawn already,
   where it's typed, and it's drawn again where it goes, as when a space
   makes it a word, once typing pauses too. *)
let draw_typed st (r : replacing) =
  match !last_drawn, !analysis with
  | Some {was_typed = Some (where, grouped); _}, Some a when not r.comment ->
    (* What can be chosen is found at the hole in the program as last
       checked, which is where the text is only if it hasn't moved since *)
    clear_menus ();
    if where = placement r && grouped = r.grouped then begin
      refresh_completions st a.holes r;
      draw_completions st.typing r.prompt (options r) (fun c ->
          read_text st r;
          choose_completion r.prompt c;
          relive st r;
          !redraw ())
    end;
    Option.iter Dom_html.clearTimeout !typing_pause;
    typing_pause := Some (Dom_html.setTimeout (fun () -> typing_pause := None; draw st) 150.)
  | _ -> draw st

let move st path = if find untyped (root st) path <> None then st.cursor <- path

(* Keys while a part of what's shown beside the program is picked, which only
   move between parts: into and out of them, and between them, or at the
   top, between slots, in the order they're drawn in. Up from the top goes
   to the node the slot's beside. *)
let picked_key st key =
  match (picked st), !last_drawn with
  | None, _ | _, None -> false
  | Some (path, part), Some {ctx; _} ->
    let parts = Option.value (Paths.find_opt ctx.slot_parts path) ~default:[] in
    let go part = if List.mem part parts then st.mode <- Picking {slot = path; part} in
    let last = List.length part - 1 in
    let sibling d =
      if part = [] then begin
        let shown (_, {outer; showing}) =
          not (Js.to_bool (outer##.classList##contains (Js.string "covered")))
          && Js.Opt.case showing##.textContent (fun () -> false) (fun t -> Js.to_string t <> "")
        in
        let slots = List.rev_map fst (List.filter shown ctx.slot_views) in
        match List.find_index (( = ) path) slots with
        | Some i when 0 <= i + d && i + d < List.length slots -> st.mode <- Picking {slot = List.nth slots (i + d); part = []}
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
        st.cursor <- path;
        select st
      end
      else go (List.take last part);
      true
    | "Escape" -> deselect st; true
    | _ -> false

(* Picks what's shown beside the selected node, or the nearest one around it *)
let pick_beside (st : state) =
  let shown path = match !last_drawn with Some {ctx; _} -> Paths.mem ctx.slot_parts path | None -> false in
  let rec up path =
    if shown path then st.mode <- Picking {slot = path; part = []}
    else match split path with
      | Some (parent, _) -> up parent
      | None -> st.message <- "nothing's shown beside this"
  in
  up st.cursor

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
  let collapse () = select st in
  match key with
  (* What changes the program, which a file can't *)
  | "Enter" | "r" | "c" | "d" | "Delete" | "Backspace" | "H" | "L" | "o" | "O" | "n" | "u" when not (editable st) -> true
  | "ArrowLeft" | "ArrowRight" when shift && not (editable st) -> true
  | "ArrowLeft" when shift -> move_rows st `Before; true
  | "ArrowRight" when shift -> move_rows st `After; true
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
  (* The next hole, or with Shift, the one before *)
  | "Tab" ->
    let holes = holes (root st) in
    let ahead = if shift then List.rev (List.filter (fun h -> h < st.cursor) holes) else List.filter (fun h -> h > st.cursor) holes in
    collapse ();
    (match ahead with h :: _ -> st.cursor <- h; st.message <- "" | [] -> st.message <- "no more holes that way");
    true
  | "Enter" | "r" -> start_replace st; true
  | "Escape" -> deselect st; true
  | "v" -> pick_beside st; true
  | "c" -> start_comment st; true
  | "d" | "Delete" | "Backspace" -> delete st; true
  | "H" -> move_rows st `Before; true
  | "L" -> move_rows st `After; true
  | "o" -> insert_row st `After; true
  | "O" -> insert_row st `Before; true
  | "n" -> open_menu st; true
  | "u" ->
    begin match st.undo with
      | previous :: rest ->
        st.doc <- previous;
        st.undo <- rest;
        st.cursor <- valid (root st) st.cursor;
        (match st.mode with Selecting _ -> select st | _ -> ());
        save st
      | [] -> st.message <- "nothing to undo"
    end;
    true
  | _ -> false


(* The program to open: the one open before, or if there's none, the
   project's first file, or scratch, or one to start with *)
let start_programs () =
  let exists = function
    | In_tree id -> entry id <> None
    | In_scratch id -> List.exists (fun s -> s.scratch_id = id) (scratches ())
    | In_file hash -> get_item (file_key hash) <> None
    | In_prelude -> true
  in
  let before =
    Option.bind (get_item open_key) (fun key ->
        if key = key_of In_prelude then Some In_prelude
        else
          let* i = String.index_opt key ':' in
          let id = String.sub key (i + 1) (String.length key - i - 1) in
          List.find_opt (fun target -> key_of target = key) [In_tree id; In_file id; In_scratch id])
  in
  match before, tree (), scratches () with
  | Some target, _, _ when exists target -> target
  | _, e :: _, _ -> In_tree e.file_id
  | _, [], s :: _ -> In_scratch s.scratch_id
  | _, [], [] ->
    let scratch_id = fresh_id () in
    set_item (scratch_text_key scratch_id) "let id x = x in id #hello";
    save_scratches [{scratch_id; scratch_name = "untitled"}];
    In_scratch scratch_id

let () =
  opened := start_programs ();
  let program, message = read_program !opened in
  let area = Dom_html.createSpan doc in
  area##.className := Js.string "cell";
  area##setAttribute (Js.string "contenteditable") (Js.string "plaintext-only");
  area##setAttribute (Js.string "spellcheck") (Js.string "false");
  let typing = anchor () in
  Dom.appendChild typing area;
  let st = {doc = program; cursor = []; mode = Selecting {anchor = None}; arguments = None; drawing = false; message; undo = [];
            area; typing} in
  redraw := (fun () -> draw st);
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
      (replacing st)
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
            (match st.mode with Picking _ -> select st | _ -> ());
            show_tab (tab_of b)
          end;
          pressed ();
          b##blur;
          draw st;
          Js._false));
  pressed ();
  (* The programs saved, and keys there, which aren't the editor's *)
  let programs_pane = Dom_html.getElementById "programs" in
  programs_pane##.onkeydown := Dom_html.handler (fun ev -> Dom_html.stopPropagation ev; Js._true);
  let new_button id make =
    let b = Dom_html.getElementById id in
    b##.onclick := Dom_html.handler (fun _ ->
        renaming := Some (make ());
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
                 incr revision;
                 if Js.Opt.case key (fun () -> true) (fun k ->
                     let k = Js.to_string k in
                     List.mem k [scratch_key; tree_key; head_key] || String.starts_with ~prefix:(work_key "") k)
                 && !renaming = None then
                   draw st;
                 Js._true))
            Js._false);
  (* Drawing it all anew, to compare with drawing again, which reuses
     what it can *)
  if profiling then
    Js.Unsafe.set Dom_html.window "muDrawAnew" (Js.wrap_callback (fun () -> last_drawn := None; forget_drawn (); draw st));
  (* And the work left, done now *)
  if profiling then Js.Unsafe.set Dom_html.window "muFinish" (Js.wrap_callback finish_work);
  Js.Opt.iter (Dom_html.getElementById "source")##.parentNode (fun details ->
      ignore (Dom_html.addEventListener (Js.Unsafe.coerce details : Dom_html.element Js.t) (Dom_html.Event.make "toggle")
                (Dom_html.handler (fun _ -> show_source st; Js._true)) Js._false));
  let inside = Dom_html.handler (fun ev -> Dom_html.stopPropagation ev; Js._true) in
  area##.onclick := inside;
  area##.ondblclick := inside;
  (* Clicking anywhere but the program's nodes, and what's typed, and the
     inputs and buttons by it, which keep their clicks, selects nothing *)
  doc##.onclick := Dom_html.handler (fun _ ->
      if (match st.mode with Idle -> false | _ -> true) then begin
        deselect st;
        draw st
      end;
      Js._true);
  doc##.onkeydown := Dom_html.handler (fun ev ->
      let key = Js.Optdef.case ev##.key (fun () -> "") Js.to_string in
      let modified = Js.to_bool ev##.ctrlKey || Js.to_bool ev##.metaKey || Js.to_bool ev##.altKey in
      let handled =
        match (replacing st) with
        (* Committing the project, rather than saving the page, even while
           typing *)
        | _ when (Js.to_bool ev##.ctrlKey || Js.to_bool ev##.metaKey) && String.lowercase_ascii key = "s" ->
          commit_project st;
          true
        | Some r ->
          not (composing ev) && begin
            read_text st r;
            replacing_key st r key ~shift:(Js.to_bool ev##.shiftKey)
          end
        (* Alt with h or l, wherever they are, whatever character it makes *)
        | None when picked st <> None -> picked_key st key
        | None when key = "e" && not modified && (match !opened with In_file _ | In_prelude -> true | _ -> false) ->
          restore st;
          true
        (* Only the source is edited *)
        | None when !tab <> Source_tab -> false
        (* With nothing selected, a key that moves the cursor only selects
           where it was again, and undo still undoes *)
        | None when (match st.mode with Idle -> true | _ -> false) ->
          if key = "u" || key = "Tab" then normal_key st key ~shift:(Js.to_bool ev##.shiftKey)
          else if List.mem key ["ArrowLeft"; "ArrowRight"; "ArrowUp"; "ArrowDown"; "h"; "j"; "k"; "l"; "Enter"] then
            (select st; true)
          else false
        | None when Js.to_bool ev##.altKey && not (Js.to_bool ev##.ctrlKey || Js.to_bool ev##.metaKey) ->
          begin match Js.Optdef.case ev##.code (fun () -> "") Js.to_string with
            | "KeyH" -> extend st (-1); true
            | "KeyL" -> extend st 1; true
            | _ -> false
          end
        | None when modified -> false
        | None ->
          match st.mode with
          | Choosing m when menu_key st m key -> true
          | _ -> normal_key st key ~shift:(Js.to_bool ev##.shiftKey)
      in
      if handled then begin
        draw st;
        Js._false
      end else Js._true);
  draw st
