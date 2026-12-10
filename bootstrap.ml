(* Fields, environments and rows are association lists keyed by name *)

(* Type annotations, as written *)
module Annot = struct
  type t =
      Var of string (* 'a *)
    | Name of string (* bound by `abstract` *)
    | Tuple of t list (* (A, B), or () *)
    | Record of row
    | Variant of row (* each tag's payload, () if it has none *)
    | Function of t * t (* A -> B *)
    | Rec of string * t (* rec 'a. T *)
    | Corec of string * t (* corec 'a. T *)

  and row = {fields : (string * field) list; rest : t option}

  and field =
      Present of t (* `name : T`, or `#tag T` *)
    | Absent (* `-name`, or `-#tag` *)
    | Flag of string option (* `name?`, or `name?'p`, maybe present *)
end

(* What a literal says *)
type written =
  | Number of {minus : bool; magnitude : int} (* a numeral, like 42 or -7 *)
  | Char of int (* a character, like \a, by its code point *)
  | String of string (* a string, like "abc", as its bytes *)

(* A literal as written, read by the notation a variable holds, or a field
   within it. Without one, it's inferred, and filled in in the typed tree. *)
type literal = {
  written : written;
  mutable notation : (string * string list) option;
  mutable inferred : bool; (* whether the notation's inferred, rather than written *)
}

(* The characters with names, written \name *)
let char_names = ["newline", 0x0A; "space", 0x20; "tab", 0x09; "return", 0x0D; "backspace", 0x08; "formfeed", 0x0C]

(* Whether a code point is a character, not a surrogate *)
let is_char c = 0 <= c && c <= 0x10FFFF && not (0xD800 <= c && c <= 0xDFFF)

(* A character as it's written: by name, as itself if it's printable, or
   else as \u and its code point in hex *)
let write_char c =
  match List.find_opt (fun (_, c') -> c = c') char_names with
  | Some (name, _) -> "\\" ^ name
  | None when c < 0x20 || (0x7F <= c && c < 0xA0) -> Printf.sprintf "\\u%04x" c
  | None ->
    let buf = Buffer.create 4 in
    Buffer.add_utf_8_uchar buf (Uchar.of_int c);
    "\\" ^ Buffer.contents buf

(* A string as it's written: its characters as themselves if they're
   printable, or else escaped, and bytes that aren't UTF-8 as \x and their
   value in hex *)
let write_string s =
  let buf = Buffer.create (String.length s + 2) in
  let rec go i =
    if i < String.length s then begin
      let d = String.get_utf_8_uchar s i in
      let length = Uchar.utf_decode_length d in
      if not (Uchar.utf_decode_is_valid d) then Printf.bprintf buf "\\x%02x" (Char.code s.[i])
      else begin match Uchar.to_int (Uchar.utf_decode_uchar d) with
        | 0x22 -> Buffer.add_string buf "\\\""
        | 0x5C -> Buffer.add_string buf "\\\\"
        | 0x0A -> Buffer.add_string buf "\\n"
        | 0x09 -> Buffer.add_string buf "\\t"
        | 0x0D -> Buffer.add_string buf "\\r"
        | 0x08 -> Buffer.add_string buf "\\b"
        | 0x0C -> Buffer.add_string buf "\\f"
        | c when c < 0x20 || c = 0x7F -> Printf.bprintf buf "\\x%02x" c
        | c when c < 0xA0 && c >= 0x80 -> Printf.bprintf buf "\\u%04x" c
        | _ -> Buffer.add_string buf (String.sub s i length)
      end;
      go (i + if Uchar.utf_decode_is_valid d then length else 1)
    end
  in
  Buffer.add_char buf '"';
  go 0;
  Buffer.add_char buf '"';
  Buffer.contents buf

(* A literal, written as it's read *)
let write_literal n =
  (match n.written with
   | Number {minus; magnitude} -> (if minus then "-" else "") ^ string_of_int magnitude
   | Char c -> write_char c
   | String s -> write_string s)
  ^ match n.notation with
  | Some (name, fields) -> " using " ^ String.concat "." (name :: fields)
  | None -> ""

(* The variables a literal's notation uses *)
let notation_uses n = match n.notation with Some (name, _) -> [name] | None -> []

(* The shapes of patterns, whose subpatterns are ['p] *)
module Pat = struct
  type 'p t =
      Var of string
    | Wildcard
    | Tuple of 'p list
    | Record of {fields : (string * 'p) list; rest : bool (* `..` *)}
    | Variant of string * 'p option (* without a payload, matching () *)
    | Roll of 'p
    | Unfold of 'p (* `~p`, a layer of codata *)
    | Or of 'p * 'p
    | As of 'p * string (* `p as x` *)
    | The of Annot.t * 'p
    | Literal of literal

  (* Patterns as read, at a location ['loc] of the front end's choosing *)
  type 'loc untyped = {pat : 'loc untyped t; loc : 'loc}

  (* The shape with [f] applied to each subpattern *)
  let map f = function
    | Var name -> Var name
    | Wildcard -> Wildcard
    | Tuple ps -> Tuple (List.map f ps)
    | Record {fields; rest} -> Record {fields = List.map (fun (name, p) -> name, f p) fields; rest}
    | Variant (tag, p) -> Variant (tag, Option.map f p)
    | Roll p -> Roll (f p)
    | Unfold p -> Unfold (f p)
    | Or (p, q) -> Or (f p, f q)
    | As (p, name) -> As (f p, name)
    | The (ann, p) -> The (ann, f p)
    | Literal n -> Literal n

  (* The names a pattern binds, and the variables its notations use, given
     how to see patterns' shapes *)
  let parts = function
    | Tuple ps -> ps
    | Record {fields; _} -> List.map snd fields
    | Variant (_, p) -> Option.to_list p
    | Roll q | Unfold q | The (_, q) | As (q, _) -> [q]
    | Or (q, r) -> [q; r]
    | Var _ | Wildcard | Literal _ -> []

  let rec binds shape p =
    match shape p with
    | Var name -> [name]
    | As (q, name) -> binds shape q @ [name]
    | Or (q, _) -> binds shape q
    | pat -> List.concat_map (binds shape) (parts pat)

  let rec uses shape p =
    match shape p with
    | Literal n -> notation_uses n
    | pat -> List.concat_map (uses shape) (parts pat)
end

(* The shapes of expressions, whose subexpressions are ['e] and patterns
   ['p] *)
module Expr = struct
  type ('e, 'p) t =
      Tuple of 'e list (* (a, b), or () *)
    | Record of {fields : (string * 'e) list; rest : 'e option}
    | Field of 'e * string

    | Variant of string * 'e option (* without a payload, carrying () *)
    | Match of 'e * ('p * 'e) list

    (* `fun p q -> body`, which is `fun p -> fun q -> body` *)
    | Function of {params : 'p list; body : 'e}
    (* `f a b`, which is `(f a) b` *)
    | Apply of {f : 'e; args : 'e list}
    (* `import <hash>`, the value of the file with that hash, or `import
       <name>`, of the file a name in the environment refers to *)
    | Import of string

    | Var of string
    | Let of {
        pat : 'p;
        defn : 'e;
        body : 'e
      }

    | Roll of 'e
    (* `recur name(p <- e, acc = init, ...) do body`, where p matches [root],
       and body continues the recursion by applying [name] *)
    | Recur of {
        name : string;
        root : 'p;
        input : 'e;
        accs : ('p * 'e) list;
        body : 'e
      }
    | Forget of 'e (* `forget e`, a subterm as plain data *)

    | Fold of 'e (* `~e`, a layer of codata *)
    (* `corecur name(seed = init, ...) do body`, where body is the top layer,
       and [name] gives what's below it, from new seeds *)
    | Corecur of {
        name : string;
        seeds : ('p * 'e) list;
        body : 'e
      }
    | Finished of 'e (* `^e`, finished codata, where a corecur's is *)

    (* `with builder do body`, where body's binds and pures use builder's
       fields *)
    | With of {builder : 'e; body : 'e}
    | Bind of {pat : 'p; defn : 'e; body : 'e} (* `let p <- e in body` *)
    | Pure of 'e (* `pure e` *)

    | The of Annot.t * 'e
    (* `e using v.f...`, e shown in the notation a variable holds, or a field
       within it *)
    | Notated of 'e * (string * string list)
    | Abstract of string * 'e (* `abstract t in e` *)
    | Alias of string * Annot.t * 'e (* `type T = annotation in e` *)

    | Literal of literal
    | Hole (* `_` *)

  (* Expressions as read, at a location ['loc] of the front end's choosing,
     each with the comment on it, if any *)
  type 'loc untyped = {expr : ('loc untyped, 'loc Pat.untyped) t; loc : 'loc; comment : string option}

  (* The shape with [e] applied to each subexpression and [p] to each
     pattern *)
  let map e p =
    let fields f = List.map (fun (name, x) -> name, f x) in
    function
    | Tuple xs -> Tuple (List.map e xs)
    | Record {fields = fs; rest} -> Record {fields = fields e fs; rest = Option.map e rest}
    | Field (x, name) -> Field (e x, name)
    | Variant (tag, x) -> Variant (tag, Option.map e x)
    | Match (x, clauses) -> Match (e x, List.map (fun (q, x) -> p q, e x) clauses)
    | Function {params; body} -> Function {params = List.map p params; body = e body}
    | Apply {f; args} -> Apply {f = e f; args = List.map e args}
    | Import hash -> Import hash
    | Var name -> Var name
    | Let {pat; defn; body} -> Let {pat = p pat; defn = e defn; body = e body}
    | Roll x -> Roll (e x)
    | Recur {name; root; input; accs; body} ->
      Recur {name; root = p root; input = e input;
             accs = List.map (fun (q, x) -> p q, e x) accs; body = e body}
    | Forget x -> Forget (e x)
    | Fold x -> Fold (e x)
    | Corecur {name; seeds; body} ->
      Corecur {name; seeds = List.map (fun (q, x) -> p q, e x) seeds; body = e body}
    | Finished x -> Finished (e x)
    | With {builder; body} -> With {builder = e builder; body = e body}
    | Bind {pat; defn; body} -> Bind {pat = p pat; defn = e defn; body = e body}
    | Pure x -> Pure (e x)
    | The (ann, x) -> The (ann, e x)
    | Notated (x, notation) -> Notated (e x, notation)
    | Abstract (name, x) -> Abstract (name, e x)
    | Alias (name, ann, x) -> Alias (name, ann, e x)
    | Literal n -> Literal n
    | Hole -> Hole

  (* The variable a `with` binds its builder to, which binds and pures use.
     It's a keyword, so it can't be written as a variable. *)
  let builder_name = "with"

  (* What a program has imported is in its scope like a variable, by the
     file's hash, under a name no variable can have *)
  let import_name hash = "import " ^ hash
  let is_import name = String.starts_with ~prefix:"import " name

  (* Whether what's imported is a hash, 64 hexadecimal digits, rather than a
     name *)
  let is_hash s = String.length s = 64 && String.for_all (function '0'..'9' | 'a'..'f' -> true | _ -> false) s

  (* The variables free in an expression, given how to see the shapes of
     expressions and patterns, with the [import_name] of each file it
     imports, and [builder_name] if it binds or pures outside any `with`.
     [each] is given each subexpression's. *)
  let free ?(each = fun _ _ -> ()) shape pat_shape e =
    let union = List.fold_left (List.fold_left (fun acc v -> if List.mem v acc then acc else v :: acc)) [] in
    let without bound vars = List.filter (fun v -> not (List.mem v bound)) vars in
    let binds = Pat.binds pat_shape and uses = Pat.uses pat_shape in
    let rec go e =
      let all es = union (List.map go es) in
      let vars =
        match shape e with
        | Var name -> [name]
        | Import hash -> [import_name hash]
        | Literal n -> notation_uses n
        | Hole -> []
        | Tuple es -> all es
        | Record {fields; rest} -> all (List.map snd fields @ Option.to_list rest)
        | Field (e, _) | Roll e | Forget e | Fold e | Finished e | The (_, e) | Abstract (_, e) | Alias (_, _, e) -> go e
        | Pure e -> union [[builder_name]; go e]
        | Notated (e, (name, _)) -> union [[name]; go e]
        | Variant (_, e) -> all (Option.to_list e)
        | Match (e, clauses) ->
          union (go e :: List.map (fun (p, body) -> union [uses p; without (binds p) (go body)]) clauses)
        | Function {params; body} ->
          union (List.map uses params @ [without (List.concat_map binds params) (go body)])
        | Apply {f; args} -> all (f :: args)
        | Let {pat; defn; body} -> union [uses pat; go defn; without (binds pat) (go body)]
        | With {builder; body} -> union [go builder; without [builder_name] (go body)]
        | Bind {pat; defn; body} -> union [[builder_name]; uses pat; go defn; without (binds pat) (go body)]
        | Recur {name; root; input; accs; body} ->
          let ps = root :: List.map fst accs in
          let bound = name :: List.concat_map binds ps in
          union (go input :: List.map uses ps @ List.map (fun (_, init) -> go init) accs
                 @ [without bound (go body)])
        | Corecur {name; seeds; body} ->
          let ps = List.map fst seeds in
          let bound = name :: List.concat_map binds ps in
          union (List.map uses ps @ List.map (fun (_, init) -> go init) seeds @ [without bound (go body)])
      in
      each e vars;
      vars
    in
    go e
end

(* Types, and checking programs: the typed tree, and the checker that builds
   it from the untyped one *)
module Type = struct
  (* A type is its shape, and the notations of its values. Unifying two
     types merges their notes, so each has the union of both's, then and
     after. *)
  type t = {shape : shape; notes : notes}

  (* A notation, other than the plain one, that values can be written and
     shown in. A literal written in one gives its type that notation, so
     values of the type are shown in it. Earlier ones are preferred, when a
     type has several. *)
  and note =
    | Decimal (* naturals, rec 'n. [#succ 'n, #zero], as numerals *)
    (* The notation a variable known before running holds, or a field within
       it, which shows values as literals. The variable is the one whose
       type, where it's bound, is [binding]. *)
    | Read of {binding : t; fields : string list}

  and shape =
    | Tuple of t list
    | Record of row
    | Variant of row (* each tag's payload, () if it has none *)
    | Function of {
        input : t;
        exists : abstract list; (* quantified in output, written `exists t.` *)
        output : t
      }
    | Recurs of recurs
    | Var of var ref
    (* An occurrence of an abstract type, with its view of the underlying type.
       The abstract type is parameterized by the variables of its underlying
       type that get generalized, so [view] is an instance of [abs.repr]. *)
    | Rigid of {abs : abstract; view : t}
    (* The type of a node with a type error, which unifies with anything, so
       one error doesn't lead to others *)
    | Error of error
    (* A row's field, which is present with a type, or absent, or a variable
       for either: a flag, whose presence isn't known yet *)
    | Present of t
    | Absent

  (* A row has a field for every name. Those not listed are the rest's, a
     row variable, or absent, without a rest. *)
  and row = {fields : (string * t) list; rest : t option}

  and error =
    (* [found] where [expected] was needed, and [why], where within them they
       differ *)
    | Mismatch of {expected : t; found : t; why : string}
    | Unbound_variable of string
    | Unimportable of {hash : string; why : string} (* a file that can't be imported, and why *)
    | Has_errors of string (* a file imported anyway, which has errors *)
    | Bound_twice of string
    | Or_binds (* the sides of an `or` bind different variables *)
    | Missing of string (* a value no pattern matches, written as a pattern *)
    | Ambiguous (* patterns only exhaustive if unknown variant types are closed *)
    | Escapes_parameter (* an existential type, through a function's parameter *)
    | Escapes_recursion of string (* an abstract type, from one iteration to the next *)
    | Escapes_bind of string (* an abstract type, out of the rest of a bind *)
    | Index_escapes of {name : string; co : bool} (* a `recur`'s or `corecur`'s index, out of it *)
    | Index_passed_in (* a `recur`'s index, in an accumulator or a parameter of its result *)
    | Not_unrolled (* a `recur`'s pattern, which doesn't unroll its input *)
    | Unfolds_unmade of string (* `~p`, matching what a `corecur` hasn't made yet *)
    | Outside of string (* `forget` outside any `recur`, or `^` outside any `corecur` *)
    | Still_indexed of string (* what `forget` gives, or `^` takes, with the index *)
    | Too_many_arguments of {given : int; takes : int} (* a function applied to more than it takes *)
    | No_builder of string (* a bind or pure, outside any `with`, by the builder's field it uses *)
    | Unknown_type of string
    | Flag_and_type of string (* an annotation's variable, as both a field's flag and a type *)
    | Not_positive of string (* a recursive type's variable, where it can't be *)
    | Not_constant of string (* a notation's variable, which isn't known before running *)
    | Unreadable of string (* a literal, which its notation reads as this instead *)
    | Unmatchable (* a literal pattern, which its notation reads as a function *)
    | No_notation of written * t (* a literal, which no notation in scope reads as this *)
    | Not_read of written (* a literal of a kind its notation doesn't read *)
    | Ambiguous_notation of (string * string list) list (* a literal, which these all could read *)

  (* A recursive type's binder is its own node, so cyclic types are cyclic
     graphs, and every layer of a cycle has the same notes. The index is
     shared by every layer too: () when absent, and the Rigid of a `recur`
     while its subterms are recursed on, or of a `corecur` while what's
     below the layer it's making is yet to be. Codata, [co], is the greatest
     fixed point, which may go on forever, rather than the least. Each
     layer of codata is made by running a `corecur`'s body, so the abstract
     types that makes are its existentials, written `exists t.` before the
     body, and each unfold opens them afresh, as an application does a
     function's. *)
  and recurs = {mutable body : t; index : t; co : bool; mutable exists : abstract list}

  (* A cell of notations. A merged cell is part of another. A cell has a level
     like a type variable's, so the notations one use of a let-bound type
     gathers aren't the others'. *)
  and notes = notes_cell ref

  and notes_cell =
    | Notations of {set : note list; mutable level : int; id : int} (* Decimal first, and an id to find it by *)
    | Merged of notes

  and var =
    | Unbound of {
        id : int;
        mutable level : int;
        mutable fun_level : int
      }
    | Link of t

  and abstract = {
    name : string;
    id : int;
    mutable fun_level : int;
    repr : t
  }

  (***
   * Inference walks a program once it's read:
   *  - Algorithm J-style, using refs for type vars rather than a Map
   *  - Attaches levels to type vars for generalization rather than scanning the environment:
   *    `let` depth for universal type variables, function depth for existential ones
   **)
  let level = ref 0
  let fun_level = ref 0 (* fun_level(language_design) > 9000 *)
  let generic = max_int
  let counter = ref 0

  (* Notes, each once, with Decimal first *)
  let union xs ys =
    let same a b =
      match a, b with
      | Decimal, Decimal -> true
      | Read a, Read b -> a.binding == b.binding && a.fields = b.fields
      | _ -> false
    in
    let all = List.fold_left (fun acc y -> if List.exists (same y) acc then acc else acc @ [y]) [] (xs @ ys) in
    let rank = function Decimal -> 0 | Read _ -> 1 in
    List.stable_sort (fun a b -> Int.compare (rank a) (rank b)) all

  let notes ?(level = !level) set =
    incr counter;
    ref (Notations {set = union [] set; level; id = !counter})

  (* The cell that a merged one is part of *)
  let rec root notes =
    match !notes with
    | Merged notes -> root notes
    | Notations _ -> notes

  let set_of notes = match !(root notes) with Notations n -> n.set | Merged _ -> assert false
  let level_of notes = match !(root notes) with Notations n -> n.level | Merged _ -> assert false

  (* A type of a shape, with notes of its own *)
  let make ?(notations = []) shape = {shape; notes = notes notations}

  let fresh ?(level = !level) () =
    incr counter;
    {shape = Var (ref (Unbound {id = !counter; level; fun_level = !fun_level})); notes = notes ~level []}

  let abstract name repr =
    incr counter;
    {name; id = !counter; fun_level = !fun_level; repr}

  let tuple items = make (Tuple items)
  let present ty = make (Present ty)
  let absent () = make Absent
  (* Records and variants with [fields] present, given their types *)
  let presents = List.map (fun (name, ty) -> name, present ty)
  let record ?rest fields = make (Record {fields = presents fields; rest})
  let variant ?rest fields = make (Variant {fields = presents fields; rest})
  let func ?(exists = []) input output = make (Function {input; exists; output})
  let rigid name repr = make (Rigid {abs = abstract name repr; view = repr})
  let error problem = make (Error problem)
  let unit () = tuple []

  (* A recursive type, whose body is made given the type itself *)
  let recursive ?notations ?(co = false) index body =
    let r = {body = unit (); index; co; exists = []} in
    let ty = make ?notations (Recurs r) in
    r.body <- body ty;
    ty

  let rec prune ty =
    match ty.shape with
    | Var {contents = Link ty} -> prune ty
    | _ -> ty

  (* A type's notations, most preferred first *)
  let notations ty = set_of ty.notes

  (* Rows are of a [kind], `Record or `Variant. [ty]'s row, if it's of [kind]. *)
  let row_of kind ty =
    match kind, (prune ty).shape with
    | `Record, Record r | `Variant, Variant r -> Some r
    | _ -> None

  (* A type of [kind] with [row] *)
  let of_row kind row = make (match kind with `Record -> Record row | `Variant -> Variant row)

  (* A row's fields through bound row variables, and the rest. A field can
     repeat, where a row variable is used with different fields listed
     before it, and the repeats agree. *)
  let rec flatten kind {fields; rest} =
    match Option.bind rest (row_of kind) with
    | Some r ->
      let more, rest = flatten kind r in
      fields @ more, rest
    | None -> fields, Option.map prune rest

  (* A field's type, if it's present *)
  let payload field =
    match (prune field).shape with
    | Present ty -> Some ty
    | _ -> None

  (* A row's present fields, each once, with their types *)
  let members kind row =
    List.fold_left (fun acc (name, field) ->
        match payload field with
        | Some ty when not (List.mem_assoc name acc) -> acc @ [name, ty]
        | _ -> acc)
      [] (fst (flatten kind row))

  (* Visits each node, following each cycle once *)
  let iter f ty =
    let recs = ref [] in
    let rec go ty =
      let ty = prune ty in
      f ty;
      match ty.shape with
      | Tuple items -> List.iter go items
      | Record r | Variant r ->
        List.iter (fun (_, ty) -> go ty) r.fields;
        Option.iter go r.rest
      | Function fn -> go fn.input; go fn.output
      | Recurs r when not (List.memq r !recs) ->
        recs := r :: !recs;
        go r.index;
        go r.body
      | Rigid r -> go r.view
      | Present ty -> go ty
      | _ -> ()
    in
    go ty

  let contains p ty =
    try iter (fun ty -> if p ty.shape then raise Exit) ty; false
    with Exit -> true

  (* What each of an abstract type's parameters - the generalized variables of
     its underlying type - is in an occurrence's [view]. Row variables aren't
     parameters, since they'd expose the shape of the underlying type. *)
  let args abs view =
    let found = ref [] and recs = ref [] in
    let rec go a b =
      let b = prune b in
      match (prune a).shape, b.shape with
      | Var ({contents = Unbound {level; _}} as v), _ when level = generic ->
        if not (List.mem_assq v !found) then
          found := !found @ [v, b]
      | Tuple t1, Tuple t2 when List.compare_lengths t1 t2 = 0 -> List.iter2 go t1 t2
      | Record r1, Record r2 -> fields `Record r1 r2
      | Variant r1, Variant r2 -> fields `Variant r1 r2
      | Function f1, Function f2 -> go f1.input f2.input; go f1.output f2.output
      | Recurs r1, Recurs r2 when not (List.memq r1 !recs) ->
        recs := r1 :: !recs;
        go r1.index r2.index;
        go r1.body r2.body
      | Rigid r1, Rigid r2 -> go r1.view r2.view
      | Present a, Present b -> go a b
      | _ -> ()
    and fields kind r1 r2 =
      let fields2 = fst (flatten kind r2) in
      List.iter (fun (name, a) -> Option.iter (go a) (List.assoc_opt name fields2)) (fst (flatten kind r1))
    in
    go abs.repr view;
    List.map snd !found

  module Show = struct
    (* A variable that appears once is shown as `*`, or a row variable as
       nothing after `..`, since its name would say nothing. So the variables
       are counted first, then shown. Types shown all together share their
       variables' names, and a variable appears once if it does in all of
       them. Each comes with the spans of its parts, by their paths, and the
       parts that are groups. *)
    let show_all_parts tys =
      let buf = Buffer.create 64 and spans = ref [] and groups = ref [] in
      let add t = Buffer.add_string buf t in
      let count = ref 0 and vars = ref [] and recs = ref [] in
      let uses = ref [] and counting = ref true in
      let next () =
        let n = !count in
        incr count;
        if n < 26 then Printf.sprintf "'%c" (Char.chr (97 + n))
        else Printf.sprintf "'t%i" n
      in
      (* Each type within one shown is a part of the one it's shown within,
         numbered in order, with its span *)
      let within = ref None in
      (* Parts between brackets, separated by commas *)
      let bracketed opening closing each parts =
        if parts = [] then add (opening ^ closing)
        else begin
          (* The part it's of is a group, whose items can be laid out a line
             to each *)
          if not !counting then groups := Option.fold ~none:[] ~some:fst !within :: !groups;
          add opening;
          List.iteri (fun i part ->
              if i <> 0 then add ", ";
              each part)
            parts;
          add closing
        end
      in
      let part f =
        let path = match !within with Some (path, parts) -> incr parts; path @ [!parts - 1] | None -> [] in
        let outer = !within and start = Buffer.length buf in
        within := Some (path, ref 0);
        f ();
        spans := (path, (start, Buffer.length buf)) :: !spans;
        within := outer
      in
      let rec go ty = part (fun () -> shape ty)

      (* A variable, counted while counting, and then named, if it's used
         more than once *)
      and var id =
        if !counting then begin
          let n = Option.value (List.assoc_opt id !uses) ~default:0 in
          uses := (id, n + 1) :: List.remove_assoc id !uses;
          None
        end
        else if List.assoc_opt id !uses = Some 1 then None
        else match List.assoc_opt id !vars with
          | Some name -> Some name
          | None ->
            let name = next () in
            vars := (id, name) :: !vars;
            Some name

      and shape ty =
        match (prune ty).shape with
        | Var {contents = Unbound {id; _}} -> if !counting then ignore (var id) else add (Option.value (var id) ~default:"*")
        | Var {contents = Link _} -> assert false
        | Error _ -> add "<error>"

        | Rigid {abs; view} ->
          add abs.name;
          begin match args abs view with
            | [] -> ()
            | args ->
              add "(";
              List.iteri (fun i ty -> if i <> 0 then add ", "; go ty) args;
              add ")"
          end

        | Tuple items -> bracketed "(" ")" go items

        | Record r ->
          row `Record "{" "}" Fun.id (fun name ty -> add (name ^ " : "); go ty) r

        | Variant r ->
          row `Variant "[" "]" (fun tag -> "#" ^ tag) (fun tag payload ->
              add ("#" ^ tag);
              match (prune payload).shape with
              | Tuple [] -> ()
              | _ -> add " "; atom payload)
            r

        (* Only within a row, but shown alone where they're why rows don't unify *)
        | Present ty -> go ty
        | Absent -> add "absent"

        (* A function's parameters and its result *)
        | Function {input; exists; output} ->
          let rec steps input exists output =
            atom input;
            add " -> ";
            if exists <> [] then
              add (Printf.sprintf "exists %s. " (String.concat ", " (List.map (fun abs -> abs.name) exists)));
            match (prune output).shape with
            | Function fn when exists = [] ->
              (* The rest is a part of its own *)
              part (fun () -> steps fn.input fn.exists fn.output)
            | _ -> go output
          in
          steps input exists output

        | Recurs r ->
          match List.assq_opt r !recs with
          | Some name -> add name
          | None ->
            let cyclic = contains (function Recurs r' -> r' == r | _ -> false) r.body in
            let name = if cyclic then next () else "_" in
            (* The name is only bound within the body, so the type is shown
               whole again anywhere else *)
            let outer = !recs in
            recs := (r, name) :: outer;
            add (if r.co then "corec" else "rec");
            (* The index, by the recursion's name, or a variable's, if it says
               anything, and nothing when it's absent *)
            begin match (prune r.index).shape with
              | Rigid {abs; _} -> add ("@" ^ abs.name)
              | Var {contents = Unbound {id; _}} -> Option.iter (fun v -> add ("@" ^ v)) (var id)
              | _ -> ()
            end;
            add (Printf.sprintf " %s. " name);
            if r.exists <> [] then
              add (Printf.sprintf "exists %s. " (String.concat ", " (List.map (fun abs -> abs.name) r.exists)));
            go r.body;
            recs := outer

      (* A type where it's a part of what's around it, like a parameter or a
         payload, in parentheses if it would go on past its end *)
      and atom ty =
        let open_ended =
          match (prune ty).shape with
          | Function _ -> true
          | Recurs r -> not (List.mem_assq r !recs)
          | _ -> false
        in
        if open_ended then add "(";
        go ty;
        if open_ended then add ")"

      (* A row's fields, between brackets, each shown by [present] if it's
         present, as `-name` if it's absent, or as `name?` if it's a flag,
         with the flag's name after if it appears more than once. Without a
         rest, those absent aren't shown, since those not listed are absent
         too. With a rest that appears once, nor are flags that appear once,
         since the rest could have those fields anyway. *)
      and row kind opening closing label present r =
        let fields, rest = flatten kind r in
        let once ty =
          match ty.shape with
          | Var {contents = Unbound {id; _}} -> not !counting && List.assoc_opt id !uses = Some 1
          | _ -> false
        in
        let fields =
          List.fold_left (fun acc (name, field) ->
              let field = prune field in
              let hidden =
                match field.shape with
                | Absent -> rest = None
                | Var _ -> once field && Option.fold ~none:false ~some:once rest
                | _ -> false
              in
              if List.mem_assoc name acc || hidden then acc else acc @ [name, field])
            [] fields
        in
        let field (name, field) =
          match (prune field).shape with
          | Present ty -> present name ty
          | Absent -> add ("-" ^ label name)
          | Var {contents = Unbound {id; _}} ->
            add (label name ^ "?");
            if !counting || List.assoc_opt id !uses <> Some 1 then shape field
          | _ -> add (label name ^ " : "); go field
        in
        let tail rest =
          add "..";
          match rest.shape with
          | Var {contents = Unbound {id; _}} when not !counting && List.assoc_opt id !uses = Some 1 -> ()
          | _ -> go rest
        in
        bracketed opening closing (function `Field f -> field f | `Rest r -> tail r)
          (List.map (fun f -> `Field f) fields @ List.map (fun r -> `Rest r) (Option.to_list rest))
      in
      List.iter (fun ty -> recs := []; go ty) tys;
      counting := false;
      count := 0;
      vars := [];
      List.map (fun ty ->
          Buffer.clear buf;
          spans := [];
          groups := [];
          recs := [];
          go ty;
          Buffer.contents buf, !spans, !groups)
        tys

    (* Each type's text and the spans of its parts *)
    let show_all_spans tys = List.map (fun (text, spans, _) -> text, spans) (show_all_parts tys)

    let show_all tys = List.map fst (show_all_spans tys)
    let show ty = List.hd (show_all [ty])
  end
  include Show

  module Describe = struct
    (* Whether a node's type is an error, so the node has one *)
    let is_error ty = match ty.shape with Error _ -> true | _ -> false

    (* What literals like [written] are called *)
    let kind = function Number _ -> "numerals" | Char _ -> "characters" | String _ -> "strings"

    (* What's imported, as it's written in errors: a hash by its first digits *)
    let short s = if Expr.is_hash s then String.sub s 0 8 else s

    let describe = function
      | Mismatch {why; _} -> why
      | Unbound_variable name -> "unbound variable " ^ name
      | Unimportable {hash; why} -> "can't import " ^ short hash ^ ": " ^ why
      | Has_errors name -> short name ^ " has errors, so what it gives may not all be there"
      | Bound_twice name -> name ^ " is bound twice"
      | Or_binds -> "both sides of `or` must bind the same variables"
      | Missing w -> "patterns are not exhaustive, missing " ^ w
      | Ambiguous ->
        "patterns are only exhaustive if more variant types are closed, \
         and which ones is ambiguous: add a catch-all clause or a type annotation"
      | Escapes_parameter -> "abstract type escapes through a parameter"
      | Escapes_recursion name -> "abstract type " ^ name ^ " escapes the recursion"
      | Escapes_bind name ->
        "abstract type " ^ name ^ " escapes the rest of the bind, which the builder may run more than once"
      | Index_escapes {name; co = false} -> "subterms in `" ^ name ^ "` can't leave it, except in what it gives back"
      | Index_escapes {name; co = true} -> "what `" ^ name ^ "` is yet to make can't leave it, except in the layer it makes"
      | Index_passed_in -> "recursion index can't be passed back in, through an accumulator or a parameter of the result"
      | Not_unrolled -> "a `recur`'s pattern must unroll its input, as in `&p`"
      | Unfolds_unmade name -> "what `" ^ name ^ "` is yet to make can't be unfolded, since it's made only when it's looked at"
      | Outside "forget" -> "`forget` is only within a `recur`"
      | Outside form -> "`" ^ form ^ "` is only within a `corecur`"
      | Still_indexed "forget" -> "what's forgotten can't be continued with"
      | Still_indexed _ -> "`^` takes codata that's all there, not what a `corecur` is yet to make"
      | Too_many_arguments {given; takes} ->
        Printf.sprintf "applied to %d argument%s, but it takes %d" given (if given = 1 then "" else "s") takes
      | No_builder field ->
        (if String.equal field "bind" then "`let p <- e`" else "`pure`") ^ " must be within a `with`, which gives its builder"
      | Unknown_type name -> "unknown type " ^ name
      | Flag_and_type name -> "'" ^ name ^ " is both whether a field is present, after `?`, and a type"
      | Not_positive _ -> "recursive type is not strictly positive"
      | Not_constant name ->
        name ^ " isn't known until the program runs, so it can't be a notation"
      | Unreadable what -> "the notation reads this as " ^ what
      | Unmatchable -> "the notation reads this as something with a function or codata in it, which can't be matched"
      | No_notation (written, ty) -> "no notation in scope reads " ^ kind written ^ " as " ^ show ty
      | Not_read written -> "the notation doesn't read " ^ kind written
      | Ambiguous_notation choices ->
        "which notation reads this is ambiguous: it could be "
        ^ String.concat " or " (List.map (fun (name, fields) -> String.concat "." (name :: fields)) choices)
        ^ ", so write one with `using`"

  end
  include Describe

  (* Copying types, to generalize and instantiate them *)
  module Generic = struct
    (* Copies a type, preserving cycles, with [leaf] choosing replacements for
       variables and abstract types, and [notes] for the copies' notes, which
       are shared by default. Types copied by one [copy leaf] share their
       copies of recursive types. *)
    let copy ?(notes = Fun.id) ?(index = Fun.id) leaf =
      let recs = ref [] in
      let rec go ty =
        let ty = prune ty in
        let like shape = {shape; notes = notes ty.notes} in
        match leaf ty with
        | Some ty -> ty
        | None ->
        match ty.shape with
        | Record r -> like (Record (row r))
        | Variant r -> like (Variant (row r))
        | Tuple items -> like (Tuple (List.map go items))
        | Function fn -> like (Function {fn with input = go fn.input; output = go fn.output})
        | Present ty -> like (Present (go ty))
        | Recurs r ->
          begin match List.assq_opt r !recs with
            | Some copy -> copy
            | None ->
              let r' = {r with index = index (go r.index)} in
              let copy = like (Recurs r') in
              recs := (r, copy) :: !recs;
              r'.body <- go r.body;
              copy
          end
        | Rigid r -> like (Rigid {r with view = go r.view})
        | _ -> ty
      and row {fields; rest} =
        {fields = List.map (fun (name, ty) -> name, go ty) fields; rest = Option.map go rest}
      in
      go

    let memo () =
      let table = Hashtbl.create 16 in
      fun (id : int) make ->
        match Hashtbl.find_opt table id with
        | Some ty -> ty
        | None ->
          let ty = make () in
          Hashtbl.add table id ty;
          ty

    let generalize ty =
      iter (fun ty ->
          begin match ty.shape with
            | Var {contents = Unbound u} when u.level > !level -> u.level <- generic
            | _ -> ()
          end;
          match !(root ty.notes) with
          | Notations n when n.level > !level -> n.level <- generic
          | _ -> ())
        ty

    (* Copies only when needed, so recursive types keep their identity *)
    let instantiate ty =
      let fresh_for = memo () and copies = memo () in
      let is_generic ty =
        level_of ty.notes = generic
        || match ty.shape with Var {contents = Unbound u} -> u.level = generic | _ -> false
      in
      let copy_notes cell =
        let cell = root cell in
        match !cell with
        | Notations {level; id; set} when level = generic -> copies id (fun () -> notes set)
        | _ -> cell
      in
      let generic_var ty =
        match ty.shape with
        | Var {contents = Unbound u} when u.level = generic ->
          Some (fresh_for u.id (fun () -> {(fresh ()) with notes = copy_notes ty.notes}))
        | _ -> None
      in
      try iter (fun ty -> if is_generic ty then raise Exit) ty; ty
      with Exit -> copy ~notes:copy_notes generic_var ty

    (* The abstract types in a type, other than those quantified by a function
       type or codata within it *)
    let abstracts ty =
      let found = ref [] and bound = ref [] in
      iter (fun ty ->
          match ty.shape with
          | Rigid {abs; _} when not (List.memq abs !found) -> found := !found @ [abs]
          | Function {exists; _} | Recurs {exists; _} -> bound := exists @ !bound
          | _ -> ())
        ty;
      List.filter (fun abs -> not (List.memq abs !bound)) !found

    (* Abstract types introduced within the current function *)
    let existentials ty = List.filter (fun abs -> abs.fun_level > !fun_level) (abstracts ty)

    let mentions abss ty = contains (function Rigid {abs; _} -> List.memq abs abss | _ -> false) ty

    (* Whether the abstract type [abs] occurs negatively in a type: within
       an odd number of functions' parameters. Within another abstract type,
       where its parameters' variance isn't known, every occurrence counts. *)
    let negative abs ty =
      let seen = ref [] in
      let rec go positive ty =
        match (prune ty).shape with
        | Rigid r when r.abs == abs -> not positive
        | Rigid r -> mentions [abs] r.view
        | Tuple items -> List.exists (go positive) items
        | Record r | Variant r ->
          List.exists (fun (_, ty) -> go positive ty) r.fields || Option.fold ~none:false ~some:(go positive) r.rest
        | Function fn -> go (not positive) fn.input || go positive fn.output
        | Recurs r when not (List.exists (fun (r', p) -> r' == r && p = positive) !seen) ->
          seen := (r, positive) :: !seen;
          go positive r.index || go positive r.body
        | Present ty -> go positive ty
        | _ -> false
      in
      go true ty

    (* At application, each existential gets a fresh abstract type, keeping the
       original underlying type to find its parameters *)
    let open_exists ty =
      let ty = prune ty in
      match ty.shape with
      | Function fn when fn.exists <> [] ->
        let fresh_for = memo () in
        let rec output ty =
          copy (fun ty ->
              match ty.shape with
              | Rigid r when List.memq r.abs fn.exists ->
                let abs = fresh_for r.abs.id (fun () -> abstract r.abs.name r.abs.repr) in
                Some {ty with shape = Rigid {abs; view = output r.view}}
              | _ -> None)
            ty
        in
        {ty with shape = Function {fn with exists = []; output = output fn.output}}
      | _ -> ty

    (* A layer of the codata [ty], [r], as an unfold sees it: each of its
       existentials gets a fresh abstract type, as at an application, while
       what's below the layer keeps its own *)
    let open_layer ty r =
      if r.exists = [] then r.body
      else
        let fresh_for = memo () in
        let rec layer t =
          copy (fun t ->
              match t.shape with
              | Recurs r' when r' == r -> Some ty
              | Rigid x when List.memq x.abs r.exists ->
                let abs = fresh_for x.abs.id (fun () -> abstract x.abs.name x.abs.repr) in
                Some {t with shape = Rigid {abs; view = layer x.view}}
              | _ -> None)
            t
        in
        layer r.body

  end
  include Generic

  module Unify = struct
    (* Undoes the changes made by the current unification, so a failed one
       leaves types as they were *)
    let trail = ref []
    let save undo = trail := undo :: !trail

    (* Unification stops at the first failure, saying why *)
    exception Fail of string

    (* A type may only contain itself through a recursive type, and not within a
       function's parameters, so recursive types stay strictly positive. Looking
       through abstract types forbids recursion via their underlying types. *)
    let occurs var ty =
      let lv, fl = match !var with Unbound u -> u.level, u.fun_level | Link _ -> generic, max_int in
      (* Through underlying types too, so an abstract type can't carry a
         `recur` index out of its scope. Notes are lowered like variables.
         What's lowered is saved only if it is, so the walk allocates little. *)
      let lower ty =
        begin match ty.shape with
          | Var {contents = Unbound u} when u.level > lv || u.fun_level > fl ->
            let level = u.level and fun_level = u.fun_level in
            save (fun () -> u.level <- level; u.fun_level <- fun_level);
            u.level <- min level lv;
            u.fun_level <- min fun_level fl
          | Rigid {abs; _} when abs.fun_level > fl ->
            let fun_level = abs.fun_level in
            save (fun () -> abs.fun_level <- fun_level);
            abs.fun_level <- fl
          | _ -> ()
        end;
        match !(root ty.notes) with
        | Notations n when n.level > lv ->
          let level = n.level in
          save (fun () -> n.level <- level);
          n.level <- lv
        | _ -> ()
      in
      let seen = ref [] in
      let rec go guarded positive ty =
        let ty = prune ty in
        lower ty;
        match ty.shape with
        | Var v when v == var ->
          if not (guarded && positive) then raise (Fail "infinite type")
        | Tuple items -> List.iter (go guarded positive) items
        | Record r | Variant r ->
          List.iter (fun (_, ty) -> go guarded positive ty) r.fields;
          Option.iter (go guarded positive) r.rest
        | Function fn ->
          go guarded false fn.input;
          go guarded positive fn.output
        | Recurs r when not (List.exists (fun (r', p) -> r' == r && p = positive) !seen) ->
          seen := (r, positive) :: !seen;
          go guarded positive r.index;
          go true positive r.body
        | Rigid r -> go false false r.view
        | Present ty -> go guarded positive ty
        | _ -> ()
      in
      go false true ty

    (* Merges two types' notes, into a cell with the union of their
       notations *)
    let merge a b =
      let a = root a and b = root b in
      if a != b then
        match !a, !b with
        | Notations x, Notations y ->
          let old_a = !a and old_b = !b in
          save (fun () -> a := old_a; b := old_b);
          a := Notations {set = union x.set y.set; level = min x.level y.level; id = x.id};
          b := Merged a
        | _ -> assert false

    let unify a b =
      let seen = ref [] and renamed = ref [] and binders = ref [] in
      let rec go a b =
        let a = prune a and b = prune b in
        match a.shape, b.shape with
        | Error _, _ | _, Error _ -> ()
        | Var v1, Var v2 when v1 == v2 -> ()
        | Var v, _ -> link v a b
        | _, Var v -> link v b a
        | shapes ->
          merge a.notes b.notes;
          match shapes with
          | Tuple t1, Tuple t2 when List.compare_lengths t1 t2 = 0 -> List.iter2 go t1 t2
          | Record r1, Record r2 -> rows `Record r1 r2
          | Variant r1, Variant r2 -> rows `Variant r1 r2
          | Function f1, Function f2 ->
            if List.compare_lengths f1.exists f2.exists <> 0 then
              raise (Fail "functions with different numbers of existential types");
            go f1.input f2.input;
            (* Existentials match up to renaming *)
            let outer = !renamed and outer_binders = !binders in
            if not (List.for_all (fun abs -> List.memq abs f2.exists) f1.exists) then
              binders := (f1.exists, f2.exists) :: outer_binders;
            go f1.output f2.output;
            renamed := outer;
            binders := outer_binders
          | Recurs r1, Recurs r2 when r1.co <> r2.co -> mismatch a b
          | Recurs r1, Recurs r2 ->
            if r1 != r2 && not (List.exists (fun (x, y) -> x == r1 && y == r2) !seen) then begin
              seen := (r1, r2) :: !seen;
              if List.compare_lengths r1.exists r2.exists <> 0 then
                raise (Fail "codata with different numbers of existential types");
              (try go r1.index r2.index with Fail _ -> mismatch a b);
              let outer = !renamed and outer_binders = !binders in
              if not (List.for_all (fun abs -> List.memq abs r2.exists) r1.exists) then
                binders := (r1.exists, r2.exists) :: outer_binders;
              go r1.body r2.body;
              renamed := outer;
              binders := outer_binders
            end
          | Rigid r1, Rigid r2 when r1.abs == r2.abs -> go r1.view r2.view
          (* Renamed existentials are compared by their parameters, so their
             underlying types stay hidden *)
          | Rigid r1, Rigid r2 when rename r1.abs r2.abs ->
            let args1 = args r1.abs r1.view and args2 = args r2.abs r2.view in
            if List.compare_lengths args1 args2 <> 0 then mismatch a b;
            List.iter2 go args1 args2
          | Present t1, Present t2 -> go t1 t2
          | Absent, Absent -> ()
          | _ -> mismatch a b

      (* Binds the variable [v] of the type [var] to [ty], whose notes become
         the variable's too *)
      and link v var ty =
        occurs v ty;
        let old = !v in
        save (fun () -> v := old);
        v := Link ty;
        merge var.notes ty.notes

      (* Pairs two existentials, one from each function type, the first time
         they meet; each may only be paired once *)
      and rename x y =
        let among (xs, ys) = List.memq x xs && List.memq y ys || List.memq y xs && List.memq x ys in
        let pairs (x', y') = x' == x && y' == y || x' == y && y' == x in
        let either (x', y') = x' == x || x' == y || y' == x || y' == y in
        List.exists pairs !renamed
        || List.exists among !binders && not (List.exists either !renamed)
           && (renamed := (x, y) :: !renamed; true)

      and mismatch a b =
        let why =
          match a.shape, b.shape with
          | Rigid r1, Rigid r2
            when String.equal r1.abs.name r2.abs.name && not (rename r1.abs r2.abs) ->
            ", a different abstract type"
          | Recurs r1, Recurs r2 when r1.co <> r2.co -> ": one is inductive, and the other codata"
          (* Otherwise their indices differ *)
          | Recurs r1, Recurs r2 ->
            let by r = match (prune r.index).shape with Rigid {abs; _} -> Some ("`" ^ abs.name ^ "`") | _ -> None in
            begin match r1.co, by r1, by r2 with
              | false, Some n, None | false, None, Some n ->
                ": one is a subterm in " ^ n ^ ", and the other is plain data - only a subterm can be passed to "
                ^ n ^ ", and `forget` makes one plain"
              | false, Some n, Some m -> ": one is a subterm in " ^ n ^ ", and the other in " ^ m
              | true, Some n, None | true, None, Some n ->
                ": one is what " ^ n ^ " is yet to make, and the other is all there - only what's all there can be \
                 looked at, and `^` puts it below what " ^ n ^ " makes"
              | true, Some n, Some m -> ": one is what " ^ n ^ " is yet to make, and the other what " ^ m ^ " is"
              | _ -> ""
            end
          | _ -> ""
        in
        raise (Fail (Printf.sprintf "cannot unify %s with %s%s" (show a) (show b) why))

      (* A row's distinct fields; repeated fields must agree *)
      and fields kind row =
        let fields, rest = flatten kind row in
        begin match rest with
          | Some {shape = Var _; _} | None -> ()
          | Some ty -> raise (Fail ("expected a row, found " ^ show ty))
        end;
        List.fold_left (fun acc (name, ty) ->
            match List.assoc_opt name acc with
            | Some ty' -> go ty ty'; acc
            | None -> acc @ [name, ty])
          [] fields,
        rest

      and rows kind r1 r2 =
        let f1, rest1 = fields kind r1 in
        let f2, rest2 = fields kind r2 in
        let missing name = raise (Fail ((match kind with `Record -> "no field ." | `Variant -> "no tag #") ^ name)) in
        let field name f1 f2 =
          match (prune f1).shape, (prune f2).shape with
          | Present _, Absent | Absent, Present _ -> missing name
          | _ -> go f1 f2
        in
        List.iter (fun (name, f) -> Option.iter (field name f) (List.assoc_opt name f2)) f1;
        let extra fs others = List.filter (fun (name, _) -> not (List.mem_assoc name others)) fs in
        let extra1 = extra f1 f2 and extra2 = extra f2 f1 in
        (* Fields a row without a rest doesn't list are absent *)
        let absents = List.iter (fun (name, f) -> field name f (absent ())) in
        match rest1, rest2 with
        | Some {shape = Var v1; _}, Some {shape = Var v2; _} when v1 == v2 ->
          List.iter (fun (name, _) -> missing name) (extra1 @ extra2)
        | _ ->
          let tail = if Option.is_some rest1 && Option.is_some rest2 then Some (fresh ()) else None in
          let extend rest extra =
            match rest with
            | Some rest -> go rest (of_row kind {fields = extra; rest = tail})
            | None -> absents extra
          in
          extend rest1 extra2;
          extend rest2 extra1
      in
      trail := [];
      match go a b with
      | () -> Ok ()
      | exception Fail why -> List.iter (fun undo -> undo ()) !trail; Error why

    (* Whether two types unify, leaving them as they were *)
    let fits a b =
      match unify a b with
      | Ok () -> List.iter (fun undo -> undo ()) !trail; true
      | Error _ -> false

    (* A variant row's tags, each once, with their fields, and its tail
       variable if it's open, which identifies the row *)
    let tags ty =
      let ty = prune ty in
      match ty.shape with
      | Variant r ->
        let fields, rest = flatten `Variant r in
        let fields = List.fold_left (fun acc (tag, field) ->
            if List.mem_assoc tag acc then acc else acc @ [tag, prune field]) [] fields in
        fields, (match rest with Some ({shape = Var _; _} as tail) -> Some tail | _ -> None)
      | Var _ -> [], Some ty
      | _ -> [], None

    (* Closes a variant row by its tail, so it can't take more tags, or a tag
       by its flag, so it's absent *)
    let close (var, kind) = ignore (unify var (match kind with `Tail -> variant [] | `Flag -> absent ()))
  end
  include Unify

  (* Typed programs. [ty] is an error if the node has one, which makes it
     evaluate to a hole, and [loc] is where it is, in whatever the program
     was read from. *)
  type 'loc expr = {
    expr : ('loc expr, 'loc pat) Expr.t;
    ty : t;
    loc : 'loc;
    comment : string option;
  }

  and 'loc pat = {
    pat : 'loc pat Pat.t;
    ty : t;
    loc : 'loc
  }

  (* What patterns bind, and whether they're exhaustive *)
  module Patterns = struct
    (* The names a pattern binds, with their types *)
    let rec bound (p : _ pat) =
      match p.pat with
      | Var name -> [name, p.ty]
      | As (q, name) -> bound q @ [name, p.ty]
      | Or (q, _) -> bound q
      | pat -> List.concat_map bound (Pat.parts pat)

    (* Whether patterns have literals, which are only known once they're read *)
    let unread (pats : _ pat list) =
      let rec has (p : _ pat) =
        match p.pat with
        | Literal _ -> true
        | pat -> List.exists has (Pat.parts pat)
      in
      List.exists has pats

    (* A wildcard in place of a pattern *)
    let wild (p : _ pat) = {p with pat = Wildcard; ty = unit ()}

    (* The type a pattern of type [ty] matches against: under `the t`, t's
       underlying type *)
    let rec row_type ty =
      match (prune ty).shape with
      | Rigid r -> row_type r.view
      | _ -> ty

    (* Record patterns' field names in order of first appearance *)
    let names fieldss =
      List.fold_left (fun acc fields ->
          acc @ List.filter (fun name -> not (List.mem name acc)) (List.map fst fields))
        [] fieldss

    (* The problem, if patterns aren't exhaustive, following Maranget's
       usefulness algorithm. Closes the open variant rows and flagged tags
       they must close to be, making the tags absent: those a match can't be
       exhaustive without, even with every other row and tag closed. Closing
       only removes values, so if closing just those isn't enough, there's no
       single least choice of rows and tags to close, and it's ambiguous.

       Literals are only known once they're read, when [read] gives the
       patterns they're read as. Until then, they're wildcards, which match
       whatever they'd be read as, so what's missing then is missing anyway,
       and the rows closed then are needed anyway. Once they're read, checking
       is done, so no more rows can be closed.

       This finds a value, as text, that no pattern matches, treating the
       open variant rows and flagged tags [closed] picks as closed, and
       collecting those it comes across into [found]. *)
    let missing_value ?read found closed (pats : _ pat list) =
      let show_fields names ws =
        String.concat ", " (List.map (fun (name, w) -> name ^ " = " ^ w) (List.combine names ws))
      in
      (* A value as a payload, in parentheses if it's more than one part *)
      let atom w = if String.contains w ' ' && w.[0] <> '(' && w.[0] <> '{' || w.[0] = '&' || w.[0] = '~' then "(" ^ w ^ ")" else w in
      (* A value, as text, that no row matches *)
      let rec go n rows =
        let rec expand = function
          | {pat = Or (p, q); _} :: rest -> expand (p :: rest) @ expand (q :: rest)
          | {pat = As (p, _); _} :: rest -> expand (p :: rest)
          | {pat = The (_, p); ty; _} :: rest when not (is_error ty) -> expand (p :: rest)
          | ({pat = Literal _; ty; loc} as p) :: rest when not (is_error ty) ->
            let read = Option.bind read (fun read -> read loc) in
            expand (Option.value read ~default:{p with pat = Wildcard} :: rest)
          | row -> [row]
        in
        match List.concat_map expand rows with
        | [] -> Some (List.init n (fun _ -> "_"))
        | _ when n = 0 -> None
        | rows ->
          (* An erroneous pattern doesn't count as missing anything *)
          let is_wild (p : _ pat) =
            match p.ty.shape, p.pat with Error _, _ | _, (Var _ | Wildcard) -> true | _ -> false
          in
          let heads = List.map List.hd rows in
          (* Rows whose head is the constructor [sub] picks out, with its k
             subpatterns in place of the head *)
          let specialize k sub rebuild =
            let rows = List.filter_map (function
                | p :: rest when is_wild p -> Some (List.init k (fun _ -> wild p) @ rest)
                | p :: rest -> Option.map (fun ps -> ps @ rest) (sub p)
                | [] -> None)
                rows
            in
            Option.map (fun w -> rebuild (List.take k w) :: List.drop k w)
              (go (k + n - 1) rows)
          in
          let fields_of p names fields =
            List.map (fun name -> Option.value (List.assoc_opt name fields) ~default:(wild p)) names
          in
          match List.find_opt (fun p -> not (is_wild p)) heads with
          | None -> Option.map (fun w -> "_" :: w) (go (n - 1) (List.map List.tl rows))

          | Some {pat = Roll _; _} ->
            specialize 1 (function {pat = Roll p; _} -> Some [p] | _ -> None)
              (fun ws -> "&" ^ List.hd ws)

          | Some {pat = Unfold _; _} ->
            specialize 1 (function {pat = Unfold p; _} -> Some [p] | _ -> None)
              (fun ws -> "~" ^ List.hd ws)

          | Some {pat = Tuple ps; _} ->
            specialize (List.length ps)
              (function {pat = Tuple ps; _} -> Some ps | _ -> None)
              (fun ws -> "(" ^ String.concat ", " ws ^ ")")

          | Some {pat = Record _; _} ->
            let names = names (List.filter_map (function
                | {pat = Record {fields; _}; _} -> Some fields
                | _ -> None)
                heads)
            in
            specialize (List.length names)
              (function {pat = Record {fields; _}; _} as p -> Some (fields_of p names fields) | _ -> None)
              (fun ws -> "{" ^ show_fields names ws ^ "}")

          | Some p ->
            let tags, tail = tags (row_type p.ty) in
            let closable kind v = if not (List.mem_assq v !found) then found := !found @ [v, kind] in
            Option.iter (closable `Tail) tail;
            let open_ = match tail with Some v -> not (closed v) | None -> false in
            (* The tags it can be, with their payloads: those present, and
               those with flags, unless they're closed, with their flags in
               place of the payloads, which aren't known *)
            let tags = List.filter_map (fun (tag, field) ->
                match field.shape with
                | Present payload -> Some (tag, payload)
                | Var _ -> closable `Flag field; if closed field then None else Some (tag, field)
                | _ -> None)
                tags
            in
            let seen = List.filter_map (function
                | {pat = Variant (tag, _); _} -> Some tag
                | _ -> None)
                heads
            in
            let case (tag, payload) =
              specialize 1
                (function
                  | {pat = Variant (tag', q); _} as p when tag' = tag -> Some [Option.value q ~default:(wild p)]
                  | _ -> None)
                (fun ws ->
                   let tag = "#" ^ tag in
                   match ws, (prune payload).shape with
                   | _, Tuple [] -> tag
                   | w :: _, _ -> tag ^ " " ^ atom w
                   | [], _ -> tag)
            in
            let complete = not open_ && List.for_all (fun (tag, _) -> List.mem tag seen) tags in
            let default () = go (n - 1) (List.filter_map (function
                | p :: rest when is_wild p -> Some rest
                | _ -> None)
                rows)
            in
            if complete then List.find_map case tags
            else match default () with
              | None -> None
              | Some w when open_ -> Some ("_" :: w) (* any other tag *)
              | Some _ -> List.find_map case tags
      in
      Option.map List.hd (go 1 (List.map (fun p -> [p]) pats))

    (* A pattern's alternatives, through `or`, `as` and `the` *)
    let rec alternatives (p : _ pat) =
      match p.pat with
      | Or (p, q) -> alternatives p @ alternatives q
      | As (p, _) -> alternatives p
      | The (_, q) when not (is_error p.ty) -> alternatives q
      | _ -> [p]

    (* A variant row's fields, each once, and the rest *)
    let distinct r =
      let fields, rest = flatten `Variant r in
      List.fold_left (fun acc (tag, field) -> if List.mem_assoc tag acc then acc else acc @ [tag, field]) [] fields,
      rest

    (* Whether [q] matches a value none of the [earlier] patterns do, by
       Maranget's usefulness algorithm. It errs towards yes: open rows and
       flagged tags are taken to have more values, a literal in [q] is a
       wildcard, and an earlier pattern with a literal or an error matches
       nothing. *)
    let useful (earlier : _ pat list) q =
      let rec erroneous (p : _ pat) = is_error p.ty || List.exists erroneous (Pat.parts p.pat) in
      let is_wild (p : _ pat) = match p.pat with Var _ | Wildcard | Literal _ -> true | _ -> is_error p.ty in
      let rec expand = function
        | {pat = Or (p, q); _} :: rest -> expand (p :: rest) @ expand (q :: rest)
        | {pat = As (p, _); _} :: rest -> expand (p :: rest)
        | {pat = The (_, p); ty; _} :: rest when not (is_error ty) -> expand (p :: rest)
        | row -> [row]
      in
      let rec go rows q =
        match List.concat_map expand rows, q with
        | rows, [] -> rows = []
        | [], _ -> true
        | rows, q -> List.exists (fun q -> head rows (List.hd q) (List.tl q)) (expand q)
      (* With [q1] at the head of [q], rather than [q] *)
      and head rows q1 q =
        let heads = List.map List.hd rows in
        let specialize k sub = List.filter_map (function
            | p :: rest when is_wild p -> Some (List.init k (fun _ -> wild p) @ rest)
            | p :: rest -> Option.map (fun ps -> ps @ rest) (sub p)
            | [] -> None)
            rows
        in
        let fields_of p names fields =
          List.map (fun name -> Option.value (List.assoc_opt name fields) ~default:(wild p)) names
        in
        let records = List.filter_map (function {pat = Record {fields; _}; _} -> Some fields | _ -> None) in
        match q1.pat with
        | _ when is_wild q1 ->
          (* As each constructor the rows' heads could be, or if they don't
             cover them all, one none of them is *)
          begin match List.find_opt (fun p -> not (is_wild p)) heads with
            | None -> go (List.map List.tl rows) q
            | Some ({pat = Roll _ | Unfold _ | Tuple _ | Record _; _} as p) ->
              let like = match p.pat with
                | Roll _ -> Pat.Roll (wild q1)
                | Unfold _ -> Pat.Unfold (wild q1)
                | Tuple ps -> Tuple (List.map (fun _ -> wild q1) ps)
                | _ -> Record {fields = []; rest = true}
              in
              head rows {q1 with pat = like} q
            | Some p ->
              let tags, tail = tags (row_type p.ty) in
              let tags = List.filter_map (fun (tag, field) ->
                  match field.shape with Absent -> None | _ -> Some tag) tags in
              let seen = List.filter_map (function {pat = Variant (tag, _); _} -> Some tag | _ -> None) heads in
              if tail = None && List.for_all (fun tag -> List.mem tag seen) tags then
                List.exists (fun tag -> head rows {q1 with pat = Variant (tag, Some (wild q1))} q) tags
              else go (List.filter_map (function p :: rest when is_wild p -> Some rest | _ -> None) rows) q
          end
        | Roll p -> go (specialize 1 (function {pat = Roll p; _} -> Some [p] | _ -> None)) (p :: q)
        | Unfold p -> go (specialize 1 (function {pat = Unfold p; _} -> Some [p] | _ -> None)) (p :: q)
        | Tuple ps ->
          go (specialize (List.length ps) (function {pat = Tuple ps; _} -> Some ps | _ -> None)) (ps @ q)
        | Record {fields; _} ->
          let names = names (fields :: records heads) in
          go (specialize (List.length names)
                (function {pat = Record {fields; _}; _} as p -> Some (fields_of p names fields) | _ -> None))
            (fields_of q1 names fields @ q)
        | Variant (tag, sub) ->
          let sub = Option.value sub ~default:(wild q1) in
          go (specialize 1 (function
              | {pat = Variant (tag', q); _} as p when String.equal tag tag' -> Some [Option.value q ~default:(wild p)]
              | _ -> None))
            (sub :: q)
        | _ -> true
      in
      go (List.filter_map (fun p -> if unread [p] || erroneous p then None else Some [p]) earlier) [q]

    (* The places in a pattern [p] where it binds a variable: the variable's
       name, the pattern there, and given another pattern for there, [p] with
       it in place. A place within one side of an `or` gives that side alone,
       which matches at least what it would there. *)
    let rec places (p : _ pat) =
      let around put = List.map (fun (name, q, put') -> name, q, fun r -> put (put' r)) in
      match p.pat with
      | Var name -> [name, p, Fun.id]
      | As (q, name) -> (name, p, Fun.id) :: around (fun r -> {p with pat = As (r, name)}) (places q)
      | Or (q, r) -> places q @ places r
      | pat ->
        List.concat (List.mapi (fun i q ->
            around (fun r -> {p with pat = (let j = ref (-1) in Pat.map (fun q -> incr j; if !j = i then r else q) pat)})
              (places q))
            (Pat.parts pat))

    (* A clause's pattern [p], with what each variable it binds to a variant
       is narrowed to what gets past the [earlier] clauses and matches [p]
       there: each tag it can't be there has a fresh flag, and if it can't be
       any tag other than those listed, the rest is fresh too. A value can't
       be one of those, so they can be taken to be present with any type, or
       absent. [binds] has the variables' types narrowed too. *)
    let narrow (earlier : _ pat list) binds (p : _ pat) =
      let places = places p in
      (* Whether a variable at [mine] can be [tag] there, where "" is a tag no
         one can write, standing for any tag not listed *)
      let can_be mine tag =
        List.exists (fun (_, (q : _ pat), put) ->
            let tagged (a : _ pat) = {a with pat = Variant (tag, Some (wild a))} in
            (* What's there with [tag], as patterns *)
            let there =
              match q.pat with
              | Var _ -> [tagged q]
              | _ ->
                List.filter_map (fun (a : _ pat) ->
                    match a.pat with
                    | Variant (tag', _) -> if String.equal tag tag' then Some a else None
                    | _ -> Some (tagged a))
                  (alternatives q)
            in
            List.exists (fun a -> useful earlier (put a)) there)
          mine
      in
      let names = List.sort_uniq String.compare (List.map (fun (name, _, _) -> name) places) in
      let narrowed = List.filter_map (fun name ->
          let mine = List.filter (fun (name', _, _) -> String.equal name name') places in
          let _, (q : _ pat), _ = List.hd mine in
          match (prune q.ty).shape with
          | Variant r ->
            let fields, rest = distinct r in
            let fields' = List.map (fun (tag, field) -> tag, if can_be mine tag then field else fresh ()) fields in
            let rest' = match rest with Some _ when not (can_be mine "") -> Some (fresh ()) | rest -> rest in
            if List.for_all2 (fun (_, a) (_, b) -> a == b) fields fields' && rest' == rest then None
            else Some (name, make (Variant {fields = fields'; rest = rest'}))
          | _ -> None)
          names
      in
      binds := List.map (fun (name, ty) -> name, Option.value (List.assoc_opt name narrowed) ~default:ty) !binds;
      let rec retype (p : _ pat) =
        let p = {p with pat = Pat.map retype p.pat} in
        match p.pat with
        | Var name | As (_, name) ->
          Option.fold ~none:p ~some:(fun ty -> {p with ty}) (List.assoc_opt name narrowed)
        | _ -> p
      in
      if narrowed = [] then p else retype p

    let exhaustive ?read pats =
      let found = ref [] in
      let missing closed = missing_value ?read found closed pats in
      match missing (fun _ -> true) with
      | Some w -> Some (Missing w)
      | None when read <> None -> Option.map (fun w -> Missing w) (missing (fun _ -> false))
      | None ->
        let forced = List.filter (fun (v, _) -> missing (fun v' -> v' != v) <> None) !found in
        match missing (fun v -> List.mem_assq v forced) with
        | None -> List.iter close forced; None
        | Some _ -> Some Ambiguous

  end
  include Patterns

  module Checking = struct
    (* Checking builds the typed tree from the untyped one. A node with a type
       error has the error as its type, and the error is reported to the front
       end the program was read from, at the node's location. *)

    type 'loc scope = {
      vars : (string * t) list;
      types : (string * t) list; (* names bound by `abstract` and `type` *)
      consts : string list; (* the variables known before running *)
      report : 'loc -> error -> unit;
      (* Given each hole and wildcard's location, the variables in scope there,
         those of them known before running, and the type expected of it *)
      holes : ('loc -> (string * t) list -> (string * t) list -> t -> unit) option;
      inferred : 'loc inferred list ref; (* literals written without notations, last first *)
      (* The innermost `recur`'s and `corecur`'s index, with the `forget`s and
         `^`s within them, which are checked once their bodies are *)
      recursion : 'loc reindexing option;
      corecursion : 'loc reindexing option;
    }

    (* An index, and each `forget` or `^` within its recursion, where it is,
       with the type with the index, and the type without it *)
    and 'loc reindexing = {index : abstract; pending : ('loc * t * t) list ref}

    (* A literal whose notation is inferred, once its type is known well
       enough that only one of the notations [known] where it's written fits *)
    and 'loc inferred = {literal : literal; ty : t; known : (string * t) list; at : 'loc}

    (* The variables in scope, each once, the innermost first, other than
       what's imported *)
    let visible scope =
      List.fold_left (fun acc (name, ty) ->
          if List.mem_assoc name acc || Expr.is_import name then acc else acc @ [name, ty])
        [] scope.vars

    (* The variables known before running in scope, each once *)
    let known scope = List.filter (fun (name, _) -> List.mem name scope.consts) (visible scope)

    (* Tells [scope.holes] of a hole or wildcard *)
    let hole scope loc expected =
      Option.iter (fun holes -> holes loc (visible scope) (known scope) expected) scope.holes

    (* [scope] with [binds] in it, which are known before running if [const] *)
    let within scope ~const binds =
      let names = List.map fst binds in
      {scope with vars = binds @ scope.vars;
                  consts = (if const then names else [])
                           @ List.filter (fun name -> not (List.mem name names)) scope.consts}

    (* A node, unless it has [problem], which becomes its type *)
    let mark scope (e : _ expr) problem =
      match problem with
      | None -> e
      | Some problem -> scope.report e.loc problem; {e with ty = error problem}

    let pmark scope (p : _ pat) problem =
      match problem with
      | None -> p
      | Some problem -> scope.report p.loc problem; {p with ty = error problem}

    (* Checks return the problem they find, if any. Here, that [found] doesn't
       unify with [expected]. *)
    let expect expected found =
      match unify expected found with
      | Ok () -> None
      | Error why -> Some (Mismatch {expected; found; why})

    (* The first problem: [problem], or else the one [next] finds *)
    let first problem next = if problem = None then next () else problem

    (* For `the T e`, e has type T with each abstract type written in T replaced
       by its underlying type, so T can be a whole signature *)
    let repr ty =
      copy (fun ty ->
          match ty.shape with
          | Rigid r -> Some r.view
          | _ -> None)
        ty

    let tagged tag payload =
      variant [tag, payload] ~rest:(fresh ())

    (* The naturals, in decimal notation *)
    let natural () =
      recursive ~notations:[Decimal] (unit ()) (fun nat -> variant ["succ", nat; "zero", unit ()])

    (* Bytes, as their bits, most significant first *)
    let byte () =
      let bit () = variant ["0", unit (); "1", unit ()] in
      tuple (List.init 8 (fun _ -> bit ()))

    (* Lists of [item] *)
    let list item =
      recursive (unit ()) (fun l -> variant ["cons", tuple [item; l]; "nil", unit ()])

    (* A literal as a notation is given it, and gives it back: a numeral's
       sign and magnitude, a character's code point, or a string's bytes *)
    let numeral () = ["plus", natural (); "minus", natural ()]
    let character () = ["char", natural ()]
    let string () = ["string", list (byte ())]
    let given = function Number _ -> numeral () | Char _ -> character () | String _ -> string ()

    (* A document, which a notation can show a value as but not read: a list
       of blocks, of inline text. Text is bytes. *)
    let document () =
      let text () = list (byte ()) in
      let inline = recursive (unit ()) (fun i ->
          variant ["text", text (); "emph", list i; "strong", list i;
                   "code", text (); "link", tuple [list (byte ()); list i]])
      in
      let block = recursive (unit ()) (fun b ->
          variant ["para", list inline; "heading", tuple [natural (); list inline];
                   "items", list b; "code", text ()])
      in
      ["doc", list block]

    (* How a notation shows values of type [ty], as any literal, or as a
       document *)
    let shows ty =
      func ty (variant (numeral () @ character () @ string () @ document ()))

    (* A notation for values of type [ty]: how it reads literals like
       [written], as [ty] or something else that says why not, and how it
       shows values, as any literal. It may read other literals too. *)
    let notation written ty =
      let read = func (variant (given written) ~rest:(fresh ())) (variant ["ok", ty] ~rest:(fresh ())) in
      record ["read", read; "show", shows ty] ~rest:(fresh ())

    (* A type with the note of the notation [binding] holds, or a field within
       it, and the problem [check] finds with that notation's type, if any *)
    let noted binding fields check =
      let ty = {(fresh ()) with notes = notes [Read {binding; fields}]} in
      let rec go held = function
        | [] -> check ty held
        | field :: fields ->
          let inner = fresh () in
          first (expect (record [field, inner] ~rest:(fresh ())) held) (fun () -> go inner fields)
      in
      ty, go (instantiate binding) fields

    (* The type of literals like [written] in a notation, and the problem with
       it, if any *)
    let notated written binding fields =
      let reads given = record ["read", func given (fresh ())] ~rest:(fresh ()) in
      noted binding fields (fun ty held ->
          if fits (reads (fresh ())) held && not (fits (reads (variant (given written) ~rest:(fresh ()))) held)
          then Some (Not_read written)
          else expect (notation written ty) held)

    (* The type of values shown in a notation, and the problem with it, if
       any. It needn't read anything. *)
    let shown binding fields =
      noted binding fields (fun ty held -> expect (record ["show", shows ty] ~rest:(fresh ())) held)

    (* What [f] gives, from the type of the variable [name] where it's bound,
       if it can hold a notation: one known before the program runs *)
    let with_notation scope name f =
      match List.assoc_opt name scope.vars with
      | None -> fresh (), Some (Unbound_variable name)
      | Some _ when not (List.mem name scope.consts) -> fresh (), Some (Not_constant name)
      | Some binding -> f binding

    (* The notations among [known] variables, and fields within them a few
       deep, that read literals like [written] as [ty]. Only how they read is
       checked, which is all that tells them apart; the rest of the one
       chosen is checked once it's filled in. The variables' types are walked
       as they're bound, and only a record with .read is instantiated, to
       check it. *)
    let notations_for known written ty =
      let wanted =
        record ["read", func (variant (given written) ~rest:(fresh ())) (variant ["ok", ty] ~rest:(fresh ()))]
          ~rest:(fresh ())
      in
      let rec within depth name fields ty =
        match row_of `Record ty with
        | Some row ->
          let fields' = members `Record row in
          (if List.mem_assoc "read" fields' && fits wanted (instantiate ty) then [name, fields] else [])
          @ (if depth > 0 then List.concat_map (fun (field, ty) -> within (depth - 1) name (fields @ [field]) ty) fields'
             else [])
        | None -> []
      in
      List.concat_map (fun (name, ty) -> within 2 name [] ty) known

    (* A literal's type, and the problem with it, if any. Its notation must be
       known before the program runs. Without one, it's inferred once the
       program is checked, so until then its type is weak: never generalized,
       so it's the same type everywhere it's used. *)
    let literal scope at n =
      match n.notation with
      | None ->
        let ty = fresh ~level:0 () in
        scope.inferred := {literal = n; ty; known = known scope; at} :: !(scope.inferred);
        ty, None
      | Some (name, fields) -> with_notation scope name (fun binding -> notated n.written binding fields)

    (* Fills in the notations of literals written without them. Each is the one
       notation that fits, of those known where it's written. Filling one in
       can pin down the types of others, so it goes in order, until none can be.
       The rest have none that fits, or more than one. *)
    let infer report inferred =
      (* The rest, once the first that only one notation fits is filled in *)
      let rec fill before = function
        | [] -> None
        | n :: after ->
          match notations_for n.known n.literal.written n.ty with
          | [name, fields] ->
            n.literal.notation <- Some (name, fields);
            n.literal.inferred <- true;
            let ty, problem = notated n.literal.written (List.assoc name n.known) fields in
            Option.iter (report n.at) (first problem (fun () -> expect n.ty ty));
            Some (List.rev_append before after)
          | _ -> fill (n :: before) after
      in
      let rec go pending =
        match fill [] pending with
        | Some rest -> go rest
        | None ->
          List.iter (fun n ->
              if not (is_error (prune n.ty)) then
                match notations_for n.known n.literal.written n.ty with
                | [] -> report n.at (No_notation (n.literal.written, n.ty))
                | choices -> report n.at (Ambiguous_notation choices))
            pending
      in
      go inferred


    (* A type annotation's type, with the problems in it reported at [loc].
       Each type variable stands for one type throughout. Within `rec 'a.
       body`, 'a is the recursive type, except in a function type's
       parameters, where it wouldn't be strictly positive. The parts with
       problems are errors, which unify with anything. *)
    let annotation scope loc ann =
      let vars = ref [] and problems = ref [] in
      let problem p =
        problems := p :: !problems;
        error p
      in
      (* The variable named [name], of a kind, `Flag or `Type *)
      let var kind name =
        match List.assoc_opt name !vars with
        | Some (kind', ty) when kind' = kind -> ty
        | Some _ -> problem (Flag_and_type name)
        | None ->
          let ty = fresh () in
          vars := (name, (kind, ty)) :: !vars;
          ty
      in
      let rec go binders : Annot.t -> t = function
        | Var name ->
          begin match List.assoc_opt name binders with
            | Some (Some ty) -> ty
            | Some None -> problem (Not_positive name)
            | None -> var `Type name
          end
        | Name name ->
          begin match List.assoc_opt name scope.types with
            | Some ty -> instantiate ty
            | None -> problem (Unknown_type name)
          end
        | Tuple items -> tuple (List.map (go binders) items)
        | Record r -> make (Record (row binders r))
        | Variant r -> make (Variant (row binders r))
        | Function (input, output) ->
          let params = List.map (fun (name, _) -> name, None) binders in
          func (go params input) (go binders output)
        | Rec (name, body) -> recursive (fresh ()) (fun ty -> go ((name, Some ty) :: binders) body)
        | Corec (name, body) -> recursive ~co:true (fresh ()) (fun ty -> go ((name, Some ty) :: binders) body)
      and row binders ({fields; rest} : Annot.row) =
        let field : Annot.field -> t = function
          | Present ty -> present (go binders ty)
          | Absent -> absent ()
          | Flag None -> fresh ()
          | Flag (Some name) -> var `Flag name
        in
        {fields = List.map (fun (name, f) -> name, field f) fields; rest = Option.map (go binders) rest}
      in
      let ty = go [] ann in
      List.iter (scope.report loc) (List.rev !problems);
      ty

    (* The names patterns bind, with their types *)
    type binds = (string * t) list ref

    let bind (binds : binds) name ty =
      if List.mem_assoc name !binds then Some (Bound_twice name)
      else (binds := (name, ty) :: !binds; None)

    (* Checking is bidirectional: each node is checked against the type
       expected of it, which is passed down to its parts as far as it's
       known, so a problem is found where it is.

       A node made of parts has a [shape]: its type, with a variable for each
       part's. If the [expected] type has that shape, the parts are checked
       against what it has there. Otherwise they're checked against the
       variables, and the problem is the node's, found with the parts' types
       filled in. Returns the checked parts, and the problem. *)
    let against expected shape parts =
      match unify expected shape with
      | Ok () -> parts (), None
      | Error _ ->
        let parts = parts () in
        parts, expect expected shape

    let slots fields = List.map (fun (name, _) -> name, fresh ()) fields

    (* Checks each of [xs] against its slot's type *)
    let each check xs slots = List.map2 (fun (name, x) (_, ty) -> name, check ty x) xs slots

    (* A node found to have type [ty], unless it has [problem], must have the
       expected type *)
    let found expected ty problem = first problem (fun () -> expect expected ty)

    (* A copy of a type with fresh variables in place of its own, sharing a
       copy for each, and with [index] given each recursive type's index *)
    let refresh ?index () =
      let fresh_for = memo () in
      copy ?index (fun ty ->
          match ty.shape with
          | Var {contents = Unbound u} -> Some (fresh_for u.id fresh)
          | _ -> None)

    (* Within a recursion's body, a type with its index and a type without it,
       one of each given by a `forget` or `^`. Once the body is checked, the
       type with it is known, as far as it's used there, and it's the other
       with the index made absent. If the type with it wasn't known, they're
       the same, which they can't be if that has it after all. *)
    let reindex scope form {index; pending} =
      let absent = copy (fun ty -> match ty.shape with Rigid r when r.abs == index -> Some (unit ()) | _ -> None) in
      List.iter (fun (loc, indexed, plain) ->
          let problem = first (expect plain (absent indexed)) (fun () ->
              if mentions [index] plain then Some (Still_indexed form) else None)
          in
          Option.iter (scope.report loc) problem)
        (List.rev !pending)

    (* Checks a pattern against the type of what it matches, adding the names
       it binds to [binds]. Given a [layer], it's a recur's root pattern, whose
       unrolling at the top gives that layer, rather than the matched type's. *)
    let rec pattern ?layer scope binds expected (p : _ Pat.untyped) : _ pat =
      let node pat ty problem = pmark scope {pat; ty; loc = p.loc} problem in
      match p.pat with
      | Var name -> node (Var name) expected (bind binds name expected)

      | Wildcard -> hole scope p.loc expected; node Wildcard expected None

      | Tuple items ->
        let slots = List.map (fun _ -> fresh ()) items in
        let ty = tuple slots in
        let items, problem = against expected ty (fun () -> List.map2 (pattern scope binds) slots items) in
        node (Tuple items) ty problem

      (* With `..`, it matches records with more fields *)
      | Record {fields; rest} ->
        let slots = slots fields in
        let ty = record slots ?rest:(if rest then Some (fresh ()) else None) in
        let fields, problem = against expected ty (fun () -> each (pattern scope binds) fields slots) in
        node (Record {fields; rest}) ty problem

      | Variant (tag, q) ->
        let payload = if q = None then unit () else fresh () in
        let ty = tagged tag payload in
        let q, problem = against expected ty (fun () -> Option.map (pattern scope binds payload) q) in
        node (Variant (tag, q)) ty problem

      | Roll q ->
        begin match layer with
          | Some layer -> node (Roll (pattern scope binds layer q)) expected None
          | None ->
            let body = fresh () in
            let ty = recursive (fresh ()) (fun _ -> body) in
            let q, problem = against expected ty (fun () -> pattern scope binds body q) in
            node (Roll q) ty problem
        end

      (* Only codata that's all there, with its index absent, can be
         unfolded. Its layer's existentials, if it's known to have any, are
         opened, each to a new abstract type. *)
      | Unfold q when (match (prune expected).shape with Recurs {co = true; exists = _ :: _; _} -> true | _ -> false) ->
        let ty = prune expected in
        let r = match ty.shape with Recurs r -> r | _ -> assert false in
        let problem = expect (unit ()) r.index in
        node (Unfold (pattern scope binds (open_layer ty r) q)) ty problem

      | Unfold q ->
        let body = fresh () in
        let ty = recursive ~co:true (unit ()) (fun _ -> body) in
        let q, problem = against expected ty (fun () -> pattern scope binds body q) in
        let problem =
          match problem, (prune expected).shape with
          | Some _, Recurs {co = true; index; _} ->
            begin match (prune index).shape with Rigid {abs; _} -> Some (Unfolds_unmade abs.name) | _ -> problem end
          | _ -> problem
        in
        node (Unfold q) ty problem

      | As (q, name) ->
        let q = pattern ?layer scope binds expected q in
        node (As (q, name)) expected (bind binds name expected)

      | The (ann, q) ->
        let ty = annotation scope p.loc ann in
        let q = pattern ?layer scope binds (repr ty) q in
        node (The (ann, q)) ty (expect expected ty)

      | Literal n ->
        let n = {n with notation = n.notation} in (* a copy, to fill in if inferred *)
        let ty, problem = literal scope p.loc n in
        node (Literal n) ty (found expected ty problem)

      (* Both sides must bind the same names, with the same types. All of them
         are bound either way, so none are found unbound. *)
      | Or (q, r) ->
        let left = ref [] and right = ref [] in
        let q = pattern ?layer scope left expected q in
        let r = pattern ?layer scope right expected r in
        let same = List.compare_lengths !left !right = 0
                   && List.for_all (fun (name, _) -> List.mem_assoc name !right) !left in
        let problem =
          if not same then Some Or_binds
          else List.find_map (fun (name, ty) -> expect ty (List.assoc name !right)) !left
        in
        let extra = List.filter (fun (name, _) -> not (List.mem_assoc name !left)) !right in
        let bound = List.filter_map (fun (name, ty) -> bind binds name ty) (!left @ extra) in
        node (Or (q, r)) expected (first problem (fun () -> List.nth_opt bound 0))

    (* What's checked a step at a time: what's left, unless it's done *)
    type 'a step = Checked of 'a | Checking of (unit -> 'a step)

    let rec finish = function
      | Checked x -> x
      | Checking rest -> finish (rest ())

    let rec check scope expected (e : _ Expr.untyped) : _ expr =
      let node expr ty problem = mark scope {expr; ty; loc = e.loc; comment = e.comment} problem in
      match e.expr with
      | Var name ->
        begin match List.assoc_opt name scope.vars with
          | Some ty ->
            let ty = instantiate ty in
            node (Var name) ty (expect expected ty)
          | None -> node (Var name) expected (Some (Unbound_variable name))
        end

      | Hole -> hole scope e.loc expected; node Hole expected None

      | Literal n ->
        let n = {n with notation = n.notation} in (* a copy, to fill in if inferred *)
        let ty, problem = literal scope e.loc n in
        node (Literal n) ty (found expected ty problem)

      (* A file that can't be imported has an error as its type, saying why *)
      | Import hash ->
        begin match List.assoc_opt (Expr.import_name hash) scope.vars with
          | Some {shape = Error problem; _} -> node (Import hash) expected (Some problem)
          | Some ty ->
            let ty = instantiate ty in
            node (Import hash) ty (expect expected ty)
          | None -> node (Import hash) expected (Some (Unimportable {hash; why = "it isn't there"}))
        end

      (* A field of a variable whose type is known to be a record with it:
         only the field's type is instantiated, rather than the whole
         record's, like a module's for each of its functions used *)
      | Field ({expr = Var v; loc; comment}, name)
        when (match Option.map prune (List.assoc_opt v scope.vars) with
            | Some {shape = Record r; _} -> List.mem_assoc name (members `Record r)
            | _ -> false) ->
        let row = match (prune (List.assoc v scope.vars)).shape with Record r -> r | _ -> assert false in
        let ty = instantiate (List.assoc name (members `Record row)) in
        let left = mark scope {expr = Var v; ty = record [name, ty] ~rest:(fresh ()); loc; comment} None in
        node (Field (left, name)) ty (expect expected ty)

      | Field (left, name) ->
        let left = check scope (fresh ()) left in
        let ty = fresh () in
        let record = record [name, ty] ~rest:(fresh ()) in
        node (Field (left, name)) ty (found expected ty (expect record left.ty))

      (* Each argument is checked against the parameter of the function the
         ones before it give *)
      | Apply {f; args} ->
        let f = check scope (fresh ()) f in
        let rec apply i fn problem = function
          | [] -> [], fn, problem
          | arg :: rest ->
            let fn = open_exists fn in
            let input = fresh () and output = fresh () in
            let too_many =
              match (prune fn).shape with
              | Var _ | Function _ | Error _ -> None
              | _ when i > 0 -> Some (Too_many_arguments {given = List.length args; takes = i})
              | _ -> None
            in
            let arg, mismatch =
              match too_many with
              | Some _ -> check scope input arg, too_many
              | None -> against (func input output) fn (fun () -> check scope input arg)
            in
            let args, output, problem = apply (i + 1) output (first problem (fun () -> mismatch)) rest in
            arg :: args, output, problem
        in
        let args, output, problem = apply 0 f.ty None args in
        node (Apply {f; args}) output (found expected output problem)

      (* Each clause's pattern is checked before its body, so its variables'
         types are known there.

         Like a function's body, each clause's body is checked a function
         level deeper, against a copy of the type expected, so the abstract
         types it introduces are existential. Clauses with them are joined as
         if each were a function called right away: their types must be the
         same up to renaming them, and the match opens them afresh. *)
      | Match (left, clauses) ->
        let ty = fresh () in
        let left = check scope ty left in
        let joined = ref None and earlier = ref [] in
        let clauses = List.mapi (fun i (pat, body) ->
            let binds = ref [] in
            let pat = pattern scope binds ty pat in
            (* A clause's variables are only what gets past the clauses
               before, and what its pattern matches *)
            let pat = narrow !earlier binds pat in
            earlier := !earlier @ [pat];
            incr fun_level;
            let output = refresh () expected in
            let body = check (within scope ~const:false !binds) output body in
            decr fun_level;
            let exists = existentials output in
            let problem =
              if exists = [] then expect expected output
              else
                let thunk = func (unit ()) output ~exists in
                match !joined with
                | None -> joined := Some (thunk, i); None
                | Some (first, _) -> expect first thunk
            in
            pat, mark scope body problem)
            clauses
        in
        (* The first clause with existentials is where they don't match the
           other clauses, if they don't *)
        let clauses =
          match !joined with
          | None -> clauses
          | Some (first, at) ->
            let opened = match (open_exists first).shape with Function fn -> fn.output | _ -> assert false in
            let problem = expect expected opened in
            List.mapi (fun i (pat, body) -> pat, if i = at then mark scope body problem else body) clauses
        in
        node (Match (left, clauses)) expected (exhaustive (List.map fst clauses))

      | Tuple items ->
        let slots = List.map (fun _ -> fresh ()) items in
        let ty = tuple slots in
        let items, problem = against expected ty (fun () -> List.map2 (check scope) slots items) in
        node (Tuple items) ty problem

      (* `{f = x, ..r}` has r's fields, other than f, which it may or may not
         have, so a field can be replaced by one of another type *)
      | Record {fields; rest} ->
        let slots = slots fields in
        let tail = Option.map (fun _ -> fresh ()) rest in
        let ty = record slots ?rest:tail in
        let extended = make (Record {fields = List.map (fun (name, _) -> name, fresh ()) slots; rest = tail}) in
        let (fields, rest), problem =
          against expected ty (fun () ->
              let fields = each (check scope) fields slots in
              fields, Option.map (check scope extended) rest)
        in
        node (Record {fields; rest}) ty problem

      | Variant (tag, x) ->
        let payload = if x = None then unit () else fresh () in
        let ty = tagged tag payload in
        let x, problem = against expected ty (fun () -> Option.map (check scope payload) x) in
        node (Variant (tag, x)) ty problem

      | Roll x ->
        let body = fresh () in
        let ty = recursive (unit ()) (fun _ -> body) in
        let x, problem = against expected ty (fun () -> check scope body x) in
        node (Roll x) ty problem

      (* A layer of codata has the index of what's below it, so within a
         `corecur`, a layer over what it's yet to make is yet to be too *)
      | Fold x ->
        let body = fresh () in
        let ty = recursive ~co:true (fresh ()) (fun _ -> body) in
        let x, problem = against expected ty (fun () -> check scope body x) in
        node (Fold x) ty problem

      (* `forget e` is e, without the innermost `recur`'s index, and `^e` is e,
         with the innermost `corecur`'s *)
      | Forget x ->
        let indexed = fresh () and plain = fresh () in
        let x = check scope indexed x in
        begin match scope.recursion with
          | Some {pending; _} ->
            pending := (e.loc, indexed, plain) :: !pending;
            node (Forget x) plain (expect expected plain)
          | None -> node (Forget x) expected (Some (Outside "forget"))
        end

      | Finished x ->
        let indexed = fresh () and plain = fresh () in
        let x = check scope plain x in
        begin match scope.corecursion with
          | Some {pending; _} ->
            pending := (e.loc, indexed, plain) :: !pending;
            node (Finished x) indexed (expect expected indexed)
          | None -> node (Finished x) expected (Some (Outside "^"))
        end

      | Let _ | Abstract _ | Alias _ -> finish (stepping scope expected e (fun e -> Checked e))

      | The (ann, x) ->
        let ty = annotation scope e.loc ann in
        let x = check scope (repr ty) x in
        node (The (ann, x)) ty (expect expected ty)

      (* `e using v.f...` has e's type, with the notation's note, so its values
         are shown in it *)
      | Notated (x, (name, fields)) ->
        let ty, problem = with_notation scope name (fun binding -> shown binding fields) in
        let x = check scope ty x in
        node (Notated (x, (name, fields))) ty (found expected ty problem)

      | Function {params; body} ->
        let (params, body), ty, problem = lambda scope expected params body in
        node (Function {params; body}) ty problem

      (* body is checked with the builder bound like a let's, so each bind and
         pure instantiates its type *)
      | With {builder; body} ->
        incr level;
        let ty = fresh () in
        let builder = check scope ty builder in
        decr level;
        generalize ty;
        let body = check (within scope ~const:false [Expr.builder_name, ty]) expected body in
        node (With {builder; body}) expected None

      (* `let p <- e in body` is checked as builder.bind e (fun p -> body) *)
      | Bind {pat; defn; body} ->
        let bind, problem = builder scope "bind" in
        let defn_ty = fresh () and rest = fresh () and output = fresh () in
        let shape = func defn_ty (func rest output) in
        let ((defn, pat, body), continuation), mismatch =
          against shape bind (fun () ->
              let defn = check scope defn_ty defn in
              let (params, body), ty, problem = lambda scope rest [pat] body in
              (* The builder may run it more than once, each time with its
                 own abstract types *)
              let problem =
                match ty.shape with
                | Function {exists = abs :: _; _} -> Some (Escapes_bind abs.name)
                | _ -> problem
              in
              (defn, List.hd params, body), problem)
        in
        let problem = first problem (fun () -> first mismatch (fun () -> continuation)) in
        node (Bind {pat; defn; body}) output (found expected output problem)

      (* `pure e` is checked as builder.pure e *)
      | Pure x ->
        let pure, problem = builder scope "pure" in
        let arg = fresh () and output = fresh () in
        let shape = func arg output in
        let x, mismatch = against shape pure (fun () -> check scope arg x) in
        node (Pure x) output (found expected output (first problem (fun () -> mismatch)))

      (* `recur name(p <- e, acc = init, ...) do body`. Within body, [name]
         continues with a subterm of e and new accumulators. p matches e, and
         its `&` unrolls e's top layer, whose subterms get a fresh index, so
         only they can be continued with. The index is one of the abstract
         types each iteration introduces, which can't leave it, except that
         the result may give out subterms: on the way out the index becomes
         e's own, since they're still e's subterms. What p binds with `as`,
         outside its `&`, is e itself, at e's own type.

         The accumulators are parameters of the result, as if body were
         `fun acc ... -> body`, so the index can't be passed back in,
         through them or any other parameter of the result: the next
         iteration, or whoever applies the result, would take what it's given
         as its own subterms. That's checked by the index's polarity in the
         result's type, and its escaping anywhere else like an existential's
         level.

         p and the accumulators are checked a function level deeper, so the
         variables in them can't be unified with anything outside, and the
         index can be in an accumulator's type where it's taken in, like a
         continuation's parameter. The inits are checked there too, before
         body, so their types (and existential types) are known in it; they
         can't call [name], so being given subterms is harmless. e is only
         checked against the layer p matches once body is. *)
      | Recur {name; root; input; accs; body} ->
        let input_ty = fresh () in
        let level = !fun_level + 1 in
        fun_level := level;
        let binds = ref [] in
        let root_ty = fresh () in
        let rec unrolls (p : _ Pat.untyped) =
          match p.pat with
          | Roll _ -> true
          | As (q, _) | The (_, q) -> unrolls q
          | Or (q, r) -> unrolls q && unrolls r
          | _ -> false
        in
        let unrolled = match root.pat with Wildcard -> true | _ -> unrolls root in
        let root = pattern ~layer:root_ty scope binds input_ty root in
        let root = pmark scope root (if unrolled then exhaustive [root] else Some Not_unrolled) in
        decr fun_level;
        let input = check scope input_ty input in
        fun_level := level;
        let accs = List.map (fun (p, init) ->
            let ty = fresh () in
            let p = pattern scope binds ty p in
            let init = check scope ty init in
            ty, (pmark scope p (exhaustive [p]), init))
            accs
        in
        let acc_tys = List.map fst accs and accs = List.map snd accs in
        let index = abstract name (unit ()) in
        let layer = recursive (make (Rigid {abs = index; view = unit ()})) (fun _ -> root_ty) in
        (* What's known of e's type already is known in body too, like which
           of its functions have existential types. It's a copy, with fresh
           variables for what isn't known, so body can't unify the index with
           them, and fresh indices, since which of its recursive types are
           subterms is up to body. *)
        if (match (prune input_ty).shape with Recurs r -> not r.co | _ -> false) then
          ignore (expect layer (refresh ~index:(fun _ -> fresh ()) () input_ty));
        let output = fresh () in
        let curried inputs = List.fold_right func inputs output in
        let continue_ty = curried (layer :: acc_tys) in
        let counter = !counter in (* abstract types made after this are made within *)
        let recursion = {index; pending = ref []} in
        let inner = within {scope with recursion = Some recursion} ~const:false (!binds @ [name, continue_ty]) in
        let body = check inner output body in
        reindex scope "forget" recursion;
        decr fun_level;
        let result = curried acc_tys in
        let problem =
          if index.fun_level < level then Some (Index_escapes {name; co = false})
          else if negative index result then Some Index_passed_in
          else
            List.find_opt (fun abs -> abs.id > counter) (abstracts result)
            |> Option.map (fun abs -> Escapes_recursion abs.name)
        in
        let outer = fresh () in
        let copy = copy (fun ty -> match ty.shape with Rigid x when x.abs == index -> Some outer | _ -> None) in
        let layer_ty = copy layer and ty = copy output in
        let problem = first problem (fun () -> expect layer_ty input_ty) in
        node (Recur {name; root; input; accs; body}) ty (found expected ty problem)

      (* `corecur name(seed = init, ...) do body`, the dual of `recur`: body is
         the top layer of codata, and [name] makes what's below it, from new
         seeds, when it's looked at. What [name] gives has a fresh index, as
         does a layer over it, and only codata with its index absent can be
         unfolded, so body can't look at what it's yet to make, which would
         never end. Each look runs body once, so codata is productive. On the
         way out, the index becomes absent, since it's all there to look at.
         `^e` gives finished codata the index, so it can go below the layer.

         The index can be anywhere within body, even in the seeds, since
         what has it can only be passed along: it's never made to give
         anything. As in a `recur`, it can't escape. The abstract types each
         iteration introduces can't go on to the next in its seeds, but they
         can be in the layer it makes, whose existentials they become, like a
         function's. The seeds are checked a function level deeper, like a
         `recur`'s accumulators. *)
      | Corecur {name; seeds; body} ->
        let level = !fun_level + 1 in
        fun_level := level;
        let binds = ref [] in
        let seeds = List.map (fun (p, init) ->
            let ty = fresh () in
            let p = pattern scope binds ty p in
            let init = check scope ty init in
            ty, (pmark scope p (exhaustive [p]), init))
            seeds
        in
        let seed_tys = List.map fst seeds and seeds = List.map snd seeds in
        let index = abstract name (unit ()) in
        let layer = fresh () in
        let unmade = recursive ~co:true (make (Rigid {abs = index; view = unit ()})) (fun _ -> layer) in
        let continue_ty = List.fold_right func seed_tys unmade in
        let counter = !counter in
        let corecursion = {index; pending = ref []} in
        let inner = within {scope with corecursion = Some corecursion} ~const:false (!binds @ [name, continue_ty]) in
        let body = check inner layer body in
        reindex scope "^" corecursion;
        decr fun_level;
        let made abs = abs.id > counter in
        let problem =
          if index.fun_level < level then Some (Index_escapes {name; co = true})
          else
            (* In the seeds, or anywhere outside *)
            List.find_opt made (abstracts (tuple seed_tys))
            |> Option.fold ~some:Option.some ~none:(List.find_opt (fun abs -> made abs && abs.fun_level < level) (abstracts layer))
            |> Option.map (fun abs -> Escapes_recursion abs.name)
        in
        let ty = copy (fun ty -> match ty.shape with Rigid x when x.abs == index -> Some (unit ()) | _ -> None) unmade in
        begin match ty.shape with
          | Recurs r -> r.exists <- List.filter made (abstracts r.body)
          | _ -> assert false
        end;
        node (Corecur {name; seeds; body}) ty (found expected ty problem)

    (* The field [name] of the innermost `with`'s builder, a fresh instance of
       it, opened like a function that's applied *)
    and builder scope name =
      match List.assoc_opt Expr.builder_name scope.vars with
      | None -> fresh (), Some (No_builder name)
      | Some ty ->
        let field = fresh () in
        let problem = expect (record [name, field] ~rest:(fresh ())) (instantiate ty) in
        open_exists field, problem

    (* A function's parameters and body, and its type, and the problem with
       it, if any: that it isn't the type expected, among others. Each
       parameter after the first is a function's within it.

       The parameter and body are checked against a refreshed copy of the
       function type expected, unless it has existential types, which the
       body determines. They're copies so that the function's own abstract
       types aren't unified with variables from outside it, which would make
       them the outside's (see [occurs]) rather than existential. *)
    and lambda ?(bound = []) scope expected params body =
      let param, params = match params with p :: ps -> p, ps | [] -> invalid_arg "lambda" in
      incr fun_level;
      let input, output =
        match (prune expected).shape with
        | Function fn when fn.exists = [] ->
          let copy = refresh () in
          copy fn.input, copy fn.output
        | _ -> fresh (), fresh ()
      in
      (* What the parameters before it bind, it can't *)
      let binds = ref bound in
      let param = pattern scope binds input param in
      let problem = exhaustive [param] in
      let inner = within scope ~const:false (List.take (List.length !binds - List.length bound) !binds) in
      let (params, body), within_problem =
        match params with
        | [] -> ([], check inner output body), None
        | _ ->
          let (params, body), _, problem = lambda ~bound:!binds inner output params body in
          (params, body), problem
      in
      decr fun_level;
      let exists = existentials output in
      let escapes = if mentions exists input then Some Escapes_parameter else None in
      let ty = func input output ~exists in
      let problem = first problem (fun () -> first within_problem (fun () -> escapes)) in
      (param :: params, body), ty, found expected ty problem

    (* A chain checked a line at a time, giving what's checked to [k], with
       what's left of it after each line, going into lines whose definitions
       are chains too. What's left keeps the levels it's at, in case
       something else is checked in between. *)
    and stepping : 'a. _ -> _ -> _ -> (_ expr -> 'a step) -> 'a step = fun scope expected e k ->
      let node expr ty problem = mark scope {expr; ty; loc = e.loc; comment = e.comment} problem in
      let pause rest =
        let at = !level and fun_at = !fun_level in
        Checking (fun () -> level := at; fun_level := fun_at; rest ())
      in
      match e.expr with
      (* p and e are checked a level deeper, so that p's variables are
         generalized for body. They're known before running if everything e
         uses is. *)
      | Let {pat; defn; body} ->
        let const =
          List.for_all (fun name -> List.mem name scope.consts)
            (Expr.free (fun (e : _ Expr.untyped) -> e.expr) (fun (p : _ Pat.untyped) -> p.pat) defn)
        in
        incr level;
        let ty = fresh () and binds = ref [] in
        let pat = pattern scope binds ty pat in
        stepping scope ty defn (fun defn ->
            let pat = pmark scope pat (exhaustive [pat]) in
            decr level;
            List.iter (fun (_, ty) -> generalize ty) !binds;
            pause (fun () ->
                stepping (within scope ~const !binds) expected body (fun body ->
                    k (node (Let {pat; defn; body}) expected None))))

      (* body sees t as a new abstract type *)
      | Abstract (name, body) ->
        let scope = {scope with types = (name, rigid name (fresh ())) :: scope.types} in
        stepping scope expected body (fun body -> k (node (Abstract (name, body)) expected None))

      (* body's annotations see T as the annotation, whose variables are
         generalized like a let's, so each use of T has its own *)
      | Alias (name, ann, body) ->
        incr level;
        let ty = annotation scope e.loc ann in
        decr level;
        generalize ty;
        let scope = {scope with types = (name, ty) :: scope.types} in
        stepping scope expected body (fun body -> k (node (Alias (name, ann, body)) expected None))

      | _ -> k (check scope expected e)

    (* The problems with patterns that have literals, once
       [read] gives the patterns they're read as, where checking would have
       found them *)
    let exhaustive_read read (program : _ expr) =
      let problems = ref [] in
      (* Unless checking found them missing something already *)
      let check ty loc pats =
        if unread pats && not (is_error ty) then
          Option.iter (fun problem -> problems := (loc, problem) :: !problems) (exhaustive ~read pats)
      in
      let rec go (e : _ expr) =
        begin match e.expr with
          | Match (_, clauses) -> check e.ty e.loc (List.map fst clauses)
          | Let {pat; _} -> check pat.ty pat.loc [pat]
          | Function {params; _} -> List.iter (fun (p : _ pat) -> check e.ty e.loc [p]) params
          | Recur {root; accs; _} -> List.iter (fun (p : _ pat) -> check p.ty p.loc [p]) (root :: List.map fst accs)
          | Corecur {seeds; _} -> List.iter (fun (p : _ pat) -> check p.ty p.loc [p]) (List.map fst seeds)
          | Bind {pat; _} -> check e.ty e.loc [pat]
          | _ -> ()
        end;
        ignore (Expr.map go Fun.id e.expr)
      in
      go program;
      List.rev !problems

    (* A program, with [vars] in scope, is checked like a let's definition *)
    let program_steps ?(vars = []) ?holes report e =
      level := 0;
      fun_level := 0;
      let inferred = ref [] in
      let scope = {vars; types = []; consts = List.map fst vars; report; holes; inferred;
                   recursion = None; corecursion = None} in
      stepping scope (fresh ()) e (fun e ->
          (* The notations inferred are a step of their own *)
          let at = !level and fun_at = !fun_level in
          Checking (fun () ->
              level := at;
              fun_level := fun_at;
              infer report (List.rev !inferred);
              decr level;
              generalize e.ty;
              Checked e))

    let program ?vars ?holes report e = finish (program_steps ?vars ?holes report e)
  end
  include Checking
end

module Parsing = struct
  (* Where a node was in the source, from its start to its stop *)
  type span = int * int

  type token =
      Let
    | In
    | Fun
    | Using
    | Abstract
    | Type
    | The
    | Rec
    | Recur
    | Forget
    | Corec
    | Corecur
    | Do
    | With
    | Pure
    | Or
    | As
    | Underscore
    | LeftParen
    | RightParen
    | LeftCurly
    | RightCurly
    | LeftSquare
    | RightSquare
    | Comma
    | Arrow
    | LeftArrow
    | Equal
    | Colon
    | Dot
    | DotDot
    | Ampersand
    | Tilde
    | Caret
    | Minus
    | Question
    | Ident of string
    | Field of string
    | Tag of string
    | TypeVar of string
    | Import of string (* `import` and a hash *)
    | Literal of written
    | Comment (* `;` to the end of the line, which goes right before an expression *)
    | EOF

  let string_of_token = function
    | Let -> "let"
    | In -> "in"
    | Fun -> "fun"
    | Using -> "using"
    | Abstract -> "abstract"
    | Type -> "type"
    | The -> "the"
    | Rec -> "rec"
    | Recur -> "recur"
    | Forget -> "forget"
    | Corec -> "corec"
    | Corecur -> "corecur"
    | Do -> "do"
    | With -> "with"
    | Pure -> "pure"
    | Or -> "or"
    | As -> "as"
    | Underscore -> "_"
    | LeftParen -> "("
    | RightParen -> ")"
    | LeftCurly -> "{"
    | RightCurly -> "}"
    | LeftSquare -> "["
    | RightSquare -> "]"
    | Comma -> ","
    | Arrow -> "->"
    | LeftArrow -> "<-"
    | Equal -> "="
    | Colon -> ":"
    | Dot -> "."
    | DotDot -> ".."
    | Ampersand -> "&"
    | Tilde -> "~"
    | Caret -> "^"
    | Minus -> "-"
    | Question -> "?"
    | Ident sym -> sym
    | Field sym -> "." ^ sym
    | Tag sym -> "#" ^ sym
    | TypeVar sym -> "'" ^ sym
    | Import hash -> "import " ^ hash
    | Literal written -> write_literal {written; notation = None; inferred = false}
    | Comment -> "a comment"
    | EOF -> "end of input"

  let line_and_col_of_pos input target =
    let rec aux pos line col =
      if Int.equal pos target then
        (line, col)
      else
        match input.[pos] with
        | '\n' -> aux (pos+1) (line+1) 1
        | _    -> aux (pos+1) line (col+1)
    in
    aux 0 1 1

  let describe input pos msg =
    let line, col = line_and_col_of_pos input pos in
    Printf.sprintf "line %i, column %i: %s" line col msg

  (* A syntax error at [pos], where [expected] would have fit there: a token,
     or `_` for a missing expression or pattern *)
  exception Syntax_error of {pos : int; msg : string; expected : string option}

  let fail ?expected pos msg = raise (Syntax_error {pos; msg; expected})

  let rec skip input pos =
    match input.[pos] with
    | ' ' | '\b' | '\012'
    | '\t' | '\011'
    | '\n' | '\r' -> skip input (pos+1)
    | _ -> pos
    | exception (Invalid_argument _) -> pos

  let is_symbol_char = function
    | 'a'..'z'
    | 'A'..'Z'
    | '0'..'9'
    | '-' | '_' -> true
    | _ -> false

  let tokenize input pos =
    let pos = skip input pos in
    let char pos = if pos < String.length input then input.[pos] else '\000' in

    let symbol start =
      let stop = ref start in
      while is_symbol_char (char !stop) do incr stop done;
      String.sub input start (!stop - start), !stop
    in

    let number minus pos =
      let sym, next = symbol pos in
      if not (String.for_all (function '0'..'9' -> true | _ -> false) sym) then
        fail pos "expected a number";
      match int_of_string_opt sym with
      | Some magnitude -> Literal (Number {minus; magnitude}), next
      | None -> fail pos "number too large"
    in

    (* A character after a backslash: itself, or its name, or u and its code
       point in hex *)
    let character pos =
      let is_alnum = function 'a'..'z' | 'A'..'Z' | '0'..'9' -> true | _ -> false in
      let char_of c next = Literal (Char c), next in
      match char pos with
      | c when is_alnum c ->
        let stop = ref pos in
        while is_alnum (char !stop) do incr stop done;
        let word = String.sub input pos (!stop - pos) in
        let hex = String.sub word 1 (String.length word - 1) in
        if String.length word = 1 then char_of (Char.code c) !stop
        else begin match List.assoc_opt word char_names with
          | Some c -> char_of c !stop
          | None when c = 'u' && 4 <= String.length hex && String.length hex <= 6
                      && String.for_all (function '0'..'9' | 'a'..'f' | 'A'..'F' -> true | _ -> false) hex ->
            let c = int_of_string ("0x" ^ hex) in
            if is_char c then char_of c !stop else fail pos "not a character"
          | None -> fail pos "unknown character name"
        end
      | c when c <= ' ' || c = '\127' -> fail pos "expected a character, or its name, like \\space"
      | c when c < '\128' -> char_of (Char.code c) (pos+1)
      | _ ->
        let d = String.get_utf_8_uchar input pos in
        if Uchar.utf_decode_is_valid d then char_of (Uchar.to_int (Uchar.utf_decode_uchar d)) (pos + Uchar.utf_decode_length d)
        else fail pos "expected a character"
    in

    (* A string from its opening quote, with its escapes: a backslash
       before a quote or a backslash, \n, \t, \r, \b and \f, \u and a code
       point in four hex digits, and \x and a byte in two *)
    let string start =
      let buf = Buffer.create 16 in
      let hex pos digits =
        let text = if pos + digits <= String.length input then String.sub input pos digits else "" in
        if String.length text = digits
        && String.for_all (function '0'..'9' | 'a'..'f' | 'A'..'F' -> true | _ -> false) text
        then int_of_string ("0x" ^ text)
        else fail pos (Printf.sprintf "expected %d hex digits" digits)
      in
      let rec go pos =
        match char pos with
        | '"' -> Literal (String (Buffer.contents buf)), pos + 1
        | '\000' when pos >= String.length input -> fail start "unterminated string"
        | '\\' ->
          let escaped c = Buffer.add_char buf c; go (pos + 2) in
          begin match char (pos+1) with
            | '"' | '\\' as c -> escaped c
            | 'n' -> escaped '\n'
            | 't' -> escaped '\t'
            | 'r' -> escaped '\r'
            | 'b' -> escaped '\b'
            | 'f' -> escaped '\012'
            | 'x' -> Buffer.add_char buf (Char.chr (hex (pos+2) 2)); go (pos + 4)
            | 'u' ->
              let c = hex (pos+2) 4 in
              if not (is_char c) then fail (pos+2) "not a character";
              Buffer.add_utf_8_uchar buf (Uchar.of_int c);
              go (pos + 6)
            | _ -> fail (pos+1) "unknown escape"
          end
        | c -> Buffer.add_char buf c; go (pos + 1)
      in
      go (start + 1)
    in

    (* `import`, and the hash or name of the file it imports, as a part of
       it *)
    let imported pos =
      let start = skip input pos in
      match symbol start with
      | _, next when next = start -> fail start "expected a file's hash or name"
      | target, next -> Import target, next
    in

    let prefixed token =
      match symbol (pos+1) with
      | _, next when Int.equal next (pos+1) -> fail pos "expected a name"
      | sym, next -> token sym, next
    in

    match char pos with
    | 'a'..'z'
    | 'A'..'Z'
    | '_' ->
      let sym, next = symbol pos in
      let token =
        match sym with
        | "let" -> Let
        | "in" -> In
        | "fun" -> Fun
        | "using" -> Using
        | "abstract" -> Abstract
        | "type" -> Type
        | "the" -> The
        | "rec" -> Rec
        | "recur" -> Recur
        | "forget" -> Forget
        | "corec" -> Corec
        | "corecur" -> Corecur
        | "do" -> Do
        | "with" -> With
        | "pure" -> Pure
        | "or" -> Or
        | "as" -> As
        | "_" -> Underscore
        | _ -> Ident sym
      in
      if sym = "import" then imported next else token, next

    (* A numeral, which is digits only, maybe after a minus sign *)
    | '0'..'9' -> number false pos
    | '-' when '0' <= char (pos+1) && char (pos+1) <= '9' -> number true (pos+1)
    | '\\' -> character (pos+1)
    | '"' -> string pos

    | '.' when char (pos+1) = '.' -> DotDot, pos+2
    | '.' when is_symbol_char (char (pos+1)) -> prefixed (fun sym -> Field sym)
    | '.' -> Dot, pos+1
    | '#' -> prefixed (fun sym -> Tag sym)
    | '\'' -> prefixed (fun sym -> TypeVar sym)

    | '-' when char (pos+1) = '>' -> Arrow, pos+2
    | '<' when char (pos+1) = '-' -> LeftArrow, pos+2
    | ',' -> Comma, pos+1
    | '=' -> Equal, pos+1
    | ':' -> Colon, pos+1
    | '&' -> Ampersand, pos+1
    | '~' -> Tilde, pos+1
    | '^' -> Caret, pos+1
    | '-' -> Minus, pos+1
    | '?' -> Question, pos+1

    | '(' -> LeftParen, pos+1
    | ')' -> RightParen, pos+1
    | '{' -> LeftCurly, pos+1
    | '}' -> RightCurly, pos+1
    | '[' -> LeftSquare, pos+1
    | ']' -> RightSquare, pos+1

    | '\000' when pos >= String.length input -> EOF, pos
    | ';' -> Comment, Option.value (String.index_from_opt input pos '\n') ~default:(String.length input)
    | c -> fail pos (Printf.sprintf "unexpected character '%c'" c)

  (* The grammar, reading [input]: an expression, a pattern, and a type, each
     of the whole input. A syntax error stops reading with Syntax_error. *)
  let grammar input =
    let tokenize = tokenize input in
    let fail ?expected pos = fail ?expected (skip input pos) in

    let unexpected ?expected pos =
      match tokenize pos with
      | Comment, _ -> fail ?expected pos "a comment goes right before an expression"
      | token, _ -> fail ?expected pos (Printf.sprintf "unexpected %s" (string_of_token token))
    in

    let expect token pos =
      match tokenize pos with
      | found, next when found = token -> next
      | _ -> unexpected ~expected:(string_of_token token) pos
    in

    let enode expr start stop = {Expr.expr; loc = (start, stop); comment = None}, stop in

    (* The comment of the lines starting with `;` from [pos], each after
       the `;` and a space, and where they end *)
    let comment pos =
      let rec lines pos found =
        let pos = skip input pos in
        if pos < String.length input && input.[pos] = ';' then
          let stop = Option.value (String.index_from_opt input pos '\n') ~default:(String.length input) in
          let line = String.sub input (pos + 1) (stop - pos - 1) in
          let line = if String.starts_with ~prefix:" " line then String.sub line 1 (String.length line - 1) else line in
          lines stop (line :: found)
        else (if found = [] then None else Some (String.concat "\n" (List.rev found))), pos
      in
      lines pos []
    in

    (* [e] with [comment] on it, before any it has already *)
    let commented comment ((e : _ Expr.untyped), pos) =
      match comment, e.comment with
      | None, _ -> e, pos
      | Some c, None -> {e with comment = Some c}, pos
      | Some c, Some inner -> {e with comment = Some (c ^ "\n" ^ inner)}, pos
    in
    let pnode pat start stop = {Pat.pat; loc = (start, stop)}, stop in

    (* A notation, `v.f...` after `using` *)
    let notation pos =
      match tokenize pos with
      | Ident name, next ->
        let rec fields acc pos =
          match tokenize pos with
          | Field name, next -> fields (name :: acc) next
          | _ -> List.rev acc, pos
        in
        let fields, pos = fields [] next in
        (name, fields), pos
      | _ -> unexpected pos
    in

    (* A literal, and `using v.f...`, naming its notation *)
    let literal written pos =
      match tokenize pos with
      | Using, next ->
        let notation, pos = notation next in
        {written; notation = Some notation; inferred = false}, pos
      | _ -> {written; notation = None; inferred = false}, pos
    in

    (* Comma separated, up to [closer], each read by [item], and `..rest`
       given [rest] *)
    let items ?rest item closer pos =
      let rec aux acc tail pos =
        let acc, tail, pos =
          match tokenize pos, rest with
          | (DotDot, next), Some rest ->
            let x, pos = rest next in
            acc, Some x, pos
          | _ ->
            let x, pos = item pos in
            x :: acc, tail, pos
        in
        match tokenize pos with
        | Comma, next -> aux acc tail next
        | token, next when token = closer -> List.rev acc, tail, next
        | _ -> unexpected ~expected:(string_of_token closer) pos
      in
      match tokenize pos with
      | token, next when token = closer -> [], None, next
      | _ -> aux [] None pos
    in

    (* A record's fields, `name <sep> item`, `name params <sep> body` given
       [func], or `name` alone given [pun], for what's named after it, up to
       [closer]. Given [flags], a record type's, `-name` is absent, and
       [flag] reads what may follow a name instead, `?` or `?'p`. *)
    let fields ?func ?pun ?rest ?flags ~sep item closer pos =
      (* A keyword can name a field, like a builder's `pure`, but not a
         variable to pun *)
      let name pos =
        match tokenize pos with
        | Ident name, next -> Some (name, false, next)
        | (Let | In | Fun | Using | Abstract | Type | The | Rec | Recur | Forget | Corec | Corecur | Do | With | Pure
          | Or | As as token), next ->
          Some (string_of_token token, true, next)
        | _ -> None
      in
      let field pos =
        let start = skip input pos in
        let named name next ~keyword =
          (* or the end, so a name typed so far is read as a pun *)
          let ends = match tokenize next with (Comma | EOF), _ -> true | token, _ -> token = closer in
          let x, pos =
            match func, pun, Option.bind flags (fun (flag, _) -> flag next) with
            | _, _, Some flagged -> flagged
            | Some (starts, func), _, _ when starts next -> func next
            | _, Some pun, _ when ends && not keyword -> pun name start next
            | _ -> item (expect sep next)
          in
          (name, x), pos
        in
        match tokenize pos, flags with
        | (Minus, next), Some (_, absent) ->
          begin match name next with
            | Some (name, _, next) -> (name, absent), next
            | None -> unexpected next
          end
        | (Comment, _), _ -> unexpected pos
        | _ ->
          match name pos with
          | Some (name, keyword, next) -> named name next ~keyword
          | None -> fail pos "a record's fields are named, like {x = a}, and a tuple's items are in parentheses"
      in
      let fields, tail, next = items ?rest field closer pos in
      List.iteri (fun i (name, _) ->
          if List.mem_assoc name (List.take i fields) then fail pos ("field ." ^ name ^ " is given twice"))
        fields;
      fields, tail, next
    in

    (* What's in parentheses, from after the opening one: (), (x), which is
       x, or (x, y, ...), a tuple of them *)
    let parenthesized item tuple pos start =
      match tokenize pos with
      | RightParen, next -> tuple [] start next
      | _ ->
        let x, pos = item pos in
        match tokenize pos with
        | RightParen, next -> x, next
        | Comma, next ->
          let xs, _, next = items item RightParen next in
          tuple (x :: xs) start next
        | _ -> unexpected ~expected:")" pos
    in

    (* Types: `rec 'a. T`, `corec 'a. T` and functions, `A -> B`, which go on
       as far as they can, and the rest, which are atomic *)
    let rec type_expr pos =
      match tokenize pos with
      | (Rec | Corec as token), next ->
        begin match tokenize next with
          | TypeVar name, next ->
            let body, pos = type_expr (expect Dot next) in
            (if token = Rec then Annot.Rec (name, body) else Annot.Corec (name, body)), pos
          | _ -> unexpected next
        end
      | _ ->
        let input, pos = atomic_type pos in
        match tokenize pos with
        | Arrow, next ->
          let output, pos = type_expr next in
          Annot.Function (input, output), pos
        | _ -> input, pos

    and starts_type pos =
      match tokenize pos with
      | (TypeVar _ | Ident _ | LeftParen | LeftCurly | LeftSquare), _ -> true
      | _ -> false

    and atomic_type pos =
      match tokenize pos with
      | TypeVar name, next -> Annot.Var name, next
      | Ident name, next -> Annot.Name name, next

      | LeftParen, next -> parenthesized type_expr (fun items _ next -> Annot.Tuple items, next) next pos

      | LeftCurly, next ->
        let present pos = let ty, pos = type_expr pos in Annot.Present ty, pos in
        let fields, rest, pos =
          fields ~flags:(flag, Annot.Absent) ~rest:type_expr ~sep:Colon present RightCurly next
        in
        Annot.Record {fields; rest}, pos

      | LeftSquare, next ->
        let tag pos =
          match tokenize pos with
          | Minus, next ->
            begin match tokenize next with
              | Tag name, next -> (name, Annot.Absent), next
              | _ -> unexpected next
            end
          | Tag name, next ->
            begin match flag next with
              | Some (field, pos) -> (name, field), pos
              | None when starts_type next ->
                let payload, pos = atomic_type next in
                (name, Annot.Present payload), pos
              | None -> (name, Annot.Present (Annot.Tuple [])), next
            end
          | _ -> unexpected pos
        in
        let tags, rest, pos = items ~rest:type_expr tag RightSquare next in
        Annot.Variant {fields = tags; rest}, pos

      | _ -> unexpected pos

    (* After a field's name, `?` or `?'p`, a flag *)
    and flag pos =
      match tokenize pos with
      | Question, next ->
        begin match tokenize next with
          | TypeVar name, next -> Some (Annot.Flag (Some name), next)
          | _ -> Some (Annot.Flag None, next)
        end
      | _ -> None
    in

    (* A type, written as an annotation. Nothing missing from it is offered
       to be filled in, as it's read whole. *)
    let annotation pos =
      try type_expr pos with Syntax_error e -> raise (Syntax_error {e with expected = None})
    in

    (* Whether an atomic pattern starts at [pos] *)
    let starts_pattern pos =
      match tokenize pos with
      | (Ident _ | Underscore | Literal _ | LeftParen | LeftCurly | Tag _), _ -> true
      | _ -> false
    in

    (* `as` binds looser than `or`, so `p or q as x` names either *)
    let rec pattern pos =
      let start = skip input pos in
      let p, pos = or_pattern pos in
      let rec names p pos =
        match tokenize pos with
        | As, next ->
          begin match tokenize next with
            | Ident name, next ->
              let p, next = pnode (Pat.As (p, name)) start next in
              names p next
            | _ -> unexpected next
          end
        | _ -> p, pos
      in
      names p pos

    and or_pattern pos =
      let start = skip input pos in
      let p, pos = tagged_pattern pos in
      match tokenize pos with
      | Or, next ->
        let q, next = or_pattern next in
        pnode (Pat.Or (p, q)) start next
      | _ -> p, pos

    (* A tag and its payload, `&` and what it unrolls, `~` and what it
       unfolds, and `the T p` *)
    and tagged_pattern pos =
      let start = skip input pos in
      match tokenize pos with
      | Tag tag, next when starts_pattern next ->
        let q, pos = atomic_pattern next in
        pnode (Pat.Variant (tag, Some q)) start pos

      | Ampersand, next ->
        let p, pos = tagged_pattern next in
        pnode (Pat.Roll p) start pos

      | Tilde, next ->
        let p, pos = tagged_pattern next in
        pnode (Pat.Unfold p) start pos

      | The, next ->
        let ty, pos = annotation next in
        let p, next = pattern pos in
        pnode (Pat.The (ty, p)) start next

      | _ -> atomic_pattern pos

    and atomic_pattern pos =
      let start = skip input pos in
      match tokenize pos with
      | Ident name, next -> pnode (Pat.Var name) start next
      | Underscore, next -> pnode Pat.Wildcard start next
      | Literal written, next ->
        let n, next = literal written next in
        pnode (Pat.Literal n) start next

      | LeftParen, next -> parenthesized pattern (fun ps -> pnode (Pat.Tuple ps)) next start

      | LeftCurly, next ->
        let pun name start stop = pnode (Pat.Var name) start stop in
        let fields, rest, pos = fields ~pun ~rest:(fun pos -> (), pos) ~sep:Equal pattern RightCurly next in
        pnode (Pat.Record {fields; rest = rest <> None}) start pos

      | Tag tag, next -> pnode (Pat.Variant (tag, None)) start next

      | _ -> unexpected ~expected:"_" pos
    in

    (* Whether an atomic expression starts at [pos], which can be an
       argument *)
    let starts_argument pos =
      match tokenize pos with
      | (Ident _ | Underscore | Literal _ | Import _ | LeftParen | LeftCurly | Tag _), _ -> true
      | _ -> false
    in

    (* An expression, after the comment on it, if any *)
    let rec expr pos =
      let comment, pos = comment pos in
      let start = skip input pos in
      let e, pos = application pos in
      commented comment (postfix start e pos)

    (* The operand of `&`, `~`, `^`, `forget`, `the T` and `pure` takes applications, but not a
       match or `using`, so `&e [clauses]` matches on `&e` *)
    and operand pos =
      let comment, pos = comment pos in
      commented comment (application pos)

    (* Matches and `using` on [left], which begins at [start] *)
    and postfix start left pos =
      match tokenize pos with
      | LeftSquare, next ->
        let clause pos =
          let pat, pos = pattern pos in
          let body, next = expr (expect Arrow pos) in
          (pat, body), next
        in
        let clauses, _, next = items clause RightSquare next in
        postfix start (fst (enode (Expr.Match (left, clauses)) start next)) next

      | Using, next ->
        let notation, next = notation next in
        postfix start (fst (enode (Expr.Notated (left, notation)) start next)) next

      | _ -> left, pos

    (* What's applied to arguments, and them, or a form that takes what's
       after it *)
    and application pos =
      let start = skip input pos in
      match tokenize pos with
      | Tag tag, next when starts_argument next ->
        let payload, pos = argument next in
        let e, pos = enode (Expr.Variant (tag, Some payload)) start pos in
        if starts_argument pos then fail pos "a tag has one payload, so several go in a tuple, like #t (a, b)";
        e, pos

      | Ampersand, next ->
        let e, next = operand next in
        enode (Expr.Roll e) start next

      | Tilde, next ->
        let e, next = operand next in
        enode (Expr.Fold e) start next

      | Caret, next ->
        let e, next = operand next in
        enode (Expr.Finished e) start next

      | Forget, next ->
        let e, next = operand next in
        enode (Expr.Forget e) start next

      | The, next ->
        let ty, pos = annotation next in
        let e, next = operand pos in
        enode (Expr.The (ty, e)) start next

      | Pure, next ->
        let e, next = operand next in
        enode (Expr.Pure e) start next

      | Let, next ->
        let sugar = match tokenize next with Ident _, after -> starts_pattern after | _ -> false in
        let pat, pos = pattern next in
        begin match tokenize pos with
          | LeftArrow, next when not sugar ->
            let defn, next = expr next in
            let body, next = expr (expect In next) in
            enode (Expr.Bind {pat; defn; body}) start next
          | _ ->
            let defn, next = if sugar then lambda Equal pos else expr (expect Equal pos) in
            let body, next = expr (expect In next) in
            enode (Expr.Let {pat; defn; body}) start next
        end

      | Fun, next -> lambda ~start Arrow next

      | Recur, next ->
        begin match tokenize next with
          | Ident name, next -> recur name start (expect LeftParen next)
          | _ -> unexpected next
        end

      | Corecur, next ->
        begin match tokenize next with
          | Ident name, next -> corecur name start (expect LeftParen next)
          | _ -> unexpected next
        end

      | With, next ->
        let builder, pos = expr next in
        let body, next = expr (expect Do pos) in
        enode (Expr.With {builder; body}) start next

      | Abstract, next ->
        begin match tokenize next with
          | Ident name, next ->
            let body, next = expr (expect In next) in
            enode (Expr.Abstract (name, body)) start next
          | _ -> unexpected next
        end

      | Type, next ->
        begin match tokenize next with
          | Ident name, next ->
            let ann, pos = annotation (expect Equal next) in
            let body, next = expr (expect In pos) in
            enode (Expr.Alias (name, ann, body)) start next
          | _ -> unexpected next
        end

      | _ ->
        let f, pos = argument pos in
        let rec args acc pos =
          if starts_argument pos then
            let arg, pos = argument pos in
            args (arg :: acc) pos
          else List.rev acc, pos
        in
        match args [] pos with
        | [], _ -> f, pos
        | args, next -> enode (Expr.Apply {f; args}) start next

    (* An atomic expression, and field accesses on it *)
    and argument pos =
      let start = skip input pos in
      let rec fields e pos =
        match tokenize pos with
        | Field name, next ->
          let e, next = enode (Expr.Field (e, name)) start next in
          fields e next
        | _ -> e, pos
      in
      let e, pos = atomic_expr pos in
      fields e pos

    and atomic_expr pos =
      let start = skip input pos in
      match tokenize pos with
      | Ident name, next -> enode (Expr.Var name) start next
      | Underscore, next -> enode Expr.Hole start next
      | Literal written, next ->
        let n, next = literal written next in
        enode (Expr.Literal n) start next
      | Import hash, next -> enode (Expr.Import hash) start next
      | Tag tag, next -> enode (Expr.Variant (tag, None)) start next

      | LeftParen, next -> parenthesized expr (fun es -> enode (Expr.Tuple es)) next start

      | LeftCurly, next ->
        let fields, rest, next =
          let pun name start stop = enode (Expr.Var name) start stop in
          fields ~func:(starts_pattern, lambda Equal) ~pun ~rest:expr ~sep:Equal expr RightCurly next
        in
        enode (Expr.Record {fields; rest}) start next

      | _ -> unexpected ~expected:"_" pos

    (* `params <arrow> body`: [arrow] is `->` after `fun`, and `=` in the
       sugar `let f x = e` and `{.f x = e}`, where the function is located
       from its parameters *)
    and lambda ?start arrow pos =
      let params_start = skip input pos in
      let rec params acc pos =
        if starts_pattern pos then
          let p, pos = atomic_pattern pos in
          params (p :: acc) pos
        else if acc = [] then unexpected ~expected:"_" pos
        else List.rev acc, pos
      in
      let params, pos = params [] pos in
      let body, next = expr (expect arrow pos) in
      let start = Option.value start ~default:params_start in
      enode (Expr.Function {params; body}) start next

    (* `recur name(p <- e, acc = init, ...) do body` *)
    and recur name start pos =
      let root, pos = pattern pos in
      let input, pos = expr (expect LeftArrow pos) in
      let rec accs pos =
        match tokenize pos with
        | Comma, next ->
          let p, pos = pattern next in
          let init, pos = expr (expect Equal pos) in
          let rest, pos = accs pos in
          (p, init) :: rest, pos
        | RightParen, next -> [], next
        | _ -> unexpected ~expected:")" pos
      in
      let accs, pos = accs pos in
      let body, next = expr (expect Do pos) in
      enode (Expr.Recur {name; root; input; accs; body}) start next

    (* `corecur name(seed = init, ...) do body` *)
    and corecur name start pos =
      let seed pos =
        let p, pos = pattern pos in
        let init, next = expr (expect Equal pos) in
        (p, init), next
      in
      let seeds, _, pos = items seed RightParen pos in
      let body, next = expr (expect Do pos) in
      enode (Expr.Corecur {name; seeds; body}) start next
    in

    let whole read () =
      let x, pos = read 0 in
      match tokenize pos with
      | EOF, _ -> x
      | _ -> unexpected pos
    in
    whole expr, whole pattern, whole annotation

  let parse input = let expr, _, _ = grammar input in expr ()
  let parse_pattern input = let _, pattern, _ = grammar input in pattern ()
  let parse_type input = let _, _, ty = grammar input in ty ()
end

(* Documents, as notations show values as them, to be drawn *)
module Doc = struct
  type inline =
    | Text of string
    | Emph of inline list
    | Strong of inline list
    | Code of string
    | Link of string * inline list (* its URL, and what it says *)

  type block =
    | Para of inline list
    | Heading of int * inline list (* from 1, the largest, to 6 *)
    | Items of block list
    | Code_block of string

  (* A document as text, much as Markdown writes it *)
  let rec inline_text = function
    | Text s -> s
    | Emph xs -> "*" ^ inlines_text xs ^ "*"
    | Strong xs -> "**" ^ inlines_text xs ^ "**"
    | Code s -> "`" ^ s ^ "`"
    | Link (url, xs) -> "[" ^ inlines_text xs ^ "](" ^ url ^ ")"

  and inlines_text xs = String.concat "" (List.map inline_text xs)

  let rec block_text = function
    | Para xs -> inlines_text xs
    | Heading (level, xs) -> String.make level '#' ^ " " ^ inlines_text xs
    | Items blocks ->
      let item b = "- " ^ String.concat "\n  " (String.split_on_char '\n' (block_text b)) in
      String.concat "\n" (List.map item blocks)
    | Code_block s -> "```\n" ^ s ^ "\n```"

  let text blocks = String.concat "\n\n" (List.map block_text blocks)
end

module Runtime : sig
  type value
  (* Evaluation pauses every so many steps, giving back the rest of it, so
     whatever runs it can stop there for a while *)
  type 'a result = Done of 'a | Paused of (unit -> 'a result)
  (* Runs the rest of an evaluation without stopping *)
  val finish : 'a result -> 'a
  (* An evaluation, then [f] of its result *)
  val after : 'a result -> ('a -> 'b result) -> 'b result
  (* What reading a program's literals finds: their values, by where they
     are, which
     evaluation is given, and the notations, for showing values *)
  type 'loc literals
  (* A value of a type, in its type's notations, which are found in
     [literals] if they're ones variables hold, and the spans of its parts:
     the values within it, by where they are within each other, numbered in
     order, and the parts shown as documents, which are written as text too *)
  (* The way into a value to one within it: a tuple's item, of so many, a
     record's field, a tag's payload, what's rolled, or a layer of codata *)
  type step = Item of int * int | Field_of of string | Payload of string | Unrolled | Unfolded
  (* A value shown, with the spans of its parts, the documents, and the
     functions within it, by part, with the way to each and its type, and
     the parts that are tuples or records, whose items are between brackets
     and after commas, so they can be laid out a line to each *)
  type shown = {
    text : string;
    spans : (int list * (int * int)) list;
    docs : (int list * Doc.block list) list;
    fns : (int list * (step list * Type.t)) list;
    groups : int list list;
  }
  val show_spans : ?literals:'loc literals -> Type.t -> value -> shown result
  val show : ?literals:'loc literals -> Type.t -> value -> string result
  (* Whether two values are the same, as far as can be told cheaply: those
     with no functions in them if they're equal within a budget of steps,
     and functions only if they're one value *)
  val same : value -> value -> bool
  (* Code outside any function runs at most once each time the program is
     evaluated, so its nodes' values can be kept between evaluations. A
     cache gives the value of a node in an environment, which the function
     it's passed finds, evaluating the node's parts on their own, each
     through the cache. *)
  type 'loc cache = 'loc Type.expr -> (string * value) list -> (unit -> value result) -> value result
  val eval :
    ?cache:'loc cache -> ?literals:'loc literals -> (string * value) list -> 'loc Type.expr -> value result
  (* The environment within `let p = e in ...`, unless binding it depends on
     a hole *)
  val define :
    ?cache:'loc cache -> ?literals:'loc literals -> (string * value) list -> 'loc Type.pat -> 'loc Type.expr ->
    (string * value) list option result
  (* Reads the literals in a program
     whose variables known before running are those of an environment.
     Gives their values, and where a notation reads one as something other
     than #ok. *)
  (* The variables notations are in, with their values, by the types
     they're bound with *)
  type bindings
  val bindings : 'loc literals -> bindings
  val no_bindings : bindings
  (* Both's variables, the first's first *)
  val join : bindings -> bindings -> bindings
  (* Given [bindings] from elsewhere, like the prelude's own, its values
     are shown in the notations their literals were read by there too *)
  val read :
    ?cache:'loc cache -> ?bindings:bindings -> (string * Type.t) list -> (string * value) list ->
    'loc Type.expr -> ('loc literals * ('loc * Type.error) list) result
  (* A record's field, which is a hole if the record is *)
  val field : value -> string -> value
  (* What isn't known, like the value of a hole *)
  val hole : value
end = struct
  type 'a result = Done of 'a | Paused of (unit -> 'a result)

  let rec finish = function
    | Done x -> x
    | Paused rest -> finish (rest ())

  let rec after r f =
    match r with
    | Done x -> f x
    | Paused rest -> Paused (fun () -> after (rest ()) f)

  type value =
      Tuple of value list
    | Record of (string * value) list
    | Variant of string * value
    (* A function, given its argument, and what to do with what it returns *)
    | Function of (value -> (value -> value result) -> value result)
    | Roll of value
    (* A layer of codata, which is made the first time it's looked at *)
    | Later of later ref
    (* The natural [n], &#succ (...&#zero), as a machine integer *)
    | Nat of int
    (* The byte [n], its eight bits (#0, #1, ...), most significant first, as
       a machine integer *)
    | Byte of int
    | Hole

  and later =
    | Made of value
    | Unmade of ((value -> value result) -> value result) (* makes it, and passes it on *)

  let unit = Tuple []

  (* A layer of codata, made if it isn't yet *)
  let force cell k =
    match !cell with
    | Made value -> k value
    | Unmade make -> make (fun value -> cell := Made value; k value)

  (* The same, all at once, where what's needed can't wait *)
  let force_now cell = finish (force cell (fun value -> Done value))

  (* Raised when evaluation needs to know more about a hole than that it is
     one, making the expression being evaluated a hole too *)
  exception Indeterminate

  (* A natural's outer roll and tag, or a byte's bits, so it can be taken
     apart *)
  let unfold = function
    | Nat 0 -> Roll (Variant ("zero", unit))
    | Nat n -> Roll (Variant ("succ", Nat (n - 1)))
    | Byte n -> Tuple (List.init 8 (fun i -> Variant (string_of_int ((n lsr (7 - i)) land 1), unit)))
    | value -> value

  (* A tuple, which is a byte if it's eight bits *)
  let tuple values =
    let rec bits i n = function
      | [] -> if i = 8 then Byte n else Tuple values
      | Variant (("0" | "1") as bit, Tuple []) :: values -> bits (i + 1) (2 * n + int_of_string bit) values
      | _ -> Tuple values
    in
    bits 0 0 values

  (* A roll, which is a natural if it's the successor of one *)
  let roll = function
    | Variant ("succ", Nat n) when n < max_int -> Nat (n + 1)
    | value -> Roll value

  (* Programs are well typed, except where marked as erroneous, which
     evaluates to a hole. So evaluation can't go wrong: the failures below
     are assertions. Patterns are exhaustive too, except where a problem is
     found with them once literals are read, and a value no pattern matches
     is a hole as well. *)
  let fields_of = function
    | Record fields -> fields
    | Hole -> raise Indeterminate
    | _ -> assert false

  let rec items_of = function
    | Tuple items -> items
    | Byte _ as value -> items_of (unfold value)
    | Hole -> raise Indeterminate
    | _ -> assert false

  let hole = Hole

  let field value name =
    try List.assoc name (fields_of value) with Indeterminate -> Hole

  (* Calls a function *)
  let call f arg =
    match f with
    | Function f -> f arg (fun value -> Done value)
    | _ -> Done Hole

  type 'loc literals = {
    values : ('loc, value) Hashtbl.t; (* of literal expressions *)
    patterns : ('loc, 'loc Type.pat) Hashtbl.t; (* of literal patterns, which their values are matched as *)
    (* The values of the variables notations are in, by the types they're
       bound with, as notes have them *)
    mutable bindings : (Type.t * (unit -> value result)) list;
  }

  let unread () = {values = Hashtbl.create 0; patterns = Hashtbl.create 0; bindings = []}

  (* A natural as a machine integer *)
  let natural value =
    let rec count n = function
      | Nat m -> Some (n + m)
      | Roll (Variant ("zero", _)) -> Some n
      | Roll (Variant ("succ", value)) -> count (n + 1) value
      | _ -> None
    in
    count 0 value

  (* A natural as a numeral's digits *)
  let digits value = Option.map string_of_int (natural value)

  (* A list's items, if it's all there *)
  let rec list_of = function
    | Roll (Variant ("nil", _)) -> Some []
    | Roll (Variant ("cons", Tuple [item; rest])) -> Option.map (fun items -> item :: items) (list_of rest)
    | _ -> None

  (* A list of bytes, as a string, if it's all there *)
  let bytes_of value =
    let byte value = match tuple (items_of value) with Byte n -> Some (Char.chr n) | _ -> None in
    match list_of value with
    | Some items ->
      (try
         let chars = List.map byte items in
         if List.mem None chars then None else Some (String.of_seq (List.to_seq (List.filter_map Fun.id chars)))
       with Indeterminate -> None)
    | None -> None

  (* Each of [xs] by [f], if it gives them all *)
  let every f xs =
    List.fold_right (fun x acc -> Option.bind acc (fun ys -> Option.map (fun y -> y :: ys) (f x))) xs (Some [])

  (* A document, as a notation gives it, if it's all there. Its blocks and
     inlines are each rolled. *)
  let document value =
    let ( let* ) = Option.bind in
    let list f value = Option.bind (list_of value) (every (function Roll x -> f x | _ -> None)) in
    let rec inline = function
      | Variant ("text", s) -> Option.map (fun s -> Doc.Text s) (bytes_of s)
      | Variant ("emph", xs) -> Option.map (fun xs -> Doc.Emph xs) (list inline xs)
      | Variant ("strong", xs) -> Option.map (fun xs -> Doc.Strong xs) (list inline xs)
      | Variant ("code", s) -> Option.map (fun s -> Doc.Code s) (bytes_of s)
      | Variant ("link", Tuple [url; xs]) ->
        let* url = bytes_of url in
        let* xs = list inline xs in
        Some (Doc.Link (url, xs))
      | _ -> None
    in
    let rec block = function
      | Variant ("para", xs) -> Option.map (fun xs -> Doc.Para xs) (list inline xs)
      | Variant ("heading", Tuple [level; xs]) ->
        let* level = natural level in
        let* xs = list inline xs in
        Some (Doc.Heading (max 1 (min 6 level), xs))
      | Variant ("items", blocks) -> Option.map (fun blocks -> Doc.Items blocks) (list block blocks)
      | Variant ("code", s) -> Option.map (fun s -> Doc.Code_block s) (bytes_of s)
      | _ -> None
    in
    match value with
    | Variant ("doc", blocks) -> list block blocks
    | _ -> None

  (* A literal, as a notation gives it, as it's written *)
  let written = function
    | Variant ("plus", m) -> digits m
    | Variant ("minus", m) -> Option.map (( ^ ) "-") (digits m)
    | Variant ("char", c) -> Option.map write_char (Option.bind (natural c) (fun c -> if is_char c then Some c else None))
    | Variant ("string", bytes) -> Option.map write_string (bytes_of bytes)
    | _ -> None

  type step = Item of int * int | Field_of of string | Payload of string | Unrolled | Unfolded

  type shown = {
    text : string;
    spans : (int list * (int * int)) list;
    docs : (int list * Doc.block list) list;
    fns : (int list * (step list * Type.t)) list;
    groups : int list list;
  }

  (* Each part is shown in the most preferred of its type's notations that
     it can be written in, or else plainly. A notation that a variable holds
     shows it by its .show, with [literals]' bindings. *)
  let show_spans ?(literals = unread ()) ty value =
    let buf = Buffer.create 32 in
    let add = Buffer.add_string buf in
    let spans = ref [] and within = ref None and docs = ref [] and fns = ref [] and groups = ref [] in
    let looks = ref 16 in (* layers of codata to show, made if they aren't yet *)
    (* A type, through abstract types to their underlying ones, which the
       values have, and the notations of each on the way *)
    let rec look ty =
      let ty = Type.prune ty in
      match ty.shape with
      | Rigid r -> let under, notations = look r.view in under, Type.notations ty @ notations
      | _ -> ty, Type.notations ty
    in
    (* Types not known are shown as a type with no parts *)
    let unknown = Type.unit () in
    let fields_of kind ty =
      match Type.row_of kind (fst (look ty)) with
      | Some r -> Type.members kind r
      | None -> []
    in
    let items_of ty n =
      match (fst (look ty)).shape with
      | Tuple items when List.length items = n -> items
      | _ -> List.init n (fun _ -> unknown)
    in
    (* How to show the value, of type [ty], at [path], in the first of
       [notes] it can be written in *)
    let rec notate path value = function
      | [] -> Done None
      | note :: notes ->
        let text s () = add s; Done () in
        let shown =
          match (note : Type.note) with
          | Decimal -> Done (Option.map text (digits value))
          | Read {binding; fields} ->
            match List.assq_opt binding literals.bindings with
            | Some notation ->
              after (notation ()) (fun notation ->
                  let show = field (List.fold_left field notation fields) "show" in
                  after (call show value) (fun native ->
                      match document native with
                      | Some blocks -> Done (Some (fun () -> docs := (path, blocks) :: !docs; text (Doc.text blocks) ()))
                      | None -> Done (Option.map text (written native))))
            | None -> Done None
        in
        after shown (function None -> notate path value notes | shown -> Done shown)
    (* Each value is a part of the one it's within, numbered in order, and
       [steps] are the way to it, last first *)
    and aux steps ty value =
      let path = match !within with Some (path, parts) -> incr parts; path @ [!parts - 1] | None -> [] in
      let outer = !within and start = Buffer.length buf in
      within := Some (path, ref 0);
      after (shape steps ty value) (fun () ->
          within := outer;
          spans := (path, (start, Buffer.length buf)) :: !spans;
          Done ())
    (* A part that's a payload, in parentheses if it's more than one, like
       a tag and its own payload, or a roll *)
    and atom steps ty value =
      let start = Buffer.length buf and before = !spans in
      after (aux steps ty value) (fun () ->
          let shown = Buffer.sub buf start (Buffer.length buf - start) in
          if shown <> "" && (shown.[0] = '&' || shown.[0] = '~' || shown.[0] = '#' && String.contains shown ' ') then begin
            Buffer.truncate buf start;
            add ("(" ^ shown ^ ")");
            let shift (path, (a, b)) = path, (a + 1, b + 1) in
            spans := List.map shift (List.take (List.length !spans - List.length before) !spans) @ before
          end;
          Done ())
    and shape steps ty value =
      let abstract = match (Type.prune ty).shape with Rigid {abs; _} -> Some abs.name | _ -> None in
      let path = match !within with Some (path, _) -> path | None -> [] in
      let ty, notes = look ty in
      after (match value with Hole -> Done None | _ -> notate path value notes) (function
          | Some show -> show ()
          | None ->
            match value with
            | Hole -> add "_"; Done ()
            (* Abstract, unless it has a notation *)
            | _ when Option.is_some abstract -> add ("<" ^ Option.get abstract ^ ">"); Done ()
            | Tuple values ->
              if values <> [] then groups := path :: !groups;
              add "(";
              let n = List.length values in
              after (parts (List.mapi (fun i item -> Item (i, n) :: steps, item)
                              (List.combine (items_of ty n) values))) (fun () -> add ")"; Done ())
            | Record values ->
              let types = fields_of `Record ty in
              if values <> [] then groups := path :: !groups;
              add "{";
              after (parts ~names:(List.map fst values)
                       (List.map (fun (name, value) ->
                            Field_of name :: steps, (Option.value (List.assoc_opt name types) ~default:unknown, value))
                           values))
                (fun () -> add "}"; Done ())
            | Variant (tag, Tuple []) -> add ("#" ^ tag); Done ()
            | Variant (tag, payload) ->
              add ("#" ^ tag ^ " ");
              atom (Payload tag :: steps) (Option.value (List.assoc_opt tag (fields_of `Variant ty)) ~default:unknown) payload
            | Function _ -> fns := (path, (List.rev steps, ty)) :: !fns; add "<function>"; Done ()
            | Nat _ when (match ty.shape with Recurs _ -> true | _ -> false) -> shape steps ty (unfold value)
            | Nat n -> add (string_of_int n); Done () (* a numeral, of a type not known *)
            | Byte _ -> shape steps ty (unfold value)
            | Roll value ->
              add "&";
              aux (Unrolled :: steps) (match ty.shape with Recurs r -> r.body | _ -> unknown) value
            (* Codata may go on forever, so it's shown so far *)
            | Later cell ->
              let layer value =
                add "~";
                aux (Unfolded :: steps) (match ty.shape with Recurs r -> r.body | _ -> unknown) value
              in
              if !looks = 0 then (add "…"; Done ())
              else (decr looks; after (force cell (fun value -> Done value)) layer))
    (* A tuple's items, or a record's fields, with their [names] *)
    and parts ?names values =
      let rec go i = function
        | [] -> Done ()
        | (steps, (ty, value)) :: values ->
          if i <> 0 then add ", ";
          Option.iter (fun names -> add (List.nth names i ^ " = ")) names;
          after (aux steps ty value) (fun () -> go (i + 1) values)
      in
      go 0 values
    in
    after (aux [] ty value) (fun () ->
        Done {text = Buffer.contents buf; spans = !spans; docs = !docs; fns = !fns; groups = !groups})

  let show ?literals ty value = after (show_spans ?literals ty value) (fun shown -> Done shown.text)

  let same a b =
    let budget = ref 1000 in
    let rec go a b =
      a == b
      || (decr budget; !budget > 0)
         && match a, b with
         | Tuple xs, Tuple ys -> List.compare_lengths xs ys = 0 && List.for_all2 go xs ys
         | Record xs, Record ys -> fields xs ys
         | Variant (s, x), Variant (t, y) -> String.equal s t && go x y
         | Roll x, Roll y -> go x y
         | Later x, Later y -> x == y
         | Nat m, Nat n | Byte m, Byte n -> m = n
         | Byte _, _ | _, Byte _ -> go (unfold a) (unfold b)
         | Hole, Hole -> true
         | _ -> false
    and fields xs ys =
      List.compare_lengths xs ys = 0
      && List.for_all2 (fun (m, x) (n, y) -> String.equal m n && go x y) xs ys
    in
    go a b

  (* The environment with what [p] binds, if it matches. Literals match as
     the patterns [patterns] has for them. *)
  let rec bind patterns env (p : _ Type.pat) value =
    match p.pat, value with
    | _ when Type.is_error p.ty -> raise Indeterminate
    | Pat.Var name, _ -> Some ((name, value) :: env)
    | Pat.Wildcard, _ -> Some env
    | Pat.Tuple ps, Tuple values -> bind_all patterns env (List.combine ps values)
    | Pat.Record {fields = ps; _}, Record values -> bind_fields patterns env ps values
    | Pat.Variant (tag, q), Variant (tag', payload) when String.equal tag tag' ->
      Option.fold q ~none:(Some env) ~some:(fun q -> bind patterns env q payload)
    | Pat.Roll _, Nat _ | Pat.Tuple _, Byte _ -> bind patterns env p (unfold value)
    | Pat.Roll p, Roll value -> bind patterns env p value
    | Pat.Unfold p, Later cell -> bind patterns env p (force_now cell)
    | Pat.The (_, p), _ -> bind patterns env p value
    | Pat.As (p, name), _ -> Option.map (fun env -> (name, value) :: env) (bind patterns env p value)
    | Pat.Literal _, _ ->
      begin match Hashtbl.find_opt patterns p.loc with
        | Some q -> bind patterns env q value
        | None -> raise Indeterminate (* not read *)
      end
    | Pat.Or (p, q), _ ->
      begin match bind patterns env p value with
        | None -> bind patterns env q value
        | found -> found
      end
    | Pat.Tuple ps, Hole -> bind_all patterns env (List.map (fun p -> p, Hole) ps)
    | Pat.Record {fields = ps; _}, Hole -> bind_fields patterns env ps (List.map (fun (name, _) -> name, Hole) ps)
    | Pat.Roll p, Hole | Pat.Unfold p, Hole -> bind patterns env p Hole
    | Pat.Variant _, Hole -> raise Indeterminate
    | _ -> None

  and bind_all patterns env pairs =
    List.fold_left (fun env (p, value) -> Option.bind env (fun env -> bind patterns env p value)) (Some env) pairs

  and bind_fields patterns env ps values =
    bind_all patterns env (List.map (fun (name, p) -> p, List.assoc name values) ps)

  (* What a pattern binds, which must match *)
  let matched = function
    | Some env -> env
    | None -> raise Indeterminate

  (* Evaluation is in continuation-passing style, so it can pause anywhere,
     giving back the rest. It pauses every so many steps, so that whatever
     runs it can stop there for a while, and to unwind the stack, which would
     otherwise grow with each step, as calls and returns aren't tail calls in
     JavaScript. A step is evaluating a node or passing on a value. *)
  let steps = 1000
  let fuel = ref steps

  let pause rest = fuel := steps; Paused rest

  (* Passes [x] to [k], as a step *)
  let return k x = if !fuel = 0 then pause (fun () -> k x) else (decr fuel; k x)

  type 'loc cache = 'loc Type.expr -> (string * value) list -> (unit -> value result) -> value result

  (* Evaluates [node], passing its value to [k]. Where evaluation needs to
     know more about a hole than that it is one, the node's value is a hole
     too. *)
  let rec eval literals env (node : _ Type.expr) k =
    if !fuel = 0 then pause (fun () -> eval literals env node k)
    else begin
      decr fuel;
      if Type.is_error node.ty then return k Hole else step literals (eval literals) env node k
    end

  (* Evaluates expressions in order, each with [part] *)
  and all part env es k =
    match es with
    | [] -> return k []
    | e :: es -> part env e (fun value -> all part env es (fun values -> return k (value :: values)))

  (* Evaluates fields in order, each with [part] *)
  and fields part env es k =
    all part env (List.map snd es) (fun values -> return k (List.combine (List.map fst es) values))

  (* Applies [f] to each of [args] in turn *)
  and apply f args k =
    match f, args with
    | _, [] -> return k f
    | Function f, arg :: args -> f arg (fun f -> apply f args k)
    | _ -> return k Hole

  (* The value of [f], or a hole if it needs to know more about one *)
  and known f k =
    match f () with
    | value -> return k value
    | exception Indeterminate -> return k Hole

  (* Evaluates [node], its parts with [part], and the bodies of functions
     and recurs with [eval]. Literals have the values [literals] has for
     them. *)
  and step literals part env (node : _ Type.expr) k =
    match node.expr with
    | Expr.Record {fields = es; rest} ->
      fields part env es (fun values ->
          match rest with
          | Some e ->
            part env e (fun rest ->
                known (fun () ->
                    let more = List.filter (fun (name, _) -> not (List.mem_assoc name values)) (fields_of rest) in
                    Record (values @ more))
                  k)
          | None -> return k (Record values))

    | Expr.Tuple es -> all part env es (fun values -> return k (tuple values))

    | Expr.Field (e, name) -> part env e (fun r -> known (fun () -> List.assoc name (fields_of r)) k)

    | Expr.Variant (tag, None) -> return k (Variant (tag, unit))
    | Expr.Variant (tag, Some e) -> part env e (fun value -> return k (Variant (tag, value)))

    | Expr.Match (e, clauses) ->
      part env e (fun value ->
          match
            List.find_map (fun (p, body) -> Option.map (fun env -> env, body) (bind literals.patterns env p value))
              clauses
          with
          | Some (env, body) -> part env body k
          | None | exception Indeterminate -> return k Hole)

    (* A function of each parameter in turn, the last giving the body *)
    | Expr.Function {params; body} ->
      let rec curried env params k =
        match params with
        | [] -> eval literals env body k
        | p :: params ->
          return k (Function (fun arg k ->
              match matched (bind literals.patterns env p arg) with
              | env -> curried env params k
              | exception Indeterminate -> return k Hole))
      in
      curried env params k

    (* The arguments are evaluated before any is applied *)
    | Expr.Apply {f; args} -> part env f (fun f -> all part env args (fun args -> apply f args k))

    | Expr.Import hash ->
      known (fun () ->
          match List.assoc_opt (Expr.import_name hash) env with
          | Some value -> value
          | None -> raise Indeterminate)
        k

    | Expr.Var name -> return k (List.assoc name env)

    | Expr.Let {pat; defn; body} ->
      part env defn (fun value ->
          match bind literals.patterns env pat value with
          | Some env -> part env body k
          | None | exception Indeterminate -> return k Hole)

    | Expr.Roll e -> part env e (fun value -> return k (roll value))
    | Expr.Fold e -> part env e (fun value -> return k (Later (ref (Made value))))
    | Expr.Forget e | Expr.Finished e -> part env e k

    | Expr.The (_, e) | Expr.Notated (e, _) | Expr.Abstract (_, e) | Expr.Alias (_, _, e) -> part env e k

    (* [name] takes a subterm of e, or e itself, which root matches, then
       the accumulators *)
    | Expr.Recur {name; root; input; accs; body} ->
      let rec loop args k =
        let env = (name, curried (1 + List.length accs) loop) :: env in
        match matched (bind_all literals.patterns env (List.combine (root :: List.map fst accs) args)) with
        | env -> eval literals env body k
        | exception Indeterminate -> return k Hole
      in
      part env input (fun input -> all part env (List.map snd accs) (fun inits -> loop (input :: inits) k))

    (* [name] takes new seeds, and gives the codata below, which is made
       when it's looked at. Without seeds, it's the codata itself. *)
    | Expr.Corecur {name; seeds; body} ->
      let n = List.length seeds in
      let rec unmade args =
        let cell = ref (Made Hole) in
        let continue = if n = 0 then Later cell else curried n (fun args k -> return k (unmade args)) in
        let env = (name, continue) :: env in
        cell := Unmade (fun k ->
            match matched (bind_all literals.patterns env (List.combine (List.map fst seeds) args)) with
            | env -> eval literals env body k
            | exception Indeterminate -> return k Hole);
        Later cell
      in
      all part env (List.map snd seeds) (fun inits -> return k (unmade inits))

    | Expr.With {builder; body} ->
      part env builder (fun builder -> part ((Expr.builder_name, builder) :: env) body k)

    | Expr.Bind {pat; defn; body} ->
      part env defn (fun value ->
          let rest = Function (fun arg k ->
              match bind literals.patterns env pat arg with
              | Some env -> eval literals env body k
              | None | exception Indeterminate -> return k Hole)
          in
          use env "bind" [value; rest] k)

    | Expr.Pure e -> part env e (fun value -> use env "pure" [value] k)

    | Expr.Literal _ ->
      return k (Option.value (Hashtbl.find_opt literals.values node.loc) ~default:Hole)

    | Expr.Hole -> return k Hole

  (* Applies the field [name] of the innermost `with`'s builder to [args] *)
  and use env name args k =
    known (fun () -> List.assoc name (fields_of (List.assoc Expr.builder_name env))) (fun f -> apply f args k)

  (* A function of [n] arguments in turn, which gives them to [f] *)
  and curried n f =
    let rec go n got =
      Function (fun arg k ->
          if n = 1 then f (List.rev (arg :: got)) k
          else return k (go (n - 1) (arg :: got)))
    in
    go n []

  (* Evaluates a node outside any function, through [cache] *)
  let rec outside literals cache env (node : _ Type.expr) =
    cache node env (fun () ->
        if Type.is_error node.ty then Done Hole
        else
          step literals (fun env part k -> after (outside literals cache env part) k) env node
            (fun value -> Done value))

  let eval ?cache ?(literals = unread ()) env node =
    match cache with
    | Some cache -> outside literals cache env node
    | None -> eval literals env node (fun value -> Done value)

  let define ?cache ?(literals = unread ()) env pat defn =
    after (eval ?cache ~literals env defn) (fun value ->
        Done (try bind literals.patterns env pat value with Indeterminate -> None))

  exception Unmatchable

  (* The pattern a value of type [ty] matches as, at [loc]: what it's made
     of, with abstract types seen through. A function can't be matched, and a hole isn't known. *)
  let rec pattern_of loc ty value : _ Type.pat =
    let rec under ty =
      let ty = Type.prune ty in
      match ty.shape with Rigid r -> under r.view | _ -> ty
    in
    let ty = under ty in
    let node pat = {Type.pat; ty; loc} in
    let fields_of kind ty = match Type.row_of kind ty with Some r -> Type.members kind r | None -> [] in
    let typed types name = Option.value (List.assoc_opt name types) ~default:(Type.unit ()) in
    match value with
    | Nat _ | Byte _ -> pattern_of loc ty (unfold value)
    | Roll value -> node (Roll (pattern_of loc (match ty.shape with Recurs r -> r.body | _ -> Type.unit ()) value))
    | Tuple values ->
      let types = match ty.shape with Tuple types when List.compare_lengths types values = 0 -> types | _ -> List.map (fun _ -> Type.unit ()) values in
      node (Tuple (List.map2 (pattern_of loc) types values))
    | Record values ->
      let types = fields_of `Record ty in
      node (Record {fields = List.map (fun (name, value) -> name, pattern_of loc (typed types name) value) values; rest = false})
    | Variant (tag, payload) -> node (Variant (tag, Some (pattern_of loc (typed (fields_of `Variant ty) tag) payload)))
    | Function _ | Later _ -> raise Unmatchable
    | Hole -> raise Indeterminate

  (* Reading is a pass of its own, before evaluation. It goes through the
     program in order, keeping track of the variables known before running,
     each with the rest of finding its value, which is only found if a
     notation needs it, and once. Then the patterns with literals read are
     checked, as checking would have if they'd been known. *)
  type bindings = (Type.t * (unit -> value result)) list
  let bindings literals = literals.bindings
  let no_bindings = []
  let join = ( @ )

  let read ?cache ?(bindings = []) vars env (program : _ Type.expr) =
    let known = List.map (fun (name, value) -> name, fun () -> Done value) env in
    let bindings =
      List.filter_map (fun (name, ty) -> Option.map (fun value -> ty, value) (List.assoc_opt name known)) vars
      @ bindings
    in
    let literals = {values = Hashtbl.create 8; patterns = Hashtbl.create 8; bindings} and problems = ref [] in
    let problem loc p = problems := (loc, p) :: !problems in
    let once find =
      let found = ref None in
      fun () ->
        match !found with
        | Some value -> Done value
        | None -> after (find ()) (fun value -> found := Some value; Done value)
    in
    let shape (e : _ Type.expr) = e.expr and pat_shape (p : _ Type.pat) = p.pat in
    let without names known = List.filter (fun (name, _) -> not (List.mem name names)) known in
    let rec each f = function
      | [] -> Done ()
      | x :: xs -> after (f x) (fun () -> each f xs)
    in
    (* A literal's notation's reading of it, from what it says,
       which is given to [f] if it's #ok *)
    let reading known loc ty n f =
      match n.notation with
      | Some (name, fields) when not (Type.is_error ty) && List.mem_assoc name known ->
        after ((List.assoc name known) ()) (fun notation ->
            let given =
              match n.written with
              | Number {minus; magnitude} -> Variant ((if minus then "minus" else "plus"), Nat magnitude)
              | Char c -> Variant ("char", Nat c)
              | String s ->
                let cons byte rest = Roll (Variant ("cons", Tuple [Byte (Char.code byte); rest])) in
                Variant ("string", String.fold_right cons s (Roll (Variant ("nil", unit))))
            in
            after (call (field (List.fold_left field notation fields) "read") given) (function
                | Variant ("ok", value) -> f value; Done ()
                | Hole -> Done () (* which isn't known *)
                | value -> after (show (Type.unit ()) value) (fun shown -> problem loc (Type.Unreadable shown); Done ())))
      | _ -> Done ()
    in
    let rec pattern known (p : _ Type.pat) =
      match p.pat with
      | Literal n ->
        reading known p.loc p.ty n (fun value ->
            match pattern_of p.loc p.ty value with
            | q -> Hashtbl.replace literals.patterns p.loc q
            | exception Unmatchable -> problem p.loc Type.Unmatchable
            | exception Indeterminate -> ())
      | pat -> each (pattern known) (Pat.parts pat)
    in
    let rec go known (e : _ Type.expr) =
      match e.expr with
      | Literal n -> reading known e.loc e.ty n (Hashtbl.replace literals.values e.loc)
      (* A let's names are known if everything its definition uses is,
         and their values are found from those *)
      | Let {pat; defn; body} ->
        after (go known defn) (fun () -> after (pattern known pat) (fun () ->
            let names = Pat.binds pat_shape pat and uses = Expr.free shape pat_shape defn in
            let known =
              if not (List.for_all (fun name -> List.mem_assoc name known) uses) then without names known
              else
                let bound =
                  once (fun () ->
                      let rec env acc = function
                        | [] -> define ?cache ~literals acc pat defn
                        | name :: names ->
                          after ((List.assoc name known) ()) (fun value -> env ((name, value) :: acc) names)
                      in
                      env [] uses)
                in
                let values = List.map (fun name -> name, fun () ->
                    after (bound ()) (function
                        | Some env -> Done (List.assoc name env)
                        | None -> Done Hole))
                    names
                in
                literals.bindings <-
                  List.map (fun (name, ty) -> ty, List.assoc name values) (Type.bound pat) @ literals.bindings;
                values @ without names known
            in
            go known body))
      | Match (e, clauses) ->
        after (go known e) (fun () ->
            each (fun (p, body) ->
                after (pattern known p) (fun () -> go (without (Pat.binds pat_shape p) known) body))
              clauses)
      | Function {params; body} ->
        after (each (pattern known) params) (fun () ->
            go (without (List.concat_map (Pat.binds pat_shape) params) known) body)
      | Recur {name; root; input; accs; body} ->
        after (go known input) (fun () ->
            after (each (fun (_, init) -> go known init) accs) (fun () ->
                let ps = root :: List.map fst accs in
                after (each (pattern known) ps) (fun () ->
                    go (without (name :: List.concat_map (Pat.binds pat_shape) ps) known) body)))
      | Corecur {name; seeds; body} ->
        after (each (fun (_, init) -> go known init) seeds) (fun () ->
            let ps = List.map fst seeds in
            after (each (pattern known) ps) (fun () ->
                go (without (name :: List.concat_map (Pat.binds pat_shape) ps) known) body))
      | Tuple es -> each (go known) es
      | Record {fields; rest} -> each (go known) (List.map snd fields @ Option.to_list rest)
      | Variant (_, e) -> each (go known) (Option.to_list e)
      | Apply {f; args} -> each (go known) (f :: args)
      | With {builder; body} -> after (go known builder) (fun () -> go known body)
      | Bind {pat; defn; body} ->
        after (go known defn) (fun () ->
            after (pattern known pat) (fun () -> go (without (Pat.binds pat_shape pat) known) body))
      | Field (e, _) | Roll e | Forget e | Fold e | Finished e | The (_, e) | Notated (e, _) | Abstract (_, e)
      | Alias (_, _, e) | Pure e ->
        go known e
      | Var _ | Import _ | Hole -> Done ()
    in
    after (go known program) (fun () ->
        let unmatched = Type.exhaustive_read (Hashtbl.find_opt literals.patterns) program in
        Done (literals, List.rev !problems @ unmatched))
end

(* The names in scope in a program, with their types and values, and the
   notations they were read with: the fields of the prelude, which must be a
   record, and the files the program imports *)
type prelude = {
  vars : (string * Type.t) list;
  env : (string * Runtime.value) list;
  bindings : Runtime.bindings; (* its own notations' variables, for showing its values *)
}

(* Checks a program, with its type errors as they're found *)
let check ?vars ?holes e =
  let errors = ref [] in
  let e = Type.program ?vars ?holes (fun loc problem -> errors := (loc, problem) :: !errors) e in
  e, List.rev !errors

(* The same, a line of a chain at a time *)
let check_steps ?vars ?holes e =
  let errors = ref [] in
  let rec go = function
    | Type.Checked e -> Type.Checked (e, List.rev !errors)
    | Checking rest -> Checking (fun () -> go (rest ()))
  in
  go (Type.program_steps ?vars ?holes (fun loc problem -> errors := (loc, problem) :: !errors) e)

(* Errors in source code, in order *)
let describe_errors code errors =
  let errors = List.stable_sort (fun ((a, _), _) ((b, _), _) -> Int.compare a b) errors in
  String.concat "\n" (List.map (fun ((pos, _), problem) ->
      Parsing.describe code pos (Type.describe problem))
      errors)

(* Code outside any function is evaluated at most once in running a program,
   so each node's value there can be kept, by where it is, for reading the
   literals and running the program to share *)
let once () : Parsing.span Runtime.cache =
  let values = Hashtbl.create 64 in
  fun node _ find ->
    match Hashtbl.find_opt values node.loc with
    | Some value -> Done value
    | None -> Runtime.after (find ()) (fun value -> Hashtbl.replace values node.loc value; Done value)

(* A program checked, its literals read, and run, with [scope]'s names in
   scope: its typed tree, its value, and its literals, or its typed tree and
   its errors *)
let run_in scope e =
  let typed, errors = check ~vars:scope.vars e in
  if errors <> [] then Error (typed, errors)
  else
    let cache = once () in
    match Runtime.finish (Runtime.read ~cache ~bindings:scope.bindings scope.vars scope.env typed) with
    | _, (_ :: _ as unread) -> Error (typed, unread)
    | literals, [] -> Ok (typed, Runtime.finish (Runtime.eval ~cache ~literals scope.env typed), literals)

let evaluate prelude code =
  match Parsing.parse code with
  | exception Parsing.Syntax_error {pos; msg; _} -> Error (Parsing.describe code pos msg)
  | e -> Result.map_error (fun (_, errors) -> describe_errors code errors) (run_in prelude e)

let load_prelude source =
  let error msg = Error ("in the prelude, " ^ msg) in
  match evaluate {vars = []; env = []; bindings = Runtime.no_bindings} source with
  | Error msg -> error msg
  | Ok (e, value, literals) ->
    match (Type.prune e.ty).shape with
    | Record row ->
      let fields = Type.members `Record row in
      Ok {vars = fields; env = List.map (fun (name, _) -> name, Runtime.field value name) fields;
          bindings = Runtime.bindings literals}
    | _ -> error ("the prelude must be a record, but it's a " ^ Type.show e.ty)

(* A file's hash, by which it's imported, of its text *)
let hash_of text = Digest.BLAKE256.to_hex (Digest.BLAKE256.string text)

(* Where files come from: the text of the file with a hash, if it's there *)
type store = string -> string option

(* A file imported: its type, its value, and its notations, and its errors,
   described, if it has any *)
type file = {ty : Type.t; value : Runtime.value; bindings : Runtime.bindings; errors : string option}

(* Files imported so far, by hash, or why they can't be. A file is checked
   and run once, however many import it, so each import of it has the same
   abstract types. *)
type files = (string, (file, string) result) Hashtbl.t

let files () : files = Hashtbl.create 8

(* Each import in a program, where it is, and what it imports: a hash, or a
   name *)
let imports_in (e : 'loc Expr.untyped) =
  let found = ref [] in
  let rec go (e : 'loc Expr.untyped) =
    (match e.expr with Import target -> found := (e.loc, target) :: !found | _ -> ());
    ignore (Expr.map go Fun.id e.expr)
  in
  go e;
  List.rev !found

let imports e = List.sort_uniq String.compare (List.map snd (imports_in e))

(* A name, which only the environment knows *)
let unnamed name = if Expr.is_hash name then Ok name else Error "names are only known in the environment"

(* [prelude] with what a program, [e], imports from [store] in scope too.
   What it imports by name is the file [resolve] gives the hash of. A file
   with errors can't be imported, unless it's [lenient] of it, which has
   what it can. A file that can't be imported has an error as its type,
   saying why. *)
let rec link : 'loc. ?resolve:(string -> (string, string) result) -> ?lenient:(string -> bool) ->
  prelude -> store -> files -> 'loc Expr.untyped -> prelude =
  fun ?(resolve = unnamed) ?(lenient = fun _ -> false) prelude store files e ->
  List.fold_left (fun scope target ->
      let name = Expr.import_name target in
      let file =
        Result.bind (resolve target) (fun hash ->
            Result.bind (load prelude store files hash) (fun file ->
                match file.errors with
                | Some errors when not (lenient hash) -> Error ("it has errors, " ^ errors)
                | _ -> Ok file))
      in
      match file with
      | Ok {ty; value; bindings; _} ->
        {vars = (name, ty) :: scope.vars; env = (name, value) :: scope.env;
         bindings = Runtime.join bindings scope.bindings}
      | Error why -> {scope with vars = (name, Type.error (Unimportable {hash = target; why})) :: scope.vars})
    prelude (imports e)

(* The file with [hash], checked and run with the prelude and its own
   imports, once *)
and load prelude store files hash =
  match Hashtbl.find_opt files hash with
  | Some file -> file
  | None ->
    match store hash with
    (* A file that isn't there yet may be later, so that's not kept *)
    | None -> Error "it isn't there"
    | Some text ->
      let file =
        if hash_of text <> hash then Error "what's there doesn't have that hash"
        else
          match Parsing.parse text with
          | exception Parsing.Syntax_error {pos; msg; _} -> Error ("it has errors, " ^ Parsing.describe text pos msg)
          | e ->
            match run_in (link prelude store files e) e with
            | Ok (typed, value, literals) -> Ok {ty = typed.ty; value; bindings = Runtime.bindings literals; errors = None}
            (* One with errors isn't run, since it might never end, so its
               value is a hole *)
            | Error (typed, errors) ->
              Ok {ty = typed.ty; value = Runtime.hole; bindings = Runtime.no_bindings;
                  errors = Some (describe_errors text errors)}
      in
      Hashtbl.replace files hash file;
      file

(* Runs a program, once it's checked and its literals are read, with the
   files it imports from [store] *)
let run ?(store = fun _ -> None) prelude code =
  let scope =
    match Parsing.parse code with
    | e -> link prelude store (files ()) e
    | exception Parsing.Syntax_error _ -> prelude
  in
  Result.map (fun ((e : _ Type.expr), value, literals) ->
      (* A value of more than a line, like a document, starts on its own *)
      let shown = Runtime.finish (Runtime.show ~literals e.ty value) in
      Printf.sprintf "the %s%s%s" (Type.show e.ty) (if String.contains shown '\n' then "\n" else " ") shown)
    (evaluate scope code)
