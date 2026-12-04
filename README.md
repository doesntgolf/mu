# μ programming language and environment

Mu is a small, total, pure functional, ML family programming language. Its
design is focused on anonymous types, inference, and polymorphism.

Starting from a Hindley-Milner type system, we add:

 - anonymous records and variants with row polymorphism
 - generative existential types
 - anonymous, strictly positive iso-recursive types, and an expression
   for structural recursion
 - units of measure (TODO)

The language is paired with and designed for a dedicated editing and evaluation
environment.

**Status:** The language design is still somewhat in flux. The bootstrapping type checker
and interpreter in OCaml is still in the beginning stages. The parser reads a program into
an untyped tree, from which the type checker builds a typed one. The editor is another
front end: it keeps the program as a tree, and reads only the text typed into it. `make` builds
`mu`, the command-line interpreter, and `workspace.js` for the editing environment
prototype in `index.html`, using `ocamlfind` and `js_of_ocaml`. `make test` runs the tests.
Both load the prelude in `prelude.ml`: a Mu record, as an OCaml string, whose fields are
in scope in every program.

## Type system

### Records, variants, and functions

Record and variant expressions don't need their types to be pre-declared - the types
inferred for their introduction and elimination forms are anonymous and use row
polymorphism for flexibility of the inferred types. Instead of tuples as a separate
construct, records begin with 0 or more positional fields, followed by 0 or more named
fields, as in `{a, b, .x = c}`. Positional fields are labelled from 1, so the fields of
that record are `.1`, `.2` and `.x`. A record can be extended with the fields of another
record, as in `{.x = c, ..r}`; fields given explicitly replace those of `r`, and must have
the same type.

Variant literals are written with a leading `#`, as in `#ok(a, b)` or `#true`. Variant
types are written with square brackets, like `[#one, #two({}, {}), ..'rest]`, with
`..'rest` denoting the row variable. Type variables, row variables included, are written
with a leading apostrophe; when a type is shown, a variable that appears only once in it
is shown as `*`, or for a row variable, as nothing after the `..`, as in `[#one, ..]`. The
optional payload of a variant is written in parentheses after the tag, and is itself a
record, which can also contain a row variable. Record types are written like
`{'a, .x : 'b, ..'rest}`.

Variants are eliminated by `match`, which is written as a list of clauses after the
scrutinee, as in `x [#some(y) -> y, #none -> d]`. Patterns mirror expressions: variables,
`_`, records (`{p, .x = q}`, or `{.x = q, ..}` to allow other fields), variants,
alternatives (`p or q`), and `p as x`, which binds `x` to the whole of what `p` matches. `as`
binds looser than `or`, so `p or q as x` names whichever matched.

Patterns must be exhaustive everywhere they occur - in a match, a `let`, a function's
parameters, a `recur`, and a bind. Patterns close exactly the open variant types they must close to
be exhaustive, at any depth, to just the tags they handle. So
`x [#some(#a) -> e1, #none -> e2]` gives `x` the type `[#some([#a]), #none]`, while adding
a clause `#some(_) -> e3` leaves the payload's type open. A variant type that's already
closed, like an annotated one, must have all of its tags handled. If there's more than one
way to choose which types to close, as in `x [#p(.a = #x, .b = _) -> e1, #p(.a = _, .b = #y)
-> e2]`, which could close either `.a` or `.b`, it's an error - so the inferred type never
depends on a choice. A catch-all clause or a type annotation resolves it. The prefix forms `&e` and
`the T e` include field accesses and applications in `e`, but not a match, so
`&x [&y -> y]` matches on `&x`.

Functions are written `fun(a, b, .c = d) -> body`, where the parameters are patterns.
They're applied with the Algol-form (`f(a, b, .c = g(x))`), rather than the curried
ML-form (`f a b (g x)`), and - like records - take 0 or more positional parameters,
followed by 0 or more named parameters. Function types are written like
`fun('a, .c : 'b) -> 'c`, and may also end the parameters with a row variable.

Bindings are written `let p = e1 in e2`, where `p` is a pattern. Two forms of sugar
define functions: `let f(x, y) = body in rest` means `let f = fun(x, y) -> body in rest`,
and the record field `{.f(x) = body}` means `{.f = fun(x) -> body}`.

### Explicit iso-recursive types

In the type system literature for iso-recursive types, explicit `roll e` and `unroll
e` expressions are used to convert back and forth between a wrapped form like
`rec 'nat. [#succ('nat), #zero]`, and the one-level-unwrapping
`[#succ(rec 'nat. [#succ('nat), #zero]), #zero]`. The two forms are isomorphic.

But in most languages that have iso-recursive types, the roll and unroll operations
are made implicit in the data constructors of the language. For example, in OCaml we
would write the previous example `type nat = Zero | Succ of nat`.  Constructing it
in an expression or pattern with `Succ n` implicitly performs the roll or unroll,
respectively.

In Mu - because of its focus on anonymous types - the roll is made explicit with the
`&e` form. Unrolling is using the same form in a pattern. There are typically difficulties
inferring recursive types with an explicit roll, because of ambiguity with where the
roll in the resulting type should be placed. Instead, a roll on its own doesn't infer a
recursive type. Because of our focus on anonymous types, the two types
`rec 'l. [#cons('l), #nil]` and `rec _. [#cons(rec _. [#nil, ..]), ..]` are
compatible, so for `&#cons(&#nil)` we simply infer the latter. An actual recursive type
comes from a type annotation, as in `the (rec 'l. [#cons('l), #nil]) &#cons(&#nil)`, is
inferred for the input of a `recur` expression (below), or arises when unification
equates a type with a roll of itself.

Recursive types must be strictly positive. In an annotation, the recursive variable may
not occur within a function's parameter types. In unification, a type may only contain
itself through a `rec` type, and not within a function's parameter types. So applying an
unrolled function to its own rolled form, as the Y combinator does, fails the occurs
check.

### Recursion

Mu has purely lexical scope, with no recursive bindings. And because recursive types
are restricted to strictly positive form, expressions like the Y combinator that
introduce general recursion (and divergence) are type errors. Instead, Mu includes a
`recur` expression for structural recursion, where recursive applications must be made
on subterms of the current input.

There are a few different systems for enforcing that recursion happens on subterms.
Maybe the simplest is doing a syntactic check on the recursive call, but this suffers
from not being compositional in the way a type-based mechanism is. There are size-
based systems, where recursive types are given an index describing size relationships
between each level. These are very expressive, but introduce subtyping to the type
system, rather than using ordinary unification like Mu aims to do. Then there are also
Mendler-style recursion combinators which use rank-2 polymorphic types to give subterms
an abstract type.

Mu's system is based on Mendler-style recursion. But instead of making the recursive type
itself abstract, we add a type index to recursive types, like sized types. But instead of
sizes, the index contains an abstract variable, which may be either present or absent. The
index on a recursive type "at rest" is in the absent state. But within a `recur`
expression, an abstract variable is introduced in the index on the recursive type of the
input data being traversed. When unrolling a recursive type, the child form has the same
type index as the parent; when rolling a new layer onto a recursive type, the index of
the new parent is always in the absent state. Type inference and checking of the type
index then uses plain unification.

The form is `recur f(p <- e, a = x, b = y) do body`, with zero or more accumulators
(here `a` and `b`, with initial values `x` and `y`):

```
recur last(&l <- xs, found = #none) do
  l [#nil -> found, #cons(x, t) -> last(t, #some(x))]
```

The pattern `p` matches `e`, and its `&` unrolls `e`'s top layer; the accumulators are
patterns too. Within `body`, the name `f` is a function which continues the recursion with
a subterm of `e` as its first argument, and new accumulator values as its following ones.
It's an ordinary value - it can be stored, passed around, or renamed. A nested `recur` has
its own name, so the inner one can continue the outer one by its name.

Accumulators are a convenience: `recur f(p <- e, a = x) do body` means
`(recur f(p <- e) do fun(a) -> body)(x)`, where `f(t, y)` within `body` means `f(t)(y)`.
So an iteration's accumulators are parameters of its result, and the rules below for the
result cover them too. The initial values are checked before `body`, so their types are
known within it, and as being given this recursion's subterms, rather than `e`'s.

The subterms of `e` get the fresh index, and `f` only accepts that index. The layer `p`
unrolls has subterms with the index, but rolling always gives an absent index, so the only
values `f` can be applied to are subterms of `e` - their subterms, found by unrolling
deeper, are fine too. The index is one of the abstract types each iteration introduces
(below), which can't leave it, except that the result may give subterms out:

 - On the way out of the `recur`, the index in the result's type becomes `e`'s own index.
   Subterms of `e` returned by the `recur` are still subterms of `e`, so if `e` is itself
   a subterm in an enclosing `recur`, that one can continue with them.
 - The result can't take subterms in, though, so the index may only occur positively in
   its type - not in a function's parameters, an odd number of times over, and so not in
   the accumulators. Otherwise whatever applies the result could hand it something that
   isn't below the current node. An accumulator could carry a subterm into the next
   iteration, where it would be the current node rather than a subterm, and
   `(recur go(&l <- xs) do fun(a) -> go(a)(a))(xs)` would apply `go` to `xs` forever.
   What takes subterms in can still go in an accumulator, like a continuation: in
   `skip(t, fun(t2) -> skip(t2, k))`, the next iteration hands the continuation a subterm
   of its own, which is below this node too.
 - It may not escape into anything defined outside of the `recur`, including through the
   underlying type of an abstract type.

A subterm only takes on the index when it's passed to `f`, which is also how the recursive
type of `e` is inferred: passing a child to `f` gives it the type of `e` itself. Functions
written outside of the `recur`, like a `length` function, take an index-polymorphic type,
so they also work on subterms.

Like a function application, each iteration of a `recur` introduces its own abstract
types - both those created by `abstract`, and those opened by calling a function with
existential types. So abstract types introduced in the body may not occur in the result,
including the accumulators, which would carry them between iterations. Otherwise, an iteration
could apply its own operations to another iteration's values, which may have a different
underlying type. To pass such a value along, wrap it in a function that creates it, like
`f(t, fun() -> k())`, or introduce the abstract type outside of the `recur`.

Outside of its `&`, `p` matches `e` itself, as of each iteration, so `&l as node` names
the node the recursion is at, with `e`'s own type. It can't be continued with, since it
doesn't have the fresh index, but it's plain data, which can go in an accumulator, and if
`e` is a subterm in an enclosing `recur`, it's a subterm there too. That's needed when a
value must be both recursed on and used as plain data. In merging two sorted lists, the
inner `recur` over the second list must sometimes pass the whole remaining list on to the
outer `recur`, while its tail is also recursed on:

```
let merge(xs, ys) =
  recur merge(&xl as xs <- xs, ys = ys) do
    xl [#nil -> ys,
        #cons(x, xt) ->
          recur inner(&yl as rest <- ys) do
            yl [#nil -> xs,
                #cons(y, yt) ->
                  @less(x, y) [#true -> &#cons(x, merge(xt, rest)),
                               #false -> &#cons(y, inner(yt))]]]
in ...
```

### Existential types and type annotation

In the HM type system, quantifiers for universal type variables aren't part of types
themselves; instead they occur in so-called "prenex form". They're generalized at
`let` (and at the implicit "top-level `let`"), and instantiated at variable usage
sites. Similarly, in the Mu type system, existential quantifiers aren't types themselves,
they're a component of function types. Existential type variables are instantiated
by the introduction form (`abstract t in <body>`), generalized at function boundaries,
and re-instantiated at function application.

The introduction expression for existential types is `abstract <T> in <body>`. It
allocates a fresh existential type variable for the abstract type, which unifies with
nothing but itself. Within `<body>`, `<T>` may be used in type annotations to refer to
it, and after `<body>` the name is out of scope, so the type is sealed.
Then, when inferring the type for a function, when we see an existential type variable, we check
whether it was introduced within the function, rather than in an enclosing scope. If
not, it remains a simple constant. If so, the existential quantifier for that variable
becomes part of the function type. This mirrors generalization of universal type
variables at `let`, and both are implemented by tracking the "level" of each type
variable - `let` depth for universal type variables, and function depth for existential
type variables. An existential type variable introduced within a function may occur in
its result type, but not in its parameter types.

At every function application, the existential quantifiers associated with the
function type are instantiated, assigning new, unique type variables for each
quantifier. Instead of being bound to the unpack scope, as in the Mitchell-Plotkin
formulation, the existential quantifier naturally flows outward with the occurrence
of the associated type variable. A function type's existential quantifiers are written
before its result type, as in `fun('a) -> exists t. t('a)`. Two function types are the
same if they differ only in the names of their existential quantifiers, so two functions
with the same signature but different implementations can be used interchangeably. A
function that's only applied within another, like `f` in `fun(f, x) -> f(x)`, is
inferred to have no existential quantifiers. So a function that creates an abstract type
can't be passed to it - each of its applications would produce a different type.

Each clause of a pattern match is generalized the same way, as if it were a function
applied right away. The abstract types a clause introduces - by `abstract`, or by calling
a function with existential types - become its existential quantifiers. The clauses'
types must then be the same up to renaming them, and the match gives each a fresh
abstract type, so the clauses can make values of different underlying types:

```
let shape = b [#rect -> abstract T in {.state = the T {.w = 2, .h = 3}, .area(the T d) = nat.mul(d.w, d.h)},
               #square -> abstract T in {.state = the T 4, .area(the T d) = nat.mul(d, d)}] in
shape.area(shape.state)
```

As with an application, each match makes its own abstract types, so the results of two
matches have different types even if they're written the same.

An abstract type is generalized along with its underlying type. If the underlying type
contains type variables that get generalized at a `let`, the abstract type becomes a type
constructor with those variables as its parameters:

```
let mod = abstract T in {.make(x) = the T x, .unwrap(the T x) = x} in ...
```

gives `mod` the type `{.make : fun('a) -> T('a), .unwrap : fun(T('a)) -> 'a}`, so
`mod.make(#a)` and `mod.make({})` have the different types `T([#a, ..])` and `T({})`.
Without the parameter, both would have type `T`, and `mod.unwrap` would return a value
of any type at all. Row variables aren't parameters, since they'd expose the shape of the
underlying type - `abstract T in the T #a` has type `T`, not `T('a)`. Within its `abstract` scope, an abstract type is written without
parameters, since its underlying type isn't generalized until the scope has ended.

Mu's type annotations - written `the <type> <expr>` - may be used in either expression
or pattern position, and they actually have a simple typing rule which isn't simply
checking whether the annotated type and the inferred type of the expression match. In
`the ty x`, the whole annotated expression (`the ty x`) is given type `ty`, and the
subexpression `x` is constrained to have type `repr(ty)`. `repr` is a type-level
operation which doesn't occur in the surface level type language. For an abstract type
`t`, `repr(t)` denotes its underlying type, which is inferred from the uses of `t` within
its `abstract` scope. For other types, `repr` goes through the structure of the type,
replacing each abstract type written in it by its underlying type - e.g. `repr({}) = {}`
and `repr(fun(t) -> [#a]) = fun(repr(t)) -> [#a]`. This makes a type annotation usable as
a sort of type constructor for an abstract type, which can be used to either construct
the abstract type (in expression position) or deconstruct it (in pattern position). This
also allows for simply annotating the whole type from the outside, similar to writing a
module signature in ML:

```
abstract t in
  the {.make : fun() -> t, .get : fun(t) -> [#a]}
      {.make() = #a, .get(x) = x}
```

The underlying type of an abstract type may not refer back to the abstract type itself;
recursion goes through `rec` types instead.

An annotation can be given a name with `type <T> = <annotation> in <body>`. Within the
type annotations in `<body>`, `<T>` stands for the annotation, which is a transparent name
rather than a new type: `type AB = [#a, #b] in the AB #a` is just `the [#a, #b] #a`. The
annotation's type variables are generalized like a `let`'s, so each use of `<T>` has its
own: with `type Id = fun('a) -> 'a`, `the Id f` and `the Id g` needn't be functions on the
same type. The name isn't in scope in its own annotation, so a recursive type is written
with `rec`, as in `type List = rec 'l. [#nil, #cons({}, 'l)]`.

### Dependencies

#### Function dependencies

Sometimes a function may work on a generic type of data, but it may depend on certain
functionality associated with the type, like an `equal` or `compare` function. In Haskell and
Rust, typeclasses and traits are used to accomplish this. In OCaml, we may use functors
(like `Set.Make`) or normal arguments (like the first argument to `List.equal`).
In Mu, we use dependencies. Every function takes a dependency argument, which is
always a record. In the body of the function, you can use the form `@<label>`, as in
`@compare(a, b)`, or `@mul(x, y)`, which refers to a field of the innermost enclosing
function's dependencies. The whole dependency record can also be bound by a pattern,
as the last parameter with the keyword `using`, as in `fun(a, b, using deps) -> body`.
The type of the dependency parameter is inferred via normal type inference. In the
application form, the dependency is specified as the last argument, again with
`using`, as in `f(a, b, using c)`. Dependencies are never passed along implicitly: not
including the dependency argument is the same as passing an empty record.

#### Package dependencies

The `@<label>` form can also be used at the top level of a file, for indirect
inter-package dependencies. To directly rely on another package, the expression
`import <hash> using <deps>` is used, where `<hash>` is the BLAKE3 hash of the file,
and `<deps>` is an expression evaluating to a record, to pass as that package's
dependencies. Externally, registries can be used as mappings from a petname to the BLAKE3
hash representing a package. File trees form a local registry with file paths as petnames.


### Builders

Code that passes values through a chain of steps, like optional values, results that
may be errors, or state, can be written with a builder: a record of how to combine the
steps. `with <builder> do <body>` gives the builder for `body`, where

- `let p <- e in rest` means `builder.bind(e, fun(p) -> rest)`
- `pure e` means `builder.pure(e)`

```
with option do
let x <- lookup(env, #a) in
let y <- lookup(env, #b) in
pure nat.add(x, y)
```

The prelude has two builders, `option`, for `#some` and `#none`, and `result`, for `#ok`
and `#error`. Any record works as a builder, so long as it has the fields its binds and
pures use, which are checked like the applications they mean. Since there's no type of
builders, there are no higher kinded types, nor a type class: each bind is checked on its
own. So with `result`, the errors from each step are joined into one variant type:

```
with result do
let n <- parse(s) in    ; might be #error(#bad_digit)
let d <- recip(n) in    ; might be #error(#divide_by_zero)
pure nat.add(d, d)
```

has type `[#ok(nat), #error([#bad_digit, #divide_by_zero, ..]), ..]`.

The builder is bound like a `let`, so each bind and pure has its own instance of its type,
as if its name were written there, and binds can be at different types. A builder that's a
parameter or dependency isn't generalized, though, so within the function each of its
fields can only be used at one type: `fun(x, y, using m) -> with m do let a <- x in let b
<- y in pure {a, b}` needs `x` and `y` to have the same type.

Binds and pures use the builder of the innermost `with` around them, which is lexical, so
it reaches into functions written within it. Other than the dependencies, which the rest of
a bind shares with the function around it, the rest is a function: the builder may run it
any number of times, so abstract types introduced in it can't escape it.

## Editing and evaluation environment

Although the current bootstrapping interpreter parses code in a familiar text format, the
language is designed to be both programmed and run within its own graphical environment.
The canonical format for storing and communicating code is not the text format used by the
bootstrap system, but a simple binary format (yet to be designed) so that content hashing
is unaffected by code formatting concerns.

### Comments

A comment is a string attached to an expression, so it's part of the program rather than
text around it, and it moves, is copied and is deleted along with what it's on. In the text
format, it's written as lines starting with `;` right before the expression, one for each
of its lines:

```
; The naturals, from zero
type Nat = rec 'n. [#succ('n), #zero] in
{; nothing yet
_, #ok}
```

Here the first comment is on the whole `type` expression, which is its line in the editor,
and the second is on the hole. A comment anywhere else, like before a pattern or a named
entry, is an error. Checking and running a program pass over comments. Later, types and
patterns may have comments too.

### Holes and errors

Programs being edited are usually incomplete or wrong somewhere, so the environment keeps
checking and running them anyway. A hole, written `_` where an expression goes, stands for
code that hasn't been written yet. It can have any type, and is inferred the type its
context needs. A type error doesn't stop checking either: the expression or pattern it's
found in gets the error as its type, and the rest of the program goes on being checked. An
error's type unifies with anything, and failed unifications are undone, so an error doesn't
spread into other types or lead to more errors.

Holes and erroneous expressions both evaluate to holes. Evaluation carries on around them,
and an expression that needs more of a hole than to pass it along, like `_.x`, `_(a)`, or
matching `_` against tags, evaluates to a hole too. So `let f(x) = x [#a -> #b, #b -> #a]
in {f(#a), f(_)}` evaluates to `{#b, _}`.

### Notation

On top of the language, we introduce a "notation" system, present both in the literal forms
of the language as well as the values that it outputs. (NOTE: the notation system is still
very early in its design, and is mostly a set of ideas at this point.) Notation serves a wide
variety of purposes in Mu. Numeric types in Mu are based on Peano numbers, but with the
notation system, they may be written and displayed in the ordinary numeric notation you would
expect. Values like lists of records, or maps from keys to values may be written and displayed
as tables, as you might write them in a spreadsheet.

The domain of the notation system in fact includes much of what you find in HTML, MathML, and
SVG - structured documents, mathematical notation, and vector graphics.

#### Numerals

A numeral, like `42` or `-7`, is read by a notation, named after it with `using`, as in
`-7 using int`. A notation is a record with `.read`, which takes the numeral as
`#plus(n)` or `#minus(n)`, its sign and magnitude, where `n` is a `nat`,
`rec 'n. [#succ('n), #zero]`, and gives back `#ok(x)`, or else another tag that says why
it can't, and `.show`, which goes the other way, from a value to a literal: a numeral, or a
character, below. So a notation for values of type `'a` that reads numerals has type
`{.read : fun([#plus(nat), #minus(nat), ..]) -> [#ok('a), ..], .show : fun('a) -> [#plus(nat), #minus(nat), #char(nat)], ..}`,
and a numeral it reads has type `'a`.

Without `using`, a numeral's notation is inferred, from the notations known where it's
written, as the one notation that reads numerals as what it's used as. So in
`nat.add(x, 2)`, `2` is read by the prelude's `nat`. There's no default: a numeral that no
notation fits, or more than one does, as in `{1}`, is an error until it's given one. A
numeral's type isn't generalized, like a weak type variable in OCaml, so it's one type
wherever it's used: with `let x = 5 in nat.add(x, x)`, it's the later use that decides
`x`'s notation, and a numeral pattern in a function is decided by what the function is
applied to. The notations are inferred once the whole program is checked, in order, and
filling one in can pin down the types of others. In the typed program, every numeral's
notation is filled in, so what's inferred is only a matter of how the program is written.
The editor shows an inferred notation dimmed beside the numeral while it's selected, and
keeps inferring it as the program changes until one is chosen. A numeral whose notation can't be inferred yet,
which the rest of the program may still pin down, is underlined as a warning rather than an
error, and says why only while it's selected.

A notation is a variable, or a field within one, which must be known before the program
runs: one bound outside any function's parameters, `recur`, match, or bind, whose definition
uses only what's known before running, and no dependencies. Numerals are read in a pass
of their own, after checking and before running, which finds the values of only the
variables notations need. A numeral its notation reads as something other than `#ok` is an
error, which says what it read it as.

A numeral in a pattern matches as the pattern for what it's read as, which can't have a
function in it. So patterns with numerals are only fully checked for exhaustiveness once
they're read. While checking, numerals count as wildcards, which match whatever they'll be
read as, so what's missing then is missing anyway, and the variant rows closed then need to
be. Once read, as checking is done by then, they're checked again without closing any more.
Where they aren't exhaustive, a value none of them match evaluates to a hole.

A numeral's type takes note of its notation, and unifying types takes the union of their
notes, so values of the type are shown in it: by its `.show`, as a numeral. So with the
`int` above, `{-3 using int, 4 using int}` is shown as `{-3, 4}`, rather than as the tags it's
made of. Notes only travel with types, though, so a function that builds a new value from
scratch, like one that negates an integer by matching on it, gives a type without them.

#### Characters

A character is written after a backslash, as in Clojure: as itself, like `\a`, `\(` or `\é`,
by name, as `\space`, `\newline`, `\tab`, `\return`, `\backspace` or `\formfeed`, or as `u`
and its code point in four to six hex digits, like `\u00e9`. It's a literal like a numeral,
which a notation's `.read` is given as `#char(c)`, its code point, as a `nat`. Everything
above goes for characters too: without `using`, a character's notation is inferred, as the
one that reads characters as what it's used as, and a character in a pattern matches as
what it's read as. A notation can read both, and its `.show` can give either, for each
value.

#### Bytes

The prelude's `byte` is a notation for bytes, which are eight bits, most significant first,
of type `{Bit, Bit, Bit, Bit, Bit, Bit, Bit, Bit}`, where `Bit` is `[#0, #1]`. It reads
numerals from 0 to 255, and ASCII characters, so `\a` and `97 using byte` are both
`{#0, #1, #1, #0, #0, #0, #0, #1}`. It shows a byte as a character if it's printable, a
space, a tab, or a newline, or else as a numeral. A byte is taken apart by matching on its
bits, as in `b [{#0, ..} -> #ascii, _ -> #other]`, and `byte.of_nat` and `byte.to_nat`
convert between bytes and naturals. Like naturals, bytes are kept as machine integers by
the interpreter, and only made of their parts as they're taken apart.

#### Strings

A string is written in double quotes, like `"hello"`, with escapes: `\"` and `\\`, `\n`,
`\t`, `\r`, `\b` and `\f`, `\u` and a code point in four hex digits, which stands for its
UTF-8 bytes, and `\x` and a byte in two, as in `"caf\xc3\xa9"`. It's a literal too, which a
notation's `.read` is given as `#string(bytes)`, its bytes, as a list
`rec 'l. [#cons(Byte, 'l), #nil]`. When a notation shows a value as a string, its characters
are written as themselves if they're printable, or else escaped, and its bytes that aren't
UTF-8 as `\x` escapes.

The prelude's `bytes` reads a string as its bytes, and shows a list of bytes as a string. So
`"héllo"` is a list of six bytes, and `"hi" [&#cons(\h, _) -> #h, _ -> #other]` is `#h`.

The prelude's `utf8` is a notation for text, an abstract type whose values are bytes that are
UTF-8: each character in one to four bytes, in as few as it can be, at most U+10FFFF, and not
a surrogate. It reads strings that are UTF-8, so `"\xff" using utf8` is an error, and shows
text as a string. `utf8.of_bytes` gives `#ok` and the text bytes are, or `#not_utf8`,
`utf8.bytes` gives text's bytes back, and `utf8.append` joins two texts. As `bytes` and `utf8`
both read strings, a string's notation is only inferred where it's used as one or the other.

#### Lists

A list is written in square brackets, as in `[a, b, c]`, which is
`&#cons(a, &#cons(b, &#cons(c, &#nil)))`, and `[a, b, ..rest]` ends in the list `rest`
instead of `#nil`. Its items all have one type, and it has the type
`rec 'l. [#cons('a, 'l), #nil]` of lists of them. It's the same type at each layer, unlike
the rolls it stands for, which each have their own unless something unifies them.

Unlike the other literals, a list isn't read by a notation, since its items are only known
once the program runs. Its type takes note of it instead, as a numeral's does, so lists of
the type are shown as lists: `[1 using nat, ..[2]]` is shown as `[1, 2]`. A notation given
for a list is preferred to showing it as one, so `[\h, \i] using bytes` is shown as `"hi"`.
A list that's never met a list literal is shown as the rolls it's made of.

#### Showing values in a notation

Only literals give types notes by being read, so a value built some other way, like a
list of bytes made with `#cons`, is shown as the tags it's made of. Any expression can be
given a notation with `using`, as in `e using v.f`, so its values are shown in it. It has
`e`'s type, with the notation's note, so the note goes wherever the type does. The
notation is known before running, like a literal's, but it needn't read anything: only its
`.show` must take `e`'s type. So with `bit = {.show(b) = b [#off -> #plus(0), #on -> #plus(1)]}`,
`#on using bit` is shown as `1`, and `&#cons(\h, &#cons(\i, &#nil)) using bytes` as `"hi"`.

`using` takes in what's before it, like a match does, so `&e using n` shows the roll in
`n`. A literal right before it is the literal's own notation, so `5 using int` is read by
`int`, while in `(5) using int`, `5`'s notation is inferred from the type `int` shows.

#### Documents

A notation's `.show` can also give a document, as `#doc(blocks)`, which the environment
draws, and `mu` writes as text, much as Markdown would. A document is a list of blocks:

- `#para(inlines)`, a paragraph
- `#heading(level, inlines)`, from level 1, the largest, to 6
- `#items(blocks)`, a list, with a block for each item
- `#code(bytes)`, a block of code

each of which is a list of inlines:

- `#text(bytes)`
- `#emph(inlines)` and `#strong(inlines)`
- `#code(bytes)`, code within a line
- `#link(url, inlines)`, where the URL is bytes

Blocks and inlines are recursive types, so each is rolled. The prelude's `doc` is a
notation that shows a list of blocks as itself, so a document is written with `using doc`,
which gives the whole of it the type of a document:

```
let t(s) = &#text(s) in
[
	&#heading(1, [t("Hello")]),
	&#para([t("Some "), &#emph([t("words")]), t(".")])
] using doc
```

Beside the program, a document is drawn on its line with its blocks run together, and
when it's picked, or a part of what it's in, it's drawn whole under the program. A
document with a hole in it isn't drawn, and is shown as what it's made of.
