/-!
Type classes
================================================================================
-/

/-!
Unbounded and bounded polymorphism
--------------------------------------------------------------------------------
-/

/-! ⏱️: ~20 min (?)
  - [ ] Parametrized polymorphism: reuse of code (type def, fct def, etc.)
    that is actually fully generic wrt an (explicit or implicit) type.
    Example with `List` and `List.length`.
-/

namespace Sandbox

/-!
Let's implement from scratch an inductive type to describe lists of naturals
numbers and the associated length method
-/

inductive ListNat where
  | nil
  | cons (n : Nat) (ns : ListNat)

def ListNat.length (ns :  ListNat) : Nat :=
  match ns with
  | nil => 0
  | cons _ ns => ns.length + 1

/-!
Nothing in this code is specific to the type `Nat`: we could have the same
definition of list type and length method working for any type `α`:
-/

inductive List.{u} (α : Type u) where
  | nil
  | cons (n : α) (ns : List α)

/-!
Instead of a type like `ListNat`, `List` is now is a function that associates
to any type (of any universe) a type, or equivalently, a type *parametrized*
by another type.
-/

#check List
-- Sandbox.List.{u} (α : Type u) : Type u

/-!
We can turn now `length` into a function which is parametrized par the type
`α`: it is a function that (here implicity) associates to a type `α` a function
of type `List α → Nat`.
-/

def List.length.{u} {α : Type u} (as : List α) : Nat :=
  match as with
  | nil => 0
  | cons _ as => as.length + 1

#check List.length
-- Sandbox.List.length.{u} {α : Type u} (as : List α) : Nat

/-!
`List Nat` works as a drop-in replacement for `ListNat`; for example we have:
-/

def zero_singleton : List Nat := List.cons 0 List.nil

#eval zero_singleton.length -- 1

/-!
but also
-/

def abc_chars : List Char := List.cons 'A' (List.cons 'B' (List.cons 'C' List.nil))

#eval abc_chars.length -- 3

/-!
The same definition of `List` and `List.length` work for literally any type α
(we sometimes talk about *unbounded* polymorphism).
-/

end Sandbox

/-!
  ⏱️: ~10 min

  - [ ] Bounded / ad hoc polymorphism : functions with arguments that may
    be of different types, but not every type is allowed.
    The implementations may also be custom for each type (no code reuse)
    example : `IO.println`.
-/

/-!
Something similar, but not identical happens with `IO.println`:
like `List.length`, `IO.println` works with terms of different type,
for example strings and natural numbers.
-/

#eval IO.println "Hello world!"
-- Hello world!

#eval IO.println 42
-- 42

/-!
So there is some degree of polymorphism, but it's not complete:
`IO.println` does not work for *every* type. For example:
-/

#eval IO.println fun (n : Nat) => n + 1
-- failed to synthesize instance of type class
--   ToString (Nat → Nat)

/-!
In this context, we talk about *bounded*, or *constrained* polymorphism.
Since the implementation of the `println` feature is likely to be quite different
for every supported type, we also use the term *ad hoc polymorphism*.
-/

/-!
Ad hoc polymorphism with and without type classes
--------------------------------------------------------------------------------
-/

/-!

⏱️: ~30 min

  - [ ] Several `IO.println` reimplementations, first without genericity,
    then with genericity but explicit companion structure, then with
    type classes.
-/

namespace Sandbox

/-!
First a version of `println` that accepts only strings.
-/

namespace V0

def println (s : String) : IO Unit := do
  let stdout ←  IO.getStdout
  stdout.putStr s!"{s}\n"

#eval println "Hello!"
-- Hello!

end V0

/-!
Then, we define a structure parametrized by a type `α`, which holds a
function that produces a representation of terms of type `α` as strings.
-/

namespace V1

structure ToString.{u} (α : Type u) where
  toString : α → String


def println {α} (instToString : ToString α) (a : α) : IO Unit := do
  let stdout ←  IO.getStdout
  let s := instToString.toString a
  stdout.putStr s!"{s}\n"

/-!
For example, to represent (the beginning of) sequences of natural numbers:
-/

def instToStringNatSeq : ToString (Nat → Nat) := {
  toString := fun f => s!"{f 0}, {f 1}, {f 2}, ..."
}

#eval println instToStringNatSeq (fun n => n + 1)
-- 1, 2, 3, ...

end V1

/-!
Now, if instead of using the `struct` keyword we use `class`,
we may declare an associated instance with the `instance` keyword
instead of `def` :
-/

namespace V2

class ToString.{u} (α : Type u) where
  toString : α → String

instance instToStringNatSeq : ToString (Nat → Nat) := {
  toString := fun f => s!"{f 0}, {f 1}, {f 2}, ..."
}

/-!
Then, we can declare the type class instance as an *instance-implicit*
parameter in `println` and we don't have to provide the instance
explicitly as a parameter.
The instance is automatically searched for at compile-time
(and an error is raised if no such instance exists).
-/

def println {α} [instToString : ToString α] (a : α) : IO Unit := do
  let stdout ←  IO.getStdout
  let s := instToString.toString a
  stdout.putStr s!"{s}\n"


#eval println fun n => n + 1 -- no need to specify the instance explicitly.
-- 1, 2, 3, ...

/-!
If we want to specify explictly what instance of `ToString String` can be used,
we can use the notation `@println` that makes all implicit parameters explicit
(even if that kind of defeats the purpose of type classes!).
-/

#eval @println (Nat → Nat) instToStringNatSeq (fun n => n + 1)
-- 1, 2, 3, ...

end V2

namespace V3
/-!
Note that actually, we don't have to name the instance when we declare it
and we don't need to name the instance-implicit parameter in `println` either,
we can use the type class itself to get access to the fields of the instance
(the type class will dispatch the request to the instance automatically):
-/

instance : ToString (Nat → Nat) := {
  toString := fun f => s!"{f 0}, {f 1}, {f 2}, ..."
}

def println {α} [ToString α] (a : α): IO Unit := do
  let stdout ←  IO.getStdout
  let s := ToString.toString a
  stdout.putStr s!"{s}\n"

#eval println fun n => n + 1 -- no need to specify the instance explicitly.
-- 1, 2, 3, ...

/-!
If for some reason you need the instance, you can always use `inferInstance`.
-/

#check inferInstance
-- inferInstance.{u} {α : Sort u} [i : α] : α

def println' {α} [ToString α] (a : α): IO Unit := do
  let stdout ←  IO.getStdout
  let instToString : ToString α := inferInstance
  let s := instToString.toString a
  stdout.putStr s!"{s}\n"

#eval println' fun n => n + 1
-- 1, 2, 3, ...

end V3

end Sandbox

/-!
Common type classes
--------------------------------------------------------------------------------

TODO:

Follow with `Number`, which is zero, one or many?

  - ToString, (Repr),

  - Inhabited, (default, use in panic!) (NonEmpty, choice!)

  - OfNat

  - Eq is builtin, but BEq, (DecidableEq ? Hash?)

  - LE, Ordering, etc. (-> sorting algs?)

  - +, *, etc.

Other/advanced (not with Number):

  - Monad (ex with Lists?)

  - Math objects? field (and simpler before?), vector space (arf, actually module + other
    type classes!),
    sigma-field (aka measurable space), topological space.

-/
