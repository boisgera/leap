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

  - ForIn

  - Math objects? field (and simpler before?), vector space (arf, actually module + other
    type classes!),
    sigma-field (aka measurable space), topological space.

-/


inductive Number where
  | zero
  | one
  | many

def Number.toString (n : Number) : String :=
  match n with
  | zero => "0"
  | one => "1"
  | many => "⊤"

#print ToString
-- class ToString.{u} (α : Type u) : Type u
-- number of parameters: 1
-- fields:
--   ToString.toString : α → String
-- constructor:
--   ToString.mk.{u} {α : Type u} (toString : α → String) : ToString α

instance : ToString Number := {
  toString := Number.toString
}

#eval Number.one
-- 1

#eval [Number.zero, Number.one, Number.many]
-- [0, 1, ⊤]

@[instance_reducible]
def nope (α : Type u) : ToString (List α) :=
  inferInstance

@[instance_reducible]
def automatic (α : Type u) [ToString α] : ToString (List α) :=
  inferInstance

/-!
  - [ ] `Repr`: role(s), analysis of the signature, all definitions associated
    (Std.Format, reprPrec, repr, Std.Format.pretty) simple example (Number),
    examples that shows the need for precedence, more complete demo of
    features from the user side with lists and pretty.
-/

/-!
The `Repr` type class also provides string representation for terms,
but only indirectly. This type class is more complex since it should
return a valid representation of the term as a Lean expression,
flexible enough to be used as a sub-expression, with support for
"smart formatting" / pretty-printing.

In order to do that, a `Repr` instance specifies a function that given
a term returns not a `String` but an instance of `Std.Format`, that
specifies pieces of strings, identations, newlines, etc, to be interpreted
in context by a pretty printer. Additionally, a precedence should be
provided that determines how "tight" the context binds to the term if
it is used in a sub-expression.
-/

/-!
TODO: comparison with __str__, __repr__, closer actually to what
`pprint` is doing (if you want to hook into this, the Python stuff
is actually harder to understand imho, see https://peps.python.org/pep-0813/
about the __pprint__ proposal).
-/

#print Repr
-- class Repr.{u} (α : Type u) : Type u
-- number of parameters: 1
-- fields:
--   Repr.reprPrec : α → Nat → Std.Format
-- constructor:
--   Repr.mk.{u} {α : Type u} (reprPrec : α → Nat → Std.Format) : Repr α

#print Std.Format
-- inductive Std.Format : Type
-- number of parameters: 0
-- constructors:
-- Std.Format.nil : Std.Format
-- Std.Format.line : Std.Format
-- Std.Format.align : Bool → Std.Format
-- Std.Format.text : String → Std.Format
-- Std.Format.nest : Int → Std.Format → Std.Format
-- Std.Format.append : Std.Format → Std.Format → Std.Format
-- Std.Format.group : Std.Format → optParam Std.Format.FlattenBehavior Std.Format.FlattenBehavior.allOrNone → Std.Format
-- Std.Format.tag : Nat → Std.Format → Std.Format

#print reprPrec
-- def Repr.reprPrec.{u} : {α : Type u} → [self : Repr α] → α → Nat → Std.Format :=
-- fun α [self : Repr α] => self.1

#print repr
-- @[reducible] def repr.{u_1} : {α : Type u_1} → [Repr α] → α → Std.Format :=
-- fun {α} [Repr α] a => reprPrec a 0

#check Std.Format.pretty
-- Std.Format.pretty (f : Std.Format) (width : Nat := Std.Format.defWidth) (indent column : Nat := 0) : String

def Number.reprPrec (n : Number) (_prec : Nat) : Std.Format :=
  match n with
  | zero => Std.Format.text "Number.zero" -- or simply "Number.zero", the coercion works.
  | one => Std.Format.text "Number.one"
  | many => Std.Format.text "Number.many"

instance : Repr Number := {
  reprPrec := Number.reprPrec
}

/-!
Eval favors `Repr` instances over `ToString` instances when both are available.
-/
#eval Number.one
-- Number.one

#eval [Number.zero, Number.one, Number.many]
-- [Number.zero, Number.one, Number.many]

namespace V0

inductive OptionNat where
  | none
  | some (n : Nat)


def OptionNat.reprPrec (n? : OptionNat) (_prec : Nat): Std.Format :=
  match n? with
  | none => Std.Format.text "OptionNat.none"
  | some n => Std.Format.text s!"OptionNat.just {n}"

instance : Repr OptionNat := {
  reprPrec := OptionNat.reprPrec
}

#eval OptionNat.some 42
-- OptionNat.some 42

#eval Option.some (OptionNat.some 42)
-- some OptionNat.some 42

#eval some OptionNat.some 42 -- Argh ...
-- Function expected at
--   some OptionNat.some
-- but this term has type
--   Option (Nat → OptionNat)

-- Note: Expected a function because this term is being applied to the argument
--   42

end V0

namespace V1

inductive OptionNat where
  | none
  | some (n : Nat)


def OptionNat.reprPrec (n? : OptionNat) (prec : Nat): Std.Format :=
  match n? with
  | none => Std.Format.text "OptionNat.none"
  | some n => let s:= s!"OptionNat.just {n}"
    let s := if prec < max_prec then s else s!"({s})"
    Std.Format.text s

instance : Repr OptionNat := {
  reprPrec := OptionNat.reprPrec
}

#eval OptionNat.some 42
-- OptionNat.some 42

#eval Option.some (OptionNat.some 42)
-- some (OptionNat.some 42)

end V1


#eval List.range 100 -- default to newline after 120 chars!
-- [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
--  32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61,
--  62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91,
--  92, 93, 94, 95, 96, 97, 98, 99]

#eval IO.println (Std.Format.pretty (repr (List.range 100)) (width := 120))
-- [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
--  32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61,
--  62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91,
--  92, 93, 94, 95, 96, 97, 98, 99]

#eval IO.println (Std.Format.pretty (repr (List.range 100)) (width := 80))
-- [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
--  22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41,
--  42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61,
--  62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81,
--  82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99]

#eval IO.println (Std.Format.pretty (repr (List.range 100)) (width := 40))
-- [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11,
--  12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
--  22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
--  32, 33, 34, 35, 36, 37, 38, 39, 40, 41,
--  42, 43, 44, 45, 46, 47, 48, 49, 50, 51,
--  52, 53, 54, 55, 56, 57, 58, 59, 60, 61,
--  62, 63, 64, 65, 66, 67, 68, 69, 70, 71,
--  72, 73, 74, 75, 76, 77, 78, 79, 80, 81,
--  82, 83, 84, 85, 86, 87, 88, 89, 90, 91,
--  92, 93, 94, 95, 96, 97, 98, 99]

#synth Repr (List Nat)
-- instReprListOfReprAtom

#print instReprListOfReprAtom
-- @[instance_reducible] def instReprListOfReprAtom.{u_1} : {α : Type u_1} → [Repr α] → [ReprAtom α] → Repr (List α) :=
-- fun {α} [Repr α] [ReprAtom α] => { reprPrec := List.repr' }

#print List.repr'
-- protected def List.repr'.{u_1} : {α : Type u_1} → [Repr α] → [ReprAtom α] → List α → Nat → Std.Format :=
-- fun {α} [Repr α] [ReprAtom α] a n =>
--   have x := { format := repr };
--   match a, n with
--   | [], x => Std.Format.text "[]"
--   | as, x_1 => Std.Format.bracketFill "[" (Std.Format.joinSep as (Std.Format.text "," ++ Std.Format.line)) "]"

/-!
Equality
--------------------------------------------------------------------------------

The "equality-as-a-proposition" doesn't need to be defined for new inductive
types. By definition, two terms of the same type are equal if they have the
same constructor and all the constructor arguments are equal.
-/

/-!
TODO: change the order: BEq, Eq, DecidableEq, LawfulEq (or the opposite for
the last two?)-/

#check Eq
-- Eq.{u_1} {α : Sort u_1} : α → α → Prop

#print Eq
-- inductive Eq.{u_1} : {α : Sort u_1} → α → α → Prop
-- number of parameters: 2
-- constructors:
-- Eq.refl : ∀ {α : Sort u_1} (a : α), a = a

#check Eq (α := Number)
-- Eq : Number → Number → Prop

theorem one_eq_one : Number.one = Number.one := Eq.refl Number.one

/-!
The boolean equality `==` however has to be defined, via a type class:
-/

#print BEq
-- class BEq.{u} (α : Type u) : Type u
-- number of parameters: 1
-- fields:
--   BEq.beq : α → α → Bool
-- constructor:
--   BEq.mk.{u} {α : Type u} (beq : α → α → Bool) : BEq α

def Number.beq (m n : Number) : Bool :=
  match m, n with
  | zero, zero => true
  | one, one => true
  | many, many => true
  | _, _ => false

instance : BEq Number := {
  beq := Number.beq
}

#eval Number.one == Number.one

/-!
However we can't
-/

#eval Number.one = Number.one
-- failed to synthesize
--   Decidable (Number.one = Number.one)

#print Decidable
-- class Decidable (p : Prop) : Type
-- number of parameters: 1
-- fields:
--   Decidable.decide : Bool
--   Decidable.reflects_decide : (decide p).Reflects p
-- constructor:
--   Decidable.intro {p : Prop} (decide : Bool) (reflects_decide : decide.Reflects p) : Decidable p

#print Bool.Reflects
-- @[reducible] def Bool.Reflects : Bool → Prop → Prop :=
-- fun x x_1 =>
--   match x, x_1 with
--   | false, p => ¬p
--   | true, p => p

/-!
The template is

```lean
instance (m n : Number) : Decidable (m = n) := {
  decide := (m == n) -- we decide to go for decide (a = b) = (a == b)
  reflects_decide := by
    match m == n with
      | true => sorry -- need a proof of m = n
      | false => sorry -- need a proof of m ≠ n
}
```
-/

/-!
Manual proof:
```lean4
instance (m n : Number) : Decidable (m = n) := {
  decide := (m == n) -- we decide to go for decide (a = b) = (a == b)
  reflects_decide := by
    match h : m == n with
      | true => -- need a proof of m = n
        simp [BEq.beq, Number.beq] at h
        split at h
        · simp [Bool.Reflects]
        · simp [Bool.Reflects]
        · simp [Bool.Reflects]
        · simp at h
      | false => -- need a proof of m ≠ n
        simp [Bool.Reflects]
        simp [BEq.beq, Number.beq] at h
        split at h
        · simp at h
        · simp at h
        · simp at h
        · rename_i h1 h2 h3
          intro m_eq_n
          cases m with
          | zero =>
            rw [m_eq_n] at h1;
            specialize h1 (Eq.refl n) (Eq.refl n)
            assumption
          | one =>
            rw [m_eq_n] at h2;
            specialize h2 (Eq.refl n) (Eq.refl n)
            assumption
          | many =>
            rw [m_eq_n] at h3;
            specialize h3 (Eq.refl n) (Eq.refl n)
            assumption
}
-/

/-!
Proof with the help of Claude:
-/
instance (m n : Number) : Decidable (m = n) := {
  decide := (m == n) -- we decide to go for decide (a = b) = (a == b)
  reflects_decide := by
    match h : m == n with
      | true => -- need a proof of m = n
        show m = n
        cases m <;> cases n <;> first | rfl | contradiction
      | false => -- need a proof of m ≠ n
        show m ≠ n
        intro m_eq_n
        subst m_eq_n -- now h : (m == m) = false
        cases m <;> contradiction
}


/-!
TODO: Explain that there is no semantic constraint attached to
`BEq`, but there is with `LawfulBEq`.
-/
