import Mathlib
import Std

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

  - Coe, CoeFun

Other/advanced (not with Number):

  - Monad (ex with Lists?)

  - ForIn

  - Math objects? field (and simpler before?), vector space (arf, actually module + other
    type classes!),
    sigma-field (aka measurable space), topological space.

-/


/-!
  - [ ] `zero-one-many` number class and `ToString`.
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
def cant_do (α : Type u) : ToString (List α) :=
  inferInstance

@[instance_reducible]
def automatic (α : Type u) [ToString α] : ToString (List α) :=
  inferInstance

/-!
  - [ ] `Repr`: role(s), analysis of the signature, all definitions associated
    (`Std.Format`, `reprPrec`, `repr`, `Std.Format.pretty`).
    Define for `Number`, define for `OptionNat` to show the need for the
    managemen of precedence, more complete demo of
    features (from the user side only) with lists and pretty.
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
Note: `ToString` has the same role as the `\_\_str\_\_` magic method in Python.
`Repr` is actually closer to the pretty-printing system found in the `pprint`
library than it is to `repr`, which explains that it's more complexe.
Note that in Python, there is a [enhancement proposal](https://peps.python.org/pep-0813/) to define a
standard `\_\_pprint\_\_` magic method but it's not accepted/implemented
as of today. Supporting pretty-printing of custom types requires hooking
with the internals of the `pprint` library.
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

In Lean, `a = b` is interpreted as `Eq a b` and refers to
*propositional equality*
-/

#check Eq
-- Eq.{u_1} {α : Sort u_1} : α → α → Prop

/-
Propositional equality is automatically defined for every inductive
types and its semantics cannot be changed. By definition, two terms
of the same type are equal if they have the same constructor and all the
constructor arguments are equal.
-/

/-!
Note that asking if `a = b` doesn't make sense if `a` and `b` are not of the
same type.
-/

/-!
For `Number` specifically, we have
-/


#check Eq (α := Number)
-- Eq : Number → Number → Prop

/-!
and we can use this proposition in proofs:
-/

theorem one_eq_one : Number.one = Number.one := Eq.refl Number.one

/-!
For programming, we have *boolean equality* `a == b` instead. With two
different characteristics : its value can be computed algorithmically,
as a bool, and we can define as we wish, via an instance of the type class
`BEq`:
-/

#print BEq
-- class BEq.{u} (α : Type u) : Type u
-- number of parameters: 1
-- fields:
--   BEq.beq : α → α → Bool
-- constructor:
--   BEq.mk.{u} {α : Type u} (beq : α → α → Bool) : BEq α

/-!
We can use this freedom to adapt the definition of boolean equality to
what works in our application context. For example:

-/

inductive FuzzyBool where
  | false
  | true
  | maybe (p : Float)

def FuzzyBool.beq (b1 b2 : FuzzyBool) : Bool :=
  match b1, b2 with
  | false, false => Bool.true
  | false, true => Bool.false
  | false, maybe p => p == 0.0
  | true, false => Bool.false
  | true, true => Bool.true
  | true, maybe p => p == 1.0
  | maybe p, false => p == 0.0
  | maybe p, true => p == 1.0
  | maybe p, maybe q => p == q

instance : BEq FuzzyBool :=
  {
    beq := FuzzyBool.beq
  }

#eval FuzzyBool.false == FuzzyBool.maybe 0.0
-- true

#eval FuzzyBool.maybe 0.2 == FuzzyBool.maybe 0.5
-- false

/-!
For `Number` we don't have this issue, the semantics of propositional equality
works fine, we only want to have a way to automate the test of equality:
-/

def Number.beq (m n : Number) : Bool :=
  match m, n with
  | zero, zero => true
  | one, one => true
  | many, many => true
  | _, _ => false

namespace Sandbox

-- This instance will be available only in `Sandbox`
scoped instance : BEq Number := {
  beq := Number.beq
}

#eval Number.one == Number.one
-- true

end Sandbox

/-!
Note that we have selected here a definition of `==` that is compatible with `=`
and as a consequence, the truth of the proposition `a = b` could be checked
algorithmically by calling `a == b`: these propositions are decidable. However
by default Lean doesn't know that:

-/

#eval Number.one = Number.one
-- failed to synthesize
--   Decidable (Number.one = Number.one)

#eval decide (Number.one = Number.one)
-- failed to synthesize
--   Decidable (Number.one = Number.one)

/-!
We need to declare an instance of `Decidable (a = b)`:
-/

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
To declare an instance for `a = b`, we need to:
  - declare how to compute `decide (a = b)`, then
  - when this computation yields `true`, provide a proof of `a = b` and
    when it yields `false`, provode a proof of `a ≠ b`.

The template for this instance declaration is:

```lean
instance (m n : Number) : Decidable (m = n) := {
  -- Here declare that `decide (a = b)` holds iff `Number.beq a b` is true
  decide := Number.beq a b
  -- Here we provide the proof that this choice is atually compatible with
  -- propositional equality:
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
```
-/

/-!
AI-assisted proof:
-/

instance (m n : Number) : Decidable (m = n) := {
  decide := Number.beq m n
  reflects_decide := by
    match h : Number.beq m n with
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
and now, that works:
-/


#eval Number.one = Number.one
-- true

#eval decide (Number.one = Number.one)
-- true

/-!
Since we have provided an instance of `Decidable (a = b)` for every pair
`(a, b)` in `Number`, we actually have `DecidableEq`:
-/

#synth DecidableEq Number
-- instDecidableEqNumber

/-!
This gives us automatically an instance of `BEq` an instance of `LawfulBeq`,
that attests that this boolean equality is consistent with the propositional
equality:
-/

#synth BEq Number
-- instBEqOfDecidableEq

#synth LawfulBEq Number
-- instLawfulBEq

#print LawfulBEq
-- class LawfulBEq.{u} (α : Type u) [BEq α] : Prop
-- ...
-- fields:
--   ReflBEq.rfl : ∀ {a : α}, (a == a) = true
--   LawfulBEq.eq_of_beq : ∀ {a b : α}, (a == b) = true → a = b
-- ...


/-!
If you intend to use terms of a type as keys in hash map (~ Python dictionaries),
you need the type to support `BEq` and `Hashable`, which declares how to map
all terms of your type to a 64-bit unsigned integer:
-/

#print Hashable
-- class Hashable.{u} (α : Sort u) : Sort (max 1 u)
-- number of parameters: 1
-- fields:
--   Hashable.hash : α → UInt64
-- constructor:
--   Hashable.mk.{u} {α : Sort u} (hash : α → UInt64) : Hashable α

def Number.hash (n : Number) : UInt64 :=
  match n with
  | zero => 0
  | one => 1
  | many => 2

instance : Hashable Number := {
  hash := Number.hash
}

#eval hash Number.one
-- 1

abbrev HashMap := Std.HashMap Number String

#eval Std.HashMap.ofList [(Number.zero, "zero"), (Number.one, "one"), (Number.many, "many")]
-- Std.HashMap.ofList [(Number.zero, "zero"), (Number.one, "one"), (Number.many, "many")]


/-!
`Inhabited` and `Nonempty`
--------------------------------------------------------------------------------
-/

#print Inhabited
-- class Inhabited.{u} (α : Sort u) : Sort (max 1 u)
-- number of parameters: 1
-- fields:
--   Inhabited.default : α
-- constructor:
--   Inhabited.mk.{u} {α : Sort u} (default : α) : Inhabited α

#eval (default : Nat) -- 0

def Number.default : Number := Number.zero

instance : Inhabited Number :=
  {
    default := Number.default
  }

#synth Nonempty Number
-- instNonemptyOfInhabited

#print Nonempty
-- inductive Nonempty.{u} : Sort u → Prop
-- number of parameters: 1
-- constructors:
-- Nonempty.intro : ∀ {α : Sort u} (val : α), Nonempty α

#print Classical.choice
-- axiom Classical.choice.{u} : {α : Sort u} → Nonempty α → α

-- Warning: the instance provided is non-computable!
#check Classical.inhabited_of_nonempty
-- Classical.inhabited_of_nonempty.{u} {α : Sort u} (h : Nonempty α) : Inhabited α


/-!
OfNat
--------------------------------------------------------------------------------

Support for *some* integer literals:
-/

#print OfNat
-- class OfNat.{u} (α : Type u) : Nat → Type u
-- number of parameters: 2
-- fields:
--   OfNat.ofNat : α
-- constructor:
--   OfNat.mk.{u} {α : Type u} {x✝ : Nat} (ofNat : α) : OfNat α x✝

instance : OfNat Number 0 := {
  ofNat := Number.zero
}

instance : OfNat Number 1 := {
  ofNat := Number.one
}

#eval (0 : Number) -- Number.zero

#eval (2 : Number)
-- failed to synthesize instance of type class
--   OfNat Number 2
-- numerals are polymorphic in Lean, but the numeral `2` cannot be used in a context where the expected type is
--   Number
-- due to the absence of the instance above

/-!
Inequalities
--------------------------------------------------------------------------------

**TODO.** LE, LT, Order, Ord, Ordering, etc.
-/

/-!
Programming with inequalities relies principally on the `Ord` typeclass,
that asserts the support for a `compare` function. The call `compare a b`
returns in a single call whether `a` is smaller than `b`, equal to `b`
or greater than `b`.
-/


#print Ord
-- class Ord.{u} (α : Type u) : Type u
-- number of parameters: 1
-- fields:
--   Ord.compare : α → α → Ordering
-- constructor:
--   Ord.mk.{u} {α : Type u} (compare : α → α → Ordering) : Ord α

#print Ordering
-- inductive Ordering : Type
-- number of parameters: 0
-- constructors:
-- Ordering.lt : Ordering
-- Ordering.eq : Ordering
-- Ordering.gt : Ordering

/-!
We can implement generic sorting algorithms for example on terms of type `List α`
if `α` has an instance of `Ord`:
-/


def insert.{u} {α : Type u} [Ord α] (a : α) (as : List α) : List α :=
  match as with
  | [] => [a]
  | a' :: as =>
    match compare a a' with
    | .lt | .eq => a :: a' :: as
    | .gt => a' :: insert a as

#eval insert 5 [0, 2, 4, 6, 8]
-- [0, 2, 4, 5, 6, 8]

-- insertion sort
def sort {α : Type u} [Ord α] (as : List α) : List α :=
  match as with
  | [] => []
  | a :: as => insert a (sort as)

/-!
Application to Number:
-/

def Number.compare (m n : Number) : Ordering :=
  match m, n with
  | zero, zero => .eq
  | zero, one => .lt
  | zero, many => .lt
  | one, zero => .gt
  | one, one => .eq
  | one, many => .lt
  | many, zero => .gt
  | many, one => .gt
  | many, many => .eq

instance : Ord Number := {
  compare := Number.compare
}

/-!
Inequalities as propositions rely on the type classes `LE` and `LT` instead:
`a ≤ b` means `LE.le a b` and `a < b` means `LT.lt a b`.
-/

#print LE
-- class LE.{u} (α : Type u) : Type u
-- number of parameters: 1
-- fields:
--   LE.le : α → α → Prop
-- constructor:
--   LE.mk.{u} {α : Type u} (le : α → α → Prop) : LE α


#print LT
-- class LT.{u} (α : Type u) : Type u
-- number of parameters: 1
-- fields:
--   LT.lt : α → α → Prop
-- constructor:
--   LT.mk.{u} {α : Type u} (lt : α → α → Prop) : LT α


/-!
There is no semantics attached to `LT` and `LE`. The type class
that states that `<` and `≤` have the usual relationship is
`Std.LawfulOrderLT`:
-/

#print Std.LawfulOrderLT
-- class Std.LawfulOrderLT.{u} (α : Type u) [LT α] [LE α] : Prop
-- number of parameters: 3
-- fields:
--   Std.LawfulOrderLT.lt_iff : ∀ (a b : α), a < b ↔ a ≤ b ∧ ¬b ≤ a
-- constructor:
--   Std.LawfulOrderLT.mk.{u} {α : Type u} [LT α] [LE α] (lt_iff : ∀ (a b : α), a < b ↔ a ≤ b ∧ ¬b ≤ a) :
--     Std.LawfulOrderLT α

/-!
Given some arbitrary instance of `LE`, it's pretty easy to derive
an instance of `LT` such that by construction of `LE`,
`LT` and `LE` are consistent/lawful.
-/

def Number.le (m n : Number) : Prop :=
  match m, n with
  | zero, zero => True
  | zero, one => True
  | zero, many => True
  | one, zero => False
  | one, one => True
  | one, many => True
  | many, zero => False
  | many, one => False
  | many, many => True

instance : LE Number := {
  le := Number.le
}

def Number.lt (m n : Number) : Prop :=
  m ≤ n ∧ ¬n ≤ m

instance : LT Number := {
  lt := Number.lt
}

instance : Std.LawfulOrderLT Number := {
  lt_iff : ∀ (a b : Number), a < b ↔ a ≤ b ∧ ¬b ≤ a := by
    simp [LT.lt, Number.lt]
}

/-!
There are (optional) more semantics attached to `<` and `≤`, for example
in `Preorder` and `LinearOrder` type classes.
-/

#print Preorder
-- class Preorder.{u_2} (α : Type u_2) : Type u_2
-- number of parameters: 1
-- parents:
--   Preorder.toLE : LE α
--   Preorder.toLT : LT α
-- fields:
--   LE.le : α → α → Prop
--   LT.lt : α → α → Prop :=
--     fun a b => a ≤ b ∧ ¬b ≤ a
--   Preorder.le_refl : ∀ (a : α), a ≤ a
--   Preorder.le_trans : ∀ (a b c : α), a ≤ b → b ≤ c → a ≤ c
--   Preorder.lt_iff_le_not_ge : ∀ (a b : α), a < b ↔ a ≤ b ∧ ¬b ≤ a := by
--     intros; rfl
-- constructor:
--   Preorder.mk.{u_2} {α : Type u_2} [toLE : LE α] [toLT : LT α] (le_refl : ∀ (a : α), a ≤ a)
--     (le_trans : ∀ (a b c : α), a ≤ b → b ≤ c → a ≤ c)
--     (lt_iff_le_not_ge : ∀ (a b : α), a < b ↔ a ≤ b ∧ ¬b ≤ a := by intros; rfl) : Preorder α
-- field notation resolution order:
--   Preorder, LE, LT

#print LinearOrder
-- class LinearOrder.{u_2} (α : Type u_2) : Type u_2
-- number of parameters: 1
-- parents:
--   LinearOrder.toPartialOrder : PartialOrder α
--   LinearOrder.toMin : Min α
--   LinearOrder.toMax : Max α
--   LinearOrder.toOrd : Ord α
-- fields:
--   LE.le : α → α → Prop
--   LT.lt : α → α → Prop :=
--     fun a b => a ≤ b ∧ ¬b ≤ a
--   Preorder.le_refl : ∀ (a : α), a ≤ a
--   Preorder.le_trans : ∀ (a b c : α), a ≤ b → b ≤ c → a ≤ c
--   Preorder.lt_iff_le_not_ge : ∀ (a b : α), a < b ↔ a ≤ b ∧ ¬b ≤ a := by
--     intros; rfl
--   PartialOrder.le_antisymm : ∀ (a b : α), a ≤ b → b ≤ a → a = b
--   Min.min : α → α → α :=
--     fun a b => if a ≤ b then a else b
--   Max.max : α → α → α :=
--     fun a b => if a ≤ b then b else a
--   Ord.compare : α → α → Ordering :=
--     fun a b => compareOfLessAndEq a b
--   LinearOrder.le_total : ∀ (a b : α), a ≤ b ∨ b ≤ a
--   LinearOrder.toDecidableLE : DecidableLE α
--   LinearOrder.toDecidableEq : DecidableEq α :=
--     decidableEqOfDecidableLE
--   LinearOrder.toDecidableLT : DecidableLT α :=
--     decidableLTOfDecidableLE
--   LinearOrder.min_def : ∀ (a b : α), min a b = if a ≤ b then a else b := by
--     intros; rfl
--   LinearOrder.max_def : ∀ (a b : α), max a b = if a ≤ b then b else a := by
--     intros; rfl
--   LinearOrder.compare_eq_compareOfLessAndEq : ∀ (a b : α), compare a b = compareOfLessAndEq a b := by
--     compareOfLessAndEq_rfl
-- constructor:
--   LinearOrder.mk.{u_2} {α : Type u_2} [toPartialOrder : PartialOrder α] [toMin : Min α] [toMax : Max α] [toOrd : Ord α]
--     (le_total : ∀ (a b : α), a ≤ b ∨ b ≤ a) (toDecidableLE : DecidableLE α) (toDecidableEq : DecidableEq α)
--     (toDecidableLT : DecidableLT α) (min_def : ∀ (a b : α), a ⊓ b = if a ≤ b then a else b := by intros; rfl)
--     (max_def : ∀ (a b : α), a ⊔ b = if a ≤ b then b else a := by intros; rfl)
--     (compare_eq_compareOfLessAndEq : ∀ (a b : α), compare a b = compareOfLessAndEq a b := by compareOfLessAndEq_rfl) :
--     LinearOrder α
-- field notation resolution order:
--   LinearOrder, PartialOrder, Min, Max, Ord, Preorder, LE, LT

/-!
Since `LE.le` and `LT.lt` provide propositions, as usual there is the option
to make them decidable if we are willing to use ≤ and < in a context where
a boolean is expected.
-/

/-!
Template:

```lean4
instance (m n : Number) : Decidable (m ≤ n) := {
  decide := match compare m n with | .lt | .eq => true | .gt => false
  reflects_decide := sorry
}
```
-/

instance (m n : Number) : Decidable (m ≤ n) := {
  decide := match compare m n with | .lt | .eq => true | .gt => false
  reflects_decide := by
    cases m <;> cases n <;> first
      | exact trivial -- m ≤ n reduces to True
      | exact id -- m ≤ n reduces to False, so ¬(m ≤ n) is False → False
}


#eval do
  if Number.zero ≤ Number.one then
    IO.println "0 ≤ 1"
-- 0 ≤ 1

/-!
As expected, you can also generate an `Ord` instance from a decidable `LE`.
-/

instance : Ord Number :=
  Std.FactoryInstances.instOrdOfDecidableLE



/-!
Monads, ForIn
--------------------------------------------------------------------------------

**TODO.** Make an instance of `Monad List` (vectorization), use it.
**TODO.** Make an infinite "iterator" over numbers?
-/




/-!
+, *, · etc.
--------------------------------------------------------------------------------

  - Math objects? field (and simpler before?), vector space (arf, actually module + other
    type classes!),
    sigma-field (aka measurable space), topological space.

-/


/-!

Coe, CoeFun
--------------------------------------------------------------------------------

-/
