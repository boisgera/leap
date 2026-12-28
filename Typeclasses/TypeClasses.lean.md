
```lean4
import Mathlib
import Std
```

<!-- frontmatter: frontmatter.yaml -->


Type Classes
================================================================================

## Contents

<style scoped>
section { font-size: 24px; }
ol { margin: 0.2em 0; }
ol:last-of-type { margin-left: 1.5em; }
a code { color: inherit; }
</style>

1. [Polymorphism](#polymorphism) · 15'
2. [Ad Hoc Polymorphism](#ad-hoc-polymorphism) · 15'

**Common Type Classes** (2 h 30'):

3. [String Representations](#string-representations) · 20'
4. [Equality](#equality) · 20'
5. [Defaults and Existence](#defaults-and-existence) · 5'
6. [Comparison and Inequalities](#comparison-and-inequalities) · 20'
7. [Deriving Instances](#deriving-instances) · 15'
8. [Coercions](#coercions) · 15'
9. [Arithmetic](#arithmetic) · 10'
10. [Algebraic Structures](#algebraic-structures) · 10'
11. [Monads](#monads) · 15'
12. [Iteration](#iteration) · 20'

⏱️ Total: ~3 h

## Polymorphism

⏱️ ~15 min. Learning outcomes:

  - define a parametrized types and generic functions,
  - explain what *polymorphism* (*genericity*) is,
  - tell *unbounded* (parametric) from *bounded* (ad hoc) polymorphism.

[↩ Contents](#contents)

---

### A list of natural numbers


Let's implement from scratch

  - a type `ListNat` of lists of natural numbers,
  - the associated `length` method:

---

```lean4
namespace Sandbox

inductive ListNat where
  | nil
  | cons (n : Nat) (ns : ListNat)
```

---

```lean4
def ListNat.length (ns : ListNat) : Nat :=
  match ns with
  | nil => 0
  | cons _ ns => ns.length + 1
```

---

### A list of anything

Nothing in this code is specific to `Nat`: the same definitions work
for any type `α` (in any universe `u`):

```lean4
inductive List.{u} (α : Type u) where
  | nil
  | cons (n : α) (ns : List α)
```

---

Instead of a type like `ListNat`, `List` is now a function that associates
a type to any type: \
it is a type *parametrized* by another type.

```lean4
#check List
-- Sandbox.List.{u} (α : Type u) : Type u
```

---

`length` is now parametrized by the type `α` too: it (implicitly) associates
to a type `α` a function of type `List α → Nat`.

```lean4
def List.length.{u} {α : Type u} (as : List α) : Nat :=
  match as with
  | nil => 0
  | cons _ as => as.length + 1

#check List.length
-- Sandbox.List.length.{u} {α : Type u} (as : List α) : Nat
```

---

`List Nat` is a drop-in replacement for `ListNat`:

```lean4
def zero_singleton : List Nat := List.cons 0 List.nil

#eval zero_singleton.length -- 1
```

but can also be used with other types:

```lean4
def abc_chars : List Char :=
  List.cons 'A' (List.cons 'B' (List.cons 'C' List.nil))

#eval abc_chars.length -- 3
```

---

*Polymorphism* (or *genericity*): a single definition (of a type,
a function, etc.) that works with terms of several types.

The same definitions of `List` and `List.length` work for literally
any type `α`: this is *unbounded* (or *parametric*) polymorphism.

```lean4
end Sandbox
```

---

### `IO.println`

Like `List.length`, `IO.println` works with terms of different types,
for example strings and natural numbers:

```lean4
#eval IO.println "Hello world!"
-- Hello world!

#eval IO.println 42
-- 42
```

---

But `IO.println` does not work for *every* type:

```lean4
/--
error: failed to synthesize instance of type class
  ToString (ℕ → ℕ)
-/
#guard_msgs (substring := true) in
#eval IO.println fun (n : Nat) => n + 1
```

---

This is *bounded* (or *constrained*) polymorphism.

Since the implementation of `println` is likely to be different
for every supported type, we also talk about *ad hoc* polymorphism.

Ad Hoc Polymorphism
--------------------------------------------------------------------------------

⏱️ ~15 min. Learning outcomes:

  - make a function generic with an explicit companion structure,
  - declare a type class (`class`) and its instances (`instance`),
  - use instance-implicit parameters `[C α]` (and `@f` to bypass them),
  - get an instance with `inferInstance` or `#synth`.

[↩ Contents](#contents)

---

### Strings only

First, a version of `println` that accepts only strings:

```lean4
namespace Sandbox

def V0.println (s : String) : IO Unit := do
  let stdout ← IO.getStdout
  stdout.putStr s!"{s}\n"

#eval V0.println "Hello!"
-- Hello!
```

---

But it does not work with natural numbers:

```lean4
/--
error: failed to synthesize instance of type class
  OfNat String 42
-/
#guard_msgs (substring := true) in
#eval V0.println 42
```

(Lean tries to interpret the numeral `42` as a `String`, and fails.)

---

With an explicit natural number, the error is more direct:

```lean4
/--
error: Application type mismatch: The argument
  42
has type
  ℕ
-/
#guard_msgs (substring := true) in
#eval V0.println (42 : Nat)
```

---

### An explicit companion structure

In the `V1` version of `println`, we're going to require as arguments:

  - the term `α` to be printed, but also

  - a explicit conversion function `α → String`.

---

We ask the conversion function to be provided as the unique `toString`
field of a structure `ToString`:

```lean4
structure V1.ToString.{u} (α : Type u) where
  toString : α → String

def V1.println {α} (instToString : V1.ToString α)
    (a : α) : IO Unit := do
  let stdout ← IO.getStdout
  let s := instToString.toString a
  stdout.putStr s!"{s}\n"
```

---

For strings, the conversion is trivial: the identity.

```lean4
def instToStringString : V1.ToString String := {
  toString := fun s => s
}
```

We pass it explicitly to `println`, along with the string to print:

```lean4
#eval V1.println instToStringString "Hello!"
-- Hello!
```

---

With `Nat.repr` (decimal representation), `println` now works
with natural numbers too:

```lean4
#check Nat.repr
-- Nat.repr (n : ℕ) : String

def instToStringNat : V1.ToString Nat := {
  toString := Nat.repr
}

#eval V1.println instToStringNat 42
-- 42
```

---

A more interesting example: to represent (the beginning of) sequences
of natural numbers:

```lean4
def instToStringNatSeq : V1.ToString (Nat → Nat) := {
  toString := fun f => s!"{f 0}, {f 1}, {f 2}, ..."
}

#eval V1.println instToStringNatSeq (fun n => n + 1)
-- 1, 2, 3, ...
```

---

### Type classes

With `class` instead of `structure`, we may declare an instance with
the `instance` keyword instead of `def`:

```lean4
class V2.ToString.{u} (α : Type u) where
  toString : α → String

instance V2.instToStringNatSeq : V2.ToString (Nat → Nat) := {
  toString := fun f => s!"{f 0}, {f 1}, {f 2}, ..."
}
```

---

The instance becomes an *instance-implicit* parameter of `println`.
It is automatically searched for at compile-time
(and an error is raised if there is no such instance):

```lean4
def V2.println {α} [instToString : ToString α]
    (a : α) : IO Unit := do
  let stdout ← IO.getStdout
  let s := instToString.toString a
  stdout.putStr s!"{s}\n"

#eval V2.println fun n => n + 1 -- no need to specify the instance!
-- 1, 2, 3, ...
```

---

`@V2.println` makes all implicit parameters explicit, so we can still
pass the instance by hand (even if that defeats the purpose of type classes!):

```lean4
#eval @V2.println (Nat → Nat) V2.instToStringNatSeq (fun n => n + 1)
-- 1, 2, 3, ...
```

---

### Anonymous instances

We don't have to name the instance, nor the instance-implicit parameter:
the type class dispatches `V3.ToString.toString` to the instance.

```lean4
class V3.ToString.{u} (α : Type u) where
  toString : α → String

instance : V3.ToString (Nat → Nat) := {
  toString := fun f => s!"{f 0}, {f 1}, {f 2}, ..."
}
```

---

```lean4
def V3.println {α} [V3.ToString α]
    (a : α) : IO Unit := do
  let stdout ← IO.getStdout
  let s := V3.ToString.toString a
  stdout.putStr s!"{s}\n"

#eval V3.println fun n => n + 1
-- 1, 2, 3, ...
```

---

If you need the instance itself, use `inferInstance`:

```lean4
#check inferInstance
-- inferInstance.{u} {α : Sort u} [i : α] : α

def V4.println {α} [V3.ToString α]
    (a : α) : IO Unit := do
  let stdout ← IO.getStdout
  let instToString : V3.ToString α := inferInstance
  let s := instToString.toString a
  stdout.putStr s!"{s}\n"

#eval V4.println fun n => n + 1
-- 1, 2, 3, ...
```

---

Outside of code, to ask Lean interactively which instance it finds,
use the `#synth` command:

```lean4
#synth V3.ToString (Nat → Nat)
-- instToStringForallNat
```

(It also reveals the name that Lean generated for our anonymous instance.)

```lean4
end Sandbox
```

## Common Type Classes

<!-- _class: title -->

⏱️ ~2 h 30 min

[↩ Contents](#contents)

---

### A running example

A type with three values: zero, one or many.

```lean4
inductive Number where
  | zero
  | one
  | many
```

## String Representations

⏱️ ~20 min. Learning outcomes:

  - define a `ToString` instance for your own type,
  - use the instances that Lean derives from yours,
  - explain how `Repr` differs from `ToString`,
  - implement `reprPrec`, with the precedence handled,
  - control the width of pretty-printed outputs.

[↩ Contents](#contents)

---

### `ToString`

```lean4
#print ToString
-- class ToString.{u} (α : Type u) : Type u
-- number of parameters: 1
-- fields:
--   ToString.toString : α → String
-- constructor:
--   ToString.mk.{u} {α : Type u} (toString : α → String) : ToString α
```

---

```lean4
def Number.toString (n : Number) : String :=
  match n with
  | zero => "0"
  | one => "1"
  | many => "⊤"

instance : ToString Number := {
  toString := Number.toString
}

#eval Number.one
-- 1
```

---

Instances can be derived from other instances:

```lean4
#eval [Number.zero, Number.one, Number.many]
-- [0, 1, ⊤]

#check (inferInstance : ToString (List Number))
-- inferInstance : ToString (List Number)
```

---

... but only when the required instances are available:

```lean4
/--
error: failed to synthesize instance of type class
  ToString (List α)
-/
#guard_msgs (substring := true) in
@[instance_reducible]
def cant_do (α : Type u) : ToString (List α) :=
  inferInstance

@[instance_reducible]
def can_do (α : Type u) [ToString α] : ToString (List α) :=
  inferInstance
```

---

### `Repr`

`Repr` also represents terms as strings, but indirectly:

  - it should produce a valid Lean expression,

  - which should also work as a sub-expression,

  - and support for "smart formatting" (pretty-printing).

---

- A `Repr α` instance turns terms of type `α` into terms of `Std.Format`:
  a language for documents with fragments of strings, indentation, newlines, etc.,
  interpreted as strings by a pretty printer (layout engine).

- A `Repr α` instance also needs to deal with *precedence*:
  how "tightly" the context binds to the term
  when it is used in a sub-expression.

---

### 🐍 Comparison with Python

- `ToString` plays the role of Python's `__str__` magic method.

- `Repr` is closer to the pretty-printing system of the `pprint` library
than to `__repr__`, hence its complexity.

(A standard `__pprint__` magic method is [proposed](https://peps.python.org/pep-0813/)
but not accepted / implemented as of today.)

---

```lean4
#print Repr
-- class Repr.{u} (α : Type u) : Type u
-- number of parameters: 1
-- fields:
--   Repr.reprPrec : α → Nat → Std.Format
-- constructor:
--   Repr.mk.{u} {α : Type u} (reprPrec : α → Nat → Std.Format) : Repr α
```

---

```lean4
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
-- Std.Format.group : Std.Format → optParam Std.Format.FlattenBehavior
--   Std.Format.FlattenBehavior.allOrNone → Std.Format
-- Std.Format.tag : Nat → Std.Format → Std.Format
```

---

```lean4
#print reprPrec
-- def Repr.reprPrec.{u} : {α : Type u} → [self : Repr α] → α → Nat → Std.Format :=
-- fun α [self : Repr α] => self.1

#print repr
-- @[reducible] def repr.{u_1} : {α : Type u_1} → [Repr α] → α → Std.Format :=
-- fun {α} [Repr α] a => reprPrec a 0

#check Std.Format.pretty
-- Std.Format.pretty (f : Std.Format) (width : Nat := Std.Format.defWidth)
--   (indent column : Nat := 0) : String
```

---

### `Repr Number`

```lean4
def Number.reprPrec (n : Number) (_prec : Nat) : Std.Format :=
  match n with
  | zero => Std.Format.text "Number.zero" -- or "Number.zero" (coercion)
  | one => Std.Format.text "Number.one"
  | many => Std.Format.text "Number.many"

instance : Repr Number := {
  reprPrec := Number.reprPrec
}
```

---

`#eval` favors `Repr` instances over `ToString` instances:

```lean4
#eval Number.one
-- Number.one

#eval [Number.zero, Number.one, Number.many]
-- [Number.zero, Number.one, Number.many]
```

---

### Precedence

A naive `Repr` instance, which ignores the precedence:

```lean4
inductive V0.OptionNat where
  | none
  | some (n : Nat)

def V0.OptionNat.reprPrec
    (n? : OptionNat) (_prec : Nat) : Std.Format :=
  match n? with
  | none => Std.Format.text "V0.OptionNat.none"
  | some n => Std.Format.text s!"V0.OptionNat.some {n}"
```

---

```lean4
instance : Repr V0.OptionNat := {
  reprPrec := V0.OptionNat.reprPrec
}
```

---

```lean4
#eval V0.OptionNat.some 42
-- V0.OptionNat.some 42

#eval Option.some (V0.OptionNat.some 42)
-- some V0.OptionNat.some 42
```

---

Argh... this is not a valid Lean expression:

```lean4
/--
error: Function expected at
  some V0.OptionNat.some
but this term has type
  Option (ℕ → V0.OptionNat)
-/
#guard_msgs (substring := true) in
#eval some V0.OptionNat.some 42
```

---

Add parentheses when the context binds tightly:

```lean4
inductive V1.OptionNat where
  | none
  | some (n : Nat)

def V1.OptionNat.reprPrec
    (n? : V1.OptionNat) (prec : Nat) : Std.Format :=
  match n? with
  | none => Std.Format.text "V1.OptionNat.none"
  | some n =>
    let s := s!"V1.OptionNat.some {n}"
    let s := if prec < max_prec then s else s!"({s})"
    Std.Format.text s

instance : Repr V1.OptionNat := {
  reprPrec := V1.OptionNat.reprPrec
}
```

---

```lean4
#eval V1.OptionNat.some 42
-- V1.OptionNat.some 42

#eval Option.some (V1.OptionNat.some 42)
-- some (V1.OptionNat.some 42)
```

---

### Pretty-printing

By default, `#eval` wraps lines after 120 characters
(and truncates long outputs):

```lean4
#eval List.range 100
-- [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
--   32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, ⋯]
```

---

The width is a parameter of `Std.Format.pretty`:

```lean4
#eval IO.println (Std.Format.pretty (repr (List.range 100)) (width := 80))
-- [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
--  22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41,
--  42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61,
--  62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81,
--  82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99]
```

---

```lean4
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
```

---

### How lists are represented

```lean4
#synth Repr (List Nat)
-- instReprListOfReprAtom

#print instReprListOfReprAtom
-- @[instance_reducible] def instReprListOfReprAtom.{u_1} :
--   {α : Type u_1} → [Repr α] → [ReprAtom α] → Repr (List α) :=
-- fun {α} [Repr α] [ReprAtom α] => { reprPrec := List.repr' }

#print List.repr'
-- protected def List.repr'.{u_1} :
--   {α : Type u_1} → [Repr α] → [ReprAtom α] → List α → Nat → Std.Format :=
-- fun {α} [Repr α] [ReprAtom α] a n =>
--   have x := { format := repr };
--   match a, n with
--   | [], x => Std.Format.text "[]"
--   | as, x_1 => Std.Format.bracketFill "["
--       (Std.Format.joinSep as (Std.Format.text "," ++ Std.Format.line)) "]"
```

## Equality

⏱️ ~20 min. Learning outcomes:

  - tell propositional `=` from boolean `==`,
  - define a `BEq` instance,
  - make `=` decidable with a `Decidable` instance
    (and a template of proof or AI-assisted proof),
  - explain what `DecidableEq` and `LawfulBEq` provide,
  - use your own type for hash map keys (`Hashable`).

[↩ Contents](#contents)

---

For any type `α` and terms `a` and `b` of type `α`, \
`a = b` stands for *propositional equality* of `a` and `b`.

It's the operator syntax for the proposition `Eq a b`.

---

```lean4
#check Eq
-- Eq.{u_1} {α : Sort u_1} : α → α → Prop

#print Eq
-- inductive Eq.{u_1} : {α : Sort u_1} → α → α → Prop
-- number of parameters: 2
-- constructors:
-- Eq.refl : ∀ {α : Sort u_1} (a : α), a = a
```

---
It is automatically defined for every inductive type and its semantics
cannot be changed: two terms are equal if they have

 - the same constructor and
 - equal constructor arguments...

...all the way down!

(Asking whether `a = b` makes no sense if `a` and `b` have different types.)

---

For `Number` specifically:

```lean4
#check Eq (α := Number)
-- Eq : Number → Number → Prop
```

and we can use this proposition in proofs:

```lean4
theorem one_eq_one : Number.one = Number.one :=
  Eq.refl Number.one
```

---


The meaning of `=` is fixed in Lean; it cannot be redefined.

(This is similar to `is` in Python even if both have different meanings)


---

### Boolean equality

For programming, we have *boolean equality* `a == b`:

  - its value is computed, as a `Bool`,

  - we can define ourselves, with an instance of `BEq`.

---

```lean4
#print BEq
-- class BEq.{u} (α : Type u) : Type u
-- number of parameters: 1
-- fields:
--   BEq.beq : α → α → Bool
-- constructor:
--   BEq.mk.{u} {α : Type u} (beq : α → α → Bool) : BEq α
```

---

Let's adapt boolean equality to the application context.

Consider for example:

```lean4
inductive FuzzyBool where
  | false
  | true
  | maybe (p : Float)
```


What is the appropriate meaning of `==` here?

---

```lean4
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
```

---

```lean4
instance : BEq FuzzyBool := {
  beq := FuzzyBool.beq
}

#eval FuzzyBool.false == FuzzyBool.maybe 0.0
-- true

#eval FuzzyBool.maybe 0.2 == FuzzyBool.maybe 0.5
-- false
```

---

Note that

```
FuzzyBool.false == FuzzyBool.maybe 0.0
```

is `true`, but

```
FuzzyBool.false = FuzzyBool.maybe 0.0
```

is false: by the rules, the lhs and the rhs are not propositionally equal.
A proof:

```lean4
example : ¬(FuzzyBool.false = FuzzyBool.maybe 0.0) :=
  FuzzyBool.noConfusion
```

---

For `Number`, propositional equality works fine;
we only want to define the boolean equality test:

```lean4
def Number.beq (m n : Number) : Bool :=
  match m, n with
  | zero, zero => true
  | one, one => true
  | many, many => true
  | _, _ => false

namespace Sandbox

-- This instance is only available in `Sandbox`
scoped instance : BEq Number := {
  beq := Number.beq
}

#eval Number.one == Number.one
-- true

end Sandbox
```

---

### Decidable equality

For fuzzy bools, the truth of `a = b` could be checked by computing `a == b`
(the meanings are consistent). These propositions `a = b` are *decidable*.

---

But Lean doesn't know that (yet):

```lean4
/--
error: failed to synthesize
  Decidable (Number.one = Number.one)
-/
#guard_msgs (substring := true) in
#eval Number.one = Number.one
```

---

```lean4
/--
error: failed to synthesize instance of type class
  Decidable (Number.one = Number.one)
-/
#guard_msgs (substring := true) in
#eval decide (Number.one = Number.one)
```

---

We need an instance of `Decidable (a = b)`:

```lean4
#print Decidable
-- class Decidable (p : Prop) : Type
-- number of parameters: 1
-- fields:
--   Decidable.decide : Bool
--   Decidable.reflects_decide : (decide p).Reflects p
-- constructor:
--   Decidable.intro {p : Prop} (decide : Bool)
--     (reflects_decide : decide.Reflects p) : Decidable p

#print Bool.Reflects
-- @[reducible] def Bool.Reflects : Bool → Prop → Prop :=
-- fun x x_1 =>
--   match x, x_1 with
--   | false, p => ¬p
--   | true, p => p
```

---

To declare an instance for `m = n`, we need to:

  - declare how to compute `decide (m = n)`, then

  - when this computation yields `true`, prove `m = n`;
    when it yields `false`, prove `m ≠ n`.

---

Here is a template of the proof:

```lean4
instance (m n : Number) : Decidable (m = n) := {
  -- `decide (m = n)` is computed as `Number.beq m n`
  decide := Number.beq m n
  -- proof that this choice is compatible with `=`
  reflects_decide := by
    match Number.beq m n with
      | true => sorry -- need a proof of m = n
      | false => sorry -- need a proof of m ≠ n
}
```

---

### A manual proof

```lean4
instance (m n : Number) : Decidable (m = n) := {
  decide := (m == n)
  reflects_decide := by
    match h : m == n with
      | true =>
        simp [BEq.beq, Number.beq] at h
        split at h
        · simp [Bool.Reflects]
        · simp [Bool.Reflects]
        · simp [Bool.Reflects]
        · simp at h
      | false =>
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
            rw [m_eq_n] at h1
            specialize h1 (Eq.refl n) (Eq.refl n)
            assumption
          | one =>
            rw [m_eq_n] at h2
            specialize h2 (Eq.refl n) (Eq.refl n)
            assumption
          | many =>
            rw [m_eq_n] at h3
            specialize h3 (Eq.refl n) (Eq.refl n)
            assumption
}
```

---

### An AI-assisted proof

```lean4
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
        subst m_eq_n -- now h : Number.beq m m = false
        cases m <;> contradiction
}
```

---

and now, it works:

```lean4
#eval Number.one = Number.one
-- true

#eval decide (Number.one = Number.one)
-- true
```

---

### `DecidableEq`, `LawfulBEq`

We have an instance of `Decidable (a = b)` for every pair `(a, b)`
of `Number`s, hence `DecidableEq`:

```lean4
#synth DecidableEq Number
-- instDecidableEqNumber
```

---

This automatically gives us an instance of `BEq`.

```lean4
#synth BEq Number
-- instBEqOfDecidableEq
```

---
It also gives us `LawfulBEq`: this boolean equality is consistent with
propositional equality.


```lean4
#synth LawfulBEq Number
-- instLawfulBEq

#print LawfulBEq
-- class LawfulBEq.{u} (α : Type u) [BEq α] : Prop
-- ...
-- fields:
--   ReflBEq.rfl : ∀ {a : α}, (a == a) = true
--   LawfulBEq.eq_of_beq : ∀ {a b : α}, (a == b) = true → a = b
-- ...
```

---

### `Hashable`

To use terms as keys of a hash map (~ Python dictionaries),
their type needs (`BEq` and) `Hashable` instances:
a map from its terms to 64-bit unsigned integers.

```lean4
#print Hashable
-- class Hashable.{u} (α : Sort u) : Sort (max 1 u)
-- number of parameters: 1
-- fields:
--   Hashable.hash : α → UInt64
-- constructor:
--   Hashable.mk.{u} {α : Sort u} (hash : α → UInt64) : Hashable α
```

---

```lean4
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

#eval Std.HashMap.ofList [
  (Number.zero, "zero"), (Number.one, "one"), (Number.many, "many")
]
-- Std.HashMap.ofList [(Number.zero, "zero"), (Number.one, "one"), (Number.many, "many")]
```

## Defaults and Existence

⏱️ ~5 min. Learning outcomes:

  - provide a default value with an `Inhabited` instance,
  - explain why getting a value out of `Nonempty` requires classical logic.

[↩ Contents](#contents)

---

```lean4
#print Inhabited
-- class Inhabited.{u} (α : Sort u) : Sort (max 1 u)
-- number of parameters: 1
-- fields:
--   Inhabited.default : α
-- constructor:
--   Inhabited.mk.{u} {α : Sort u} (default : α) : Inhabited α

#synth Inhabited Nat
-- instInhabitedNat

#eval (default : Nat) -- 0
```

---

```lean4
def Number.default : Number := Number.zero

instance : Inhabited Number := {
  default := Number.default
}

#eval (default : Number)
-- Number.zero
```

---

Every inhabited type is nonempty:

```lean4
#synth Nonempty Number
-- instNonemptyOfInhabited

#print Nonempty
-- inductive Nonempty.{u} : Sort u → Prop
-- number of parameters: 1
-- constructors:
-- Nonempty.intro : ∀ {α : Sort u} (val : α), Nonempty α
```

---

The converse holds only classically:

```lean4
#print Classical.choice
-- axiom Classical.choice.{u} : {α : Sort u} → Nonempty α → α

-- Warning: the instance provided is non-computable!
#check Classical.inhabited_of_nonempty
-- Classical.inhabited_of_nonempty.{u} {α : Sort u}
--   (h : Nonempty α) : Inhabited α
```

## Comparison and Inequalities

⏱️ ~20 min. Learning outcomes:

  - define an `Ord` instance and write generic algorithms with it (sorting),
  - tell `compare` from the propositions `≤` and `<` (`LE`, `LT`),
  - define lawful `LE` and `LT` instances,
  - make `≤` decidable, to use it in `if` conditions.

[↩ Contents](#contents)

---

Programming with order relies mostly on the `Ord` type class,
which provides a `compare` function.

`compare a b` tells whether

  - `a` is smaller than,
  - equal to or
  - greater than `b`.

---


```lean4
#print Ord
-- class Ord.{u} (α : Type u) : Type u
-- number of parameters: 1
-- fields:
--   Ord.compare : α → α → Ordering
-- constructor:
--   Ord.mk.{u} {α : Type u} (compare : α → α → Ordering) : Ord α
```

---

```lean4
#print Ordering
-- inductive Ordering : Type
-- number of parameters: 0
-- constructors:
-- Ordering.lt : Ordering
-- Ordering.eq : Ordering
-- Ordering.gt : Ordering
```

---

### Sorting

Generic sorting algorithms work on `List α` for any `α` with an `Ord`
instance. For example, insertion sort:

```lean4
def insertSorted.{u} {α : Type u} [Ord α] (a : α) (as : List α) : List α :=
  match as with
  | [] => [a]
  | a' :: as =>
    match compare a a' with
    | .lt | .eq => a :: a' :: as
    | .gt => a' :: insertSorted a as

#eval insertSorted 5 [0, 2, 4, 6, 8]
-- [0, 2, 4, 5, 6, 8]
```

---

```lean4
def insertionSort.{u} {α : Type u} [Ord α] (as : List α) : List α :=
  match as with
  | [] => []
  | a :: as => insertSorted a (insertionSort as)
```

---

Application to `Number`:

```lean4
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

#eval insertionSort [Number.many, Number.zero, Number.one]
-- [Number.zero, Number.one, Number.many]
```

---

### `LE` and `LT`

Inequalities as propositions rely on `LE` and `LT` instead:
`a ≤ b` means `LE.le a b` and `a < b` means `LT.lt a b`.

```lean4
#print LE
-- class LE.{u} (α : Type u) : Type u
-- number of parameters: 1
-- fields:
--   LE.le : α → α → Prop
-- constructor:
--   LE.mk.{u} {α : Type u} (le : α → α → Prop) : LE α
```

---

```lean4
#print LT
-- class LT.{u} (α : Type u) : Type u
-- number of parameters: 1
-- fields:
--   LT.lt : α → α → Prop
-- constructor:
--   LT.mk.{u} {α : Type u} (lt : α → α → Prop) : LT α
```

---

No semantics is attached to the relative roles of `LT` and `LE`. The type class which states
that `<` and `≤` have the usual relationship is `Std.LawfulOrderLT`:

```lean4
#print Std.LawfulOrderLT
-- class Std.LawfulOrderLT.{u} (α : Type u) [LT α] [LE α] : Prop
-- number of parameters: 3
-- fields:
--   Std.LawfulOrderLT.lt_iff : ∀ (a b : α), a < b ↔ a ≤ b ∧ ¬b ≤ a
-- constructor:
--   Std.LawfulOrderLT.mk.{u} {α : Type u} [LT α] [LE α]
--     (lt_iff : ∀ (a b : α), a < b ↔ a ≤ b ∧ ¬b ≤ a) :
--     Std.LawfulOrderLT α
```

---


```lean4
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
```

---

Given an instance of `LE`, it's easy to derive an instance of `LT`
which is lawful by construction:


```lean4
def Number.lt (m n : Number) : Prop :=
  m ≤ n ∧ ¬n ≤ m

instance : LT Number := {
  lt := Number.lt
}

instance : Std.LawfulOrderLT Number := {
  lt_iff : ∀ (a b : Number), a < b ↔ a ≤ b ∧ ¬b ≤ a := by
    simp [LT.lt, Number.lt]
}
```

---

### Order type classes

More (optional) semantics may be attached to `<` and `≤`,
for example with the `Preorder`, `PartialOrder` and `LinearOrder` type classes.

---

```lean4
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
-- ...
```

---

```lean4
#print PartialOrder
-- class PartialOrder.{u_2} (α : Type u_2) : Type u_2
-- number of parameters: 1
-- parents:
--   PartialOrder.toPreorder : Preorder α
-- fields:
--   LE.le : α → α → Prop
--   LT.lt : α → α → Prop :=
--     fun a b => a ≤ b ∧ ¬b ≤ a
--   Preorder.le_refl : ∀ (a : α), a ≤ a
--   Preorder.le_trans : ∀ (a b c : α), a ≤ b → b ≤ c → a ≤ c
--   Preorder.lt_iff_le_not_ge : ∀ (a b : α), a < b ↔ a ≤ b ∧ ¬b ≤ a := by
--     intros; rfl
--   PartialOrder.le_antisymm : ∀ (a b : α), a ≤ b → b ≤ a → a = b
--- ...
```

---

```lean4
#print LinearOrder
-- class LinearOrder.{u_2} (α : Type u_2) : Type u_2
-- number of parameters: 1
-- parents:
--   LinearOrder.toPartialOrder : PartialOrder α
--   LinearOrder.toMin : Min α
--   LinearOrder.toMax : Max α
--   LinearOrder.toOrd : Ord α
-- fields:
--   LinearOrder.le_total : ∀ (a b : α), a ≤ b ∨ b ≤ a
--   LinearOrder.toDecidableLE : DecidableLE α
--   ...
```

---

### Decidable inequalities

`LE.le` and `LT.lt` are propositions: as usual, we may make them
decidable, to use `≤` and `<` where a boolean is expected.

The template:

```lean4
instance (m n : Number) : Decidable (m ≤ n) := {
  decide := match compare m n with | .lt | .eq => true | .gt => false
  reflects_decide := sorry
}
```

---

```lean4
instance (m n : Number) : Decidable (m ≤ n) := {
  decide := match compare m n with | .lt | .eq => true | .gt => false
  reflects_decide := by
    cases m <;> cases n <;> first
      | exact trivial -- m ≤ n reduces to True
      | exact id -- m ≤ n reduces to False: ¬(m ≤ n) is False → False
}

#eval do
  if Number.zero ≤ Number.one then
    IO.println "0 ≤ 1"
-- 0 ≤ 1
```

---

Conversely, an `Ord` instance can be generated from a decidable `LE`:

```lean4
instance : Ord Number :=
  Std.FactoryInstances.instOrdOfDecidableLE
```

## Deriving Instances

⏱️ ~15 min. Learning outcomes:

  - let Lean generate instances with `deriving`,
  - know which type classes can be derived, and how the derived instances behave,
  - recognize when deriving fails or is not what you want.

[↩ Contents](#contents)

---

Writing `Repr`, `BEq`, `Hashable` or `Ord` instances by hand is
tedious and follows always the same pattern. Lean can write them for you:

```lean4
namespace Deriving

inductive Shape where
  | circle (r : Nat)
  | rect (w h : Nat)
  deriving Repr, BEq, Hashable, Ord, Inhabited
```

---

```lean4
#eval Shape.rect 2 3
-- Deriving.Shape.rect 2 3

#eval Shape.circle 1 == Shape.circle 1
-- true

#eval compare (Shape.circle 5) (Shape.rect 1 1)
-- Ordering.lt

#eval (default : Shape)
-- Deriving.Shape.circle 0
```

---

It works with structures too:

```lean4
structure Point where
  x : Int
  y : Int
  deriving Repr, BEq, Ord

#eval ({ x := 1, y := 2 } : Point)
-- { x := 1, y := 2 }

#eval compare (Point.mk 1 5) (Point.mk 2 0)
-- Ordering.lt
```

---

An instance can also be derived after the type is declared,
even in another file:

```lean4
inductive Suit where
  | clubs | diamonds | hearts | spades

deriving instance Repr, DecidableEq for Suit

#eval Suit.hearts
-- Deriving.Suit.hearts

#eval decide (Suit.hearts = Suit.spades)
-- false
```

---

### Which type classes?

<style scoped>
section { font-size: 24px; }
</style>

| Type class    | Derived behavior                                    |
|---------------|-----------------------------------------------------|
| `Repr`        | constructor name, then the fields' `repr`           |
| `BEq`         | same constructor, fields pairwise `==`              |
| `DecidableEq` | same, but decides `=`                               |
| `Hashable`    | mixes the constructor and the fields' hashes        |
| `Ord`         | constructors in declaration order, then fields      |
| `Inhabited`   | first constructor with inhabited fields             |
| `Nonempty`    | same, as a proposition                              |

---

A few others: `ReflBEq`, `LawfulBEq`, `TypeName`,
`Lean.ToJson`, `Lean.FromJson` in Lean;
`Countable`, `Encodable` in Mathlib.

But most type classes have no deriving handler:

```lean4
/--
error: No deriving handlers have been implemented for class `ToString`
-/
#guard_msgs in
inductive Coin where
  | heads | tails
  deriving ToString
```

---

### Under the hood

<style scoped>
section { font-size: 24px; }
</style>

`deriving` generates ordinary code; for `Ord Shape`, roughly:

```lean
def ord : Shape → Shape → Ordering
  | .circle a, .circle b => compare a b
  | .circle _, _ => .lt
  | _, .circle _ => .gt
  | .rect a₁ a₂, .rect b₁ b₂ =>
    (compare a₁ b₁).then (compare a₂ b₂)

instance : Ord Shape := ⟨ord⟩
```

<!-- See the generated code with `set_option trace.Elab.Deriving.ord true in`. -->

---

### Generic types

For a generic type, the derived instance requires an instance
for the type parameter:

```lean4
inductive Tree (α : Type) where
  | leaf
  | node (l : Tree α) (v : α) (r : Tree α)
  deriving Repr

#check @instReprTree
-- @instReprTree : {α : Type} → [Repr α] → Repr (Tree α)

#eval Tree.node .leaf 3 .leaf
-- Deriving.Tree.node (Deriving.Tree.leaf) 3 (Deriving.Tree.leaf)
```

---

### Limitations

Deriving needs instances for the types of all the fields;
for example, functions can't be compared:

```lean4
/-- error: failed to synthesize instance of type class
  BEq (ℕ → ℕ) -/
#guard_msgs (substring := true) in
structure Counter where
  step : Nat → Nat
  deriving BEq
```

---

The derived instance is *structural*, which is not always what you mean.
For example, fractions:

```lean4
structure Frac where
  num : Int
  den : Nat
  deriving BEq

#eval Frac.mk 1 2 == Frac.mk 2 4
-- false
```

Same for `Ord`: it follows the order of the constructors.

---

A derived `BEq` is not known to be lawful:

```lean4
/-- error: failed to synthesize -/
#guard_msgs (substring := true) in
#synth LawfulBEq Frac
```

Fix: also derive `ReflBEq, LawfulBEq`, or derive `DecidableEq` instead.

```lean4
end Deriving
```

---

### 🐍 Comparison with Python

Python's `@dataclass` generates special methods in a similar way:

<style scoped>
section { font-size: 24px; }
</style>

| Python                                    | Lean                  |
|-------------------------------------------|-----------------------|
| `@dataclass`: `__repr__`, `__eq__`        | `deriving Repr, BEq`  |
| `@dataclass(order=True)`: `__lt__`, …     | `deriving Ord`        |
| `@dataclass(frozen=True)`: `__hash__`     | `deriving Hashable`   |

## Coercions

⏱️ ~15 min. Learning outcomes:

  - define implicit coercions between types,
  - spot where Lean inserts coercions,
  - make terms callable like functions.

[↩ Contents](#contents)

---

A coercion is a conversion that Lean inserts automatically when a term
of type `α` is given where a term of type `β` is expected:

```lean4
#print Coe
-- class Coe.{u, v} (α : semiOutParam (Sort u)) (β : Sort v) :
--   Sort (max (max 1 u) v)
-- number of parameters: 2
-- fields:
--   Coe.coe : α → β
-- constructor:
--   Coe.mk.{u, v} {α : semiOutParam (Sort u)} {β : Sort v}
--     (coe : α → β) : Coe α β
```

---

### From `Number` to `Nat`

`many` means "2 or more": we map it to the smallest such number.

```lean4
def Number.toNat (n : Number) : Nat :=
  match n with
  | zero => 0
  | one => 1
  | many => 2
```

---

```lean4
instance : Coe Number Nat := {
  coe := Number.toNat
}
```

---

Now a `Number` can be used wherever a `Nat` is expected:

```lean4
def double (n : Nat) : Nat := 2 * n

#eval double Number.many
-- 4
```

---

Lean has inserted the coercion for us, and unfolded the `Coe` instance
into a plain call to the conversion function:

```lean4
#check double Number.many
-- double Number.many.toNat : ℕ

#eval (Number.many : Nat) + 1
-- 3
```

---

### The `↑` notation

`↑x` (typed `\u` or `\uparrow`) means "`x`, coerced to another type".

As *input*, it asks Lean to insert a coercion here. The target type is
not part of the notation: it comes from the context.

---

```lean4
#eval double ↑Number.many
-- 4

#eval (↑Number.many : Nat) + 1
-- 3
```

(Often, the arrow is not needed: `(Number.many : Nat)` does the same.)

---

It helps when Lean does not see that a coercion is needed:

```lean4
/--
error: failed to synthesize instance of type class
  HAdd Number ℕ
-/
#guard_msgs (substring := true) in
#eval Number.many + 1

#eval ↑Number.many + 1
-- 3
```

---

It also controls *where* the cast happens.

Truncated subtraction in `Nat`, then cast to `Int`:

```lean4
#eval (↑((2 : Nat) - 3) : Int)
-- 0
```

Cast to `Int`, then subtraction in `Int`:

```lean4
#eval (↑(2 : Nat) - ↑(3 : Nat) : Int)
-- -1
```

---

### `↑` as output

The elaborator unfolds the `Coe` instance: the term contains the conversion
function itself (`Number.toNat`), not `Coe.coe`. Lean displays it as `↑`
only if it has the `coe` attribute:

```lean4
attribute [coe] Number.toNat

#check double Number.many
-- double ↑Number.many : ℕ
```

(Instead of `double Number.many.toNat` before.)

---

In practice, tag the conversion function when you define it:

```lean4
@[coe] def Number.toNat (n : Number) : Nat :=
  match n with
  | zero => 0
  | one => 1
  | many => 2
```

The cast tactics (`norm_cast`, `push_cast`, etc.), which move or eliminate
the arrows in proofs, also rely on this attribute.

---

### Where coercions come from

From instances of `Coe α β` and its relatives (`CoeHead`, `CoeOut`,
`CoeTail`, `CoeDep`), which Lean can chain, here `Number → Nat → Int`:

```lean4
#eval (Number.many : Int)
-- 2

#check (Number.many : Int)
-- ↑↑Number.many : ℤ
```

---

Two arrows that look identical may be different functions!
Hover over them in the infoview, or disable the `↑` display:

```lean4
set_option pp.coercions false in
#check (Number.many : Int)
-- Number.many.toNat.cast : ℤ
```

---

### Sibling notations

| Notation | Class               | Coerces to                                  |
|----------|---------------------|---------------------------------------------|
| `↑x`     | `Coe` and relatives | another type                                |
| `⇑f`     | `CoeFun`            | a function                                  |
| `↥S`     | `CoeSort`           | a type (e.g. a set viewed as a subtype)     |

---

### From `Nat` to `Number`

```lean4
def Number.ofNat (n : Nat) : Number :=
  match n with
  | 0 => zero
  | 1 => one
  | _ => many

instance : Coe Nat Number := {
  coe := Number.ofNat
}

def five : Nat := 5

#eval (five : Number)
-- Number.many
```

---

The round trip loses information:

```lean4
#eval ((five : Number) : Nat)
-- 2
```

---

### Numeric literals: `OfNat`

Support for (some) natural number literals:

```lean4
#print OfNat
-- class OfNat.{u} (α : Type u) : Nat → Type u
-- number of parameters: 2
-- fields:
--   OfNat.ofNat : α
-- constructor:
--   OfNat.mk.{u} {α : Type u} {x✝ : Nat} (ofNat : α) : OfNat α x✝
```

---

```lean4
instance : OfNat Number 0 := {
  ofNat := Number.zero
}

instance : OfNat Number 1 := {
  ofNat := Number.one
}

#eval (0 : Number) -- Number.zero
```

---

Only the literals with an instance are supported:

```lean4
/--
error: failed to synthesize instance of type class
  OfNat Number 2
-/
#guard_msgs (substring := true) in
#eval (2 : Number)
```

---

Even with our `Coe Nat Number` instance, numeric literals do not use
coercions, only `OfNat`:

```lean4
/--
error: failed to synthesize instance of type class
  OfNat Number 5
-/
#guard_msgs (substring := true) in
#eval (5 : Number)
```

---

But a literal of type `Nat` can be coerced:

```lean4
#eval ((5 : Nat) : Number)
-- Number.many
```

---

### Coercion to functions

With a `CoeFun` instance, terms of a type can be *applied* like functions:

```lean4
#print CoeFun
-- class CoeFun.{u, v} (α : Sort u) (γ : outParam (α → Sort v)) :
--   Sort (max (max 1 u) v)
-- number of parameters: 2
-- fields:
--   CoeFun.coe : (f : α) → γ f
-- ...
```

---

For example, an affine function `x ↦ a * x + b`, stored as its coefficients:

```lean4
structure Affine where
  a : Nat
  b : Nat

instance : CoeFun Affine (fun _ => Nat → Nat) := {
  coe := fun f x => f.a * x + f.b
}

def affine : Affine := { a := 2, b := 1 }

#eval affine 3
-- 7
```

## Arithmetic

⏱️ ~10 min. Learning outcomes:

  - explain what `a + b`, `a * b`, etc. stand for,
  - define `Add` and `Mul` instances for your own type.

[↩ Contents](#contents)

---

There is no addition on `Number` yet:

```lean4
/--
error: failed to synthesize instance of type class
  HAdd Number Number
-/
#guard_msgs (substring := true) in
#check Number.one + Number.one
```

---

`a + b` stands for `HAdd.hAdd a b`, where the types of `a`, `b` and `a + b`
may differ (*heterogeneous* addition):

```lean4
#check HAdd
-- HAdd.{u, v, w} (α : Type u) (β : Type v) (γ : outParam (Type w)) :
--   Type (max (max u v) w)
```

---

When they are all the same, an instance of `Add` is enough:

```lean4
#print Add
-- class Add.{u} (α : Type u) : Type u
-- number of parameters: 1
-- fields:
--   Add.add : α → α → α
-- constructor:
--   Add.mk.{u} {α : Type u} (add : α → α → α) : Add α
```

---

| Notation | Class (homogeneous) | Class (heterogeneous) |
|----------|---------------------|-----------------------|
| `a + b`  | `Add`               | `HAdd`                |
| `a - b`  | `Sub`               | `HSub`                |
| `a * b`  | `Mul`               | `HMul`                |
| `a / b`  | `Div`               | `HDiv`                |
| `a % b`  | `Mod`               | `HMod`                |
| `a ^ b`  | `Pow`               | `HPow`                |
| `-a`     | `Neg`               |                       |

---

### Arithmetic on `Number`

```lean4
def Number.add (m n : Number) : Number :=
  match m, n with
  | zero, n => n
  | m, zero => m
  | _, _ => many

def Number.mul (m n : Number) : Number :=
  match m, n with
  | zero, _ => zero
  | _, zero => zero
  | one, n => n
  | m, one => m
  | many, many => many
```

---

```lean4
instance : Add Number := { add := Number.add }

instance : Mul Number := { mul := Number.mul }

#eval Number.one + Number.one
-- Number.many

#eval (1 : Number) * 0
-- Number.zero
```

---

Generic functions which only need `+` and `0` now work,
for example `List.sum`:

```lean4
#check @List.sum
-- @List.sum : {α : Type u_1} → [Add α] → [Zero α] → List α → α

#eval [Number.one, Number.zero, Number.one].sum
-- Number.many
```

---

### `Zero` and `One`

`List.sum` needs `+`, but also a `0` (the sum of the empty list):

```lean4
#eval ([] : List Number).sum
-- Number.zero
```

---

The `0` of a type is provided by the `Zero` type class
(and similarly, the `1` by `One`):

```lean4
#print Zero
-- class Zero.{u} (α : Type u) : Type u
-- number of parameters: 1
-- fields:
--   Zero.zero : α
-- constructor:
--   Zero.mk.{u} {α : Type u} (zero : α) : Zero α
```

---

We never declared an instance of `Zero Number`, but Lean finds one:

```lean4
#synth Zero Number
-- Zero.ofOfNat0

#check @Zero.ofOfNat0
-- @Zero.ofOfNat0 : {α : Type u_1} → [OfNat α 0] → Zero α
```

It is derived from our `OfNat Number 0` instance (see Coercions):
the `0` is the literal `0`, that is `Number.zero`.

---

Likewise, `One Number` is derived from `OfNat Number 1`;
`List.prod` needs it:

```lean4
#synth One Number
-- One.ofOfNat1

#check @List.prod
-- @List.prod : {α : Type u_1} → [Mul α] → [One α] → List α → α

#eval [Number.many, Number.one].prod
-- Number.many
```

---

Conversely, an instance of `Zero` (resp. `One`) provides the literal `0`
(resp. `1`):

```lean4
#check @Zero.toOfNat0
-- @Zero.toOfNat0 : {α : Type u_1} → [Zero α] → OfNat α 0
```

## Algebraic Structures

⏱️ ~10 min. Learning outcomes:

  - declare that your type is a mathematical structure,
    with the proofs of its laws,
  - reuse Mathlib's generic theorems and tactics for it,
  - find your way in Mathlib's hierarchy of structures.

[↩ Contents](#contents)

---

### `Number` is a commutative monoid

Addition on `Number` is associative and commutative, with neutral
element `0`: `Number` is an `AddCommMonoid`.

```lean4
#print AddCommMonoid
-- class AddCommMonoid.{u_2} (M : Type u_2) : Type u_2
--   ...
--   AddSemigroup.add_assoc : ∀ (a b c : M), a + b + c = a + (b + c)
--   AddZeroClass.zero_add : ∀ (a : M), 0 + a = a
--   AddZeroClass.add_zero : ∀ (a : M), a + 0 = a
--   NSMul.nsmul : ℕ → M → M
--   AddCommMagma.add_comm : ∀ (a b : M), a + b = b + a
--   ...
```

---

```lean4
instance : AddCommMonoid Number := {
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_zero := by intro a; cases a <;> rfl
  nsmul := nsmulRec -- n • a = a + ... + a (n times)
  add_comm := by intro a b; cases a <;> cases b <;> rfl
}
```

---

We get all the theorems about commutative monoids for free. For example,
the generic theorem

```lean4
#check nsmul_add -- `n • a` is `a + ... + a`, `n` times
-- nsmul_add.{u_4} {M : Type u_4} [AddCommMonoid M] (a b : M) (n : ℕ) :
--   n • (a + b) = n • a + n • b
```

can be specialized to numbers:

```lean4
#check nsmul_add (M := Number)
-- nsmul_add : ∀ (a b : Number) (n : ℕ), n • (a + b) = n • a + n • b
```

---

### Mathlib's hierarchy

Many mathematical structures are type classes:

```lean4
#check Field
-- Field.{u} (K : Type u) : Type u

#check Module -- vector spaces when `R` is a field
-- Module.{u, v} (R : Type u) (M : Type v) [Semiring R] [AddCommMonoid M] :
--   Type (max u v)

#check MeasurableSpace -- σ-algebras
-- MeasurableSpace.{u_6} (α : Type u_6) : Type u_6

#check TopologicalSpace
-- TopologicalSpace.{u} (X : Type u) : Type u
```

## Monads

⏱️ ~15 min. Learning outcomes:

  - explain that `Monad` is a type class for *generic types*
    (`IO`, `Option`, `List`, etc.),
  - define a `Monad` instance from `pure` and `bind`,
  - use `do` notation with options and lists.

[↩ Contents](#contents)

---

`Monad` is a type class for generic types
(functions `Type u → Type v` such as `Option`, `List` or `IO`),
whose main fields are `pure` and `bind`:

```lean4
#check Monad
-- Monad.{u, v} (m : Type u → Type v) : Type (max (u + 1) v)

#check @Pure.pure
-- @pure : {f : Type u_1 → Type u_2} → [self : Pure f] →
--   {α : Type u_1} → α → f α

#check @Bind.bind
-- @bind : {m : Type u_1 → Type u_2} → [self : Bind m] →
--   {α β : Type u_1} → m α → (α → m β) → m β
```

---

### `Option` is a monad

Lean already declares that `Option` is a monad, but let's do it ourselves
(in a namespace, with a higher priority):

  - `pure a` is `some a`,
  - `bind a? f` stops if `a?` is `none`, and otherwise passes
  the value `a` in `some a` to `f`.

---

```lean4
namespace MyOption

def optionBind {α β : Type u}
    (a? : Option α) (f : α → Option β) : Option β :=
  match a? with
  | none => none
  | some a => f a

scoped instance (priority := high) : Monad Option := {
  pure := fun a => some a
  bind := optionBind
}
```

---

A computation that may fail:

```lean4
def div? (m n : Nat) : Option Nat :=
  if n == 0 then none else some (m / n)

#eval div? 12 4
-- some 3

#eval div? 12 0
-- none
```

---

`do` notation then chains computations that may fail,
and stops at the first failure:

```lean4
def calc? (a b c : Nat) : Option Nat := do
  let x ← div? a b
  let y ← div? x c
  return x + y

#eval calc? 12 2 3
-- some 8
```

---

A division by zero, at any step, makes the whole computation fail:

```lean4
#eval calc? 12 0 3
-- none

#eval calc? 12 2 0
-- none

end MyOption
```

---

### `List` is a monad

Mathlib already declares that `List` is a monad, but let's do it ourselves
(in a namespace, with a higher priority):

  - `pure a` is the list `[a]`,
  - `bind as f` applies `f` to every element of `as` and concatenates the results.


---

```lean4
namespace MyList

def flatMap {α β : Type u}
    (as : List α) (f : α → List β) : List β :=
  match as with
  | [] => []
  | a :: as => f a ++ flatMap as f

#eval flatMap [1, 2, 3] (fun x => [x, 10 * x])
-- [1, 10, 2, 20, 3, 30]
```

---

```lean4
scoped instance (priority := high) : Monad List := {
  pure := fun a => [a]
  bind := flatMap
}
```

---

`do` notation then computes all the combinations
(like Python's `[x + y for x in [1, 2, 3] for y in [10, 20]]`):

```lean4
def sums : List Nat := do
  let x ← [1, 2, 3]
  let y ← [10, 20]
  return x + y

#eval sums
-- [11, 21, 12, 22, 13, 23]
```

---

```lean4
def pairs : List (Nat × Char) := do
  let n ← [1, 2]
  let c ← ['a', 'b']
  return (n, c)

#eval pairs
-- [(1, 'a'), (1, 'b'), (2, 'a'), (2, 'b')]

end MyList
```

## Iteration

⏱️ ~20 min. Learning outcomes:

  - explain how `for` loops work (`ForIn`),
  - define (possibly infinite) iterators with `Std.Stream`,
  - compare them with Python iterators.

[↩ Contents](#contents)

---

### `ForIn`

`for x in xs do ...` relies on an instance of `ForIn`:

```lean4
#print ForIn
-- class ForIn.{u, v, u₁, u₂} (m : Type u₁ → Type u₂) (ρ : Type u)
--     (α : outParam (Type v)) : ...
-- ...
-- fields:
--   ForIn.forIn : {β : Type u₁} →
--     ρ → β → (α → β → m (ForInStep β)) → m β
-- ...
```

---

```lean4
#print ForInStep
-- inductive ForInStep.{u} : Type u → Type u
-- number of parameters: 1
-- constructors:
-- ForInStep.done : {α : Type u} → α → ForInStep α
-- ForInStep.yield : {α : Type u} → α → ForInStep α
```

`forIn xs init f` applies `f` to each element `x` and to the loop state `b`:
`f x b` yields `.yield b'` to continue, or `.done b'` to break.

---

### `Std.Stream`

Implementing `ForIn` directly is tedious. A stream is simpler: given
its current state, it produces the next value and the new state
(or `none` when it is exhausted):

```lean4
#print Std.Stream
-- class Std.Stream.{u, v} (stream : Type u) (value : outParam (Type v)) :
--   Type (max u v)
-- number of parameters: 2
-- fields:
--   Std.Stream.next? : stream → Option (value × stream)
-- ...
```

---

The natural numbers, as an infinite stream:

```lean4
structure Nats where
  next : Nat

instance : Std.Stream Nats Nat := {
  next? := fun s => some (s.next, { next := s.next + 1 })
}
```

---

Every stream automatically gets a `ForIn` instance:

```lean4
#synth ForIn IO Nats Nat
-- Std.instForInOfMonadOfStream
```

---

so we can loop over it (and better `break` at some point!):

```lean4
#eval do
  for n in Nats.mk 0 do
    if n > 3 then break
    IO.println n
-- 0
-- 1
-- 2
-- 3
```

---

Loops also work in pure code, with `Id.run`:

```lean4
def firstSquares : List Nat := Id.run do
  let mut squares := []
  for n in Nats.mk 1 do
    if n * n > 50 then break
    squares := squares ++ [n * n]
  return squares

#eval firstSquares
-- [1, 4, 9, 16, 25, 36, 49]
```

---

A finite stream returns `none` when it is exhausted:

```lean4
structure Countdown where
  n : Nat

instance : Std.Stream Countdown Nat := {
  next? := fun c =>
    match c.n with
    | 0 => none
    | k + 1 => some (k + 1, { n := k })
}
```

---

```lean4
#eval Id.run do
  let mut ks := []
  for k in Countdown.mk 3 do
    ks := ks ++ [k]
  return ks
-- [3, 2, 1]
```

---

### 🐍 Comparison with Python

| Python                              | Lean                                  |
|-------------------------------------|---------------------------------------|
| `for` loop protocol (`__iter__`)    | `ForIn`                               |
| `__next__()` returns the next value | `next?` returns `some (value, rest)`  |
| `raise StopIteration`               | `none`                                |
| the iterator is mutated             | a new stream state is returned        |
