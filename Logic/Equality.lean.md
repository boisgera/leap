
```lean4
import Mathlib
import Lean

-- Slide helper (hidden on the title slide):
-- `#whnf t` prints the weak head normal form of `t`.
open Lean Meta Elab Command Term in
elab "#whnf " t:term : command => liftTermElabM do
  let e ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  logInfo m!"{e} ⟶ {← whnf e}"
```

<!-- frontmatter: frontmatter.yaml -->


Equality and Reductions
================================================================================

## The `Eq` type

`a = b` is notation for `Eq a b`, an inductive type with a single
constructor, `Eq.refl a : a = a`:

```lean4
#print Eq
-- inductive Eq.{u_1} : {α : Sort u_1} → α → α → Prop
-- number of parameters: 2
-- constructors:
-- Eq.refl : ∀ {α : Sort u_1} (a : α), a = a
```

---

`rfl` is `Eq.refl _`, with the term inferred:

```lean4
#check (rfl : 1 = 1)
-- rfl : 1 = 1

example : 1 = 1 :=
  Eq.refl 1

example : 1 = 1 :=
  rfl
```

## Definitional equality

`rfl` proves `a = a`, but also `a = b` whenever `a` and `b`
*reduce* to the same term: they are *definitionally equal*.

```lean4
example : 2 + 2 = 4 :=
  rfl
```

---

The `#reduce` command normalizes a term completely, using a set of
elementary reductions. Each step yields a term that is
*definitionally equal* (equal by definition) to the original one.

The main reductions are named after Greek letters.

---

### δ- and ζ-reductions

δ-reduction replaces a global definition by its value:

```lean4
def answer := 42

#reduce answer -- 42
```

ζ-reduction does the same for a local definition:

```lean4
#reduce (let m := 3; m + m) -- 6
```

---

### β-reduction

β-reduction applies a function abstraction to its argument:

```lean4
#reduce (fun n => n + 1) 42 -- 43
```

---

### ι-reduction

ι-reduction eliminates a pattern match when the matched term
is in *constructor form*:

```lean4
#reduce match true with
  | false => "not OK"
  | true => "OK"
-- "OK"
```

---

The match is also eliminated here:

```lean4
#reduce fun (n : ℕ) => match n + 1 with
  | 0 => false
  | _ + 1 => true
-- fun n => true
```

(`n + 1` is `Nat.succ n`: in constructor form, even if `n` is a variable.)

---

When the matched term is not in constructor form, the reduction gets stuck:

```lean4
#reduce fun (n : ℕ) => match 0 + n with
  | 0 => false
  | _ + 1 => false
-- fun n =>
--   Nat.rec false (fun n n_ih => false)
--     ((Nat.rec ⟨fun x => x, PUnit.unit⟩
--       (fun n n_ih => ⟨fun x => (n_ih.1 x).succ, n_ih⟩) n).1 0)
```

---

### Projection reduction

Accessing a field of a structure built from its constructor:

```lean4
structure Point2D where
  (x y : ℕ)

#reduce ({ x := 3, y := 5 } : Point2D).y -- 5
```

(With projectors defined by pattern matching, this would be a combination
of δ-, β- and, crucially, ι-reductions.)

---

### η and proof irrelevance

Definitional equality also includes η-equivalence
(for functions and structures) and proof irrelevance:

```lean4
example (f : ℕ → ℕ) : f = fun x => f x := rfl       -- η (functions)

example (p : ℕ × ℕ) : p = (p.1, p.2) := rfl         -- η (structures)

example (P : Prop) (h₁ h₂ : P) : h₁ = h₂ := rfl     -- proof irrelevance
```

## Quotient reduction

A *setoid* is a type `α` endowed with an *equivalence relation* `r`:

```lean4
#print Setoid
-- class Setoid.{u} (α : Sort u) : Sort (max 1 u)
-- number of parameters: 1
-- fields:
--   Setoid.r : α → α → Prop
--   Setoid.iseqv : Equivalence ⇑self
-- constructor:
--   Setoid.mk.{u} {α : Sort u} (r : α → α → Prop) (iseqv : Equivalence r) : Setoid α
```

---

```lean4
#print Equivalence
-- structure Equivalence.{u} {α : Sort u} (r : α → α → Prop) : Prop
-- number of parameters: 2
-- fields:
--   Equivalence.refl : ∀ (x : α), r x x
--   Equivalence.symm : ∀ {x y : α}, r x y → r y x
--   Equivalence.trans : ∀ {x y z : α}, r x y → r y z → r x z
-- constructor:
--   Equivalence.mk.{u} {α : Sort u} {r : α → α → Prop}
--     (refl : ∀ (x : α), r x x) (symm : ∀ {x y : α}, r x y → r y x)
--     (trans : ∀ {x y z : α}, r x y → r y z → r x z) : Equivalence r
```

---

Any setoid can be quotiented:

```lean4
#check Quotient
-- Quotient.{u} {α : Sort u} (s : Setoid α) : Sort u
```

To any `a : α` we may associate its equivalence class `Quotient.mk s a`
(or `⟦a⟧`):

```lean4
#check Quotient.mk
-- Quotient.mk.{u} {α : Sort u} (s : Setoid α) (a : α) : Quotient s
```

---

A function `f : α → β` induces a function `Quotient s → β`
**if equivalent terms are mapped to the same value**.
Given a proof `h` of this, the new function is `Quotient.lift f h`:

```lean4
#check Quotient.lift
-- Quotient.lift.{u, v} {α : Sort u} {β : Sort v} {s : Setoid α}
--   (f : α → β) :
--   (∀ (a b : α), a ≈ b → f a = f b) → Quotient s → β
```

---

The quotient reduction rule simplifies `Quotient.lift f h (Quotient.mk s a)`
into `f a`:

```lean4
example {α β : Type} {s : Setoid α} (f : α → β)
    (h : ∀ a b, a ≈ b → f a = f b) (a : α) :
    Quotient.lift f h (Quotient.mk s a) = f a :=
  rfl
```

---

### Example: multisets

`Multiset α` is the type of unordered lists of elements of type `α`:
the quotient of `List α` by the permutation relation `List.Perm`.

```lean4
#print Multiset
-- def Multiset.{u} : Type u → Type u :=
-- fun α => Quotient (List.isSetoid α)
```

---

The setoid structure on `List α`:

```lean4
#print List.isSetoid
-- @[instance_reducible] def List.isSetoid.{u_1} :
--   (α : Type u_1) → Setoid (List α) :=
-- fun α => { r := List.Perm, iseqv := ⋯ }
```

---

Two lists are related by `List.Perm` iff one is a permutation of the other:

```lean4
#print List.Perm
-- inductive List.Perm.{u} : {α : Type u} → List α → List α → Prop
-- number of parameters: 1
-- constructors:
-- List.Perm.nil : ∀ {α : Type u}, [].Perm []
-- List.Perm.cons : ∀ {α : Type u} (x : α) {l₁ l₂ : List α},
--   l₁.Perm l₂ → (x :: l₁).Perm (x :: l₂)
-- List.Perm.swap : ∀ {α : Type u} (x y : α) (l : List α),
--   (y :: x :: l).Perm (x :: y :: l)
-- List.Perm.trans : ∀ {α : Type u} {l₁ l₂ l₃ : List α},
--   l₁.Perm l₂ → l₂.Perm l₃ → l₁.Perm l₃
```

---

`Multiset.ofList` maps a list to its equivalence class:

```lean4
#print Multiset.ofList
-- def Multiset.ofList.{u_1} : {α : Type u_1} → List α → Multiset α :=
-- fun {α} => Quot.mk ⇑(List.isSetoid α)
```

---

`Multiset.card` counts the elements of a multiset (with multiplicities).
It is `List.length`, lifted to the quotient (from Mathlib's sources):

```lean
def card : Multiset α → ℕ :=
  Quot.lift length fun _l₁ _l₂ => Perm.length_eq
```

```lean4
#check List.Perm.length_eq
-- List.Perm.length_eq.{u_1} {α : Type u_1} {l₁ l₂ : List α}
--   (p : l₁.Perm l₂) : l₁.length = l₂.length
```

---

So, thanks to the quotient reduction, the cardinal of the multiset
of a list reduces to the length of the list:

```lean4
#reduce fun {α : Type} (list : List α) =>
  Multiset.card (Multiset.ofList list)
-- fun {α} list =>
--   (List.rec ⟨0, PUnit.unit⟩
--     (fun head tail tail_ih => ⟨Nat.succ tail_ih.1, tail_ih⟩) list).1
```

## Weak head normal form

`#reduce` normalizes everything, in depth. Lean usually stops earlier,
at the *weak head normal form* (whnf): only the head of the term is reduced,
until it is a constructor, a function abstraction, or stuck.

```lean4
#whnf (fun x => x + 1) 2
-- (fun x => x + 1) 2 ⟶ 3

#whnf List.map (· + 1) [1, 2, 3]
-- List.map (fun x => x + 1) [1, 2, 3] ⟶
--   (fun x => x + 1) 1 :: List.map (fun x => x + 1) [2, 3]
```

---

Compare with `#reduce`:

```lean4
#reduce List.map (· + 1) [1, 2, 3]
-- [2, 3, 4]
```

## Reflexivity

`rfl` proves `a = b` when `a` and `b` are definitionally equal.
Lean does not normalize both sides: it checks definitional equality
(with `Lean.Meta.isDefEq`), reducing terms only as much as needed.

---

### The `rfl` tactic

`rfl` is also the name of a tactic. Both proofs are the same:

```lean4
example : 2 + 2 = 4 := by rfl

example : 2 + 2 = 4 := rfl
```

---

### What `rfl` can prove

```lean4
example : (fun x => x + 1) 2 = 2 + 1 := rfl         -- β
def double (n : ℕ) := n + n
example : double 3 = 6 := rfl                       -- δ, then arithmetic
example : (let x := 5; x + 1) = 5 + 1 := rfl        -- ζ
example : [1, 2].length = 2 := rfl                  -- ι
example (n : ℕ) : n + 0 = n := rfl                  -- ι (on `0`)
example (xs : List ℕ) : [] ++ xs = xs := rfl        -- ι (on `[]`)
example (ns : List ℕ) :
    ([1, 2] ++ ns).length = ns.length + 2 := rfl
```

---

### What `rfl` cannot prove

These all fail with a type mismatch error:

```lean
-- stuck: `Nat.add` recurses on its 2nd argument, a variable
example (n : ℕ) : 0 + n = n := rfl
example (n : ℕ) : n + 1 = 1 + n := rfl
-- stuck: `++` recurses on its 1st argument, a variable
example (xs : List ℕ) : xs ++ [] = xs := rfl
-- equal on every input, but not definitionally equal
example : (fun n : ℕ => 0 + n) = (fun n => n + 0) := rfl
-- both sides reduce to different values
example : 2 + 2 = 5 := rfl
example : some 1 = none := rfl
```

---

For true but non-definitional equalities, we need theorems
(here, proven by induction in Lean's library):

```lean4
example (n : ℕ) : 0 + n = n :=
  Nat.zero_add n

example (n : ℕ) : n + 1 = 1 + n :=
  Nat.add_comm n 1

example (xs : List ℕ) : xs ++ [] = xs :=
  List.append_nil xs
```

## Properties of equality

Equality is symmetric, transitive, and compatible with functions
(congruence):

```lean4
#check Eq.symm
-- Eq.symm.{u} {α : Sort u} {a b : α} (h : a = b) : b = a

#check Eq.trans
-- Eq.trans.{u} {α : Sort u} {a b c : α} (h₁ : a = b) (h₂ : b = c) : a = c

#check congrArg
-- congrArg.{u, v} {α : Sort u} {β : Sort v} {a₁ a₂ : α} (f : α → β)
--   (h : a₁ = a₂) : f a₁ = f a₂
```

---

### 🧩 Using the properties [▶️](https://live.lean-lang.org/#codez=JYWwDg9gTgLgBAWQIYwBYBtgCMBQOCmAHkuOvnABRJxZwDGcAXHIKiEAlJakrc9QLw0OFVHR704ArB0Y44cuP3GMBAZ2hQAnniIkwZStTHtOTBRMFNZ86gGo4ARnO07j5XDVRNOIA%3D%3D%3D)

Prove these statements with `Eq.symm`, `Eq.trans` and `congrArg`.

```lean
example (a b c : ℕ) (hab : a = b) (hcb : c = b) :
    a = c := sorry

example (a b : ℕ) (h : a = b) :
    a + 1 = b + 1 := sorry
```

---

### 🔓

```lean4
example (a b c : ℕ) (hab : a = b) (hcb : c = b) :
    a = c :=
  Eq.trans hab (Eq.symm hcb)

example (a b : ℕ) (h : a = b) :
    a + 1 = b + 1 :=
  congrArg (fun n => n + 1) h
```
