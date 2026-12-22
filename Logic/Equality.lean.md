
```lean4
import Mathlib
```

<!-- frontmatter: frontmatter.yaml -->


Equality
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

example (n : ℕ) : n + 0 = n :=
  rfl
```

(See the "Reductions" deck for the details.)

---

But not every true equality is a definitional one:

```lean
example (n : ℕ) : 0 + n = n :=
  rfl -- ❌ type mismatch
```

We need a theorem instead (proven by induction in Lean's library):

```lean4
example (n : ℕ) : 0 + n = n :=
  Nat.zero_add n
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
