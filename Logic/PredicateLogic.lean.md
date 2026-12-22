
```lean4
import Mathlib.Data.Set.Basic
```

<!-- frontmatter: frontmatter.yaml -->


Predicate Logic
================================================================================

## Predicates

A *predicate* on a type `α` is a function `α → Prop`:
it maps every `x : α` to a proposition about `x`.

```lean4
def IsPositive (n : Nat) : Prop := n > 0

#check IsPositive
-- IsPositive (n : ℕ) : Prop

#check IsPositive 3
-- IsPositive 3 : Prop
```

---

Quantifiers turn predicates into propositions:

  - `∀ x, p x`: "`p x` holds for every `x`",

  - `∃ x, p x`: "`p x` holds for some `x`".

Type `\forall` (or `\all`) to get `∀` and `\exists` (or `\ex`) to get `∃`.

```lean4
#check ∀ n : Nat, n + 0 = n
-- ∀ (n : ℕ), n + 0 = n : Prop
```

## Universal quantifier `∀`

A proof of `∀ x : α, p x` is a *function*: given any `x : α`,
it produces a proof of `p x`.

(`∀ x : α, p x` is the dependent function type `(x : α) → p x`.)

```lean4
example : ∀ n : Nat, n + 0 = n :=
  fun n => Nat.add_zero n
```

---

Conversely, to *use* a proof `h : ∀ x, p x`, apply it to some `a : α`:
`h a` is a proof of `p a`.

```lean4
example {p : Nat → Prop} (h : ∀ n, p n) : p 0 :=
  h 0
```

---

Implication `p → q` is actually a special case of `∀`, where the
proof of `p` is the variable and `q` does not depend on it:

```lean4
example {p q : Prop} : (p → q) = (∀ _hp : p, q) :=
  rfl
```

---

In tactic mode, `intro` introduces the variable, just as for implications:

```lean4
example {α : Type} {p q : α → Prop} :
    (∀ x, p x ∧ q x) → ∀ x, p x := by
  intro h x
  exact (h x).left
```

---

### 🧩 `∀` and `∧` [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvQjcDwFzwCoE8rAL5JTwCO68qgSYTwAKATgPZSFoBQ8H8AFIABE8IAGnjEQ8QOREpfgEp4gFMJufQcOniF%2FIWRAy0AXnbwAzgzp1srIA%3D)

Prove that `∀` distributes over `∧`.

```lean
example {α : Type} {p q : α → Prop} :
    (∀ x, p x ∧ q x) ↔ (∀ x, p x) ∧ (∀ x, q x) :=
  sorry
```

---

### 🔓

```lean4
example {α : Type} {p q : α → Prop} :
    (∀ x, p x ∧ q x) ↔ (∀ x, p x) ∧ (∀ x, q x) :=
  Iff.intro
    (fun h => ⟨fun x => (h x).left, fun x => (h x).right⟩)
    (fun ⟨hp, hq⟩ => fun x => ⟨hp x, hq x⟩)
```

## Existential quantifier `∃`

`∃ x, p x` is notation for `Exists p`, an inductive type:

```lean4
#print Exists
-- inductive Exists.{u} : {α : Sort u} → (α → Prop) → Prop
-- number of parameters: 2
-- constructors:
-- Exists.intro : ∀ {α : Sort u} {p : α → Prop} (w : α),
--   p w → Exists p
```

---

Its only constructor `Exists.intro` takes a *witness* `w`
and a proof that `w` satisfies the predicate:

```lean4
example : ∃ n : Nat, n + 1 = 3 :=
  Exists.intro 2 rfl
```

Since there is a single constructor, we can also use
the anonymous constructor notation:

```lean4
example : ∃ n : Nat, n + 1 = 3 :=
  ⟨2, rfl⟩
```

---

To *use* a proof of `∃ x, p x`, destructure it to get a witness `w`
and a proof of `p w`:

```lean4
example {α : Type} {p q : α → Prop} :
    (∃ x, p x ∧ q x) → ∃ x, p x :=
  fun ⟨w, hpw, _⟩ => ⟨w, hpw⟩
```

---

In tactic mode, `exists` provides the witness, and `rcases`
(or `rintro`) destructures a proof of `∃`:

```lean4
example {α : Type} {p q : α → Prop} :
    (∃ x, p x ∧ q x) → ∃ x, p x := by
  rintro ⟨w, hpw, _⟩
  exists w
```

---

### 🧩 `∃` and `∨` [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvQjcDwFzwCoE8rAL5JTwCO68qgSYTwAKATgPZSFoBQ8H8AFIMBE8IAGnjEQ8QBREpfgEp4gFMJufQcOniF%2FIWRAy0AXnbwAzgzp1srIA%3D)

Prove that `∃` distributes over `∨`.

```lean
example {α : Type} {p q : α → Prop} :
    (∃ x, p x ∨ q x) ↔ (∃ x, p x) ∨ (∃ x, q x) :=
  sorry
```

---

### 🔓

```lean4
example {α : Type} {p q : α → Prop} :
    (∃ x, p x ∨ q x) ↔ (∃ x, p x) ∨ (∃ x, q x) := by
  constructor
  · rintro ⟨w, hpw | hqw⟩
    · exact .inl ⟨w, hpw⟩
    · exact .inr ⟨w, hqw⟩
  · rintro (⟨w, hpw⟩ | ⟨w, hqw⟩)
    · exact ⟨w, .inl hpw⟩
    · exact ⟨w, .inr hqw⟩
```

## Quantifiers and negation

### 🧩 [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvQjcDwFzwCoE8rAL5JTryqBJhPAAoBOA9lIWgFDyvwAUANYMBE8IANPGIgAlPEAphPEAARH0Gdh6ALwt4AZ1rVq2JkA%3D%3D)

Prove that "there is no `x` such that `p x`" means
"for every `x`, not `p x`".

```lean
example {α : Type} {p : α → Prop} :
    (¬∃ x, p x) ↔ ∀ x, ¬p x :=
  sorry
```

---

### 🔓

```lean4
example {α : Type} {p : α → Prop} :
    (¬∃ x, p x) ↔ ∀ x, ¬p x :=
  Iff.intro
    (fun hnot_ex => fun x => fun hpx => hnot_ex ⟨x, hpx⟩)
    (fun hall => fun ⟨w, hpw⟩ => hall w hpw)
```

---

### 🧩 [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvQjcDwFzwCoE8rAL5JTryqBJhPAAoBOA9lIWgFDyvwAUANYABE8IANPGIgAlPAqBgIj6DOw9AF4W8AM61q1bEyA%3D%3D)

And the other way around: if not every `x` satisfies `p`,
is there an `x` that does not?

```lean
example {α : Type} {p : α → Prop} :
    (¬∀ x, p x) → ∃ x, ¬p x :=
  sorry
```

---

### 🔓

Not constructively: knowing that `∀ x, p x` is absurd
does not tell us *which* `x` fails.

With classical logic (a proof by contradiction), it works:

---

```lean4
example {α : Type} {p : α → Prop} :
    (¬∀ x, p x) → ∃ x, ¬p x :=
  fun hnot_all =>
    Classical.byContradiction fun hnot_ex =>
      hnot_all fun x =>
        Classical.byContradiction fun hnot_px =>
          hnot_ex ⟨x, hnot_px⟩
```

## Sets

In Mathlib, a set of elements of type `α` has type `Set α`.
It is a thin wrapper around a predicate on `α`
(in older versions of Mathlib, it was simply `α → Prop`):

```lean4
#print Set
-- structure Set.{u} (α : Type u) : Type u
-- number of parameters: 1
-- fields:
--   Set.Mem : α → Prop
-- constructor:
--   Set.ofPred.{u} {α : Type u} (Mem : α → Prop) : Set α
```

---

The set-builder notation `{x | p x}` is `Set.ofPred p`,
and `x ∈ s` (type `\in`) is `s.Mem x`:

```lean4
def Pos : Set Nat := {n | n > 0}

example : 3 ∈ Pos :=
  Nat.succ_pos 2

example : (3 ∈ Pos) = (3 > 0) :=
  rfl
```

---

### Sets ≃ predicates

Sets and predicates carry the same information: going from one to the
other and back gives what we started with, by definition:

```lean4
example {α : Type} (p : α → Prop) :
    (fun x => x ∈ {y | p y}) = p := rfl

example {α : Type} (s : Set α) :
    {x | x ∈ s} = s := rfl
```

---

### Set notation is logic in disguise

| Set        | Definition                |
|------------|---------------------------|
| `s ∩ t`    | `{x \| x ∈ s ∧ x ∈ t}`    |
| `s ∪ t`    | `{x \| x ∈ s ∨ x ∈ t}`    |
| `sᶜ`       | `{x \| x ∉ s}`            |
| `s ⊆ t`    | `∀ x, x ∈ s → x ∈ t`      |
| `Set.univ` | `{x \| True}`             |
| `∅`        | `{x \| False}`            |

---

Lean agrees, by definition
(type `\cap`, `\cup`, `\compl`, `\subseteq` and `\empty`):

```lean4
example {α : Type} (s t : Set α) : s ∩ t = {x | x ∈ s ∧ x ∈ t} := rfl
example {α : Type} (s t : Set α) : s ∪ t = {x | x ∈ s ∨ x ∈ t} := rfl
example {α : Type} (s : Set α) : sᶜ = {x | x ∉ s} := rfl
example {α : Type} (s t : Set α) : (s ⊆ t) = ∀ x, x ∈ s → x ∈ t := rfl
example {α : Type} : (Set.univ : Set α) = {_x | True} := rfl
example {α : Type} : (∅ : Set α) = {_x | False} := rfl
```

---

Two sets are equal when they have the same elements
(*extensionality*):

```lean4
#check Set.ext
-- Set.ext {α : Type u} {a b : Set α}
--   (h : ∀ (x : α), x ∈ a ↔ x ∈ b) : a = b
```

---

### 🧩 Intersection [▶️](https://live.lean-lang.org/#codez=JYWwDg9gTgLgBAWQIYwBYBtgCMBQOCmAHkuOvnAN6CNwHAFxwAqAnmPgL5wAUAznPPQGV88KgEo6OOFLi9AlER84gMKIZdALwzoUJniIkwZSjXrNWHHgsHC4YidJXz46%2BPN6113TdqA%3D)

Prove these two results about intersections.

```lean
example {α : Type} (s t : Set α) :
    s ∩ t ⊆ s := sorry

example {α : Type} (s t : Set α) :
    s ∩ t = t ∩ s := sorry
```

---

### 🔓

```lean4
example {α : Type} (s t : Set α) :
    s ∩ t ⊆ s :=
  fun _ hx => hx.left

example {α : Type} (s t : Set α) :
    s ∩ t = t ∩ s :=
  Set.ext fun _ =>
    ⟨fun ⟨hs, ht⟩ => ⟨ht, hs⟩, fun ⟨ht, hs⟩ => ⟨hs, ht⟩⟩
```
