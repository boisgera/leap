
```lean4
import Mathlib.Data.Set.Basic
```

<!-- frontmatter: frontmatter.yaml -->


Predicate Logic
================================================================================

## Predicates

<style scoped>
section { font-size: 36px; }
</style>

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

A proof of `∀ x : α, p x` is a function, which\
given any `x : α`, produces a proof of `p x`.

```lean4
example : ∀ n : Nat, n + 0 = n :=
  fun n => Nat.add_zero n
```


---

This function is *dependent*: its codomain changes with the value of the
argument.

`∀ x : α, p x` is the same as `(x : α) → p x`.

```lean4
example {α} (p : α → Prop) :
    (∀ (x : α), p x) = ((x : α) → p x) :=
  rfl
```

---

To use a proof `h : ∀ x, p x`, apply it to some `a : α`:
`h a` is a proof of `p a`.

```lean4
example {p : Nat → Prop} (h : ∀ n, p n) : p 0 :=
  h 0
```

---

Implication `p → q` is actually a special case of `∀`, where the
proof of `p` is the variable and `q` does not depend on it:

```lean4
example {p q : Prop} : (p → q) = (∀ _ : p, q) :=
  rfl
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

Its only constructor `Exists.intro` takes

- a *witness* `w`, and

- a proof that `w` satisfies the predicate.


```lean4
#check Exists.intro
-- Exists.intro.{u} {α : Sort u} {p : α → Prop}
--   (w : α) (h : p w) : Exists p
```

---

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

A proof of `∃ x : α, p x` is:

a pair `⟨w, h⟩`, with `w : α` and `h : p w`.

This pair is *dependent*: the type of its second component changes with the
value of the first one.

```lean4
example : ∃ n : Nat, n + 1 = 3 :=
  ⟨2, (rfl : 2 + 1 = 3)⟩
```

---

### `∀` and `∃`, side by side

|               | `∀ x : α, p x` | `∃ x : α, p x` |
|---------------|----------------|----------------|
| dependent     | function       | pair           |
| term          | `fun x => h`   | `⟨w, h⟩`       |
| where         | `h : p x`      | `h : p w`      |
| not dependent | `p → q`        | `p ∧ q`        |

---

Conjunction `p ∧ q` is the special case of `∃` where `q` does not depend on the
proof of `p`, like `p → q` for `∀`:

```lean4
example {p q : Prop} : (p ∧ q) ↔ (∃ _ : p, q) :=
  Iff.intro
    (fun ⟨hp, hq⟩ => ⟨hp, hq⟩)
    (fun ⟨hp, hq⟩ => ⟨hp, hq⟩)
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

### 🧩 `∃` and `∨` [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvQjcDwFzwCoE8rAL5JTwCO68qgSYTwAKATgPZSFoBQ8H8AFIMBE8IAGnjEQ8QBREpfgEp4gFMJufQcOniF%2FIWRAy0AXnbwAzgzp1srIA%3D)

Prove that `∃` distributes over `∨`.

```lean
example {α : Type} {p q : α → Prop} :
    (∃ x, p x ∨ q x) ↔ (∃ x, p x) ∨ (∃ x, q x) :=
  sorry
```

---

### 🔓

<style scoped>
section { font-size: 30px; }
</style>

```lean4
example {α : Type} {p q : α → Prop} :
    (∃ x, p x ∨ q x) ↔ (∃ x, p x) ∨ (∃ x, q x) :=
  Iff.intro
    (fun ⟨w, hpw_or_qw⟩ =>
      match hpw_or_qw with
      | Or.inl hpw => Or.inl ⟨w, hpw⟩
      | Or.inr hqw => Or.inr ⟨w, hqw⟩)
    (fun h =>
      match h with
      | Or.inl ⟨w, hpw⟩ => ⟨w, Or.inl hpw⟩
      | Or.inr ⟨w, hqw⟩ => ⟨w, Or.inr hqw⟩)
```

## Quantifiers and negation

### 🧩 [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEA7CwD6YAeBLAzsHqWAZkakdAIYA2Vqyw8A3oI3A8AXPACoCeADmAF8mvdvFaAkwngAFKBF5C2AKHgr4ACgA1gYCJ4GADTwRGAJTxAKYTxAAES6DGo%2BwC8y%2BDmhRuioA%3D%3D%3D)

Prove that "there is no `x` such that `p x`" means
"for every `x`, not `p x`".

```lean
theorem not_exists_iff_forall_not {α : Type} {p : α → Prop} :
    (¬∃ x, p x) ↔ ∀ x, ¬p x :=
  sorry
```

---

### 🔓

```lean4
theorem not_exists_iff_forall_not {α : Type} {p : α → Prop} :
    (¬∃ x, p x) ↔ ∀ x, ¬p x :=
  Iff.intro
    (fun hnot_ex => fun x => fun hpx => hnot_ex ⟨x, hpx⟩)
    (fun hall => fun ⟨w, hpw⟩ => hall w hpw)
```

---

### 🧩 [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEYAeBLAzsNB9AdhYWEAZrvlkdAIYA218A3oI3A8AXPACoCeADmAL4NureM0BJhPAAKUCNwEsAUPCXwAFABrAAETwkAGnhCkASnjjAwETa9ag6wC8i%2BGmhRO8oA%3D)

And the other way around: if not every `x` satisfies `p`,
is there an `x` that does not?

```lean
theorem exists_not_of_not_forall {α : Type} {p : α → Prop} :
    (¬∀ x, p x) → ∃ x, ¬p x :=
  sorry
```

---

### 🔓

Not constructively: knowing that `∀ x, p x` is absurd
does not tell us *which* `x` fails.

With classical logic (the law of excluded middle `Classical.em`), it works:

---

<style scoped>
section { font-size: 30px; }
</style>

```lean4
theorem exists_not_of_not_forall {α : Type} {p : α → Prop} :
    (¬∀ x, p x) → ∃ x, ¬p x :=
  fun hnot_all =>
    match Classical.em (∃ x, ¬p x) with
    | Or.inl hex => hex
    | Or.inr hnot_ex =>
      have hall : ∀ x, p x := fun x =>
        match Classical.em (p x) with
        | Or.inl hpx => hpx
        | Or.inr hnot_px => absurd ⟨x, hnot_px⟩ hnot_ex
      absurd hall hnot_all
```

---

### 🔓 Alternate proof [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEA7CwD6YAeBLAzsHqWAZkakdAIYA2Vqyw8A3oI3A8AXPACoCeADmAF8mvdvFaAkwngAFKBF5C2AKHgr4ACgA1gYCJ4GADTwRGAJTxAKYTxAAES6DGo%2BwC8y%2BAEkSAOiyJgs5yrVEAK6I8CD06BjwDgB88EEhkTFxwaG8ibFhKBHwgBfk%2BqkYgJfkxn7q8aHUVFGx5TkA7gYgvHWF1RU08HWpdSWKoJAwCOHhYFRYCIwiHDJyCvAadvCSU04q5Zlo4SIxpbAUwADGIPAAwlQUODhYB9TucIadWKClAD7wAPJQnohVTW1Nrw%2BXy8UFCWzaFAARjhAlAACZgrIiDZ0JGKPrgaD3TC4fCotAQUjhchQSoAciYrA4PH4Qkmogk0lk8nYpU01nyRlMkh0%2BUWkTYq2SIRRlWqpWGWVG42FiLQmHFqlUIAoADcwHL8agplYbPN%2BY5SkqRtg8ARiKQSZV8e5YMiTUbNWLyukkFkRmMEGoUeCTIogA%3D%3D%3D)

The raw proof uses excluded middle twice, each time to get rid of a double
negation. Let's make it a lemma:

```lean4
theorem not_not_elim {p : Prop} : ¬¬p → p :=
  fun hnot_not_p =>
    match Classical.em p with
    | Or.inl hp => hp
    | Or.inr hnot_p => absurd hnot_p hnot_not_p
```

---

With this lemma and `not_exists_iff_forall_not`, the proof becomes:

```lean4
theorem exists_not_of_not_forall' {α : Type} {p : α → Prop} :
    (¬∀ x, p x) → ∃ x, ¬p x :=
  fun hnot_all =>
    not_not_elim fun hnot_ex =>
      have hnot_not_p : ∀ x, ¬¬p x :=
        not_exists_iff_forall_not.mp hnot_ex
      hnot_all fun x => not_not_elim (hnot_not_p x)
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
