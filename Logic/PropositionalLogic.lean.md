
<!-- frontmatter: frontmatter.yaml -->


Propositional Logic
================================================================================

## Propositions as types

In Lean,

  - a proposition is a type (\*),
  - and its terms are its proofs.

<small>

(\*) Almost! Strictly speaking, `1 = 1` is a `Prop`, not a `Type` like `Nat`.
But `Prop` and `Type` are very similar: both are **sorts** (`Sort 0` and `Sort 1`).

</small>

---

  - Since `Nat : Type`, `42 : Nat` means \
    "`42` is a term of type `Nat`",

  - If `p : Prop`, `h : p` means \
    "`h` is a term of type `p`", \
    that is \
    "`h` is a **proof** of `p`".

So to prove `p`, build a term of type `p`. If Lean's type checker accepts it,
`p` holds.

## `True`

The `True` proposition is defined as:

```lean4
inductive True : Prop where
  | intro : True
```

```lean4
#print True
-- inductive True : Prop
-- number of parameters: 0
-- constructors:
-- True.intro : True
```

---

To prove the proposition `True`, use `True.intro`.


```lean4
#check (True.intro : True)
-- True.intro : True
```

Lean even has a theorem named after this result:

```lean4
#print trivial
-- theorem trivial : True :=
-- True.intro
```

---

So if instead of the low-level proof you want to use the theorem, be my guest!

```lean4
#check (trivial : True)
-- trivial : True
```


## `False`

The `False` proposition is even simpler:

```lean4
inductive False : Prop
```


```lean4
#print False
-- inductive False : Prop
-- number of parameters: 0
-- constructors:
```

It has no constructor!

---
### Consistency

If you manage to build a term of type `False` without additional hypotheses
or axioms, you have proven that Lean's logic is *inconsistent*.

## `And`

The conjunction operator `∧` is the notation for `And`:

```lean4
#print And
-- structure And (a b : Prop) : Prop
-- number of parameters: 2
-- fields:
--   And.left : a
--   And.right : b
-- constructor:
--   And.intro {a b : Prop} (left : a) (right : b) : a ∧ b
```

---
Let's  prove that the proposition `True ∧ True` holds,
something that we denote:

```lean
⊢ True ∧ True
```

We have to provide a term of type `And True True`.

---


### 🧩 Exercise ([▶️ Playground](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEwoFcwH0CGA7AJmpq8AXPACopjyDkRGRcQLwBQ88AztFAJ5A%3D%3D%3D))

```lean
theorem true_and_true : True ∧ True :=
  sorry
```

---

We don't have much of a choice here since `And` has a single constructor
named `intro`; to make a term in `And a b`, we have to provide a term of type
`a` and a term of type `b`. Here, since `a = b = True`, we can
use `True.intro`:

```lean4
theorem true_and_true : True ∧ True :=
  And.intro True.intro True.intro
```

---

### `theorem` is `def` for propositions

Both give a name to a term of a given type:


```lean4
def answer : Nat :=
  42

theorem true_and_true' : True ∧ True :=
  And.intro True.intro True.intro
```


---

With `theorem`, the type has to be a proposition, and the term is its proof:

```lean
theorem answer : Nat := 42
-- ❌ type of theorem `answer` is not a proposition
```

---

If we don't want to give a name to a theorem, we can use the keyword
`example` instead of `theorem`:

```lean4
example : True ∧ True :=
  And.intro True.intro True.intro
```

---

### 🧩 [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBDAdgEwPoGcwBsBm6EB2%2B8A3gA7wBc8AClBBQL7wAUIVtFAlDfFUDkRAJoBeAFDx4maFACe48WAAeiWBRxh%2BAFSgBXLcN0GxSNFlwEiF0jKjygA%3D%3D%3D)

Prove a more general version of this theorem, valid for any proposition `p`:

```lean
theorem and_self_of_self {p : Prop} (hp : p) : p ∧ p :=
  sorry
```

Then rederive our earlier result as a special case:

```lean
example : True ∧ True := and_self_of_self sorry
```

---

### 🔓

```lean4
theorem and_self_of_self {p : Prop} (hp : p) : p ∧ p :=
  And.intro hp hp

example : True ∧ True := and_self_of_self True.intro
```

---

Anything that produces a term whose type is a proposition is de facto a
theorem. Despite being given a constructor without the keyword
`theorem` or `example`, `And.intro` or `True.intro` are theorems:
given assumptions (optionally), they produce proofs of propositions.

## `Or`

The disjunction operator `∨` represents the `Or` type:

```lean4
#print Or
-- inductive Or : Prop → Prop → Prop
-- number of parameters: 2
-- constructors:
-- Or.inl : ∀ {a b : Prop}, a → a ∨ b
-- Or.inr : ∀ {a b : Prop}, b → a ∨ b
```

---

There are exactly two possible ways to prove `a ∨ b`:

  - either you have a proof `ha` of `a` and then you can use the first
    constructor `Or.inl` ("intro left"),

  - or you have a proof `hb` of `b` and then you can use the second
    constructor `Or.inr` ("intro right").

---

### 🧩 [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEAueAVATgVwYCiJWYYgLzwDOA9mmgJ4BQoksBeW8uAYmDCQceZbfWhwk8DlxzMepCtTrghTMd1ajOyotP40gA%3D%3D)

Prove these propositions with `Or.inl`, `Or.inr` and `True.intro`.
Careful: one of them cannot be proven! Which one, and why?

```lean
example : True ∨ True := sorry
example : True ∨ False := sorry
example : False ∨ True := sorry
example : False ∨ False := sorry
```

---

### 🔓

```lean4
example : True ∨ True :=
  Or.inl True.intro -- Or.inr True.intro also works

example : True ∨ False :=
  Or.inl True.intro

example : False ∨ True :=
  Or.inr True.intro

-- example : False ∨ False :=
--   sorry -- impossible: neither side has a proof!
```

## Implication

There is no new operator to denote implication in Lean: the operator `→` used
in function type is used, with actually the same meaning.

---

### 🧠 Think about it ...

With this "function semantics" a proof `p → q` is a function
from `p` to `q`, that is a function that given any proof of `p` can produce a
proof of `q`. This is exactly the meaning that we want!

---

### 🧩 [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8Bc8AKAnA9lAvmvCoEmExaAvAFDzwDOOWWAnlVaJLAsvAI5HY8hdKXKAKIj6Ua9RizYdocJCn7pBBIign8y%2FCSlTVaDJqyA)

Prove these implications.

```lean
example {p : Prop} : p → p :=
  sorry

example {p q : Prop} : p → p ∨ q :=
  sorry

example {p q : Prop} : p ∨ q → q ∨ p :=
  sorry
```

---

### 🔓

```lean4
example {p : Prop} : p → p :=
  -- the identity is a proof!
  fun hp => hp

example {p q : Prop} : p → p ∨ q :=
  fun hp => Or.inl hp

example {p q : Prop} : p ∨ q → q ∨ p :=
  fun hp_or_q =>
    match hp_or_q with
    | Or.inl hp => Or.inr hp
    | Or.inr hq => Or.inl hq
```

---

### 🧩 [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL6bwqDkRGvIEmEZ8gFERUYC8AUPPAM7664CerVqEiwEyJjgLFSFKrQAUKWqgCUmNh268BQA%3D)

Prove these implications.

```lean
example {p q : Prop} : p ∧ q → p ∨ q :=
  sorry

example {p q : Prop} : p ∧ q → (p → q) :=
  sorry
```

---

### 🔓

```lean4
example {p q : Prop} : p ∧ q → p ∨ q :=
  fun hp_and_q =>
    Or.inl hp_and_q.left -- or Or.inr hp_and_q.right

example {p q : Prop} : p ∧ q → (p → q) :=
  fun hp_and_q =>
    fun _ =>
      hp_and_q.right
```

---

### 🧩 [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8Bc8AKAnA9lAvmvCoEmE8AKlgK4KoC8AUPPAM45ZYCeDDoksCZEWx5C6AGJgYLBGRT0mrdlyA%3D%3D)

Prove these implications.

```lean
example {p : Prop} : p → True :=
  sorry

example {p : Prop} : False → p :=
  sorry
```

---

### 💡 New syntax: `nomatch`

`False` has no constructor: if `h : False`, a `match` on `h` has no case to
deal with. But a `match` without any case is a syntax error in Lean:

```lean
match h with
-- ❌ expected '|'
```

---

Use `nomatch` instead: it produces a term of any type.

```lean
nomatch h
```

---

### 🔓

Anything implies `True`:


```lean4
example {p : Prop} : p → True :=
  fun _ => True.intro
```


`False` implies anything:


```lean4
example {p : Prop} : False → p :=
  fun hf => nomatch hf -- no constructor, no case!
```

---

When we feel the need, we can use local variables with `have`
(we could have used `let`, but `have` is more appropriate for `Prop` terms
since it forgets the value of your term and remembers only its existence.)

---

### 🧩 [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEYAeAHawCGwCWEB28A3ivAI7xTwBc8AClBCgL7UBQ8H8AFCYOREZ8QEmEFAJRDuJYeWFQxVALzt4AZ2hQAnq1ahIMBNlhoomHPiIlylGvUYsqSjj3HTR4p%2FxezqijqqgbWIA%3D%3D%3D)

Prove these two theorems, using `have` for intermediate proofs if that helps.

```lean
theorem exportation {p q r : Prop} :
    (p ∧ q → r) → (p → q → r) :=
  sorry

theorem importation {p q r : Prop} :
    (p → q → r) → (p ∧ q → r) :=
  sorry
```

---

### 🔓

```lean4
theorem exportation {p q r : Prop} :
    (p ∧ q → r) → (p → q → r) :=
  fun hr_of_p_and_q =>
    fun hp hq =>
      have hp_and_q := And.intro hp hq
      hr_of_p_and_q hp_and_q
```

---

```lean4
theorem importation {p q r : Prop} :
    (p → q → r) → (p ∧ q → r) :=
  fun hr_of_p_of_q =>
    fun hp_and_q =>
      have hp := And.left hp_and_q
      have hq := And.right hp_and_q
      hr_of_p_of_q hp hq
```

---

Note that since we need all fields of the term `hp_and_q` in
`importation` we could have done some pattern matching instead:

```lean4
example {p q r : Prop} : (p → q → r) → (p ∧ q → r) :=
  fun hr_of_p_of_q =>
    fun hp_and_q =>
      match hp_and_q with
      | And.intro hp hq => hr_of_p_of_q hp hq
```

---

Since `And` is a structure, with a single constructor,
a term of this type can be built from the constructor arguments,
or here decomposed into these arguments,
using the anonymous constructor `⟨⟩` notation.

```lean4
example {p q r : Prop} : (p → q → r) → (p ∧ q → r) :=
  fun hr_of_p_of_q =>
    fun hp_and_q =>
      have ⟨hp, hq⟩ := hp_and_q
      hr_of_p_of_q hp hq
```

## Equivalence

Equivalence is denoted by the `↔` operator and corresponds to the following
`Prop`:

```lean4
#print Iff
-- structure Iff (a b : Prop) : Prop
-- number of parameters: 2
-- fields:
--   Iff.mp : a → b
--   Iff.mpr : b → a
-- constructor:
--   Iff.intro {a b : Prop} (mp : a → b) (mpr : b → a) : a ↔ b
```

---

To prove `p ↔ q` you need to provide to `Iff.intro`:

  - a proof of `p → q` (the *modus ponens*) and

  - a proof of `q → p` (the *reverse modus ponens*).

---

### 🧩 [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEYAeAHawCGwCWEB28A3ivAI7xTwBc8AClBCgL7UBQ8H8AFCYOREZ8QEmEFAJRDuJYeWFQxVALzt4AMwCuBEFAD6EZVpRaMeACZby8gHxKOajSRDmrnTiAwA3MPBAGjp8gvgAQRMAOmw8YAYve1JrF21dfUMTM2jkv1ZWUEgYBGxYNChMHHwiEnJKGnpGFio4nnFpUXEG%2FibZakUbdS8EvQNExzjbNN9UyziOVw9ozqDQgBswZWBRlNjnKfdPBzng4xCobABzEFXvdLNJ3p1%2B29TvL1jWZAwCpbKBSroGZmoJRriDqAFMIAW0gXIuvAAM7QKAAT1YQA%3D)

Prove this equivalence, using `importation` and `exportation`
(the playground already has their proofs).

```lean
example {p q r : Prop} : (p → q → r) ↔ (p ∧ q → r) :=
  sorry
```

---

### 🔓

```lean4
example {p q r : Prop} : (p → q → r) ↔ (p ∧ q → r) :=
  Iff.intro importation exportation
```

---

### 🧩 [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8BO8Bc8AKGA9lAL47wqAURPABTqDkRJgJTyAphLVWi4zZxi9gC8AKHjwAzoQwYAnsKA%3D)

Prove that `∨` distributes over `∧`.

```lean
example {p q r : Prop} : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) :=
  sorry
```

---

### 🔓

```lean4
example {p q r : Prop} : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) :=
  Iff.intro
    fun hp_or_q_and_r =>
      match hp_or_q_and_r with
      | Or.inl hp =>
        And.intro (Or.inl hp) (Or.inl hp)
      | Or.inr hq_and_r =>
        And.intro (Or.inr hq_and_r.left) (Or.inr hq_and_r.right)
    fun hp_or_q_and_p_or_r =>
      have hp_or_q := hp_or_q_and_p_or_r.left
      have hp_or_r := hp_or_q_and_p_or_r.right
      match hp_or_q with
      | Or.inl hp => Or.inl hp
      | Or.inr hq =>
        match hp_or_r with
        | Or.inl hp => Or.inl hp
        | Or.inr hr => Or.inr (And.intro hq hr)
```

---

Using the anonymous constructor notation `⟨ ⟩` to assemble and destructure,
we have the slightly terser:

---


```lean4
example {p q r : Prop} : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) :=
  Iff.intro
    fun hp_or_q_and_r =>
      match hp_or_q_and_r with
      | Or.inl hp => ⟨Or.inl hp, Or.inl hp⟩
      | Or.inr hq_and_r =>
        have ⟨hq, hr⟩ := hq_and_r
        ⟨Or.inr hq, Or.inr hr⟩
    fun hp_or_q_and_p_or_r =>
      have ⟨hp_or_q, hp_or_r⟩ := hp_or_q_and_p_or_r
      match hp_or_q with
      | Or.inl hp => Or.inl hp
      | Or.inr hq =>
        match hp_or_r with
        | Or.inl hp => Or.inl hp
        | Or.inr hr => Or.inr ⟨hq, hr⟩
```

## Growing Complexity

Proofs are becoming a bit complex at this stage!

Writing every proof term by hand quickly gets painful: to handle more complex
proofs, we will need new tools. In Lean, they are called **tactics**.

## Negation and Classical Logic

<!-- _class: title -->

---

### `False`


```lean4
#print False
-- inductive False : Prop
-- number of parameters: 0
-- constructors:
```

---
### Elimination of `False`:


You can make a term of `False` disappear with:


```lean4
#check False.elim
-- False.elim.{u} {C : Sort u} (h : False) : C
```


Here `C` can be any type or prop! This is the *ex falso quodlibet* principle
(or *principle of explosion*):

> from falsehood, anything (follows).

---

### 🧩 [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEAueAxMMDODBJhPADPALzwCMShAUPPBgPYBO9AnhUA%3D)

Prove that `False` implies `0 = 1`.

```lean
example : False → 0 = 1 :=
  sorry
```

---

### 🔓

```lean4
example : False → 0 = 1 :=
  False.elim
```


---

We have already seen another way to do it, with `nomatch`:


```lean4
example : False → 0 = 1 :=
  fun hf => nomatch hf
```


Both do the same thing: from `hf : False`, `False.elim hf` and `nomatch hf`
produce a term of any type.

---
### Negation

The negation `Not p` or `¬p` of a prop `p` is not a new construct.
Instead, it's defined as `p → False`:


```lean4
#print Not
-- def Not : Prop → Prop :=
-- fun a => a → False
```


Thus a proof of `¬p` is a proof that a proof of `p` would be absurd
(would generate an inconsistency).


---
### 🧩 Law of non-contradiction [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8Bc8AKAnA9lAvmvADUAUKg5EQlQCUaAvAFDzwDOOWWAno0A)

Prove that a proposition and its negation cannot both hold.

```lean
example {p : Prop} : ¬(p ∧ ¬p) :=
  sorry
```

---

### 🔓

```lean4
example {p : Prop} : ¬(p ∧ ¬p) :=
  fun hp_and_not_p =>
    have ⟨hp, hnot_p⟩ := hp_and_not_p
    hnot_p hp
```

---

### 🧩 `absurd` [▶️](https://live.lean-lang.org/#codez=CYUwZgBAtgng%2BgQwEYGcCuAnYEDeCIBcEAChgPYAOAvrkoRAMpkYAuEAbjQBQAWggQT0EASgi9AQQT0ANcPp0CAXgBQECCmYYYioA%3D%3D%3D)

What does the `absurd` function do?

```lean4
#check absurd
-- absurd.{v} {a : Prop} {b : Sort v} (h₁ : a) (h₂ : ¬a) : b
```

Provide your own implementation of it:

```lean
def my_absurd {a : Prop} {b : Sort v} (h₁ : a) (h₂ : ¬a) : b :=
  sorry
```

---

### 🔓

From a proof of `a` and a proof of `¬a` (a latent contradiction),
`absurd` produces a term of any type or proposition `b`:
the principle of explosion again!

```lean4
def my_absurd {a : Prop} {b : Sort v} (h₁ : a) (h₂ : ¬a) : b :=
  False.elim (h₂ h₁)
```

---
### 🧩 Double negation introduction [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8Bc8AKAnA9lAvmvCoEmE8ANeSqgLwBQ88AzjllgJ51A)

Prove that every proposition implies its double negation.

```lean
example {p : Prop} : p → ¬¬p :=
  sorry
```

---

### 🔓

```lean4
example {p : Prop} : p → ¬¬p :=
  fun hp =>
    fun hnot_p =>
      hnot_p hp
```

---

### 🧩 Double negation elimination [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8Bc8AKAnA9lAvmvADXEqBJhPCqgLwBQ88AzjllgJ51A)

Prove the converse: every proposition is implied by its double negation.

```lean
example {p : Prop} : ¬¬p → p :=
  sorry
```

---

### 🔓

Trick question: this cannot be proven with the principles of
(constructive) logic that we have used so far!

A proof of `¬¬p` only tells us that `p` cannot be refuted;
it proves that a proof of `¬p` is absurd.
But it does not provide a proof of `p`.

---

### Law of excluded middle


We need to assert the *law of excluded middle* as a new axiom: every proposition is either true or false.

```lean4
#check Classical.em
-- Classical.em (p : Prop) : p ∨ ¬p
```

---

### 🧩 Double neg. elimination (continued) [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8Bc8AKAnA9lAvmvADXEqBJhPCqgLwBQ88AzjllgJ51A)

Now prove it, using `Classical.em`.

```lean
example {p : Prop} : ¬¬p → p :=
  sorry
```

---

### 🔓

```lean4
example {p : Prop} : ¬¬p → p :=
  match (Classical.em p) with
  | Or.inl hp => fun _ => hp
  | Or.inr hnot_p =>
      fun hnot_not_p =>
        have false := hnot_not_p hnot_p
        false.elim
```

---

<!-- _class: title -->

Appendix
================================================================================

## Appendix - Negation

```lean4
example : 0 ≠ 1 := -- same as ¬ (0 = 1), same as 0 = 1 → False
  fun zero_eq_one =>
    nomatch zero_eq_one

theorem de_morgan_2 {p q : Prop} : ¬ (p ∨ q) → ¬ p ∧ ¬ q :=
  fun hnot_p_or_q =>
    And.intro
      (fun hp => hnot_p_or_q (Or.inl hp))
      (fun hq => hnot_p_or_q (Or.inr hq))
```

## Appendix - Rules of inference

```lean4
variable {p q r s: Prop}

theorem modus_ponens (hp : p) (hpq : p → q) : q :=
  hpq hp
```

---

```lean4
theorem modus_tollens (hpq : p → q) (hnot_q : ¬q) : ¬p :=
  fun hp => hnot_q (hpq hp)

theorem modus_tollens₁ (hpq : p → q) (hnot_q : ¬q) : ¬p :=
  fun hp => hp |> hpq |> hnot_q

theorem modus_tollens₂ (hpq : p → q) (hnot_q : ¬q) : ¬p :=
  hnot_q ∘ hpq

theorem modus_tollens₃ (hpq : p → q) (hnot_q : ¬q) : ¬p :=
  (· |> hpq |> hnot_q)
```

---

```lean4
#print And
-- structure And (a b : Prop) : Prop
-- number of parameters: 2
-- fields:
--   And.left : a
--   And.right : b
-- constructor:
--   And.intro {a b : Prop} (left : a) (right : b) : a ∧ b

#check And.elim
-- And.elim.{u_1} {a b : Prop} {α : Sort u_1} (f : a → b → α) (h : a ∧ b) : α
```

---

```lean4
theorem hypothetical_syllogism (hpqr : (p → q) ∧ (q → r)) : p → r :=
  (And.right hpqr) ∘ (And.left hpqr)

theorem hypothetical_syllogism₁ (hpqr : (p → q) ∧ (q → r)) : p → r :=
  hpqr.right ∘ hpqr.left

theorem hypothetical_syllogism₂ (hpqr : (p → q) ∧ (q → r)) : p → r :=
  hpqr.2 ∘ hpqr.1
```

---

```lean4
-- Structure destructuring
theorem hypothetical_syllogism₃ (hpqr : (p → q) ∧ (q → r)) : p → r :=
  have {left := hpq, right := hqr} := hpqr
  hqr ∘ hpq

-- Probably not a great idea here, but it works
theorem hypothetical_syllogism₄ (hpqr : (p → q) ∧ (q → r)) : p → r :=
  -- Shortcut for: have {left := left, right := right} := hpqr
  have {left, right} := hpqr
  right ∘ left

-- Unique constructor, dependant pair destructuring works
theorem hypothetical_syllogism₅ (hpqr : (p → q) ∧ (q → r)) : p → r :=
  have ⟨hpq, hqr⟩ := hpqr
  hqr ∘ hpq
```

---

```lean4
#check False.elim
-- False.elim.{u} {C : Sort u} (h : False) : C

#print False.elim
-- def False.elim.{u} : {C : Sort u} → False → C :=
-- fun {C} h => False.rec (fun x => C) h
--
-- About recursors: <https://lean-lang.org/doc/reference/latest/The-Type-System/Inductive-Types/#recursors>
```

---

```lean4
def explosion (hq_and_not_q : q ∧ ¬q) : p :=
  have ⟨hq, hnq⟩ := hq_and_not_q
  have false : False := hnq hq
  False.elim false
```

---

```lean4
-- "nomatch": See https://lean-lang.org/doc/reference/latest/Terms/Pattern-Matching/#Lean___Parser___Term___nomatch
def explosion₁ (hq_and_not_q : q ∧ ¬q) : p :=
  have ⟨hq, hnq⟩ := hq_and_not_q
  have false : False := hnq hq
  nomatch false
```

---

```lean4
#print Or
-- inductive Or : Prop → Prop → Prop
-- number of parameters: 2
-- constructors:
-- Or.inl : ∀ {a b : Prop}, a → a ∨ b
-- Or.inr : ∀ {a b : Prop}, b → a ∨ b
```

---

```lean4
theorem disjunctive_syllogism (h : (p ∨ q) ∧ ¬q) : p :=
  have ⟨hpq, hnq⟩ := h
  match hpq with
  | Or.inl hp => hp
  | Or.inr hq => explosion (And.intro hq hnq)

theorem disjunctive_syllogism₁ (h : (p ∨ q) ∧ ¬q) : p :=
  have ⟨hpq, hnq⟩ := h
  match hpq with
  | Or.inl hp => hp
  | Or.inr hq => explosion ⟨hq, hnq⟩
```

---

```lean4
#print Or.elim
-- theorem Or.elim : ∀ {a b c : Prop}, a ∨ b → (a → c) → (b → c) → c :=
-- fun {a b c} h left right =>
--   match h with
--   | Or.inl h => left h
--   | Or.inr h => right h

theorem disjunctive_syllogism₂ (h : (p ∨ q) ∧ ¬q) : p :=
  have ⟨hpq, hnq⟩ := h
  Or.elim hpq (.) (explosion ⟨·, hnq⟩)
```

---

```lean4
theorem constructive_dilemma (hpqr : (p → q) ∧ (r → s) ∧ (p ∨ r)) : q ∨ s :=
  have ⟨hpq, hrs, hpr⟩ := hpqr
  match hpr with
  | Or.inl hp => Or.inl (hpq hp)
  | Or.inr hr => Or.inr (hrs hr)

theorem destructive_dilemma (hpqrs : (p → q) ∧ (r → s) ∧ (¬q ∨ ¬s)) : ¬p ∨ ¬r :=
  have ⟨hpq, hrs, hqs⟩ := hpqrs
  match hqs with
  | Or.inl hnq => Or.inl (hnq ∘ hpq)
  | Or.inr hns => Or.inr (hns ∘ hrs)

theorem bidirectional_dilemma (hpqrs :(p → q) ∧ (r → s) ∧ (p ∨ ¬s)) : q ∨ ¬r :=
  have ⟨hpq, hrs, hps⟩ := hpqrs
  match hps with
  | Or.inl hp => Or.inl (hpq hp)
  | Or.inr hns => Or.inr (hns ∘ hrs)
```

---

```lean4
theorem simplification (hpq : (p ∨ q) ∧ ¬q) : p :=
  have ⟨hpq, hnq⟩ := hpq
  match hpq with
  | Or.inl hp => hp
  | Or.inr hq => explosion (And.intro hq hnq)

theorem conjunction (hp : p) (hq : q) : p ∧ q :=
  And.intro hp hq

theorem addition (hp : p) : p ∨ q :=
  Or.inl hp
```

---

```lean4
theorem composition_of_conjuction (hpqr: (p → q) ∧ (p → r)) : p → (q ∧ r) :=
  let ⟨hpq, hpr⟩ := hpqr
  fun hp => And.intro (hpq hp) (hpr hp)

theorem composition_of_disjunction (hpqr: (p → q) ∨ (p → r)) : p → (q ∨ r) :=
  match hpqr with
  | Or.inl hpq => fun hp => Or.inl (hpq hp)
  | Or.inr hpr => fun hp => Or.inr (hpr hp)
```

## Appendix - De Morgan's laws

```lean4
#check Iff
-- ⊢ Prop → Prop → Prop

#print Iff
-- structure Iff (a b : Prop) : Prop
-- number of parameters: 2
-- fields:
--   Iff.mp : a → b
--   Iff.mpr : b → a
-- constructor:
--   Iff.intro {a b : Prop} (mp : a → b) (mpr : b → a) : a ↔ b
```

---

```lean4
theorem de_morgan_theorem_1 : ¬(p ∨ q) ↔ ¬p ∧ ¬q :=
  Iff.intro
    (fun hnot_p_or_q =>
      And.intro
       (fun hp => hnot_p_or_q (Or.inl hp))
       (fun hq => hnot_p_or_q (Or.inr hq))
    )
    (fun hnot_p_and_not_q =>
      have ⟨hnot_p, hnot_q⟩ := hnot_p_and_not_q
      (fun hp_or_q =>
        match hp_or_q with
        | Or.inl hp => hnot_p hp
        | Or.inr hq => hnot_q hq
      )
    )
```

---

Let's code golf a little ...

```lean4
theorem de_morgan_theorem_1₁ : ¬(p ∨ q) ↔ ¬p ∧ ¬q :=
  ⟨
    fun hnot_p_or_q => ⟨
       fun hp => hnot_p_or_q (Or.inl hp),
       fun hq => hnot_p_or_q (Or.inr hq)
    ⟩,
    fun ⟨hnot_p, hnot_q⟩ =>
      fun
      | Or.inl hp => hnot_p hp
      | Or.inr hq => hnot_q hq
  ⟩
```

---

Split the result in two prior (local) theorems and use this to have
the `fun` keyword disappear into the context if we want; however
if we do that for the converse instance we cannot destructure the
argument.

---


```lean4
theorem de_morgan_theorem_1₂ : ¬(p ∨ q) ↔ ¬p ∧ ¬q :=
  have h₁ (hnot_p_or_q : ¬(p ∨ q)) : ¬p ∧ ¬q := ⟨
    fun hp => hnot_p_or_q (Or.inl hp),
    fun hq => hnot_p_or_q (Or.inr hq)
  ⟩
  have h₂ : ¬p ∧ ¬q → ¬(p ∨ q) := fun ⟨hnot_p, hnot_q⟩ =>
    fun
    | Or.inl hp => hnot_p hp
    | Or.inr hq => hnot_q hq
  ⟨h₁, h₂⟩
```

## Sources

  - [Propositional logic (Wikipedia)](https://en.wikipedia.org/wiki/Propositional_logic)

  - [Logic and Proof: Propositional Logic in Lean](https://leanprover-community.github.io/logic_and_proof/propositional_logic_in_lean.html)
