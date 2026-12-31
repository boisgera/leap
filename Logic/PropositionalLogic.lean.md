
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
      fun hnot_not_p => absurd hnot_p hnot_not_p
```

---

<!-- _class: title -->

Appendix
================================================================================

## Appendix - Laws of Propositional Logic

34 laws to prove, with explicit proof terms (no tactics)!

📖 Source: [List of classically valid argument forms][wp-laws], Wikipedia.

[wp-laws]: https://en.wikipedia.org/wiki/Propositional_logic#List_of_classically_valid_argument_forms

---

### Notations

| Wikipedia              | Lean      |
|------------------------|-----------|
| `a ⊨ b` ("therefore")  | `a → b`   |
| `a ⟚ b` ("equivalent") | `a ↔ b`   |

🏛️ marks the laws whose proof uses the law of excluded middle `Classical.em`.
The other ones are also valid in constructive logic.

## Appendix - Rules of Inference

<style scoped>
section { font-size: 26px; }
</style>

| Name | Law |
|------|-----|
| Modus Ponens | `(p → q) ∧ p → q` |
| Modus Tollens | `(p → q) ∧ ¬q → ¬p` |
| Hypothetical Syllogism | `(p → q) ∧ (q → r) → (p → r)` |
| Disjunctive Syllogism | `(p ∨ q) ∧ ¬p → q` |
| Constructive Dilemma | `(p → q) ∧ (r → s) ∧ (p ∨ r) → q ∨ s` |
| Destructive Dilemma | `(p → q) ∧ (r → s) ∧ (¬q ∨ ¬s) → ¬p ∨ ¬r` |
| Bidirectional Dilemma | `(p → q) ∧ (r → s) ∧ (p ∨ ¬s) → q ∨ ¬r` |
| Simplification | `p ∧ q → p` |
| Conjunction | `p → q → p ∧ q` |
| Addition | `p → p ∨ q` |

---

### 🧩 Modus Ponens [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEsIBMCuBnA%2BgBwgOzD3XgG9t4BHeALngAUoJsBfGgKHk%2FgApzAkwkoBKeIHIieP0o0AvB3jpoUAJ5sgA%3D%3D%3D)

If `p` then `q`; `p`; therefore `q`.

```lean
theorem modus_ponens {p q : Prop} :
    (p → q) ∧ p → q :=
  sorry
```

---

### 🔓 Modus Ponens [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEsIBMCuBnA%2BgBwgOzD3XgG9t4BHeALngAUoJsBfGgKHk%2FgApzAkwkoBKeIHIieP0o0AvB3gAzVHngh4UgHyzOIAIYA3MPEAX5CAqYIcnABpl2QJfk05ZuWnzOG2yA%3D%3D)


```lean4
theorem modus_ponens {p q : Prop} :
    (p → q) ∧ p → q :=
  fun h =>
    have ⟨hq_of_p, hp⟩ := h
    hq_of_p hp
```


---

### 🧩 Modus Tollens [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEsIBMCuBnA%2BsCAbXYAduvAN4AO8AjvAFzwAKUE5AvnQFDzfwAUlgJMJqASniByIngAamkMmVaAXi7x00KAE8OQA)

If `p` then `q`; not `q`; therefore not `p`.

```lean
theorem modus_tollens {p q : Prop} :
    (p → q) ∧ ¬q → ¬p :=
  sorry
```

---

### 🔓 Modus Tollens [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEsIBMCuBnA%2BsCAbXYAduvAN4AO8AjvAFzwAKUE5AvnQFDzfwAUlgJMJqASniByIngAamkMmVaAXi7wAZqkLwQ8BQD5l3EAEMAbmHiAL8hBVMEFZnIAaTYQjBMVQJfkdBZv2r1mpS6zq7ufFY2dpQg5MIcQA)


```lean4
theorem modus_tollens {p q : Prop} :
    (p → q) ∧ ¬q → ¬p :=
  fun h =>
    have ⟨hq_of_p, hnot_q⟩ := h
    fun hp => hnot_q (hq_of_p hp)
```


---

### 🧩 Hypothetical Syllogism [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEICeAHCozAJYGMCGANgPoDOSBBEA5liQgN4rwCO8U8AXPAApQQoBfTgCh4Y%2BAAomgJMIWASniByIkmtZUBbKnw1CjgF5R8EtChJhQA%3D)

If `p` then `q`; if `q` then `r`; therefore, if `p` then `r`.

```lean
theorem hypothetical_syllogism {p q r : Prop} :
    (p → q) ∧ (q → r) → (p → r) :=
  sorry
```

---

### 🔓 Hypothetical Syllogism [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEICeAHCozAJYGMCGANgPoDOSBBEA5liQgN4rwCO8U8AXPAApQQoBfTgCh4Y%2BAAomgJMIWASniByIkmtZUBbKnw1CjgF5R8AGYBXAHaJ4egHyGxIPADcw8QBfkIZkQhGiKADSIUF4%2BzICX5Jx6iHbG5ohMNoHBRKwSHklMIChywkA%3D%3D%3D)


```lean4
theorem hypothetical_syllogism {p q r : Prop} :
    (p → q) ∧ (q → r) → (p → r) :=
  fun h =>
    have ⟨hq_of_p, hr_of_q⟩ := h
    fun hp => hr_of_q (hq_of_p hp)
```


---

### 🧩 Disjunctive Syllogism [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEATAlgZwFYFcB2BjYyAbmAPqoCeANpRAOZoIDeADvAI7wBc8AClBMwC%2BXAFDxx8ABStAFETsAlPEDkRPAA1rQEmE7LgF4x8VNCjkRQA)

Either `p` or `q`, or both; not `p`; therefore `q`.

```lean
theorem disjunctive_syllogism {p q : Prop} :
    (p ∨ q) ∧ ¬p → q :=
  sorry
```

---

### 🔓 Disjunctive Syllogism [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEATAlgZwFYFcB2BjYyAbmAPqoCeANpRAOZoIDeADvAI7wBc8AClBMwC%2BXAFDxx8ABStAFETsAlPEDkRPAA1rQEmE7LgF4x8AGY54IeDoB8%2B8SACGxeIAvyEMxLQSbADQnsEYCWaAl%2BS6JlbwsDbAuKbOrlDu8ADuyKChAD7wAPJQAHTI2JQmrBbwNgBGqJhQiIXevv5pmTl5UCYcxSBsIkA)


```lean4
theorem disjunctive_syllogism {p q : Prop} :
    (p ∨ q) ∧ ¬p → q :=
  fun h =>
    have ⟨hp_or_q, hnot_p⟩ := h
    match hp_or_q with
    | Or.inl hp => absurd hp hnot_p
    | Or.inr hq => hq
```


---

### 🧩 Constructive Dilemma [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBjCA7AzsKBXRwCWAbmAPoAmeANnLAIbwDeADvAI7xTxrwBc8AClAiMAvjwBQ8SfAAUzQEmErAJTxA5EQyOCtMrWz4gCiJ2yhWwNduAXgmdoUAJ5igA)

If `p` then `q`; if `r` then `s`; `p` or `r`; therefore `q` or `s`.

```lean
theorem constructive_dilemma {p q r s : Prop} :
    (p → q) ∧ (r → s) ∧ (p ∨ r) → q ∨ s :=
  sorry
```

---

### 🔓 Constructive Dilemma [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBjCA7AzsKBXRwCWAbmAPoAmeANnLAIbwDeADvAI7xTxrwBc8AClAiMAvjwBQ8SfAAUzQEmErAJTxA5EQyOCtMrWz4gCiJ2yhWwNduAXgnwAZlhTwQ8cwD4rkkDSLxAF%2BQgWxCGtiRgAaBzQAoKgwkEYAqGIoQEvyHnMHN3haYERHWPjE%2BAB3PFAMgB94AHkoADo8FAoHZhcq2vrG6T9I4KbFcta6lA4QDhbqwY5OiMCCkb6gA%3D)


```lean4
theorem constructive_dilemma {p q r s : Prop} :
    (p → q) ∧ (r → s) ∧ (p ∨ r) → q ∨ s :=
  fun h =>
    have ⟨hq_of_p, hs_of_r, hp_or_r⟩ := h
    match hp_or_r with
    | Or.inl hp => Or.inl (hq_of_p hp)
    | Or.inr hr => Or.inr (hs_of_r hr)
```


---

### 🧩 Destructive Dilemma [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEATMBnYUCuBjYBLAbmAPqK4A2csAhvAN4AO8AjvFPCvAFzwAKUE9AL5cAUPHHwAFI0BJhMwCU8QOREUtnJSKVkgDUtAFETxtG%2BHO2MD2tpwC8Y9tCgBPEUA)

If `p` then `q`; if `r` then `s`; not `q` or not `s`; therefore not `p` or not `r`.

```lean
theorem destructive_dilemma {p q r s : Prop} :
    (p → q) ∧ (r → s) ∧ (¬q ∨ ¬s) → ¬p ∨ ¬r :=
  sorry
```

---

### 🔓 Destructive Dilemma [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEATMBnYUCuBjYBLAbmAPqK4A2csAhvAN4AO8AjvFPCvAFzwAKUE9AL5cAUPHHwAFI0BJhMwCU8QOREUtnJSKVkgDUtAFETxtG%2BHO2MD2tpwC8Y%2BADMMAO3gh41gHx3xIKoXiAF%2BQgTEQQ9kT0ADSuKKHhUNEgThDARCHQRMmpKICX5FzWrt7w1MBYbkkpaaFQmZUcAO64oEUAPvAA8lAAdLhOZK5Zae4eHd29%2FZKOLiCMngOVLJLBcRGu9PLyraM9TmwV2cPbvWyTzq5sc%2FtEHEuxYUR7UBsiQA)


```lean4
theorem destructive_dilemma {p q r s : Prop} :
    (p → q) ∧ (r → s) ∧ (¬q ∨ ¬s) → ¬p ∨ ¬r :=
  fun h =>
    have ⟨hq_of_p, hs_of_r, hnot_q_or_not_s⟩ := h
    match hnot_q_or_not_s with
    | Or.inl hnot_q => Or.inl (fun hp => hnot_q (hq_of_p hp))
    | Or.inr hnot_s => Or.inr (fun hr => hnot_s (hs_of_r hr))
```


---

### 🧩 Bidirectional Dilemma [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEAjAlgE2TAxsZEB2AhgDYD66RcsB8A3gA7wCO8U8AzvAFzwAKUEdAL5cAUPHHwAFA0BJhEwCU8QOREU1nLaKV0%2BIAoieABqN8Ocz37WnALxj20KAE8RQA%3D%3D)

If `p` then `q`; if `r` then `s`; `p` or not `s`; therefore `q` or not `r`.

```lean
theorem bidirectional_dilemma {p q r s : Prop} :
    (p → q) ∧ (r → s) ∧ (p ∨ ¬s) → q ∨ ¬r :=
  sorry
```

---

### 🔓 Bidirectional Dilemma [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEAjAlgE2TAxsZEB2AhgDYD66RcsB8A3gA7wCO8U8AzvAFzwAKUEdAL5cAUPHHwAFA0BJhEwCU8QOREU1nLaKV0%2BIAoieABqN8Ocz37WnALxj4AMwCueeCHiWAfDfEgCANzDxAC%2FIQRhIIWxI6ABpnNlDwqGiQOlCoEjwIYBI2QEvyLktnT3gqYEwXJJS0jKz4AHdkUEKAH3gAeSgAOmQ8ImcGd1aOrp7JYLiI3vkmgc68VhB0zI5%2BtpnWSQcnEFZ%2B%2BaqOEdiwkjmoeUmgA%3D)


```lean4
theorem bidirectional_dilemma {p q r s : Prop} :
    (p → q) ∧ (r → s) ∧ (p ∨ ¬s) → q ∨ ¬r :=
  fun h =>
    have ⟨hq_of_p, hs_of_r, hp_or_not_s⟩ := h
    match hp_or_not_s with
    | Or.inl hp => Or.inl (hq_of_p hp)
    | Or.inr hnot_s => Or.inr (fun hr => hnot_s (hs_of_r hr))
```


---

### 🧩 Simplification [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBnAlrADgG2QM2QYwENhkIA7eAbzXgEd4AueABSgjQF8GAoeX%2BawOREteICTCfgwC8PJNCgBPLkA%3D%3D%3D)

`p` and `q` are true; therefore `p` is true.

```lean
theorem simplification {p q : Prop} :
    p ∧ q → p :=
  sorry
```

---

### 🔓 Simplification [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBnAlrADgG2QM2QYwENhkIA7eAbzXgEd4AueABSgjQF8GAoeX%2BawOREteICTCfgwC8PeNgCu5EGgD6BUgBMldCQD54iles0A6DGGzAuQA%3D%3D)


```lean4
theorem simplification {p q : Prop} :
    p ∧ q → p :=
  fun hp_and_q => hp_and_q.left
```


---

### 🧩 Conjunction [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBjCA7AVgVxY4BLV8A3gA7wCO8AXPAApQTEC%2BVAUPO%2FKYEmE58PpgciJelALxt4AZ2hQAniyA%3D%3D)

`p` and `q` are true separately; therefore they are true conjointly.

```lean
theorem conjunction {p q : Prop} :
    p → q → p ∧ q :=
  sorry
```

---

### 🔓 Conjunction [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBjCA7AVgVxY4BLV8A3gA7wCO8AXPAApQTEC%2BVAUPO%2FKYEmE58PpgciJelALxt4AMyzwQpEBREA%2BeAEEUAEwB0uFMHoy5ZFkA%3D%3D)


```lean4
theorem conjunction {p q : Prop} :
    p → q → p ∧ q :=
  fun hp hq => And.intro hp hq
```


---

### 🧩 Addition [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBDAJsglsNEB28DeADvAI7wBc8AClBAQL7kBQ8L8RgSYRvyAURCeQLzN4AZ2hQAnoyA)

`p` is true; therefore `p` or `q` is true.

```lean
theorem addition {p q : Prop} :
    p → p ∨ q :=
  sorry
```

---

### 🔓 Addition [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBDAJsglsNEB28DeADvAI7wBc8AClBAQL7kBQ8L8RgSYRvyAURCeQLzN4AMwCuuEEX4A%2BeAHkoAOjTYANvEmMgA)


```lean4
theorem addition {p q : Prop} :
    p → p ∨ q :=
  fun hp => Or.inl hp
```


## Appendix - Composition and De Morgan

<style scoped>
section { font-size: 30px; }
</style>

| Name | Law |
|------|-----|
| Composition of Conjunction | `(p → q) ∧ (p → r) ↔ (p → q ∧ r)` |
| Composition of Disjunction 🏛️ | `(p → q) ∨ (p → r) ↔ (p → q ∨ r)` |
| De Morgan's Theorem (1) 🏛️ | `¬(p ∧ q) ↔ ¬p ∨ ¬q` |
| De Morgan's Theorem (2) | `¬(p ∨ q) ↔ ¬p ∧ ¬q` |

---

### 🧩 Composition of Conjunction [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBjCsAOEDOBLYWIDsB9CAM0OXwCsBXfRXA%2BAb1XgEd4p4AueABSgRUAXx4AoeJPgAKVoCTCdgEp4gciIZ8zssAphOvgKOaqMu4BeCfAzQoATzFA)

`p` implies `q` and `p` implies `r`: the same as `p` implies both.

```lean
theorem composition_of_conjunction {p q r : Prop} :
    (p → q) ∧ (p → r) ↔ (p → q ∧ r) :=
  sorry
```

---

### 🔓 Composition of Conjunction [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBjCsAOEDOBLYWIDsB9CAM0OXwCsBXfRXA%2BAb1XgEd4p4AueABSgRUAXx4AoeJPgAKVoCTCdgEp4gciIZ8zssAphOvgKOaqMu4BeCfACSJEgDos%2BYIPOTpJWvBAfWJgHzwAgvgAJnYOgjIgNgA2YCTAXsrSkVBYAOYg8SCoiorOMm74HvC%2BeZKBIfaOEKVSru5ZxX5JCdGxwLlSnfn13k2eWYo2KentuUA%3D)


```lean4
theorem composition_of_conjunction {p q r : Prop} :
    (p → q) ∧ (p → r) ↔ (p → q ∧ r) :=
  Iff.intro
    (fun h hp => And.intro (h.left hp) (h.right hp))
    (fun h =>
      And.intro
        (fun hp => (h hp).left)
        (fun hp => (h hp).right))
```


---

### 🧩 Composition of Disjunction 🏛️ [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBjCsAOEDOBLYWIDsB9CAM0IBMsMArAV30VwPgG9V4BHeKeALngAKUCKgC%2BfAFDxp8ABTtASYScAlPEAURHMXdVgFMJN8JVw1RVvALxT4GaFACeEoA%3D)

`p` implies `q` or `p` implies `r`: the same as `p` implies one of them.

```lean
theorem composition_of_disjunction {p q r : Prop} :
    (p → q) ∨ (p → r) ↔ (p → q ∨ r) :=
  sorry
```

---

### 🔓 Composition of Disjunction [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBjCsAOEDOBLYWIDsB9CAM0IBMsMArAV30VwPgG9V4BHeKeALngAKUCKgC%2BfAFDxp8ABTtASYScAlPEAURHMXdVgFMJN8JVw1RVvALxT4ASRIkAdFnzBhl6bJL14IL%2BzMA%2BVxlYAENgRG9vAHccEEDpAB94AHkoB3wAGy8OYjJfP2TUx0zZEGzSQnYQVGU4%2BESUtJ4QKByK%2BH8Cxrlm1srqmpk5D3wvdoDB6RCw7wBhdOCMbERg9Ls4eHZo0Fr6woyfMdrJ0PDRqvgt2ImZXbTM0rHOoqHPQkfSgeu6p%2Fwmng6Go4eO5Xu8TDsfk18BBgG0AXtisMDh1ggAjDC0KDkA4gaGw%2FoSIA%3D%3D)

<style scoped>
section { font-size: 26px; }
</style>


```lean4
theorem composition_of_disjunction {p q r : Prop} :
    (p → q) ∨ (p → r) ↔ (p → q ∨ r) :=
  Iff.intro
    (fun h hp =>
      match h with
      | Or.inl hq_of_p => Or.inl (hq_of_p hp)
      | Or.inr hr_of_p => Or.inr (hr_of_p hp))
    (fun h =>
      match Classical.em p with
      | Or.inl hp =>
        match h hp with
        | Or.inl hq => Or.inl (fun _ => hq)
        | Or.inr hr => Or.inr (fun _ => hr)
      | Or.inr hnot_p => Or.inl (fun hp => absurd hp hnot_p))
```


---

### 🧩 De Morgan's Theorem (1) 🏛️ [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEATMB9W0DmBDAdigjPAN4AO8AjvAFzwAKUEJAvtQFDwfwA1AFGYOREFAJTxAKYTcygCiJulKgF528AM7QoAT1ZA)

Not both: at least one of them is false.

```lean
theorem de_morgan_1 {p q : Prop} :
    ¬(p ∧ q) ↔ ¬p ∨ ¬q :=
  sorry
```

---

### 🔓 De Morgan's Theorem (1) [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEATMB9W0DmBDAdigjPAN4AO8AjvAFzwAKUEJAvtQFDwfwA1AFGYOREFAJTxAKYTcygCiJulKgF528AJIAzFQDoAljmANFHHioCuOeCBwRgKEilyIUlOQD59nWFmABjEPADCAGywAZyDNTyx%2FdTh4MgB3TVBXDgAfeAB5KC0cfzMyZyTODKyoeEMTM0cnMwsrGzsHUoBBHEQs3QhciqEhAtSi7RLzS2t4Z3TM7Ryh2p7OUuNTaesUaBQahpA6lob8uY53Lx8lm1X1ynjEvfg%2Biezq4byq49zbbfJ1fzAVYF7x4vurJUARstvZ3lBNBgQMAekA%3D%3D%3D)

<style scoped>
section { font-size: 30px; }
</style>


```lean4
theorem de_morgan_1 {p q : Prop} :
    ¬(p ∧ q) ↔ ¬p ∨ ¬q :=
  Iff.intro
    (fun hnot_p_and_q =>
      match Classical.em p with
      | Or.inl hp =>
        Or.inr (fun hq => hnot_p_and_q (And.intro hp hq))
      | Or.inr hnot_p => Or.inl hnot_p)
    (fun hnot_p_or_not_q hp_and_q =>
      match hnot_p_or_not_q with
      | Or.inl hnot_p => hnot_p hp_and_q.left
      | Or.inr hnot_q => hnot_q hp_and_q.right)
```


---

### 🧩 De Morgan's Theorem (2) [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEATMB9W0DmBDAdigTPAN4AO8AjvAFzwAKUEJAvtQFDwfwA1AFGYBREFAJTxAKYTcygciJulKgF528AM7QoAT1ZA)

Neither of them: both are false.

```lean
theorem de_morgan_2 {p q : Prop} :
    ¬(p ∨ q) ↔ ¬p ∧ ¬q :=
  sorry
```

---

### 🔓 De Morgan's Theorem (2) [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEATMB9W0DmBDAdigTPAN4AO8AjvAFzwAKUEJAvtQFDwfwA1AFGYBREFAJTxAKYTcygciJulKgF528AJIAzFQDoAljmANFHHioCuOeCBwRgKEimgpKcgHz7OAQRyItOvZ1%2FxDJmZkTmYWVjZ2lDwA8lBeADZBQkIuvgGmIA6OoZbWtlD2%2FrFeUGbkySlpxhlhebiIKLWUIBEFWanwsFjAAMYgQfmFAO6aoB0APvDF2okt8CHmuTb1jbnk6vFgKsBBE1Nx2qWZ89mL4SgrTepQmhggO5kpQA%3D)

<style scoped>
section { font-size: 30px; }
</style>


```lean4
theorem de_morgan_2 {p q : Prop} :
    ¬(p ∨ q) ↔ ¬p ∧ ¬q :=
  Iff.intro
    (fun hnot_p_or_q =>
      And.intro
        (fun hp => hnot_p_or_q (Or.inl hp))
        (fun hq => hnot_p_or_q (Or.inr hq)))
    (fun hnot_p_and_not_q hp_or_q =>
      match hp_or_q with
      | Or.inl hp => hnot_p_and_not_q.left hp
      | Or.inr hq => hnot_p_and_not_q.right hq)
```


## Appendix - Algebraic Laws

<style scoped>
section { font-size: 30px; }
</style>

| Name | Law |
|------|-----|
| Commutation (1) | `p ∨ q ↔ q ∨ p` |
| Commutation (2) | `p ∧ q ↔ q ∧ p` |
| Commutation (3) | `(p ↔ q) ↔ (q ↔ p)` |
| Association (1) | `p ∨ (q ∨ r) ↔ (p ∨ q) ∨ r` |
| Association (2) | `p ∧ (q ∧ r) ↔ (p ∧ q) ∧ r` |
| Distribution (1) | `p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r)` |
| Distribution (2) | `p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r)` |

---

### 🧩 Commutation (1) [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBjCtYFdgENgEsIDsB9ARngG8AHeAR3gC54AFKCCgX3oCh4f4rAKIhrxAKYRDBVOgF5u8AM7QoAT05A)

The order does not matter in a disjunction.

```lean
theorem commutation_1 {p q : Prop} :
    p ∨ q ↔ q ∨ p :=
  sorry
```

---

### 🔓 Commutation (1) [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBjCtYFdgENgEsIDsB9ARngG8AHeAR3gC54AFKCCgX3oCh4f4rAKIhrxAKYRDBVOgF5u8AJIAzeQDoc%2BYCxk8AFPLT54ICoWiFakgHybesbIhAGjJ2gHccoKzwA%2B8APJQV%2BAA2DvAWvv6qUA4e8N5%2BAVEgZubhAcFJAJRWOnoG1MZQhFQWMTbAdnkFRfCu7ry8cRFBeaEp8ZF5MY0JIWHtzYZZQA%3D%3D%3D)

<style scoped>
section { font-size: 30px; }
</style>


```lean4
theorem commutation_1 {p q : Prop} :
    p ∨ q ↔ q ∨ p :=
  Iff.intro
    (fun hp_or_q =>
      match hp_or_q with
      | Or.inl hp => Or.inr hp
      | Or.inr hq => Or.inl hq)
    (fun hq_or_p =>
      match hq_or_p with
      | Or.inl hq => Or.inr hq
      | Or.inr hp => Or.inl hp)
```


---

### 🧩 Commutation (2) [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBjCtYFdgENgEsIDsB9AJngG8AHeAR3gC54AFKCCgX3oCh4f4rByIhrxAKYRDBVOgF5u8AM7QoAT05A)

The order does not matter in a conjunction.

```lean
theorem commutation_2 {p q : Prop} :
    p ∧ q ↔ q ∧ p :=
  sorry
```

---

### 🔓 Commutation (2) [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBjCtYFdgENgEsIDsB9AJngG8AHeAR3gC54AFKCCgX3oCh4f4rByIhrxAKYRDBVOgF5u8AJIAzeQDoc%2BYCxk8AFPLT54IeJIB88AIL4AJirUsDSqDgDmIYPYA2YecACUm%2BDp6BkamFtaq6hD2ji5uIEqe3n5AA%3D)


```lean4
theorem commutation_2 {p q : Prop} :
    p ∧ q ↔ q ∧ p :=
  Iff.intro
    (fun h => And.intro h.right h.left)
    (fun h => And.intro h.right h.left)
```


---

### 🧩 Commutation (3) [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBjCtYFdgENgEsIDsB9AZngG8AHeAR3gC54AFKCCgX3oCh4f4AKKoBTCGgEp4wvrWEUxdALzd4AZ2hQAnpyA%3D%3D%3D)

The order does not matter in an equivalence.

```lean
theorem commutation_3 {p q : Prop} :
    (p ↔ q) ↔ (q ↔ p) :=
  sorry
```

---

### 🔓 Commutation (3) [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBjCtYFdgENgEsIDsB9AZngG8AHeAR3gC54AFKCCgX3oCh4f4AKKoBTCGgEp4wvrWEUxdALzd4ASQBmKgHQ58wFop58VafPBDw5APmVrN2lifWwKUe45F7%2Bh46YtWNWnRAuTkFuQA%3D%3D)


```lean4
theorem commutation_3 {p q : Prop} :
    (p ↔ q) ↔ (q ↔ p) :=
  Iff.intro
    (fun h => Iff.intro h.mpr h.mp)
    (fun h => Iff.intro h.mpr h.mp)
```


---

### 🧩 Association (1) [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBDAzsiBjAlo4mIDsB9ARngG8AHeAR3ingC54AFKCCgX0YCh4%2F4qgCiJ4AClrCoASniAUwlFCa0iYwC8veGihQAntyA)

Parentheses do not matter in a chain of disjunctions.

```lean
theorem association_1 {p q r : Prop} :
    p ∨ (q ∨ r) ↔ (p ∨ q) ∨ r :=
  sorry
```

---

### 🔓 Association (1) [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBDAzsiBjAlo4mIDsB9ARngG8AHeAR3ingC54AFKCCgX0YCh4%2F4qgCiJ4AClrCoASniAUwlFCa0iYwC8veAEkAZloB0mfMDbq%2BIrQFd88EPBUA%2BE%2F1g50NmwHdMoR3wA%2B8AHkofXwAG2sqe0Dgg3CRIJDwkApJH3h%2FBIN6eJiw62ppKMy8nJD6EAK0jNzs4vKpWztosuspRzNLa0a052BXLs9vfn5qxNFipJTG5tiIqpmSuvzCpqXS2YrU4b8F%2Bum1pZApVKA%3D%3D)

<style scoped>
section { font-size: 26px; }
</style>


```lean4
theorem association_1 {p q r : Prop} :
    p ∨ (q ∨ r) ↔ (p ∨ q) ∨ r :=
  Iff.intro
    (fun h =>
      match h with
      | Or.inl hp => Or.inl (Or.inl hp)
      | Or.inr (Or.inl hq) => Or.inl (Or.inr hq)
      | Or.inr (Or.inr hr) => Or.inr hr)
    (fun h =>
      match h with
      | Or.inl (Or.inl hp) => Or.inl hp
      | Or.inl (Or.inr hq) => Or.inr (Or.inl hq)
      | Or.inr hr => Or.inr (Or.inr hr))
```


---

### 🧩 Association (2) [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBDAzsiBjAlo4mIDsB9AJngG8AHeAR3ingC54AFKCCgX0YCh4%2F4qgciJ4AClrCoASniAUwlFCa0iYwC8veGihQAntyA)

Parentheses do not matter in a chain of conjunctions.

```lean
theorem association_2 {p q r : Prop} :
    p ∧ (q ∧ r) ↔ (p ∧ q) ∧ r :=
  sorry
```

---

### 🔓 Association (2) [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBDAzsiBjAlo4mIDsB9AJngG8AHeAR3ingC54AFKCCgX0YCh4%2F4qgciJ4AClrCoASniAUwlFCa0iYwC8veAEkAZloB0mfMDbq%2BIrQFd88EPBUA%2BE%2FxCIAbmHiAL8hAUANJ5DUfiBQgJfkIarWjnweXr7W1CFBoZKOZpbWtg78Tq7uMd5BCUnhDCqR2dEF%2FoHWoSEpQA)

<style scoped>
section { font-size: 30px; }
</style>


```lean4
theorem association_2 {p q r : Prop} :
    p ∧ (q ∧ r) ↔ (p ∧ q) ∧ r :=
  Iff.intro
    (fun h =>
      have ⟨hp, ⟨hq, hr⟩⟩ := h
      ⟨⟨hp, hq⟩, hr⟩)
    (fun h =>
      have ⟨⟨hp, hq⟩, hr⟩ := h
      ⟨hp, ⟨hq, hr⟩⟩)
```


---

### 🧩 Distribution (1) [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEATAlgZ2FZAjArsZEAdgPoCM8A3gA7wCO8U8AXPAApQRUC%2BzAUPAPg1A5ETwAFPUAURAwCU8QCmE4kXTnSxyqHKYBefvFTQoAT15A%3D%3D)

Conjunction distributes over disjunction.

```lean
theorem distribution_1 {p q r : Prop} :
    p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) :=
  sorry
```

---

### 🔓 Distribution (1) [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEATAlgZ2FZAjArsZEAdgPoCM8A3gA7wCO8U8AXPAApQRUC%2BzAUPAPg1A5ETwAFPUAURAwCU8QCmE4kXTnSxyqHKYBefvACSAM0MA6ZIQwQ9AsYZyF4IeNoB81wSACGANzDxAF%2BQgVAA0jrTE0MRQgJfkzNqO7gKwnsAAxk4g4ZGMAO7IoInwAD7wAPJQZoQANmHOLmUV5jWBIWHRhSXllYwgjK4N3QFBob3RMu629o51hclpGfB5BYKCnY3VQ62Zsf0toV1NbR0D5ox7jjF1m%2FvrPTHjQA%3D)

<style scoped>
section { font-size: 30px; }
</style>


```lean4
theorem distribution_1 {p q r : Prop} :
    p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) :=
  Iff.intro
    (fun h =>
      have ⟨hp, hq_or_r⟩ := h
      match hq_or_r with
      | Or.inl hq => Or.inl ⟨hp, hq⟩
      | Or.inr hr => Or.inr ⟨hp, hr⟩)
    (fun h =>
      match h with
      | Or.inl ⟨hp, hq⟩ => ⟨hp, Or.inl hq⟩
      | Or.inr ⟨hp, hr⟩ => ⟨hp, Or.inr hr⟩)
```


---

### 🧩 Distribution (2) [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEATAlgZ2FZAjArsZEAdgPoBM8A3gA7wCO8U8AXPAApQRUC%2BzAUPAPg1AFETwAFPUDkRAwCU8QCmE4kXTnSxyqHKYBefvFTQoAT15A%3D%3D)

Disjunction distributes over conjunction.

```lean
theorem distribution_2 {p q r : Prop} :
    p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) :=
  sorry
```

---

### 🔓 Distribution (2) [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEATAlgZ2FZAjArsZEAdgPoBM8A3gA7wCO8U8AXPAApQRUC%2BzAUPAPg1AFETwAFPUDkRAwCU8QCmE4kXTnSxyqHKYBefvACSAM0MA6ZIQwQ9AsYZyF4IeNoB81wbACGwAMZOnAO7IoO4CAD7wAPJQZoQANo40rvCAF%2BTRsQkgVAA0UTHmmVSAl%2BSh8BHp5owpILS5IFBFzi6pFYSMNbmt7Q0y7rb2jk2lXr7%2B8EEhgoIRafnxibnEjcmthaUzxJ1zhcvNq4nrLXPttXmx3btnlakdjj28QA%3D)

<style scoped>
section { font-size: 30px; }
</style>


```lean4
theorem distribution_2 {p q r : Prop} :
    p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) :=
  Iff.intro
    (fun h =>
      match h with
      | Or.inl hp => ⟨Or.inl hp, Or.inl hp⟩
      | Or.inr ⟨hq, hr⟩ => ⟨Or.inr hq, Or.inr hr⟩)
    (fun h =>
      match h with
      | ⟨Or.inl hp, _⟩ => Or.inl hp
      | ⟨_, Or.inl hp⟩ => Or.inl hp
      | ⟨Or.inr hq, Or.inr hr⟩ => Or.inr ⟨hq, hr⟩)
```


## Appendix - Implication and Equivalence

<style scoped>
section { font-size: 30px; }
</style>

| Name | Law |
|------|-----|
| Double Negation 🏛️ | `p ↔ ¬¬p` |
| Transposition 🏛️ | `(p → q) ↔ (¬q → ¬p)` |
| Material Implication 🏛️ | `(p → q) ↔ ¬p ∨ q` |
| Material Equivalence (1) | `(p ↔ q) ↔ (p → q) ∧ (q → p)` |
| Material Equivalence (2) 🏛️ | `(p ↔ q) ↔ (p ∧ q) ∨ (¬p ∧ ¬q)` |
| Material Equivalence (3) 🏛️ | `(p ↔ q) ↔ (p ∨ ¬q) ∧ (¬p ∨ q)` |
| Exportation | `(p ∧ q → r) → (p → (q → r))` |
| Importation | `(p → (q → r)) → (p ∧ q → r)` |

---

### 🧩 Double Negation 🏛️ [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEATCBXARgGzAfQHZgHMBDYASwl3gG8AHeALngAUoIaBfBgKHl%2FjsAphPAA1wuvQC8PeAGdoUAJ5cgA%3D)

`p` is equivalent to the negation of not `p`.

```lean
theorem double_negation {p : Prop} :
    p ↔ ¬¬p :=
  sorry
```

---

### 🔓 Double Negation [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEATCBXARgGzAfQHZgHMBDYASwl3gG8AHeALngAUoIaBfBgKHl%2FjsAphPAA1wuvQC8PeAEkAZnIB0pXMFbTeACjkpKIOiFwRg2OhIB88Q8dNWaASg3xtuq0ZPvbFp71gkAxiDwAMIYRADO4aT%2BRBiKcPzwAO6koD7wAD7wAPJQyrgYdvAWdulZuflQbjZmlkRo4ShQiNUmBp6eDlxAA%3D)


```lean4
theorem double_negation {p : Prop} :
    p ↔ ¬¬p :=
  Iff.intro
    (fun hp hnot_p => hnot_p hp)
    (fun hnot_not_p =>
      match Classical.em p with
      | Or.inl hp => hp
      | Or.inr hnot_p => absurd hnot_p hnot_not_p)
```


---

### 🧩 Transposition 🏛️ [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEwoEMB2BnADhdBLYuEq8A3pvAI7wBc8AClBJgL40BQ8n8AFOYEmElAJTxAKYQ8ANVQHjMw6gF4O8dNCgBPNkA%3D%3D)

If `p` then `q`: the same as if not `q` then not `p`.

```lean
theorem transposition {p q : Prop} :
    (p → q) ↔ (¬q → ¬p) :=
  sorry
```

---

### 🔓 Transposition [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEwoEMB2BnADhdBLYuEq8A3pvAI7wBc8AClBJgL40BQ8n8AFOYEmElAJTxAKYQ8ANVQHjMw6gF4O8AJIAzVQDpcqJBCWduqgK7EQFAPoRV58iFQRg5qiHLyAfPDsOnPM5eu2soL6PMam9o6Y%2FuYRPi7w7iGcsMjAAMYg8ADCADbI6HhpyDkacJTwAO74IEnwAD7wAPJQWqg5nlTuHbUNza1QnrGdHsgARuhGUAAmnuTcXpHRQ4PeFILBQA%3D%3D)


```lean4
theorem transposition {p q : Prop} :
    (p → q) ↔ (¬q → ¬p) :=
  Iff.intro
    (fun hq_of_p hnot_q hp => hnot_q (hq_of_p hp))
    (fun hnot_p_of_not_q hp =>
      match Classical.em q with
      | Or.inl hq => hq
      | Or.inr hnot_q => absurd hp (hnot_p_of_not_q hnot_q))
```


---

### 🧩 Material Implication 🏛️ [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEsCGwxQJZIDYH12wAct0BjFdCAO3gG8D4BHeALngAUoICBfFgKHiD4ACnqAkwkYBKeIBTCeABr6gCiJGLALwD4AZ2hQAnnyA%3D%3D%3D)

If `p` then `q`: the same as not `p` or `q`.

```lean
theorem material_implication {p q : Prop} :
    (p → q) ↔ ¬p ∨ q :=
  sorry
```

---

### 🔓 Material Implication [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEsCGwxQJZIDYH12wAct0BjFdCAO3gG8D4BHeALngAUoICBfFgKHiD4ACnqAkwkYBKeIBTCeABr6gCiJGLALwD4ASQBmOgHTpKwTpsHCdAV2ogGOCDpz01APjNDkwEiHgBhLEgAzoGk2Ppw8PQA7uig7oIAPvAA8lCGlFjwIM4uKWlGUCK29o702ZLx8Emp6YUglBDATvCueemZ9Y1OFUIiVjYNTQT2UDhM2S1uvYKe3lmDTiNj8DFx01VtRh0LOfBIAEaBllAAJlllO5XV%2BZR1TK22FUA%3D%3D)

<style scoped>
section { font-size: 30px; }
</style>


```lean4
theorem material_implication {p q : Prop} :
    (p → q) ↔ ¬p ∨ q :=
  Iff.intro
    (fun hq_of_p =>
      match Classical.em p with
      | Or.inl hp => Or.inr (hq_of_p hp)
      | Or.inr hnot_p => Or.inl hnot_p)
    (fun hnot_p_or_q hp =>
      match hnot_p_or_q with
      | Or.inl hnot_p => absurd hp hnot_p
      | Or.inr hq => hq)
```


---

### 🧩 Material Equivalence (1) [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEsCGwxQJZIDYH0wEcBXdAN2zADsBjMHARngG8AHefeALngAUoJmAvpwBQ8MfAAUrQCmEbAJTxZU%2BICTCefEDkRJPZrmCjgF5R8AM7QoAT2FA%3D%3D%3D)

An equivalence is an implication both ways.

```lean
theorem material_equivalence_1 {p q : Prop} :
    (p ↔ q) ↔ (p → q) ∧ (q → p) :=
  sorry
```

---

### 🔓 Material Equivalence (1) [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEsCGwxQJZIDYH0wEcBXdAN2zADsBjMHARngG8AHefeALngAUoJmAvpwBQ8MfAAUrQCmEbAJTxZU%2BICTCefEDkRJPZrmCjgF5R8AJIAzMwDp0FYH2NiJZwhXgh4BgHzwAghQAm1rZ8bpawrCBhzFByDpLOru5ephZBdhChWGBmwKEYAOYgwLFAA%3D)


```lean4
theorem material_equivalence_1 {p q : Prop} :
    (p ↔ q) ↔ (p → q) ∧ (q → p) :=
  Iff.intro
    (fun h => And.intro h.mp h.mpr)
    (fun h => Iff.intro h.left h.right)
```


---

### 🧩 Material Equivalence (2) 🏛️ [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEsCGwxQJZIDYH0wEcBXdAN2zADsBjMHAJngG8AHefeALngAUoJmAvpwBQ8MfAAUrQCmEbAJTxZU%2BIHIiefEAURJIA1rNdvwKOAXlHwAztCgBPYUA%3D%3D%3D)

`p` iff `q`: either both are true, or both are false.

```lean
theorem material_equivalence_2 {p q : Prop} :
    (p ↔ q) ↔ (p ∧ q) ∨ (¬p ∧ ¬q) :=
  sorry
```

---

### 🔓 Material Equivalence (2) [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEsCGwxQJZIDYH0wEcBXdAN2zADsBjMHAJngG8AHefeALngAUoJmAvpwBQ8MfAAUrQCmEbAJTxZU%2BIHIiefEAURJIA1rNdvwKOAXlHwAkgDNLAOnQVgfM2ImXCFeCHjGAfM%2FHIwFReAMJYSADOEehU2DZw8KwA7uig%2FmIAPvAA8lB2FFierL45efaFgBfkIMwANJ42sKzVgJfk6fBZuflQnhQQwDjFfuLDpV3wVb39tfBuHiDsJSCTA5IgDczd83LNcv6u7p7eQyOBwYcpaSPto%2BXj1XXzzUcW1vmOEJKz8DjPW58HP0WzF2Vw6ZQo3QmfQGD2W%2BCevjaYistns7yR4n2c0G8CQACMIoQoAATIo9aHAjEuL7zZ74wkkzzsJbQwy7IA%3D%3D)

<style scoped>
section { font-size: 26px; }
</style>


```lean4
theorem material_equivalence_2 {p q : Prop} :
    (p ↔ q) ↔ (p ∧ q) ∨ (¬p ∧ ¬q) :=
  Iff.intro
    (fun h =>
      match Classical.em p with
      | Or.inl hp => Or.inl ⟨hp, h.mp hp⟩
      | Or.inr hnot_p =>
        Or.inr ⟨hnot_p, fun hq => hnot_p (h.mpr hq)⟩)
    (fun h =>
      match h with
      | Or.inl ⟨hp, hq⟩ => Iff.intro (fun _ => hq) (fun _ => hp)
      | Or.inr ⟨hnot_p, hnot_q⟩ =>
        Iff.intro
          (fun hp => absurd hp hnot_p)
          (fun hq => absurd hq hnot_q))
```


---

### 🧩 Material Equivalence (3) 🏛️ [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEsCGwxQJZIDYH0wEcBXdAN2zADsBjMHAZngG8AHefeALngAUoJmAvpwBQ8MfAAUrQCmEbAJTxZU%2BIAoieABr8CwOREk9azVbOAXlHwAztCgBPYUA%3D%3D%3D)

`p` iff `q`: both (`p` or not `q`) and (not `p` or `q`).

```lean
theorem material_equivalence_3 {p q : Prop} :
    (p ↔ q) ↔ (p ∨ ¬q) ∧ (¬p ∨ q) :=
  sorry
```

---

### 🔓 Material Equivalence (3) [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEsCGwxQJZIDYH0wEcBXdAN2zADsBjMHAZngG8AHefeALngAUoJmAvpwBQ8MfAAUrQCmEbAJTxZU%2BIAoieABr8CwOREk9azVbOAXlHwAkgDNLAOnQVgfM2ImXCFeCHjGAfM%2FHIwFReAMJYSADOEehU2DZw8KwA7uig%2FmIAPvAA8lB2FFierL7wgBfkufmFIMwANDl59lCSIDawrNVygJfk6fBZFY2eFBDAOMV%2B4hNl%2FRRNru6e7CUgQyOsEi1tTSBacnXTVSujnXL%2Bcx6l1TjQOIf4dcvDo1dQOPid3uOTVrb2jhA9LjcHmqHwBARQwUGj2Yz1e8BSaUmkz6DQKUNWH3gSAARhFCFAACZFdGjMGZer5LaLHwLE5IwHzbag%2BngoJeS7XW7w1IgMm9Cn2KpjIp8lGUknUrG4%2FFEpkPEY7YRAA%3D)

<style scoped>
section { font-size: 22px; }
</style>


```lean4
theorem material_equivalence_3 {p q : Prop} :
    (p ↔ q) ↔ (p ∨ ¬q) ∧ (¬p ∨ q) :=
  Iff.intro
    (fun h =>
      match Classical.em p with
      | Or.inl hp => ⟨Or.inl hp, Or.inr (h.mp hp)⟩
      | Or.inr hnot_p =>
        ⟨Or.inr (fun hq => hnot_p (h.mpr hq)), Or.inl hnot_p⟩)
    (fun ⟨hp_or_not_q, hnot_p_or_q⟩ =>
      Iff.intro
        (fun hp =>
          match hnot_p_or_q with
          | Or.inl hnot_p => absurd hp hnot_p
          | Or.inr hq => hq)
        (fun hq =>
          match hp_or_not_q with
          | Or.inl hp => hp
          | Or.inr hnot_q => absurd hq hnot_q))
```


---

### 🧩 Exportation [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEYAeAHawCGwCWEB2A5PAN4rwCO8U8AXPAApQQoC%2BtAUPF%2FABRmDkRBXiAkwioBKEbzKielUVDESaAXk7wAztCgBPdkA)

If (`p` and `q`) then `r`; therefore, if `p` then (if `q` then `r`).

```lean
theorem exportation' {p q r : Prop} :
    (p ∧ q → r) → (p → (q → r)) :=
  sorry
```

---

### 🔓 Exportation [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEYAeAHawCGwCWEB2A5PAN4rwCO8U8AXPAApQQoC%2BtAUPF%2FABRmDkRBXiAkwioBKEbzKielUVDESaAXk7wAZgFc88EFAD6EdfpT6MeACb7KygHxquWnSDIgbt3QaMmzl67wBBSwA6bDxgJl1XcjF2IA%3D)


```lean4
theorem exportation' {p q r : Prop} :
    (p ∧ q → r) → (p → (q → r)) :=
  fun hr_of_p_and_q =>
    fun hp hq => hr_of_p_and_q (And.intro hp hq)
```


---

### 🧩 Importation [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBLWAHawCGxEQHYHJ4BvFeAR3ingC54AFKCFAXxoCh5P4AKUwJMIeFAVACUI%2BAN7xA5ETkJlcdQC8HeAGdoUAJ5sgA%3D)

If `p` then (if `q` then `r`); therefore, if (`p` and `q`) then `r`.

```lean
theorem importation' {p q r : Prop} :
    (p → (q → r)) → (p ∧ q → r) :=
  sorry
```

---

### 🔓 Importation [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBLWAHawCGxEQHYHJ4BvFeAR3ingC54AFKCFAXxoCh5P4AKUwJMIeFAVACUI%2BAN7xA5ETkJlcdQC8HeADMArrnggoAfQhq9KA0YpKAfKs6btIExlwATPeYs79h46dc6Hz1wA6ABswNWA%2FPUcXMkCoRABzEGA2IA)


```lean4
theorem importation' {p q r : Prop} :
    (p → (q → r)) → (p ∧ q → r) :=
  fun hr_of_p_of_q =>
    fun hp_and_q => hr_of_p_of_q hp_and_q.left hp_and_q.right
```


## Appendix - Idempotence and Contradiction

<style scoped>
section { font-size: 30px; }
</style>

| Name | Law |
|------|-----|
| Idempotence of Disjunction | `p ↔ p ∨ p` |
| Idempotence of Conjunction | `p ↔ p ∧ p` |
| Law of Excluded Middle 🏛️ | `p ∨ ¬p` |
| Law of Non-Contradiction | `¬(p ∧ ¬p)` |
| Explosion | `p ∧ ¬p → q` |

---

### 🧩 Idempotence of Disjunction [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBLAJnADhYYB2BjMA%2BhAGYHKIDOAVgK57CITbwDea8AXPAApQRoBfTgCh4Y%2BO0AphBPiAKIhkcAvKPgVoUAJ7CgA%3D%3D%3D)

`p` is true: the same as `p` or `p` is true.

```lean
theorem idempotence_of_disjunction {p : Prop} :
    p ↔ p ∨ p :=
  sorry
```

---

### 🔓 Idempotence of Disjunction [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBLAJnADhYYB2BjMA%2BhAGYHKIDOAVgK57CITbwDea8AXPAApQRoBfTgCh4Y%2BO0AphBPiAKIhkcAvKPgBJYsQB0ibMD4qxACmJ14IdooB88APJRt2ADZm0ASgPxjp80SgELlh5isACGwLggLr7%2B8ADuiKBB8AA%2BtvY6zubwVi5JqXYOUC7Z1ubuQA%3D%3D%3D)


```lean4
theorem idempotence_of_disjunction {p : Prop} :
    p ↔ p ∨ p :=
  Iff.intro
    (fun hp => Or.inl hp)
    (fun hp_or_p =>
      match hp_or_p with
      | Or.inl hp => hp
      | Or.inr hp => hp)
```


---

### 🧩 Idempotence of Conjunction [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBLAJnADhYYB2BjMA%2BhAGYG4TYBWArnsIhfAN5rwBc8AClBGgL7sAUPBHxWgFMIx8QOREUtgF5h8AM7QoAT0FA%3D)

`p` is true: the same as `p` and `p` is true.

```lean
theorem idempotence_of_conjunction {p : Prop} :
    p ↔ p ∧ p :=
  sorry
```

---

### 🔓 Idempotence of Conjunction [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBLAJnADhYYB2BjMA%2BhAGYG4TYBWArnsIhfAN5rwBc8AClBGgL7sAUPBHxWgFMIx8QOREUtgF5h8AJLFiAOkTZgPJSIAUxWvBCt5APngBBbMk3aeJ1qYCUe%2BIeOmCAQ1sEzS28%2FZAD1ABswYmA3IA%3D%3D)


```lean4
theorem idempotence_of_conjunction {p : Prop} :
    p ↔ p ∧ p :=
  Iff.intro
    (fun hp => And.intro hp hp)
    (fun hp_and_p => hp_and_p.left)
```


---

### 🧩 Law of Excluded Middle 🏛️ [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEYAeBjANgVwCZiwfVgEsss0x4BvAB3gC54AFKCKgXzoCh5v4bAKIngAamrQC8XeAGdoUAJ4cgA%3D)

`p` or not `p` is true (*tertium non datur*).

```lean
theorem excluded_middle {p : Prop} :
    p ∨ ¬p :=
  sorry
```

---

### 🔓 Law of Excluded Middle [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEYAeBjANgVwCZiwfVgEsss0x4BvAB3gC54AFKCKgXzoCh5v4bAKIngAamrQC8XeAGE0AQwDOcwihloAdHF4cgA%3D)

We take this one as given: `Classical.em` is provided by Lean, which derives it
from the axiom of choice.


```lean4
theorem excluded_middle {p : Prop} :
    p ∨ ¬p :=
  Classical.em p
```


---

### 🧩 Law of Non-Contradiction [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEA7CiD6BjFwoEMAmAlusASvAN4AO8AXPAApQSUC%2BtAUPF%2FADUAU1QOREvSgEpaAXk7wAztCgBPdkA%3D%3D)

`p` and not `p` cannot both be true.

```lean
theorem non_contradiction {p : Prop} :
    ¬(p ∧ ¬p) :=
  sorry
```

---

### 🔓 Law of Non-Contradiction [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEA7CiD6BjFwoEMAmAlusASvAN4AO8AXPAApQSUC%2BtAUPF%2FADUAU1QOREvSgEpaAXk7wAZgFdE8EJVQ5EeVMmCpqEgHzSuy1es0RtlAHRQCAcxDAlKtRq07LAGzAzg7IA%3D%3D%3D)


```lean4
theorem non_contradiction {p : Prop} :
    ¬(p ∧ ¬p) :=
  fun hp_and_not_p =>
    hp_and_not_p.right hp_and_not_p.left
```


---

### 🧩 Explosion [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEYAeAHANhAzgSwgO3gG8V4BHeALngAUoIUBfSgKHjfhMHIieAGpMCTCMpQC8reJmhQAnsyA)

`p` and not `p`; therefore `q`, whatever `q` is.

```lean
theorem explosion {p q : Prop} :
    p ∧ ¬p → q :=
  sorry
```

---

### 🔓 Explosion [▶️](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEYAeAHANhAzgSwgO3gG8V4BHeALngAUoIUBfSgKHjfhMHIieAGpMCTCMpQC8reADMArgRAoA%2BgEM8AEzl4IwOSWEA%2BMWwUAjTJKjL4sxSrUatAOjRhxwC%2FKWr1mlHajYA5iDAzEA%3D%3D%3D)


```lean4
theorem explosion {p q : Prop} :
    p ∧ ¬p → q :=
  fun hp_and_not_p =>
    absurd hp_and_not_p.left hp_and_not_p.right
```


## Sources

  - [Propositional logic (Wikipedia)](https://en.wikipedia.org/wiki/Propositional_logic)

  - [Logic and Proof: Propositional Logic in Lean](https://leanprover-community.github.io/logic_and_proof/propositional_logic_in_lean.html)
