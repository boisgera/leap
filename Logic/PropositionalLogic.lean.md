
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
  fun h => nomatch h -- no constructor, no case!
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

## Tactics

Proofs are becoming a bit complex at this stage.

It's probably a good moment to introduce *tactics*.

They are enabled with the `by` keyword.

---

Consider the proof sketch [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8BO8Bc8AKGA9lAL47wqAURPABTqDkRJgJTyAphLVWi4zZxi9gC88AEYBPAFDx4AZ0IYMkoA%3D)


```lean4
example {p q r : Prop} : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) := by
  sorry
```

---

Position your cursor just before the `sorry`, and you will get the state
of the proof in the infoview, with the list of assumptions and the goal.
Here, we see

```lean4
p q r : Prop
⊢ p ∨ q ∧ r ↔ (p ∨ q) ∧ (p ∨ r)
```

---

  - **assumptions:** `p`, `q` and `r` are (any) propositions,

  - **goal:** `p ∨ q ∧ r ↔ (p ∨ q) ∧ (p ∨ r)`.


---

If you happen to have a term of the goal type, your proof is over: just
use the tactic `exact` followed by this term:

---


```lean4
example {p q r : Prop} : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) := by
  exact Iff.intro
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

---

Yes, this is not very useful here... Note how `exact` is somehow the "inverse"
of the `by` keyword, much like `return` is the inverse of `do`.

---

Now, since our final goal has the structure `a ↔ b`,
we know that there it is sufficient to have proofs of `a → b` and `b → a`,
since we can then apply the theorem `Iff.intro` to these proofs.

---

We may ask Lean to reduce the current proof to the proof
of the two subgoals with the `apply` tactic. [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8BO8Bc8AKGA9lAL47wqAURPABTqDkRJgJTyAphLVWi4zZxi9gC88AEYBPAFDx4YKLDHwAkgDNlAOgCWAOwAuRKfADt8AM6EMGSdONmLkoA%3D%3D)


```lean4
example {p q r : Prop} : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) := by
  apply Iff.intro
  · sorry
  · sorry
```

---

Now the first `sorry` is associated to the proof

```lean4
p q r : Prop
⊢ p ∨ q ∧ r → (p ∨ q) ∧ (p ∨ r)
```

and the second one to:

```lean4
p q r : Prop
⊢ (p ∨ q) ∧ (p ∨ r) → p ∨ q ∧ r
```

---

Since here `Iff.intro` was actually the unique constructor of a known type,
we could even have used the `constructor` tactic instead:

```lean4
example {p q r : Prop} : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) := by
  constructor
  · sorry
  · sorry
```

---

Now in the first subproof the goal is a function.

We can transfer its input argument into our assumptions with `intro`
followed by the name that we want to give the assumption. [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8BO8Bc8AKGA9lAL47wqAURPABTqDkRJgJTyAphLVWi4zZxi9gC88AEYBPAFDx4YKLDHwAkgDNlAOgCWAOwAuRKfADt8bXsLwAFlAD6hDNdTWwWgCbWMB6QGc7GSdOMfDD8JIA%3D%3D%3D)

```lean4
example {p q r : Prop} : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) := by
  apply Iff.intro
  · intro hp_or_q_and_r
    sorry
  · sorry
```

---

The state of the first subgoal now is:

```lean4
p q r : Prop
hp_or_q_and_r : p ∨ q ∧ r
⊢ (p ∨ q) ∧ (p ∨ r)
```

Since the goal is an `And` which has a unique constructor, we can use the same
trick as before:

---


```lean4
example {p q r : Prop} : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) := by
  apply Iff.intro
  · intro hp_or_q_and_r
    apply And.intro
    · sorry
    · sorry
  · sorry
```


---

The new subproofs are:

```lean4
p q r : Prop
hp_or_q_and_r : p ∨ q ∧ r
⊢ p ∨ q
```

and

```lean4
p q r : Prop
hp_or_q_and_r : p ∨ q ∧ r
⊢ p ∨ r
```

---

In both cases we could do some pattern matching on the `Or` terms with `match`
but in this context we can also use the (similar) `cases` tactic. [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8BO8Bc8AKGA9lAL47wqAURPABTqDkRJgJTyAphLVWi4zZxi9gC88AEYBPAFDx4YKLDHwAkgDNlAOgCWAOwAuRKfADt8bXsLwAFlAD6hDNdTWwWgCbWMB6bPnwAgq81dfWlpYwBjMABnYEjLGzsHJ1d3eAB3DR0LTxCAHxMtGDj4QQA%2BeEi7DEkQ3PysC0dnNyxS8srqkPComLjbe0bkrHTM7Ok87UKrYrKKjCrR%2BHGteoHm6ba5juNZ%2BaA%3D%3D)


```lean4
example {p q r : Prop} : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) := by
  apply Iff.intro
  · intro hp_or_q_and_r
    apply And.intro
    · cases hp_or_q_and_r with
      | inl hp => sorry
      | inr hq_and_r => sorry
    · cases hp_or_q_and_r with
      | inl hp => sorry
      | inr hq_and_r => sorry
  · sorry
```

---

### ⚠️ `cases` is not `match`

The alternatives of `cases … with` look like `match` patterns,
but they are not as general. Each one is
  - a bare constructor name (`inl`, not `Or.inl`),
  - followed by plain names for its arguments.

---

### What `cases` does better

Both `match` and `cases` substitute the scrutinee in the goal and
in the assumptions that depend on it, but `cases` also

  - removes it from the context and
  - tags the new subgoals (with the constructor name).

---

### Full case analysis with `cases`

Using `cases … with` on the proofs of `∨`, and `have` with the anonymous
constructor on the proofs of `∧` (a single constructor). [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8BO8Bc8AKGA9lAL47wqAURPABTqDkRJgJTyAphLVWi4zZxi9gC88AEYBPAFDx4YKLDHwAkgDNlAOgCWAOwAuRKfADt8bXsLwAFlAD6hDNdTWwWgCbWMB6QGMwAZ2C%2BljZ2Dk6u7vAA7ho6Fp7wAD4mWjBB8IIAfPC%2BdhiS0tJJ2lgWjs5uWJnx0hZgAG4IgBfkpQA0lhiAl%2BQ4wqVhFdXZuflGyWZBtvZl4cH2HgWW9U1WEw5tyyGd3eMhU24z7vE%2B%2FoHrk1ExcfNFKWmZgxh58dcl6FXz3n4B27PnsQPXqSs6SyOQewyuyRKlRBQwkQA%3D%3D%3D)

---

```lean4
example {p q r : Prop} : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) := by
  apply Iff.intro
  · intro hp_or_q_and_r
    cases hp_or_q_and_r with
    | inl hp => sorry
    | inr hq_and_r =>
      have ⟨hq, hr⟩ := hq_and_r
      sorry
  · intro hp_or_q_and_p_or_r
    have ⟨hp_or_q, hp_or_r⟩ := hp_or_q_and_p_or_r
    cases hp_or_q with
    | inl hp => sorry
    | inr hq =>
      cases hp_or_r with
      | inl hp => sorry
      | inr hr => sorry
```

---

Consider the 5 subproofs with `sorry`.

---

Subproof 1 of 5:

```lean4
case mp.inl
p q r : Prop
hp : p
⊢ (p ∨ q) ∧ (p ∨ r)
```

---

Subproof 2 of 5:

```lean4
case mp.inr
p q r : Prop
hq_and_r : q ∧ r
hq : q
hr : r
⊢ (p ∨ q) ∧ (p ∨ r)
```

---

Subproof 3 of 5:

```lean4
case mpr.inl
p q r : Prop
hp_or_q_and_p_or_r : (p ∨ q) ∧ (p ∨ r)
hp_or_r : p ∨ r
hp : p
⊢ p ∨ q ∧ r
```

---

Subproof 4 of 5:

```lean4
case mpr.inr.inl
p q r : Prop
hp_or_q_and_p_or_r : (p ∨ q) ∧ (p ∨ r)
hq : q
hp : p
⊢ p ∨ q ∧ r
```

---

Subproof 5 of 5:

```lean4
case mpr.inr.inr
p q r : Prop
hp_or_q_and_p_or_r : (p ∨ q) ∧ (p ∨ r)
hq : q
hr : r
⊢ p ∨ q ∧ r
```

---

In each case it's now pretty easy to build an explicit term of the required
type. That would lead to:

---


```lean4
example {p q r : Prop} : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) := by
  apply Iff.intro
  · intro hp_or_q_and_r
    cases hp_or_q_and_r with
    | inl hp => exact ⟨Or.inl hp, Or.inl hp⟩
    | inr hq_and_r =>
      have ⟨hq, hr⟩ := hq_and_r
      exact ⟨Or.inr hq, Or.inr hr⟩
  · intro hp_or_q_and_p_or_r
    have ⟨hp_or_q, hp_or_r⟩ := hp_or_q_and_p_or_r
    cases hp_or_q with
    | inl hp => exact Or.inl hp
    | inr hq =>
      cases hp_or_r with
      | inl hp => exact Or.inl hp
      | inr hr => exact Or.inr ⟨hq, hr⟩
```

---

### `cases` without `with`

We can also simply write `cases hp_or_q_and_r`, without the `with` clause.
Lean still creates one subgoal per constructor of `Or`. [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8BO8Bc8AKGA9lAL47wqAURPABTqDkRJgJTyAphLVWi4zZxi9gC88AEYBPAFDx4YKLDHwAkgDNlAOgCWAOwAuRKfADt8bXsLwAFlAD6hDNdTWwWgCbWMB6bPnwAgq81dfWlpYwBjMABnYEjLGzsHJ1d3TxDjSLsMSRC0%2BAyMLNT0zOyjPJKJIA%3D%3D%3D)

```lean4
example {p q r : Prop} : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) := by
  apply Iff.intro
  · intro hp_or_q_and_r
    apply And.intro
    · cases hp_or_q_and_r
      · sorry
      · sorry
    · sorry
  · sorry
```

---

Lean picks the names of the new assumptions itself:

```lean4
case mp.left.inl
p q r : Prop
h✝ : p
⊢ p ∨ q
```

```lean4
case mp.left.inr
p q r : Prop
h✝ : q ∧ r
⊢ p ∨ q
```

---

The `✝` marks an *inaccessible* name: it shows up in the infoview,
but you cannot refer to it in your proof.

(The `case` tags record where each subgoal comes from:
`mp` from `Iff.intro`, `left` from `And.intro`, `inl` and `inr` from `cases`.)

---

### `rename_i`

The `rename_i` tactic names the inaccessible assumptions of the
current goal. [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8BO8Bc8AKGA9lAL47wqAURPABTqDkRJgJTyAphLVWi4zZxi9gC88AEYBPAFDx4YKLDHwAkgDNlAOgCWAOwAuRKfADt8bXsLwAFlAD6hDNdTWwWgCbWMB6bPnwAgq81dfWlpYwBjMABnYEjLGzsHJ1d3TxDjDGAtSGBrDTjUkPhIuwxJQtDMTOzcy0dnNw9ykOKMUtTjFraKzskgA)

---


```lean4
example {p q r : Prop} : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) := by
  apply Iff.intro
  · intro hp_or_q_and_r
    apply And.intro
    · cases hp_or_q_and_r
      · rename_i hp
        sorry
      · rename_i hq_and_r
        sorry
    · sorry
  · sorry
```

---

Now the assumptions can be used:

```lean4
case mp.left.inl
p q r : Prop
hp : p
⊢ p ∨ q
```

```lean4
case mp.left.inr
p q r : Prop
hq_and_r : q ∧ r
⊢ p ∨ q
```

---

### Full proof with `cases` and `rename_i`

Using `cases` without `with` and `rename_i` on the proofs of `∨`, and `have`
with the anonymous constructor on the proofs of `∧`. [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8BO8Bc8AKGA9lAL47wqAURPABTqDkRJgJTyAphLVWi4zZxi9gC88AEYBPAFDx4YKLDHwAkgDNlAOgCWAOwAuRKfADt8bXsLwAFlAD6hDNdTWwWgCbWMB6QGMwAZ2C%2BljZ2Dk6u7p5GmMBakMDWGkGR0qBgXjrwgBfkAPIYmlowQQA08Ln5hVaAl%2BSRxhgxcQmWjs5uHtLtlmAAbgiZFqglFhiVOML9Ya3J8KnpWWXaWP0l81qLwwbGpkRBtvbN4cH2be0W3b1Wuw6Dh%2B4jQjsh%2B243x95%2BAQ97NdGxEPGJVimMwyKwqUG%2BdV%2B%2FyaUx8%2FkCFxCr3atXqf0agI6HWBpTy2jBU1RUIxyOx4FmKywfQGlnWQA%3D%3D%3D)

---

```lean4
example {p q r : Prop} : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) := by
  apply Iff.intro
  · intro hp_or_q_and_r
    cases hp_or_q_and_r
    · rename_i hp
      exact ⟨Or.inl hp, Or.inl hp⟩
    · rename_i hq_and_r
      have ⟨hq, hr⟩ := hq_and_r
      exact ⟨Or.inr hq, Or.inr hr⟩
  · intro hp_or_q_and_p_or_r
    have ⟨hp_or_q, hp_or_r⟩ := hp_or_q_and_p_or_r
    cases hp_or_q
    · rename_i hp
      exact Or.inl hp
    · rename_i hq
      cases hp_or_r
      · rename_i hp
        exact Or.inl hp
      · rename_i hr
        exact Or.inr ⟨hq, hr⟩
```

---

### `rcases`

The `rcases` tactic ("recursive cases") performs the case analysis
*and* destructures the new assumptions in a single step,
according to a pattern:

  - `|` separates the alternatives, one per constructor of `Or`,

  - `⟨hq, hr⟩` destructures the proof of `q ∧ r`
    (anonymous constructor notation).

---

With the pattern `hp | ⟨hq, hr⟩`, we get [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8BO8Bc8AKGA9lAL47wqAURPABTqDkRJgJTyAphLVWi4zZxi9gC88AEYBPAFDx4YKLDHwAkgDNlAOgCWAOwAuRKfADt8bXsLwAFlAD6hDNdTWwWgCbWMB6bPnwAgq81dfWlpYwwAYzAAZ2Aoyxs7BydXd3gAdw0dC3j4AB94QAvyC1QAGksMQEvyTxDjKLsMSRCa%2BDqMBura%2BsajFq6JIA%3D%3D%3D)

```lean4
example {p q r : Prop} : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) := by
  apply Iff.intro
  · intro hp_or_q_and_r
    apply And.intro
    · rcases hp_or_q_and_r with hp | ⟨hq, hr⟩
      · sorry
      · sorry
    · sorry
  · sorry
```

---

The subgoals are:

```lean4
case mp.left.inl
p q r : Prop
hp : p
⊢ p ∨ q
```

```lean4
case mp.left.inr
p q r : Prop
hq : q
hr : r
⊢ p ∨ q
```

---

### Full proof with `rcases`

A single `rcases` per assumption replaces the nested `cases` and `have`. [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8BO8Bc8AKGA9lAL47wqAURPABTqDkRJgJTyAphLVWi4zZxi9gC88AEYBPAFDx4YKLDHwAkgDNlAOgCWAOwAuRKfADt8bXsLwAFlAD6hDNdTWwWgCbWMB6RgDGYAM7AfpY2dg5Oru7wAO4aOhbB8AA%2B8IAX5BaoADSWGICX5J5G8KBg3jqpAPIYmlowwVkVVTVWedLSxkUl5ZXaWOl1XVo9uQbGpkTBtvaOzm4h9h4tmL4BQVYTYdPWs5ExcalWSZaZwQDkBxZDC23gHfXajVD5V8Wlt9XBj4XXL%2F33xx%2Ft3yqWDSR3OeSAA%3D)

Note that the second direction now has 4 subgoals instead of 3:
`rcases` splits both proofs of `∨`, even when `hp` alone would be enough.

---

```lean4
example {p q r : Prop} : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) := by
  apply Iff.intro
  · intro hp_or_q_and_r
    rcases hp_or_q_and_r with hp | ⟨hq, hr⟩
    · exact ⟨Or.inl hp, Or.inl hp⟩
    · exact ⟨Or.inr hq, Or.inr hr⟩
  · intro hp_or_q_and_p_or_r
    rcases hp_or_q_and_p_or_r with ⟨hp | hq, hp' | hr⟩
    · exact Or.inl hp
    · exact Or.inl hp
    · exact Or.inl hp'
    · exact Or.inr ⟨hq, hr⟩
```

---

### `rintro` = `intro` + `rcases`

`rintro pat` introduces an assumption and destructures it right away:
it is `intro h` followed by `rcases h with pat`.

---

For example, in our proof with `rcases`,

```lean
intro hp_or_q_and_r
rcases hp_or_q_and_r with hp | ⟨hq, hr⟩
```

becomes

```lean
rintro (hp | ⟨hq, hr⟩)
```

---

Note the parentheses: `rintro` can introduce several assumptions at once
(`rintro pat₁ pat₂ …`), so a pattern with a top-level `|` must be
parenthesized.

---

With `rintro`, `constructor` instead of `apply Iff.intro`, and `.inl` as a
shortcut for `Or.inl` (Lean infers the namespace from the expected type),
we end up with a rather short proof:

---


```lean4
example {p q r : Prop} : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) := by
  constructor
  · rintro (hp | ⟨hq, hr⟩)
    · exact ⟨.inl hp, .inl hp⟩
    · exact ⟨.inr hq, .inr hr⟩
  · rintro ⟨hp | hq, hp' | hr⟩
    · exact .inl hp
    · exact .inl hp
    · exact .inl hp'
    · exact .inr ⟨hq, hr⟩
```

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

---

Same theorem, proven with tactics:

```lean4
theorem de_morgan_2' {p q : Prop} : ¬ (p ∨ q) → ¬ p ∧ ¬ q := by
  intro hnot_p_or_q
  apply And.intro
  . rw [Not] at *
    intro hp
    apply hnot_p_or_q
    apply Or.inl
    exact hp
  . rw [Not] at *
    intro hq
    apply hnot_p_or_q
    apply Or.inr
    exact hq
```

---

```lean4
theorem de_morgan_1 {p q : Prop} : ¬ p ∧ ¬ q → ¬ (p ∨ q)  := by
  intro hnot_p_and_not_q
  have hnot_p := hnot_p_and_not_q.1
  have hnot_q := hnot_p_and_not_q.2
  have hp_or_not_p := Classical.em p
  cases hp_or_not_p with
  | inl hp =>
    have false := hnot_p hp
    apply false.elim
  | inr hnot_p' =>
    repeat rw [Not] at *
    intro hp_or_q
    cases hp_or_q with
    | inl hp => exact hnot_p hp
    | inr hq => exact hnot_q hq

#print de_morgan_1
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
