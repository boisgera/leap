
```lean4
import Mathlib.Data.Set.Basic
```

<!-- frontmatter: frontmatter.yaml -->


Tactics
================================================================================

## Contents

<style scoped>
section { font-size: 30px; }
</style>

1. [Tactic Mode: `by`](#tactic-mode-by)
2. [`exact`](#exact)
3. [`assumption`](#assumption)
4. [`intro`](#intro)
5. [`apply`](#apply)
6. [Constructors](#constructors): `constructor`, `left`, `right`, `exists`
7. [`refine`](#refine)
8. [Case Analysis](#case-analysis)
9. [`rintro`](#rintro)
10. [Automation](#automation)
11. [Summary](#summary)

**[Appendix](#appendix)**: [Basic Examples](#propositional-logic-basic-examples) · [Laws of Propositional Logic](#laws-of-propositional-logic) · [Predicate Logic](#predicate-logic)

## Tactic Mode: `by`

Writing every proof term by hand gets difficult when proofs become complex.

**Tactics** are tools that build these terms for us, step by step.

They are enabled with the `by` keyword.

[↩ Contents](#contents)

---

### Assumptions and goal [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL7wAUAFillAJRnnpap3XyDkRGpgLzwBGAngCh48AM75cuIUA)


```lean4
example {p q : Prop} (hp : p) (hq : q) : p ∧ q := by
  sorry
```


Position your cursor just before the `sorry`: the infoview displays the state of
the proof.

---

```lean4
p q : Prop
hp : p
hq : q
⊢ p ∧ q
```

  - Before `⊢`, the **assumptions**: what we have.

  - After `⊢`, the **goal**: what we want to prove.

Each tactic transforms this state.

The proof is over when there is no goal left.

---

### `sorry`

`sorry` is a tactic that closes any goal, by cheating!

Lean accepts the proof, with a warning: "declaration uses `sorry`".

It's very handy as a placeholder: write the structure of the proof first, then
replace the `sorry`s one by one.

## `exact`

If you have a term whose type is the goal, the proof is over: give this term to
`exact`. [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8Bc8AKAnA9lAvvABQAWK6UAlGvOQLzwBGAngFDzyhgDGALvGVasu0OEhQBHGtjyFS5WtVJT0E6hXiByIngqGLdp3B94gC%2FIyAGgETAl%2BSsgA%3D%3D%3D)


```lean4
example {p : Prop} (hp : p) : p := by
  exact hp

example {p q : Prop} (hp : p) (hq : q) : p ∧ q := by
  exact ⟨hp, hq⟩
```


[↩ Contents](#contents)

---

`by` and `exact` are inverses of each other:

  - `by` lets you use tactics where a term is expected,

  - `exact` lets you use a term where a tactic is expected.

So at any point of a tactic proof, you can go back to terms with `exact`.

## `assumption`

If the goal is one of the assumptions, `assumption` finds it for you.
No need to name it! [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL7wAUAFillAJRnnpap3WYC88ARgJ4BQ88MAGchAV2gAXAJb4AdvAC0C%2BADMpsgCZD4lXkA%3D%3D)


```lean4
example {p q : Prop} (hp : p) (hq : q) : p := by
  assumption -- finds hp
```


[↩ Contents](#contents)

---

`assumption` only looks for the *exact* goal, it doesn't reason:

```lean
example {p q : Prop} (hp : p) : p ∨ q := by
  assumption
-- ❌ Tactic `assumption` failed
```

There is a proof of `p` among the assumptions, but no proof of `p ∨ q`.

## `intro`

If the goal is an implication `p → q`, `intro hp` adds `hp : p` to the
assumptions; the new goal is `q`. [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8Bc8AKAnA9lAvmvCoEmExaAvPAEYCeAUPPAJYB2ALrvABYoC0fHinQpARUTFG8UGADG7IfSA%3D%3D%3D)


```lean4
example {p : Prop} : p → p := by
  intro hp -- hp : p ⊢ p
  exact hp
```


[↩ Contents](#contents)

---

### Why does it work?

A proof of `p → q` is a function: given any proof of `p`, it produces a proof of
`q`. So `intro hp` is the tactic version of `fun hp => …`:


```lean4
example {p : Prop} : p → p :=
  fun hp => hp
```


---

### Several assumptions at once [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL6bwqBJhGvJShgLzwBGAngFDzwCWAdgC4HwAFikHoAtGPiAiojLt4oMAGNeQqKyA)


```lean4
example {p q : Prop} : p → q → p := by
  intro hp hq -- ⊢ p
  exact hp
```


---

### Universal quantifier `∀` [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8Bc8ByYAu9BJhPAAoBOA9lAL7wAUAFmvIABE8AdgDTwosCUDz7nGi3gBqeAEZeqALzwARgE8AUPHgBLFtjKt4AWl3xARUSDqwsZJXxQYAMa56p0RO5KgA%3D%3D)

A proof of `∀ n, p n` is also a function! So `intro` introduces the variable:


```lean4
example {p : Nat → Prop} (h : ∀ n, p n) : ∀ n, p (n + 1) := by
  intro n -- ⊢ p (n + 1)
  exact h (n + 1)
```


---

### Negation [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL7wAUAFlOlioEmEaAlGeQHb4AuA%2BtfADWpMsvFBgC88AEYBPAFDx4ASxbsC8SvAC0G%2BICKieADEwMAM7A58UGADG7NWy7oKVNVAYygA%3D)

`¬p` is defined as `p → False`: to prove it, assume `p` with `intro`,
then prove `False`.


```lean4
example {p q : Prop} (hpq : p → q) (hnot_q : ¬q) : ¬p := by
  intro hp -- ⊢ False
  exact hnot_q (hpq hp)
```


---

### 🧩 [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL6bwqBJhPABQVoCU8l6GAvPAEYCeAUPPAM75cuHkA%3D%3D%3D)

Prove with `intro` and `exact`:

```lean
example {p q : Prop} : p → (p → q) → q := by
  sorry
```

---

### 🔓 [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL6bwqBJhPABQVoCU8l6GAvPAEYCeAUPPAJYA7AC4F4ACxST0AWhnxARURpe8UGADGwiVHSTuQA%3D%3D)


```lean4
example {p q : Prop} : p → (p → q) → q := by
  intro hp hpq -- ⊢ q
  exact hpq hp
```


## `apply`

If the goal is `q` and you have a proof `hpq : p → q`, `apply hpq` changes the
goal to `p`. [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL7wAUAFillAJRmXrXyBJhGnVowLzwBGAngCh48MFFh94DeAFpp8QEVE8KEPigwAYwAuk5UA%3D)


```lean4
example {p q : Prop} (hp : p) (hpq : p → q) : q := by
  apply hpq -- ⊢ p
  exact hp
```


[↩ Contents](#contents)

---

### Fill the hole `_` [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL7wAUAFillAJRmXrXyBJhGnVowLzwBGAngCh48MFFh94DeAH14AWjnxARUTwoQ%2BKDABjAC6S1QA%3D)

`hpq` is a function: give it a proof of `p`, and you get a proof of `q`.
This proof of `p` is missing, so leave a **hole** `_`:


```lean4
example {p q : Prop} (hp : p) (hpq : p → q) : q := by
  apply hpq _ -- ⊢ p
  exact hp
```


The hole becomes the new goal. `apply hpq` does the same thing: it adds the
missing holes for you.

---

### `apply` works backwards

`apply` starts from the **goal**, not from what you already know:

  - "I want `q`. I have a proof of `p → q`. So it is enough to prove `p`."

It replaces the goal with new ones; your assumptions are left untouched.

A proof with `apply` thus reads in reverse order: from the conclusion, back to
the assumptions.

---

### 🧩 Transitivity [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8BO8Bc8AKGA9lAL47wAUKgSYRoCU8tF6tGDTNmD2AvPAEYBPAFDx4AZ0IYMIoA%3D%3D)

Prove with `intro`, `apply` and `exact`:

```lean
example {p q r : Prop} : (p → q) → (q → r) → (p → r) := by
  sorry
```

---

### 🔓 [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8BO8Bc8AKGA9lAL47wAUKgSYRoCU8tF6tGDTNmD2AvPAEYBPAFDx4ASwB2AFyLwAFlHTzUWRfAC0G%2BICKiTKPhgosQQtViLFrbrQGjJhUsuXreqAdBgAxtMfCgA%3D)


```lean4
example {p q r : Prop} : (p → q) → (q → r) → (p → r) := by
  intro hpq hqr hp -- ⊢ r
  apply hqr        -- ⊢ q
  apply hpq        -- ⊢ p
  exact hp
```


---

### Universal quantifier `∀` [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8ByYAu8gSYTwAKATgPZQC%2B8AFABabyAARPAHYA08K7RaHAJSYAUPHH02XHkP50p3dO2EYAvPABGATzHwAluzyV4DXvAC05%2BICKiAe11gosLSYkWrt3g6cwXpkUA%3D%3D)

`apply` also uses a `∀`. Lean finds the right value of the variable:


```lean4
example {p q : Nat → Prop} (h : ∀ n, p n → q n) :
    (∀ n, p n) → (∀ n, q n) := by
  intro hp n -- ⊢ q n
  apply h    -- ⊢ p n
  apply hp
```


---

### Negation [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL7wAUAFlOlioEmEaAlGeQHb4AuA%2BtfADWpMsvFBgC88AEYBPAFDx4ASxbsC8SvI0BaTfEBFRPABiYGAGdgc%2BGCiwpatl3Ta9aC1ZtqqG%2BE%2F1QLoMABjdg8ZIA%3D%3D%3D)

`hnot_q : ¬q` is a proof of `q → False`. So if the goal is `False`,
`apply hnot_q` changes it to `q`:


```lean4
example {p q : Prop} (hpq : p → q) (hnot_q : ¬q) : ¬p := by
  intro hp     -- ⊢ False
  apply hnot_q -- ⊢ q
  apply hpq    -- ⊢ p
  exact hp
```


---

### 🧩 Double negation introduction [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8Bc8AKAnA9lAvmvCoEmE8ANeSqgLzwBGAngFDzwDOOWWLQA)

Prove with `intro`, `apply` and `exact`:

```lean
example {p : Prop} : p → ¬¬p := by
  sorry
```

---

### 🔓 [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8Bc8AKAnA9lAvmvCoEmE8ANeSqgLzwBGAngFDzwCWAdgC67wAWKfpxzcA%2BlFbwwUWIwEjxktqDABjbgMlA%3D)

`¬¬p` is `¬p → False`, so we can also introduce `hnot_p`:


```lean4
example {p : Prop} : p → ¬¬p := by
  intro hp hnot_p
  apply hnot_p
  exact hp
```


---

### Apply a theorem

Theorems work too: if the *conclusion* matches the goal, the *assumptions*
become the **subgoals**:


```lean4
#check And.intro
-- And.intro {a b : Prop}
--   (left : a)  -- subgoal 1
--   (right : b) -- subgoal 2
--   : a ∧ b     -- goal
```


No assumption, no subgoal: the proof is over!

---

### Several subgoals [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL7wAUAFillAJRnnpap3XyDkRGpgLzwBGAngCh48MFFj94AQQB2AEwB0ASxkAXAsPgB2%2BAFpd8QEVE8KJpGgwAY1XxKmnfqNoz8C9dupBQA%3D%3D)

`And.intro` has two assumptions, so there are two subgoals:


```lean4
example {p q : Prop} (hp : p) (hq : q) : p ∧ q := by
  apply And.intro
  · -- ⊢ p
    exact hp
  · -- ⊢ q
    exact hq
```


---

After `apply And.intro`, there are two goals:

```lean4
case left
p q : Prop
hp : p
hq : q
⊢ p
```

---

```lean4
case right
p q : Prop
hp : p
hq : q
⊢ q
```

---

### Do we need the dots?

No! Tactics work on the *first* goal; when it is closed, the next one becomes
the first: [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL7wAUAFillAJRnnpap3XyDkRGpgLzwBGAngCh48MFFj94AQQB2AEwB0ASxkAXAsPigwAY1XxKm7XoOpBQA%3D%3D)


```lean4
example {p q : Prop} (hp : p) (hq : q) : p ∧ q := by
  apply And.intro
  exact hp
  exact hq
```


---

But the dots `·` (type `\.`) are good practice. Each one *focuses* on a
single subgoal:

  - the infoview only displays this subgoal,

  - the structure of the proof is visible,

  - Lean complains at the right place if the subgoal is not closed
    at the end of the block.

---

### Do we need to deal with every subgoal?

Yes, but not immediately! If you forget some of them, Lean tells you what is
missing:

```lean
example {p q : Prop} (hp : p) (hq : q) : p ∧ q := by
  apply And.intro
  · exact hp
-- ❌ unsolved goals: case right ⊢ q
```

Add `· sorry` to postpone the second subgoal: the error becomes a mere warning.

---

### Provide some arguments

`apply` looks at the goal to guess the arguments of the theorem. But sometimes,
it's not enough. For example, to prove `a ≤ c` with:


```lean4
#check Nat.le_trans
-- Nat.le_trans {n m k : ℕ} : n ≤ m → m ≤ k → n ≤ k
```


the goal tells Lean that `n` is `a` and `k` is `c`. But what is the middle
point `m`?

---

Lean can't guess it. After `apply Nat.le_trans`, the goals are:

```lean4
⊢ a ≤ ?m
⊢ ?m ≤ c
⊢ Nat
```

`?m` is a *metavariable*: a value still to be found. And the last goal asks you
to provide it!

---

### Name the argument [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvM8BG8DG8Bc8ByYALgL7wAUAFmOrioCZEaAlORalrugxs7fFzgF40ATwBQ8eGCixh%2BIgDo4AfUIAnMADsAzuQiCm4%2BAHb4AWlPxARUSS%2BaQxNBgMheFVSGT5q2lsZ78R2dXNlEgA%3D)

You know that the middle point should be `b`. So tell it to Lean:


```lean4
example {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  apply Nat.le_trans (m := b)
  · -- ⊢ a ≤ b
    exact hab
  · -- ⊢ b ≤ c
    exact hbc
```


---

### Or give a proof [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvM8BG8DG8Bc8ByYALgL7wAUAFmOrioCZEaAlORalrugxs7fFzgF40ATwBQ8eGCixh%2BIgDo4AfUIAnMADsAzvCroAtPviAiojR9M4%2BKDAZCutqKA%3D%3D)

With `hab : a ≤ b` as the first proof, Lean deduces that `m` is `b`.
Only the second proof is left:


```lean4
example {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  apply Nat.le_trans hab -- ⊢ b ≤ c
  exact hbc
```


---

### Skip an argument: `_` [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvM8BG8DG8Bc8ByYALgL7wAUAFmOrioCZEaAlORalrugxs7fFzgF40ATwBQ8eGCixh%2BIgDo4AfUIAnMADsAzvCXxWWALSH4gIqJJfNOPigwGQvuqigA%3D%3D%3D)

What if you only have the second proof? Use a hole `_` for the first one.
It becomes a subgoal:


```lean4
example {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  apply Nat.le_trans _ hbc -- ⊢ a ≤ b
  exact hab
```


---

### Extreme case: give everything [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvM8BG8DG8Bc8ByYALgL7wAUAFmOrioCZEaAlORalrugxs7fFzgF40ATwBQ8eGCixh%2BIgDo4AfUIAnMADsAzvCrpWGUUA%3D)

Then there is no goal left. `apply` does the same thing as `exact`:


```lean4
example {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  apply Nat.le_trans hab hbc
```


So everything that you can do with `exact`, you can do with `apply`.
But `exact` is clearer: it says that the proof is over.

## Constructors

To prove `p ∧ q`, `p ∨ q`, `∃ n, p n`, etc., apply one of the constructors
of the type: `And.intro`, `Or.inl`, `Exists.intro`, etc.

This is so common that some tactics do it without having to name the constructor:

  - `constructor`, `left`, `right` and `exists`.

[↩ Contents](#contents)

---

### `constructor` [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL7wAUAFillAJRnnpap3XyDkRGpgLzwBGAngCh48AMb4AdgGcALrgCuomflzD4AdvigwS%2BJTWbtuhoKA%3D)

If the goal is a type with a **single constructor**, `constructor` applies it.
Here, it does the same thing as `apply And.intro`:


```lean4
example {p q : Prop} (hp : p) (hq : q) : p ∧ q := by
  constructor
  · exact hp
  · exact hq
```


---

### Equivalence [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL7wAUAFlOlioEmEaAlGeailuvVEzfICmEamALzwARgE8AUPHgBjfADsAzgBdcAVxnL8uKfADt8ALSH4gIqJ4dNLumgwm%2BJVS6DxswM7X4t%2ByygSgA%3D%3D%3D)

`Iff` also has a single constructor: prove one implication, then the other.


```lean4
example {p q : Prop} (hpq : p → q) (hqp : q → p) : p ↔ q := by
  constructor
  · -- ⊢ p → q
    exact hpq
  · -- ⊢ q → p
    exact hqp
```


---

### Why a *single* constructor?

Because there is no choice to make: there is only one way to build a proof.

  - Structures, such as `And` and `Iff`, always have a single constructor.
    They are the most common case.

  - But they are not the only one: `True` and `∃` are not structures, and they
    also have a single constructor.

  - `p ∨ q` has two: you have to choose!

---

### 🧩 [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8BO8Bc8AKGA9lAL7wAUAFirlAJQWXq6oNVa4YPYBQ8%2F8FIHIiCuhFccAXngAjAJ594AZ0IYMCoA%3D)

Prove with `constructor` and `exact`:

```lean
example {p q r : Prop} (hp : p) (hq : q) (hr : r) :
    p ∧ (q ∧ r) := by
  sorry
```

---

### 🔓 [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8BO8Bc8AKGA9lAL7wAUAFirlAJQWXq6oNVa4YPYBQ8%2F8FIHIiCuhFccAXngAjAJ594AY0IA7AM4AXDAFclmwhkUB2%2BKDD741E8rVbd%2Bw4v6nzlps%2Fivw7o0A)


```lean4
example {p q r : Prop} (hp : p) (hq : q) (hr : r) :
    p ∧ (q ∧ r) := by
  constructor
  · exact hp
  · constructor
    · exact hq
    · exact hr
```


---

### 🧩 All together [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8BO8Bc8AKGA9lAL47wAUKg5ERryBJhJgJQOUqPqMYvYC88AIwCeAKHjwAzoQwZRQA%3D%3D%3D)

Prove with `intro`, `apply`, `constructor` and `exact`:

```lean
example {p q r : Prop} : (p ∧ q → r) → (p → q → r) := by
  sorry
```

---

### 🔓 [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8BO8Bc8AKGA9lAL47wAUKg5ERryBJhJgJQOUqPqMYvYC88AIwCeAKHjwAlgDsALkXgALDAH1CAM2VRlYKQBNl6BSgWox8MFFhDFK9Zu16D8ALTP4gIqJ4NNGYDGhKQBnOQBXXxlCDDMAdvhQMHDFKBi48ESTESA%3D)


```lean4
example {p q r : Prop} : (p ∧ q → r) → (p → q → r) := by
  intro hr_of_p_and_q hp hq
  apply hr_of_p_and_q -- ⊢ p ∧ q
  constructor
  · exact hp
  · exact hq
```


---

### `left` and `right` [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL7wAUAFillAJSbwqAURGpgLzwBGAngFDzxgosLvADyuAHQBLAHYx4AWgXxARUQM%2B8UGADGAF3iUePLdDhIU6LHkIkKVBnWrxml9tw1wAZvqWr1%2FLT0DKB4gA)

Shortcuts for `apply Or.inl` and `apply Or.inr`:


```lean4
example {p q : Prop} (hp : p) : p ∨ q := by
  apply Or.inl -- ⊢ p
  exact hp

example {p q : Prop} (hp : p) : p ∨ q := by
  left -- ⊢ p
  exact hp
```


---

### ⚠️ Sufficient, not necessary

The subgoals are *sufficient* conditions: if you prove them, you are done.
But they may be harder to prove than the goal ... or even impossible!


```lean4
example {p q : Prop} (hq : q) : p ∨ q := by
  left  -- ⊢ p
  sorry -- 😱 stuck!
```


---

The goal `p ∨ q` was provable, but the new one is not:

```lean4
p q : Prop
hq : q
⊢ p
```

`left` was legal, but it was the wrong choice. Lean won't warn you!

When you are stuck, go back and try something else: here, `right`.

---

### `exists` [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEAuehgIngOyfAcmALgDQbwDU8AjPALzwDMSNARgJ4BQ88YUsz8AoiACWAZzzCAdIPR4ATgHt4AJngBaFfEBFREtIVqddvBkAzGK1ahIsBMjSZkuQsTKUa9REzYdQIsUtZA%3D)

To prove `∃ n, p n`, provide a witness `w`. The new goal is `p w`:


```lean4
example : ∃ n : Nat, n + 1 = 3 := by
  apply Exists.intro 2 -- ⊢ 2 + 1 = 3
  rfl
```


---

`exists` is a shortcut that also tries to prove the new goal. If it is simple
enough, you are done!


```lean4
example : ∃ n : Nat, n + 1 = 3 := by
  exists 2
```


In Mathlib, you will mostly see `use 2` instead: it is very similar, but you need
to import Mathlib.

## `refine`

`refine` is like `exact`, but the term may have holes `?_`.
Each hole becomes a new goal. [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL7wAUAFillAJRnnpap3XyDkRGpgLzwBGAngCh48XMABmASwB2CQBfklADTwA%2FAH1Al%2BTwAtNviAiojTD4oMAGMALvAaCgA%3D%3D)


```lean4
example {p q : Prop} (hp : p) (hq : q) : p ∧ q := by
  refine ⟨hp, ?_⟩ -- ⊢ q
  exact hq
```


[↩ Contents](#contents)

---

### `_` or `?_`?

  - `_` means "Lean, find this yourself",

  - `?_` means "I will prove this later": it is a new goal.

What if Lean can't fill a hole `_`?

  - With `apply`, it becomes a new goal, as if it were `?_`,

  - With `exact` and `refine`, this is an error.

---

So with `refine`, mark each new goal with `?_`: [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvM8BG8DG8Bc8ByYALgL7wAUAFmOrioCZEaAlORalrugxs7fFzgF40ATwBQ8eACdgAMwCWAOwQFCAOjgB9QpLAKAzvAD8G%2BKywBac%2FEBFRPHppx8UGAyFT1UUA)


```lean4
example {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  refine Nat.le_trans ?_ hbc -- ⊢ a ≤ b
  exact hab
```


With `_` instead, it fails:

```lean
  refine Nat.le_trans _ hbc
  -- ❌ don't know how to synthesize placeholder
```

---

### `refine` or `apply`? [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL7wAUAFillAJRmXrXyBJhGnVowLzwBGAngCh48MFFh94DeAFpp8QEVE8KEPigwAYwAuk5QLXQ4SFIxwFi9KkroUoJlK1Ts0mbvxW5gAMwCWAOwRSAPwA%2BjJyisrCalo6AkA%3D)

Both may leave some subgoals. But with `apply`, Lean finds out what is missing.
With `refine`, you have to show every hole:


```lean4
example {p q : Prop} (hp : p) (hpq : p → q) : q := by
  apply hpq -- ⊢ p
  exact hp

example {p q : Prop} (hp : p) (hpq : p → q) : q := by
  refine hpq ?_ -- ⊢ p
  exact hp
```


---

In return, the term can have any shape. With `⟨ ⟩`, give what you already know,
and only keep the interesting subgoals: [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8BO8Bc8AKGA9lAL7wAUAFirlAJQWXq6oNWpYvyBJhJg9gCh4w%2BCkDkRGngTOAXngAjAJ5DMwAGYBLAHYJAF%2BTUANPCZGA%2FAH1Al%2BTwAtDfiAiokwqwUWIuMcVoMAGMALp4CQA%3D%3D%3D)


```lean4
example {p q r : Prop} (hp : p) (hq : q) (hqr : q → r) :
    p ∧ q ∧ r := by
  refine ⟨hp, hq, ?_⟩ -- ⊢ r
  apply hqr
  exact hq
```


(`apply ⟨hp, hq, ?_⟩` fails: Lean does not know which type `⟨ ⟩` should build.)

---

You can also start with a function, and combine everything in a single step: [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL7wAUAFulqgJSbwqBJhA%2FIOREamAvPAEYCeAKHjxcwAGYBLAHYIxAVynxyKTgD54gC%2FJlAGngB%2BAPqBL8ngBaU%2FEBFRGiHxQYAMYAXJagFA%3D)


```lean4
example {p q : Prop} (hq : q) : p → p ∧ q := by
  refine fun hp => ⟨hp, ?_⟩ -- ⊢ q
  exact hq
```


Here, `refine` does the work of `intro`, `constructor` and `exact`.

---

To sum up:

  - Use `apply` when you know **which theorem** to use. \
    Lean deals with the arguments.

  - Use `refine` when you know **what the proof looks like**. \
    You write it, except for a few holes.

## Case Analysis

How do we use a **compound** assumption such as `h : p ∨ q` or
`h : p ∧ (q ∨ r)`?

Take it apart! `h` was built with a constructor: consider each possible one,
and get its arguments.

[↩ Contents](#contents)

---

  - `match`, as in term proofs,

  - `cases … with`, `cases` and `rename_i`,

  - `rcases` and `obtain`,

  - `exfalso` and `contradiction`, when there is no case at all,

  - `by_cases`, for excluded middle.

---

### `match`, again [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL7wAUAFpvCoBREaAlFenShgLzwBGAngFDzwIYAC4BjSpQDuAS2Hl%2B8AD7wA8rgB00gHYx45FGwB88ALQm9ragoG5pAc3LDr8UGFHCLC5Ws1bce9CNTc3J0LFRnOAAzJwEBV3cA3iA%3D%3D%3D)

As in a term proof, but with tactics:


```lean4
example {p q : Prop} (h : p ∨ q) : q ∨ p := by
  match h with
  | Or.inl hp => -- hp : p
    right
    exact hp
  | Or.inr hq => -- hq : q
    left
    exact hq
```


---

### Nested patterns [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8BO8Bc8AKGA9lAL7wAUAFjvCoOREF6gFESYCUrOAUPDxfWhxbl%2BGDtgC88AEYBPbvAhgALgGNq1AO4BLJZXkAfeIAvySlAA08APIYAdFoB2MeJVSBL8njiAfPJ5wAZko%2B8KBgKkrGphYurgYR5la2DliUGO5eQRhaAOaUgbzB4GFxUamcQA%3D)


```lean4
example {p q r : Prop} (h : p ∧ (q ∨ r)) :
    (p ∧ q) ∨ (p ∧ r) := by
  match h with
  | ⟨hp, Or.inl hq⟩ =>
    left
    exact ⟨hp, hq⟩
  | ⟨hp, Or.inr hr⟩ =>
    right
    exact ⟨hp, hr⟩
```


---

### `cases … with` [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL7wAUAFpvCoBREaAlFenShgLzwBGAngFDzwAxmADOwEfEoB3AJYAXcv3gAfeDIB2MSSjYA%2BeAFoD2qlCUDcMgObk55%2BKDCC52pao25J6PYePl0WKj2cABmdgICjs5evEA%3D%3D%3D)

Very similar! Just `inl` instead of `Or.inl`:


```lean4
example {p q : Prop} (h : p ∨ q) : q ∨ p := by
  cases h with
  | inl hp => -- hp : p
    right
    exact hp
  | inr hq => -- hq : q
    left
    exact hq
```


---

### Conjunctions, too [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL7wAUAFpvCoOREaAlFenShgLzwBGAngFDzwAxmADOwEfEoB3AJYAXcv3gAfeDIB2cgpJTl0bAHzxQYQXPiAL8j0AaHYEvyXkA%3D%3D%3D)

`And` has a single constructor `intro`, with two arguments: there is a single
case, and we get a proof of each side.


```lean4
example {p q : Prop} (h : p ∧ q) : q ∧ p := by
  cases h with
  | intro hp hq => exact ⟨hq, hp⟩
```


---

### `cases … with` or `match`?

As you like, they are very similar! Only the patterns differ a bit:

  - With `cases`, a constructor name and names for its arguments: `inl hp`.

  - With `match`, any pattern, even a nested one: `⟨hp, Or.inl hq⟩`.

---

### `cases` without `with`

Lean still creates one subgoal per constructor: [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL7wAUAFpvCoBREaAlFenShgLzwBGAngFDzwAxmADOwEfHL94Advi4AlgHNyAF2kDRIgK7RVC%2FADtpcuADN1AzSJ16DxoA%3D%3D%3D)


```lean4
example {p q : Prop} (h : p ∨ q) : q ∨ p := by
  cases h
  · right
    assumption
  · left
    assumption
```


---

But Lean picks the names of the new assumptions itself:

```lean4
case inl
p q : Prop
h✝ : p
⊢ q ∨ p
```

The `✝` marks an *inaccessible* name: `exact h✝` won't work!

(But `assumption` can find it, since it doesn't need any name.)

---

### `rename_i` [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL7wAUAFpvCoBREaAlFenShgLzwBGAngFDzwAxmADOwEfHL94Advi5gAO0jAA%2BgEtJUaQNzqA5uQAuO%2BKDCCjW6XIXKIazeVSm4AMxMCB5y5JdA%3D%3D)

It names the inaccessible assumptions:


```lean4
example {p q : Prop} (h : p ∨ q) : q ∨ p := by
  cases h
  · rename_i hp
    right
    exact hp
  · rename_i hq
    left
    exact hq
```


---

### `rcases` [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL7wAUAFpvCoBREaAlFenShgLzwBGAngFDzxcAYzABnYKPiUA7gEsALpXIoAPlNT94AdsGyA5uXmaBoMEPlSomnXABmRgSfDn1vIA)

`rcases h with pattern` also makes one subgoal per case, and the pattern names
the new assumptions. For `Or`, separate the cases with `|`:


```lean4
example {p q : Prop} (h : p ∨ q) : q ∨ p := by
  rcases h with hp | hq
  · right
    exact hp
  · left
    exact hq
```


---

For `And`, use the anonymous constructor `⟨ ⟩`: [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL7wAUAFpvCoOREaAlFenShgLzwBGAngFDzxcAYzABnYKPiUA7gEsALpUAX5OSgAaKakCX5P3igwQ%2BfBWoNqnUA%3D%3D)


```lean4
example {p q : Prop} (h : p ∧ q) : q ∧ p := by
  rcases h with ⟨hp, hq⟩
  exact ⟨hq, hp⟩
```


---

### `rcases` and `∃` [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8ByYAu8gSYTwAKATgPZQC%2B8AFABabyDARPAHYA08K78g5ERoOASmZsuPDpgC88AEYBPAFDx4ZAMZgAzsC3wmAdwCWeJoAvyCQyipAl%2BTwAtPf3XmvAUPYr4oI1rx7PVVAwdQIrVAA6OAAzPCUgA%3D%3D)

A proof of `∃ n, p n` is a (dependent) pair, so the pattern is the same as
for `And`. We get a witness `n` and a proof of `p n`:


```lean4
example {p q : Nat → Prop} (h : ∃ n, p n ∧ q n) : ∃ n, p n := by
  rcases h with ⟨n, hpq⟩ -- hpq : p n ∧ q n
  exists n
  exact hpq.left
```


---

### `rcases` is *recursive* [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8BO8Bc8AKGA9lAL7wAUAFjvCoBREF6g5ESYCUrN9mOAvPAEYBPAFDxMAYzABnYFPjUA7gEsALtUooAPvEAX5AH0ANPIyBL8ngBac%2FD00FCACaEAdgHIV8J8GD20o%2BAHb4OAAzFT8xUDBxdw0%2FQIwlAHNKMLEI8GjjYSA)

Patterns can be nested, to split everything in a single step:


```lean4
example {p q r : Prop} (h : p ∨ (q ∧ r)) : p ∨ r := by
  rcases h with hp | ⟨_, hr⟩ -- _ : we don't need q
  · left
    exact hp
  · right
    exact hr
```


---

### `obtain` [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL7wAUAFpvCoOREaAlFenShgLzwBGAngFDzx8nAC5gAlgDt4gC%2FJyUADTxyqQJfkmDuX7xQYAMbCZyxXJW8gA)

Same patterns as `rcases`, but written in the order of `have`:


```lean4
example {p q : Prop} (h : p ∧ q) : q ∧ p := by
  obtain ⟨hp, hq⟩ := h
  exact ⟨hq, hp⟩
```


It is mostly used when there is a single case.

---

### 🧩 [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8BO8Bc8AKGA9lAL7wAUAFjvCoOREF6gFESYCUrOAUPDxfWhxbl%2BGDtgC88AEYBPbvADOhDBjlA%3D%3D)

Prove with `rcases` or `cases`:

```lean
example {p q r : Prop} (h : p ∧ (q ∨ r)) :
    (p ∧ q) ∨ (p ∧ r) := by
  sorry
```

---

### 🔓 [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8BO8Bc8AKGA9lAL7wAUAFjvCoOREF6gFESYCUrOAUPDxfWhxbl%2BGDtgC88AEYBPbpgDGYAM7Bl8agHcAlgBdqgC%2FJKUADQb0AHw0ZAl%2BTyA7fDgAzXfJ6gwC3fCOnzdjyOGNoA5pRuvPCe3r7GZpS2nEA%3D%3D%3D)


```lean4
example {p q r : Prop} (h : p ∧ (q ∨ r)) :
    (p ∧ q) ∨ (p ∧ r) := by
  rcases h with ⟨hp, hq | hr⟩
  · left
    exact ⟨hp, hq⟩
  · right
    exact ⟨hp, hr⟩
```


---

### No case at all: `False` [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8Bc8AKAnA9lAvvABQAWAZmvAGJgwDOwAlJSqgLzwBGAngFDzwAxmAZ145XkA%3D%3D%3D)

`False` has no constructor, so there is no case to deal with. The proof is over,
whatever the goal is!


```lean4
example {p : Prop} (hf : False) : p := by
  cases hf
```


---

### `exfalso` [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL7wAUAFillAJRnkB2%2BALgPpXwA1tmamAvPABGATwBQ8eKABmYGAGd8k5fAC0q%2BICKieADE584BPhgosEfEYt2ajdqhHQYAMbML9oA%3D%3D%3D)

From falsehood, anything follows: whatever the goal is, `exfalso` replaces it
with `False`.


```lean4
example {p q : Prop} (hp : p) (hnot_p : ¬p) : q := by
  exfalso      -- ⊢ False
  apply hnot_p -- ⊢ p
  exact hp
```


---

### `contradiction` [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL7wAUAFillAJRnkB2%2BALgPpXwA1tmamAvPABGATwBQ8eAGN8DZrjAATAJZTmy2WLGhIsBMl55CJCgDNeAMTAwAzsDrUBw8ZJlyFKtRoZigA%3D)

It closes any goal when the assumptions are obviously contradictory:


```lean4
example {p q : Prop} (hp : p) (hnot_p : ¬p) : q := by
  contradiction

example {p : Prop} (hf : False) : p := by
  contradiction
```


---

### `by_cases` [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL7wAUAFpvCoEmEaAlGeQORUA1tDV6GAvPACMAngCh4goQH0AxmADOwOfHIosUMfADt8UGGkAXZcpTwAtKeNV147boPLWKsxadYOIoA%3D%3D)

The law of excluded middle, as a tactic: one case where `p` is true, one case
where it is false.


```lean4
example {p q : Prop} (h : p → q) (h' : ¬p → q) : q := by
  by_cases hp : p
  · exact h hp  -- hp : p
  · exact h' hp -- hp : ¬p
```


---

### 🧩 Double negation elimination [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8Bc8AKAnA9lAvvABQAWAdjgC4D6FNK6ANY1AJRrwMC88ARgJ4AoePADOOLFiFA%3D)

Prove with `by_cases`:

```lean
example {p : Prop} (hnot_not_p : ¬¬p) : p := by
  sorry
```

---

### 🔓 [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8Bc8AKAnA9lAvvABQAWAdjgC4D6FNK6ANY1AJRrwMC88ARgJ4AoeH37UAxmADOwKfBINOw%2BAHb4oMOMryoyteJxlKWMABMAllvOH4AWls6OLeGDKn5dWlWqLmuoA%3D%3D%3D)


```lean4
example {p : Prop} (hnot_not_p : ¬¬p) : p := by
  by_cases hp : p
  · exact hp
  · contradiction -- hp : ¬p and hnot_not_p : ¬¬p
```


## `rintro`

`rintro pattern` is `intro h` followed by `rcases h with pattern`.

So, instead of: [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL6bwqDkRGvIEmEVlKGAvPAEYCeAUPPAJYB2AFwLwAFl3i4AxmADOwGaPgB3HgJHxAF%2BQioAGlGpAl%2BTjQYSQM0jUe7UY4nocJCnRY8hElgpVa6epmbs4rj8QvgWuvpG3CZmFlaiUEZAA)


```lean4
example {p q : Prop} : p ∧ q → q ∧ p := by
  intro h
  rcases h with ⟨hp, hq⟩
  exact ⟨hq, hp⟩
```


[↩ Contents](#contents)

---

you can write:


```lean4
example {p q : Prop} : p ∧ q → q ∧ p := by
  rintro ⟨hp, hq⟩
  exact ⟨hq, hp⟩
```


---

### ⚠️ Parentheses [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL6bwqAURGvIEmEVlKGAvPAEYCeAUPPLgJYB2AFwLwAFAAsUAH3jjUASi7wA7T14BzcYKXdQYAMaDZUJargAzbd13hDs1ByA%3D)

`rintro` can introduce several assumptions at once (`rintro pat₁ pat₂ …`).
So a pattern with a top-level `|` must be parenthesized:


```lean4
example {p q : Prop} : p ∨ q → q ∨ p := by
  rintro (hp | hq)
  · right
    exact hp
  · left
    exact hq
```


---

### 🧩 Law of non-contradiction [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8Bc8AKAnA9lAvmvADUAUKg5EQlQCUaAvPAEYCeAUPPAM45ZbtA%3D)

Prove with `rintro`:

```lean
example {p : Prop} : ¬(p ∧ ¬p) := by
  sorry
```

---

### 🔓 [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8Bc8AKAnA9lAvmvADUAUKg5EQlQCUaAvPAEYCeAUPPFgJYB2ALrniAL8gAWUADTxRvHPwD6UQJfkHeGCiwW02QqirQYAMb9peoA)

A negation is an implication, so `rintro` works, too:


```lean4
example {p : Prop} : ¬(p ∧ ¬p) := by
  rintro ⟨hp, hnot_p⟩
  apply hnot_p
  exact hp
```


## Automation

When all the cases look alike, let Lean do the work for you!

  - `tac₁ <;> tac₂`: run a tactic on all the subgoals,

  - `first`: try several tactics,

  - `grind`: let Lean find the proof.

[↩ Contents](#contents)

---

### `<;>` [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL7wAUAFillAJRnnpap3XyDkRGpgLzwBGAngCh48AMb4AdgGcALrgCuomflzD4AdvhgpU%2BdBkBLSWs3bd%2BoxMGDQkWAmScseQiQpV4teozQtP7Jx4BNXFpOUVlXHgAHgBuAD4tHT0oQ2MgA%3D%3D)

`tac₁ <;> tac₂` runs `tac₁`, then `tac₂` on *every* subgoal that it produces:


```lean4
example {p q : Prop} (hp : p) (hq : q) : p ∧ q := by
  constructor
  · assumption
  · assumption

example {p q : Prop} (hp : p) (hq : q) : p ∧ q := by
  constructor <;> assumption
```


---

### `first` [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL7wAUAFulqgJSbwqAURGpgLzwBGAngFDzwAzAJa4AzgBc%2B8AD7w4A8QG54YUaICu0cUPwA7fgFoDgsEJiisu%2FAwL4B8OwymzcQgObklKtZqja98EbwAO74uADWogCEPEA%3D%3D%3D)

`first | tac₁ | tac₂` runs `tac₁`; if it fails, it undoes its effects and runs
`tac₂` instead.


```lean4
example {p q : Prop} (hq : q) : p ∨ q := by
  first
  | left; assumption  -- fails: no proof of p
  | right; assumption -- works!
```


Lean now makes (and fixes) the wrong choices for us!

---

### `<;>` and `first` [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL7wAUAFpvCoBREaAlFenShgLzwBGAngFDzxcAYzABnYKPiUA7gEsALpXIoAPlPQAeANwA%2BfvABms3KPn61cA%2FK3wxogK7R5s%2FADtzg2QHNy126IcnF3cgA%3D%3D)

In the first case, we need `right`; in the second one, `left`.
Let Lean find out:


```lean4
example {p q : Prop} (h : p ∨ q) : q ∨ p := by
  rcases h with hp | hq <;>
  first
  | left; assumption
  | right; assumption
```


---

### 🧩 Distribution [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8BO8Bc8AKGA9lAL44BQ8V8KgFETwAU6g5ESYCU8gKYSN1oesNeGDtgC88AEYBPSvADOhDBhlA%3D%3D%3D)

Now with everything that you have learned:

```lean
example {p q r : Prop} :
    p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) := by
  sorry
```

---

### 🔓 Without automation [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8BO8Bc8AKGA9lAL44BQ8V8KgFETwAU6g5ESYCU8gKYSN1oesNeGDtgC88AEYBPSvADGhAHYBnAC4YArnNWEMsgO2YAlovWFGACxQAfeIAvyC6gA08CxkCX5G1lVDoMNvsAOhMYVygXYMVQq3dveF9wALtIrEcIk1SPA2NTInsreFs0sIByQtcs6nj4PwDI6Kg4hP9VeHqwpprE1varEs7anoz85wrYoA)


```lean4
example {p q r : Prop} :
    p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) := by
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


---

### 🔓 With automation [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8BO8Bc8AKGA9lAL44BQ8V8KgFETwAU6g5ESYCU8gKYSN1oesNeGDtgC88AEYBPSvADGhAHYBnAC4YArnNWEMsgO2YAlovWFGACxQAfeIAvyC6gA08CxkCX5BwA8AbgB88kpqmtq68L5%2BslQAZkYYalHwtnDRqj7wYMrKGtCqRkqJthhGAOYWaRlZOVB5BVSGxaZE9lZJrs6uUADkbW7u4f6JsfGqhfApFZnZufmKY8VlFQoq6lo6WBGV0zWz5EA%3D)


```lean4
example {p q r : Prop} :
    p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) := by
  constructor
  · rintro (hp | ⟨hq, hr⟩) <;> constructor <;>
    first
    | left; assumption
    | right; assumption
  · rintro ⟨hp | hq, hp' | hr⟩ <;>
    first
    | left; assumption
    | right; constructor <;> assumption
```


---

### 🔓 With `grind` [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8BO8Bc8AKGA9lAL44BQ8V8KgFETwAU6g5ESYCU8gKYSN1oesNeGDtgC88AEYBPSvADmGAJYA7ACbkgA%3D)

`grind` is a powerful, general-purpose tactic. It can prove this on its own:


```lean4
example {p q r : Prop} :
    p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) := by
  grind
```


But it doesn't tell you *why* the result is true!

## Summary

The shape of the goal, or of the assumption, tells you which tactic to use.

[↩ Contents](#contents)

---

### Prove a goal

| Goal             | Tactic                                   |
|------------------|------------------------------------------|
| `p → q`, `¬p`, `∀ x, p x` | `intro`, `rintro`               |
| `p ∧ q`, `p ↔ q` | `constructor`                            |
| `p ∨ q`          | `left`, `right`                          |
| `∃ x, p x`       | `exists`                                 |
| anything         | `exact`, `assumption`, `apply`, `refine` |


---

### Use an assumption `h`

| Assumption       | Tactic                            |
|------------------|-----------------------------------|
| `p → q`, `¬p`    | `apply h`                         |
| `∀ x, p x`       | `apply h`                         |
| `p ∧ q`          | `cases h`, `rcases h`, `obtain`   |
| `p ∨ q`          | `cases h`, `rcases h`             |
| `∃ x, p x`       | `cases h`, `rcases h`, `obtain`   |
| `False`          | `cases h`, `contradiction`        |

---

<!-- _class: title -->

Appendix
================================================================================

[↩ Contents](#contents)

## Propositional Logic: Basic Examples

The examples of the Propositional Logic slides, proven with tactics:
step by step, without automation.

For each of them, follow 🧩 to try it yourself in the playground, and 🔓 to play
with the solution.

[↩ Contents](#contents)

---

### `True` and `∧` [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEwoFcwH0CGA7AJmpq8AXPACopjyDkRGRcQLzwBGAngFDzwDO0U7boSDATY8XMABsAZmggzx0%2BAG8ADsXgAFKBBUBfeAAoQakioCU6tTRONWHbr3ZA%3D%3D) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEwoFcwH0CGA7AJmpq8AXPACopjyDkRGRcQLzwBGAngFDzwDGEWAzgS7BoHeAHb4YAB4YhtVADoAlliQRRE6bODywy1VHVtQkGAmx4%2BYADYAzNBHtW78AN4AHYvAAKh9wF94AAoQTxJ3AEovTxowxlZRHn5BYSgNSRk5UPStLPc2IA%3D%3D)


```lean4
theorem true_and_true : True ∧ True := by
  constructor
  · exact True.intro
  · exact True.intro

theorem and_self_of_self {p : Prop} (hp : p) : p ∧ p := by
  constructor
  · exact hp
  · exact hp
```

---

### `True` and `∨` [🧩](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEAueAVATgVwYCiJ4DEwYBnBRAXngCMBPAKHniIHs007bRJZT9CT5c6LEgo16jFm1pA%3D) [🔓](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEAueAVATgVwYCiJ4DEwYBnBRAXngCMBPAKHnjgDMAXe%2BUMAYxdU2AB0ASwB2LNAHtatTtDhJ8hEvFzosSCjXZohAcwAWbBpx58swsZNpA%3D%3D)

```lean4
example : True ∨ False := by
  left
  exact True.intro

example : False ∨ True := by
  right
  exact True.intro
```

---

### Identity and weakening [🧩](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8Bc8AKAnA9lAvmvCoEmExaAvPAEYCeAUPPAM45ZYP2iSwLLwBHItjyF0pcoAoiQZRoMmrdgyA%3D%3D) [🔓](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8Bc8AKAnA9lAvmvCoEmExaAvPAEYCeAUPPAJYB2ALrvABZSPygwAY3Y8%2B9QdDhIUARyLY8hdKXKAKInjzUVOvzaccY%2FnABm7foJFGgA)

```lean4
example {p : Prop} : p → p := by
  intro hp
  exact hp

example {p q : Prop} : p → p ∨ q := by
  intro hp
  left
  exact hp
```

---

### Use a conjunction [🧩](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL6bwqDkRGvIEmEZ8gFERUYC88ARgJ4BQ88Azvly5uXUJFgJkTHAWKkKVWgAoUtVAEpMrTj36DhXIA%3D%3D%3D) [🔓](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL6bwqDkRGvIEmEZ8gFERUYC88ARgJ4BQ88uAlgDsALgXiAL8gAWUADTwA%2BoEvyHvDgAzYStBgAxsPjSuXbdDhIU6LHkIksFKrQAUKWqgCUmVpxUCRY8fJykqiKClrgegaoXEA%3D%3D%3D)

```lean4
example {p q : Prop} : p ∧ q → p ∨ q := by
  rintro ⟨hp, _⟩
  left
  exact hp

example {p q : Prop} : p ∧ q → (p → q) := by
  rintro ⟨_, hq⟩ _
  exact hq
```

---

### `True` and `False` [🧩](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8Bc8AKAnA9lAvmvCoEmE8AKlgK4KoC88ARgJ4BQ88Azjllm66EiwEyItjyF0AMTAxOCMinpM2HbrzZA) [🔓](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8Bc8AKAnA9lAvmvCoEmE8AKlgK4KoC88ARgJ4BQ88AlgHYAuu8APrt4oMAGNeFasAB0Pfjlasx0OEhTpseQugBiYGAGcEZTQxYiFAgBYAzEeLAmj8e%2FAC0H%2BNxzxxONxG%2FFSSOFgAND5%2BTiYAhKxAA%3D)

```lean4
example {p : Prop} : p → True := by
  intro _
  exact True.intro

example {p : Prop} : False → p := by
  intro hf
  cases hf -- no constructor, no case!
```

---

### *Ex falso quodlibet* [🧩](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEAueAxMMDODBJhPADPALzwCMSxARgJ4BQ88GA9gE7O1A%3D%3D%3D) [🔓](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEAueAxMMDODBJhPADPALzwCMSxARgJ4BQ88AlgHYAuATgPbwAWAZnfFC90GLgFox8QEVEqEcAGgwAYxY9%2BQA%3D%3D%3D)

```lean4
example : False → 0 = 1 := by
  intro hf
  exfalso -- ⊢ False
  exact hf
```

---

### Exportation and importation [🧩](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8BO8Bc8AKGA9lAL47wAUKgSYRry0YCU8gKYSUqDkRHQ89gLzwARgE8AUPHgBnQhgxigA) [🔓](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8BO8Bc8AKGA9lAL47wAUKgSYRry0YCU8gKYSUqDkRHQ89gLzwARgE8AUPHgBjQgDsAzgBcMAV0kLCGcfADtmAJYylheAAsMAfUIAzc1Es30gC%2FITUADSnUgS%2FItE0GDWmFta29uboLh5augZGgaF2YDIAJmGmKCaoPvBgULDCccEJyWFZfgHObh7eQA%3D)

```lean4
example {p q r : Prop} : (p → q → r) ↔ (p ∧ q → r) := by
  constructor
  · rintro hr_of_p_of_q ⟨hp, hq⟩
    exact hr_of_p_of_q hp hq
  · intro hr_of_p_and_q hp hq
    apply hr_of_p_and_q
    exact ⟨hp, hq⟩
```

## Laws of Propositional Logic

The 34 laws of the appendix of the Propositional Logic slides, proven with
tactics.

🏛️ marks the laws that need the law of excluded middle: here, `by_cases`.

📖 Source: [Propositional logic][wp-laws], Wikipedia.

[wp-laws]: https://en.wikipedia.org/wiki/Propositional_logic#List_of_classically_valid_argument_forms

[↩ Contents](#contents)

## Rules of Inference

<!-- _class: title -->

---

### Modus Ponens [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEsIBMCuBnA%2BgBwgOzD3XgG9t4BHeALngAUoJsBfGgKHk%2FgApzAkwkoBKeIHIieP0o0AvPABGATw7x00KIqA) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEsIBMCuBnA%2BgBwgOzD3XgG9t4BHeALngAUoJsBfGgKHk%2FgApzAkwkoBKeIHIieP0o0AvPABGATw7woASzzBG8QBfkICpggAzHABp4IbIEvyJQENs2ADbyzewziVgAHtYDGwM9jYgA%3D%3D)

```lean4
theorem modus_ponens {p q : Prop} :
    (p → q) ∧ p → q := by
  rintro ⟨hq_of_p, hp⟩
  apply hq_of_p
  exact hp
```

---

### Modus Tollens [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEsIBMCuBnA%2BsCAbXYAduvAN4AO8AjvAFzwAKUE5AvnQFDzfwAUlgJMJqASniByIngAamkMmVaAXngAjAJ5d46aFHVA%3D) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEsIBMCuBnA%2BsCAbXYAduvAN4AO8AjvAFzwAKUE5AvnQFDzfwAUlgJMJqASniByIngAamkMmVaAXngAjAJ5d4UAJaFgzeIAvyEFUwQAZpnIAaeCEIRgmKoEvyW%2BQ0BDcuVyrb9xypPb19bE3NLDTAADw8AY2A3DiA%3D%3D%3D)

```lean4
theorem modus_tollens {p q : Prop} :
    (p → q) ∧ ¬q → ¬p := by
  rintro ⟨hq_of_p, hnot_q⟩ hp
  apply hnot_q
  apply hq_of_p
  exact hp
```

---

### Hypothetical Syllogism [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEICeAHCozAJYGMCGANgPoDOSBBEA5liQgN4rwCO8U8AXPAApQQoBfTgCh4Y%2BAAomgJMIWASniByIkmtZUBbKnw1CjgF54AIySj4JaFBNA%3D%3D) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEICeAHCozAJYGMCGANgPoDOSBBEA5liQgN4rwCO8U8AXPAApQQoBfTgCh4Y%2BAAomgJMIWASniByIkmtZUBbKnw1CjgF54AIySi2WAHbA%2B8QBfkIZkQgAzIigA0iKI5fNAl%2BSIUUzwUFAIkT28iZiCQsMQHZ1dTMAAPPBxgAOEgA)

```lean4
theorem hypothetical_syllogism {p q r : Prop} :
    (p → q) ∧ (q → r) → (p → r) := by
  rintro ⟨hq_of_p, hr_of_q⟩ hp
  apply hr_of_q
  apply hq_of_p
  exact hp
```

---

### Disjunctive Syllogism [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEATAlgZwFYFcB2BjYyAbmAPqoCeANpRAOZoIDeADvAI7wBc8AClBMwC%2BXAFDxx8ABStAFETsAlPEDkRPAA1rQEmE7LgF54AI3Jj4qaFCNA%3D) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEATAlgZwFYFcB2BjYyAbmAPqoCeANpRAOZoIDeADvAI7wBc8AClBMwC%2BXAFDxx8ABStAFETsAlPEDkRPAA1rQEmE7LgF54AI3Jj4UZNmD94gC%2FIQrAD7wQbADSPsEYCWaBL8mMB2%2BDAADwAzAENKVAhjcTDmZkpyNw8vGMCgsPxHZn90zOBHNhEgA%3D%3D)

```lean4
theorem disjunctive_syllogism {p q : Prop} :
    (p ∨ q) ∧ ¬p → q := by
  rintro ⟨hp | hq, hnot_p⟩
  · exfalso
    apply hnot_p
    exact hp
  · exact hq
```

---

### Constructive Dilemma [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBjCA7AzsKBXRwCWAbmAPoAmeANnLAIbwDeADvAI7xTxrwBc8AClAiMAvjwBQ8SfAAUzQEmErAJTxA5EQyOCtMrWz4gCiJ2yhWwNduAXngAjAJ4TO0KHaA%3D) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBjCA7AzsKBXRwCWAbmAPoAmeANnLAIbwDeADvAI7xTxrwBc8AClAiMAvjwBQ8SfAAUzQEmErAJTxA5EQyOCtMrWz4gCiJ2yhWwNduAXngAjAJ4T2eFJgjxAF%2BQgWxCADNijADTwIGhevlCBIMwAPkFQgJfk9gDt8FTewPaSNIyMFDZBnj5%2BGfBgAB40uEGMSQ4A5iDpUvBZOXnBocRQxWUVwLFiQA%3D)


```lean4
theorem constructive_dilemma {p q r s : Prop} :
    (p → q) ∧ (r → s) ∧ (p ∨ r) → q ∨ s := by
  rintro ⟨hq_of_p, hs_of_r, hp | hr⟩
  · left
    apply hq_of_p
    exact hp
  · right
    apply hs_of_r
    exact hr
```

---

### Destructive Dilemma [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEATMBnYUCuBjYBLAbmAPqK4A2csAhvAN4AO8AjvFPCvAFzwAKUE9AL5cAUPHHwAFI0BJhMwCU8QOREUtnJSKVkgDUtAFETxtG%2BHO2MD2tpwC88AEYBPMe2hQnQA) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEATMBnYUCuBjYBLAbmAPqK4A2csAhvAN4AO8AjvFPCvAFzwAKUE9AL5cAUPHHwAFI0BJhMwCU8QOREUtnJSKVkgDUtAFETxtG%2BHO2MD2tpwC88AEYBPMa1wA7dBHiAL8hBMiEADMiegAaeBAUfyCoMJBXCGAiFgAfcPjElEBL8mcAdvgKAOBncTcPcPpi%2BCp6ejIHNISkyura%2Bt8o4MqwAA8qHHLclwBzECKJeFL%2BcKhmmrqGjNnW8MjAohnxnr7gaZEgA%3D)


```lean4
theorem destructive_dilemma {p q r s : Prop} :
    (p → q) ∧ (r → s) ∧ (¬q ∨ ¬s) → ¬p ∨ ¬r := by
  rintro ⟨hq_of_p, hs_of_r, hnot_q | hnot_s⟩
  · left
    intro hp
    apply hnot_q
    apply hq_of_p
    exact hp
  · right
    intro hr
    apply hnot_s
    apply hs_of_r
    exact hr
```

---

### Bidirectional Dilemma [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEAjAlgE2TAxsZEB2AhgDYD66RcsB8A3gA7wCO8U8AzvAFzwAKUEdAL5cAUPHHwAFA0BJhEwCU8QOREU1nLaKV0%2BIAoieABqN8Ocz37WnALxIAnmPbQodoA%3D) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEAjAlgE2TAxsZEB2AhgDYD66RcsB8A3gA7wCO8U8AzvAFzwAKUEdAL5cAUPHHwAFA0BJhEwCU8QOREU1nLaKV0%2BIAoieABqN8Ocz37WnALxIAnmJbI8wfvEAX5CEYkIAMxJ0ANPAgbF6%2BUIEgDAA%2BQXgQwCRsgJfk9gDt8BTewPbiBHR0RDZBnj5%2BOfBgAB4E2EF0aQ4A5iDZEvCOzhBBUOV5BUUgcQlsvfmFQSGlPW1VNcDdIkA%3D%3D%3D)


```lean4
theorem bidirectional_dilemma {p q r s : Prop} :
    (p → q) ∧ (r → s) ∧ (p ∨ ¬s) → q ∨ ¬r := by
  rintro ⟨hq_of_p, hs_of_r, hp | hnot_s⟩
  · left
    apply hq_of_p
    exact hp
  · right
    intro hr
    apply hnot_s
    apply hs_of_r
    exact hr
```

---

### Simplification [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBnAlrADgG2QM2QYwENhkIA7eAbzXgEd4AueABSgjQF8GAoeX%2BawOREteICTCfgwC88AEYBPHkmhR5QA%3D%3D%3D) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBnAlrADgG2QM2QYwENhkIA7eAbzXgEd4AueABSgjQF8GAoeX%2BawOREteICTCfgwC88AEYBPHvCjJSwVvEAX5CDQAaeAH1Al%2BQKwADwJ5g8LVyA)

```lean4
theorem simplification {p q : Prop} :
    p ∧ q → p := by
  rintro ⟨hp, _⟩
  exact hp
```

---

### Conjunction [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBjCA7AVgVxY4BLV8A3gA7wCO8AXPAApQTEC%2BVAUPO%2FKYEmE58PpgciJelALzwARgE828AM7Qo0oA%3D%3D) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBjCA7AVgVxY4BLV8A3gA7wCO8AXPAApQTEC%2BVAUPO%2FKYEmE58PpgciJelALzwARgE828XCmD14IUiDIzkKAM4KMOaDIDt8MAA8AhjiXFDx85dUsgA%3D)

```lean4
theorem conjunction {p q : Prop} :
    p → q → p ∧ q := by
  intro hp hq
  constructor
  · exact hp
  · exact hq
```

---

### Addition [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBDAJsglsNEB28DeADvAI7wBc8AClBAQL7kBQ8L8RgSYRvyAURCeQLzwARgE9m8AM7QoYoA) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBDAJsglsNEB28DeADvAI7wBc8AClBAQL7kBQ8L8RgSYRvyAURCeQLzwARgE9m8NNmA14IAuIA2YAGbBxYAB6IAxsFnygA%3D)

```lean4
theorem addition {p q : Prop} :
    p → p ∨ q := by
  intro hp
  left
  exact hp
```

## Composition and De Morgan

<!-- _class: title -->

---

### Composition of Conjunction [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBjCsAOEDOBLYWIDsB9CAM0OXwCsBXfRXA%2BAb1XgEd4p4AueABSgRUAXx4AoeJPgAKVoCTCdgEp4gciIZ8zssAphOvgKOaqMu4BeeACMAnhPgZoUa0A) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBjCsAOEDOBLYWIDsB9CAM0OXwCsBXfRXA%2BAb1XgEd4p4AueABSgRUAXx4AoeJPgAKVoCTCdgEp4gciIZ8zssAphOvgKOaqMu4BeeACMAnhKQEMwKNXrQbAds5Z8DiPEAX5CDZiMlQAGngQKCDCVEBL8nDUG0kKe0dnKET4dzAADwBDenDA0mj4jKy8goio1hAEyXdPb3CM5IcnYBcpTPhGwVKuyRz84BkQeMUAOgAbMBJgMp6vPtqMwYqR6THayagsAHMQeaA%3D)


```lean4
theorem composition_of_conjunction {p q r : Prop} :
    (p → q) ∧ (p → r) ↔ (p → q ∧ r) := by
  constructor
  · rintro ⟨hq_of_p, hr_of_p⟩ hp
    constructor
    · exact hq_of_p hp
    · exact hr_of_p hp
  · intro h
    constructor
    · intro hp
      exact (h hp).left
    · intro hp
      exact (h hp).right
```

---

### Composition of Disjunction 🏛️: `→` [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBjCsAOEDOBLYWIDsB9CAM0IBMsMArAV30VwPgG9V4BHeKeALngAKUCKgC%2BfAFDxp8ABTtASYScAlPEAURHMXdVgFMJN8JVw1RVvALzwARgE8p8DNCi2gA%3D) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBjCsAOEDOBLYWIDsB9CAM0IBMsMArAV30VwMLXgG9V4BHeKeALngAFKBFQBfAQCh4s%2BAApOgJMJuASniAKIgXLe6lYvgqeWqOv4BeeACMAnjN5Z8wUQpBdiZTgB94IKB8JUdRBUewB2%2BAAbMBJge1kwAA8AQ0Zfd1JA31DZCKgsAHMQOLl4JNTgX39MzhCpKVBIGARkNEwcPCJMyhp6Rk6WVD4Obl4BYVEJaVKDI01dQ21FrnUtWYWLaztZR2cIX3tbQkRkjDAMbPGc%2BDyTs4uQS4B3HEe3eB8%2FeJuomJLS%2BC7FyEb4JFJpNzfPKFYqgwFOYFw8oQqDhX6xb5A%2FYhADk32RlWSVgwtCg5GyOOy9Ua0DgSBQ6GwTC6ZB6dAYzPYnB4fEEIjEkn433WK3m61M8EAKYRLOYmMzmewASRIJAAdFj6W0mQNulR2f1mKxWoyOsxdb0OQM0KigA%3D%3D)

```lean4
theorem composition_of_disjunction_mp {p q r : Prop} :
    (p → q) ∨ (p → r) → (p → q ∨ r) := by
  rintro (hq_of_p | hr_of_p) hp
  · left
    exact hq_of_p hp
  · right
    exact hr_of_p hp
```

---

### `←` 🏛️ [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBjCsAOEDOBLYWIDsB9CAM0IBMsMArAV30VwPgG9V4BHeKeALngAKUCKgC%2BfAFDxp8ABTtASYScAlPEAURHMXdVgFMJN8JVw1RVvALzwARgE8p8DNCi2gA%3D) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBjCsAOEDOBLYWIDsB9CAM0IBMsMArAV30VwMLXgG9V4BHeKeALngAFKBFQBfAQCh4s%2BAApOgJMJuASniAKIgXLe6lYvgqeWqOv4BeeACMAnjN5Z8wUQpBdiZTgB94IKB8JUdRBUewB2%2BAAbMBJge1kwAA8AQ0Zfd1JA31DZCKgsAHMQOLl4JNTgX39MzhCpKVBIGARkNEwcPCJMyhp6Rk6WVD4Obl4BYVEJaVKDI01dQ21FrnUtWYWLaztZR2cIX3tbQkRkjDAMbPGc%2BDyTs4uQS4B3HEe3eB8%2FeJuomJLS%2BC7FyEb4JFJpNzfPKFYqgwFOYFw8oQqDhX6xb5A%2FYhADk32RlWSVgwtCg5GyOOy9Ua0DgSBQ6GwTC6ZB6dAYzPYnB4fEEIjEkn433WK3m61M8EAKYRLOYmMzmewASRIJAAdFj6W0mQNulR2f1mKxWoyOsxdb0OQM0KigA%3D%3D)


```lean4
theorem composition_of_disjunction_mpr {p q r : Prop} :
    (p → q ∨ r) → (p → q) ∨ (p → r) := by
  intro h
  by_cases hp : p
  · rcases h hp with hq | hr
    · left
      intro _
      exact hq
    · right
      intro _
      exact hr
  · left
    intro hp'
    exact absurd hp' hp
```

---

Put both directions together:

```lean4
theorem composition_of_disjunction {p q r : Prop} :
    (p → q) ∨ (p → r) ↔ (p → q ∨ r) :=
  Iff.intro composition_of_disjunction_mp composition_of_disjunction_mpr
```

---

### De Morgan's Theorem (1) 🏛️ [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEATMB9W0DmBDAdigjPAN4AO8AjvAFzwAKUEJAvtQFDwfwA1AFGYOREFAJTxAKYTcygCiJulKgF54AIwCe7eAGdoUVUA) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEATMB9W0DmBDAdigjPAN4AO8AjvAFzwAKUEJAvtQFDwfwA1AFGYOREFAJTxAKYTcygCiJulKgF54AIwCe7eAGMIOAM7AoAV3XBoagO3wAljj0R4IHBGAoSKXIhTk1HFSnVZtYNp2ZDQkXvDmUBYYIMDhHFY2dp6cnFgkJAA2ynYOTi5uHvHwYAAeWEbwgBfkICQANMmAl%2BTh5plgAGZxqRxlFcDBZvBR1gzwPPaOzvAAPrmT5CI19U0tJeWVE%2FkDqea9G3keyaxAA%3D%3D)


```lean4
theorem de_morgan_1 {p q : Prop} :
    ¬(p ∧ q) ↔ ¬p ∨ ¬q := by
  constructor
  · intro hnot_p_and_q
    by_cases hp : p
    · right
      intro hq
      apply hnot_p_and_q
      exact ⟨hp, hq⟩
    · left
      exact hp
  · rintro (hnot_p | hnot_q) ⟨hp, hq⟩
    · exact hnot_p hp
    · exact hnot_q hq
```

---

### De Morgan's Theorem (2) [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEATMB9W0DmBDAdigTPAN4AO8AjvAFzwAKUEJAvtQFDwfwA1AFGYBREFAJTxAKYTcygciJulKgF54AIwCe7eAGdoUVUA) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEATMB9W0DmBDAdigTPAN4AO8AjvAFzwAKUEJAvtQFDwfwA1AFGYBREFAJTxAKYTcygciJulKgF54AIwCe7eAGMIOAM7AoAV3XBoagO3wAljj0R4IHBGAoSKaCnJqOmnXsPGonvDmVjZ2JIEcWCQkADbKdg5OLm4enJwxYABmwBHwYAAeWEZhgcHWDHapafBRsfH2js6uUO65UBYYIDnVeYXFIFXm7eW2gBfkDUkANAmN5ICX5PA8IGQAPpVCpb1FwDNJJWnmBdu77pWsQA%3D)


```lean4
theorem de_morgan_2 {p q : Prop} :
    ¬(p ∨ q) ↔ ¬p ∧ ¬q := by
  constructor
  · intro hnot_p_or_q
    constructor
    · intro hp
      apply hnot_p_or_q
      left
      exact hp
    · intro hq
      apply hnot_p_or_q
      right
      exact hq
  · rintro ⟨hnot_p, hnot_q⟩ (hp | hq)
    · exact hnot_p hp
    · exact hnot_q hq
```

## Algebraic Laws

<!-- _class: title -->

---

### Commutation (1) [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBjCtYFdgENgEsIDsB9ARngG8AHeAR3gC54AFKCCgX3oCh4f4rAKIhrxAKYRDBVOgF54AIwCe3eAGdoUBUA) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBjCtYFdgENgEsIDsB9ARngG8AHeAR3gC54AFKCCgX3oCh4f4rAKIhrxAKYRDBVOgF54AIwCe3JAQDOwKGkTBoigO3woOfGojwAFCCoAfeCGoBKRTz0GA5iGCPeYAB6ZNNik89ABswADMPXi9ff1tdfUNjM1t4awsHKOccN0io%2BB8%2FYBtqIPhQiM8eAtjAoA%3D%3D%3D)


```lean4
theorem commutation_1 {p q : Prop} :
    p ∨ q ↔ q ∨ p := by
  constructor
  · rintro (hp | hq)
    · right
      exact hp
    · left
      exact hq
  · rintro (hq | hp)
    · right
      exact hq
    · left
      exact hp
```

---

### Commutation (2) [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBjCtYFdgENgEsIDsB9AJngG8AHeAR3gC54AFKCCgX3oCh4f4rByIhrxAKYRDBVOgF54AIwCe3eAGdoUBUA) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBjCtYFdgENgEsIDsB9AJngG8AHeAR3gC54AFKCCgX3oCh4f4rByIhrxAKYRDBVOgF54AIwCe3JAQDOwKGkTBoigO3woOfGojxAF%2BQgKAGnghqgS%2FJFPZPlXrN23vD1gAHpk021I5e8L7%2BwDYUuvqGxma21hYOns6uGlpQwd5%2BARZZoTkRtpxAA)


```lean4
theorem commutation_2 {p q : Prop} :
    p ∧ q ↔ q ∧ p := by
  constructor
  · rintro ⟨hp, hq⟩
    constructor
    · exact hq
    · exact hp
  · rintro ⟨hq, hp⟩
    constructor
    · exact hp
    · exact hq
```

---

### Commutation (3) [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBjCtYFdgENgEsIDsB9AZngG8AHeAR3gC54AFKCCgX3oCh4f4AKKoBTCGgEp4wvrWEUxdALzwARgE9u8AM7QoqoA%3D%3D%3D) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBjCtYFdgENgEsIDsB9AZngG8AHeAR3gC54AFKCCgX3oCh4f4AKKoBTCGgEp4wvrWEUxdALzwARgE9uSAgGdgUNImDQ1AdvhQc%2BbRHiAL8hDVCEAGaEKAGnggK9p9UCX5Gp7I%2BFo6ega88MZgAB6Yeu6ejoTU%2FhHw0bHA7naJFEYmZhbWHl5JbrYlFH7hgcG6%2BlApkTFx5TmNac2ZxYnJQA)


```lean4
theorem commutation_3 {p q : Prop} :
    (p ↔ q) ↔ (q ↔ p) := by
  constructor
  · rintro ⟨hq_of_p, hp_of_q⟩
    constructor
    · exact hp_of_q
    · exact hq_of_p
  · rintro ⟨hp_of_q, hq_of_p⟩
    constructor
    · exact hq_of_p
    · exact hp_of_q
```

---

### Association (1) [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBDAzsiBjAlo4mIDsB9ARngG8AHeAR3ingC54AFKCCgX0YCh4%2F4qgCiJ4AClrCoASniAUwlFCa0iYwC88AEYBPXvDRQo2oA) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBDAzsiBjAlo4mIDsB9ARngG8AHeAR3ingC54AFKCCgX0YCh4%2F4qgCiJ4AClrCoASniAUwlFCa0iYwC88AEYBPXvHQFkwKAFd0waDoDtdTPkMRRIKgB94IWi5BSdfKwBswAGbAANzw%2FkHe%2FGAAHoimrhSRfoEh1gDmIMCRfDFxwK7USemZ2fC58Z6W1rZsoiKO8B7U0h5e%2FPDJEe05sRWJ7VZQmBmp4VndZb35bkVDI6FzJRPl01DcQA%3D%3D%3D)


```lean4
theorem association_1 {p q r : Prop} :
    p ∨ (q ∨ r) ↔ (p ∨ q) ∨ r := by
  constructor
  · rintro (hp | hq | hr)
    · left; left
      exact hp
    · left; right
      exact hq
    · right
      exact hr
  · rintro ((hp | hq) | hr)
    · left
      exact hp
    · right; left
      exact hq
    · right; right
      exact hr
```

---

### Association (2) [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBDAzsiBjAlo4mIDsB9AJngG8AHeAR3ingC54AFKCCgX0YCh4%2F4qgciJ4AClrCoASniAUwlFCa0iYwC88AEYBPXvDRQo2oA) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBDAzsiBjAlo4mIDsB9AJngG8AHeAR3ingC54AFKCCgX0YCh4%2F4qgciJ4AClrCoASniAUwlFCa0iYwC88AEYBPXvHQFkwKAFd0waDoDtdTPkMR4gC%2FIQFADTwQ1NyCiBL8h189fANjU3N%2BeCswAA9EU0dnL2o%2FcMiYuO9La1s2RydXdySvX39dfUMTMygS1Njgdwpq%2BGja%2BM93YqA%3D%3D)


```lean4
theorem association_2 {p q r : Prop} :
    p ∧ (q ∧ r) ↔ (p ∧ q) ∧ r := by
  constructor
  · rintro ⟨hp, hq, hr⟩
    constructor
    · exact ⟨hp, hq⟩
    · exact hr
  · rintro ⟨⟨hp, hq⟩, hr⟩
    constructor
    · exact hp
    · exact ⟨hq, hr⟩
```

---

### Distribution (1) [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEATAlgZ2FZAjArsZEAdgPoCM8A3gA7wCO8U8AXPAApQRUC%2BzAUPAPg1A5ETwAFPUAURAwCU8QCmE4kXTnSxyqHKYBeeFgCe%2FeKmhRDQA%3D%3D%3D) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEATAlgZ2FZAjArsZEAdgPoCM8A3gA7wCO8U8AXPAApQRUC%2BzAUPAPg1A5ETwAFPUAURAwCU8QCmE4kXTnSxyqHKYBeeFgCe%2FeAGMi6KDmPBoRgO0NkhDBHiAL8hBUANPBD0APj5QgJfkRgL2ADZgAGbAoYJgAB4AhlZuHt6%2BIYLw9pgA5iCx2QKJKcBpXoFZOQ5OHOLulZnwAY0ZwTJx9qaE5pbWUHFh8KWpHkM1kTETJcljtF0mZhj9NsU1o%2BXj67nIBUXrI3Nbg0A)


```lean4
theorem distribution_1 {p q r : Prop} :
    p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  constructor
  · rintro ⟨hp, hq | hr⟩
    · left
      exact ⟨hp, hq⟩
    · right
      exact ⟨hp, hr⟩
  · rintro (⟨hp, hq⟩ | ⟨hp, hr⟩)
    · constructor
      · exact hp
      · left
        exact hq
    · constructor
      · exact hp
      · right
        exact hr
```

---

### Distribution (2) [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEATAlgZ2FZAjArsZEAdgPoBM8A3gA7wCO8U8AXPAApQRUC%2BzAUPAPg1AFETwAFPUDkRAwCU8QCmE4kXTnSxyqHKYBeeFgCe%2FeKmhRDQA%3D%3D%3D) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEATAlgZ2FZAjArsZEAdgPoBM8A3gA7wCO8U8AXPAApQRUC%2BzAUPAPg1AFETwAFPUDkRAwCU8QCmE4kXTnSxyqHKYBeeFgCe%2FeAGMi6KDmPBoRgO0NkhDBHEgaAH3iAL8hC0ANPAgUICX5DJGAvZgAB4AhlbeAHSOADaBVAFJhKluweHwkbHxXpmMvhmOpSF2Dk4c3m7wnmVpAOSNgVWC%2BfDJYABmwHkC0XHAaXn2vQND8CPxbhM9%2FYNdw4Vjbi2LmADmICurc2M%2B%2Fh25QA%3D)


```lean4
theorem distribution_2 {p q r : Prop} :
    p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) := by
  constructor
  · rintro (hp | ⟨hq, hr⟩)
    · exact ⟨.inl hp, .inl hp⟩
    · exact ⟨.inr hq, .inr hr⟩
  · rintro ⟨hp | hq, hp' | hr⟩
    · left
      exact hp
    · left
      exact hp
    · left
      exact hp'
    · right
      exact ⟨hq, hr⟩
```

## Implication and Equivalence

<!-- _class: title -->

---

### Double Negation 🏛️ [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEATCBXARgGzAfQHZgHMBDYASwl3gG8AHeALngAUoIaBfBgKHl%2FjsAphPAA1wuvQC88NAE8e8AM7QocoA%3D%3D%3D) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEATCBXARgGzAfQHZgHMBDYASwl3gG8AHeALngAUoIaBfBgKHl%2FjsAphPAA1wuvQC88NAE8e8AMYUAzsCgoFwaPIDt8UrjUR4IOiFwRg2GvN5EaNDDJMWrNvvDAAPIppPv4PQMjF0s8MIDeWWwFImUwZX8GfltAzx8%2FU1S9bwAzIgxlCFS7BydQq1drEvTfYH8uIA%3D%3D%3D)


```lean4
theorem double_negation {p : Prop} :
    p ↔ ¬¬p := by
  constructor
  · intro hp hnot_p
    apply hnot_p
    exact hp
  · intro hnot_not_p
    by_cases hp : p
    · exact hp
    · exfalso
      apply hnot_not_p
      exact hp
```

---

### Transposition 🏛️ [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEwoEMB2BnADhdBLYuEq8A3pvAI7wBc8AClBJgL40BQ8n8AFOYEmElAJTxAKYQ8ANVQHjMw6gF54AIwCeHeOmhQ1QA%3D%3D) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEwoEMB2BnADhdBLYuEq8A3pvAI7wBc8AClBJgL40BQ8n8AFOYEmElAJTxAKYQ8ANVQHjMw6gF54AIwCeHeAGMi6JAFcNwaOoDt8XKiQR4ICgH0IAM1vkQqCMFtUQmdZ2SZMABsVazcPCl94fyCQm3snHy54MAAPZANrRPhTc0tQ92d42zDPTMjVWw1kdDB0aypaCKTTVPTgesiWlIdkQPQISL8A4PyPTCKSpqTs5LSMm0GZ1vmfIA%3D%3D)


```lean4
theorem transposition {p q : Prop} :
    (p → q) ↔ (¬q → ¬p) := by
  constructor
  · intro hq_of_p hnot_q hp
    apply hnot_q
    apply hq_of_p
    exact hp
  · intro hnot_p_of_not_q hp
    by_cases hq : q
    · exact hq
    · exfalso
      apply hnot_p_of_not_q
      · exact hq
      · exact hp
```

---

### Material Implication 🏛️ [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEsCGwxQJZIDYH12wAct0BjFdCAO3gG8D4BHeALngAUoICBfFgKHiD4ACnqAkwkYBKeIBTCeABr6gCiJGLALzwARgE8B8AM7QouoA%3D%3D%3D) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEsCGwxQJZIDYH12wAct0BjFdCAO3gG8D4BHeALngAUoICBfFgKHiD4ACnqAkwkYBKeIBTCeABr6gCiJGLALzwARgE8B8ElQDOwKAFcSwaHoDt8dJRMR4IBjggAzHAT2CdOMoZghs70rN5C8LYYAOYgwD5CSARE2s6uHl4JgmAAHkgWIQm2WGDu8RHZeQUg4ZHwGA6cIiCUEMBe8AA%2BadI1RfC57tiGEFnwSSnOre21Ebn5wIURtvPVDHxAA)


```lean4
theorem material_implication {p q : Prop} :
    (p → q) ↔ ¬p ∨ q := by
  constructor
  · intro hq_of_p
    by_cases hp : p
    · right
      apply hq_of_p
      exact hp
    · left
      exact hp
  · rintro (hnot_p | hq) hp
    · exfalso
      apply hnot_p
      exact hp
    · exact hq
```

---

### Material Equivalence (1) [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEsCGwxQJZIDYH0wEcBXdAN2zADsBjMHARngG8AHefeALngAUoJmAvpwBQ8MfAAUrQCmEbAJTxZU%2BICTCefEDkRJPZrmCjgF54AIwCeo%2BAGdoUc0A%3D%3D%3D) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEsCGwxQJZIDYH0wEcBXdAN2zADsBjMHARngG8AHefeALngAUoJmAvpwBQ8MfAAUrQCmEbAJTxZU%2BICTCefEDkRJPZrmCjgF54AIwCeo%2BFQgUAzsCiEqwaBYDt8DBXsR4gC%2FIQ%2BDgQAGY4zAA08CDMQaH4gJfkFmJWtvaOzlBJ8O5gAB5ITlGBIWFZOfmF0bE4%2BG4e6F58fgHVEVExJQlZKXYOTi7i2fB5BcBFrWXDFWNVncJAA%3D)


```lean4
theorem material_equivalence_1 {p q : Prop} :
    (p ↔ q) ↔ (p → q) ∧ (q → p) := by
  constructor
  · rintro ⟨hq_of_p, hp_of_q⟩
    constructor
    · exact hq_of_p
    · exact hp_of_q
  · rintro ⟨hq_of_p, hp_of_q⟩
    constructor
    · exact hq_of_p
    · exact hp_of_q
```

---

### Material Equivalence (2) 🏛️: `→` [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEsCGwxQJZIDYH0wEcBXdAN2zADsBjMHAJngG8AHefeALngAUoJmAvpwBQ8MfAAUrQCmEbAJTxZU%2BIHIiefEAURJIA1rNdvwKOAXngAjAJ6j4AZ2hQrQA%3D%3D%3D) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEsCGwxQJZIDYH0wEcBXdAN2zADsBjMHAJh1gAd4BvF%2FeALngAUoITAL7cAUPAnwAFC0AphPHwBKeICTCaS0DkRAuWAKImkAazfH1LuAXngAjAJ7j4GCsAHxAF%2BQh8OCADMcTADTwIEyePviAl%2BR2NjhUSADOYLGBLDxMdgDt8FhgXsB2EmAAHkhUwK5BAe4hvkkREhkYAOYguZLwVBAUsU6EJdB58BmFxaVB%2FRnojs7u%2FflFJUnSQVWc7oqioqCQMAjIqBjYeESk5NS0DMxQbBzcfALCYq0y8FqmelKGz8amak%2FyplwWGx2BxOCDSNz%2BQLheAAHzKFAgwF8FQRSPCazqbQ6XSgPWAfVa40mYJwAG54EN5tNCfAJqD4GSKXMRqlMe1Ot1elAxrTiUlyZTSkhLLFCFAACYLECo3w8ulTfAC5nwYWiiVQwIy%2FDrTbQOCIFBoTC4AjEMhZU70K4KG78QQiLj9X7aeDyJ4vXQGIwmZQAuwASS8XgAdPKwbsjQdTccLTR6IwWBH9iajubKHHzkxuUA%3D%3D%3D)


```lean4
theorem material_equivalence_2_mp {p q : Prop} :
    (p ↔ q) → (p ∧ q) ∨ (¬p ∧ ¬q) := by
  rintro ⟨hq_of_p, hp_of_q⟩
  by_cases hp : p
  · left
    exact ⟨hp, hq_of_p hp⟩
  · right
    constructor
    · exact hp
    · intro hq
      exact hp (hp_of_q hq)
```

---

### Material Equivalence (2) 🏛️: `←` [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEsCGwxQJZIDYH0wEcBXdAN2zADsBjMHAJngG8AHefeALngAUoJmAvpwBQ8MfAAUrQCmEbAJTxZU%2BIHIiefEAURJIA1rNdvwKOAXngAjAJ6j4AZ2hQrQA%3D%3D%3D) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEsCGwxQJZIDYH0wEcBXdAN2zADsBjMHAJh1gAd4BvF%2FeALngAUoITAL7cAUPAnwAFC0AphPHwBKeICTCaS0DkRAuWAKImkAazfH1LuAXngAjAJ7j4GCsAHxAF%2BQh8OCADMcTADTwIEyePviAl%2BR2NjhUSADOYLGBLDxMdgDt8FhgXsB2EmAAHkhUwK5BAe4hvkkREhkYAOYguZLwVBAUsU6EJdB58BmFxaVB%2FRnojs7u%2FflFJUnSQVWc7oqioqCQMAjIqBjYeESk5NS0DMxQbBzcfALCYq0y8FqmelKGz8amak%2FyplwWGx2BxOCDSNz%2BQLheAAHzKFAgwF8FQRSPCazqbQ6XSgPWAfVa40mYJwAG54EN5tNCfAJqD4GSKXMRqlMe1Ot1elAxrTiUlyZTSkhLLFCFAACYLECo3w8ulTfAC5nwYWiiVQwIy%2FDrTbQOCIFBoTC4AjEMhZU70K4KG78QQiLj9X7aeDyJ4vXQGIwmZQAuwASS8XgAdPKwbsjQdTccLTR6IwWBH9iajubKHHzkxuUA%3D%3D%3D)


```lean4
theorem material_equivalence_2_mpr {p q : Prop} :
    (p ∧ q) ∨ (¬p ∧ ¬q) → (p ↔ q) := by
  rintro (⟨hp, hq⟩ | ⟨hnot_p, hnot_q⟩)
  · constructor
    · intro _; exact hq
    · intro _; exact hp
  · constructor
    · intro hp; exact absurd hp hnot_p
    · intro hq; exact absurd hq hnot_q
```

---

Put both directions together:

```lean4
theorem material_equivalence_2 {p q : Prop} :
    (p ↔ q) ↔ (p ∧ q) ∨ (¬p ∧ ¬q) :=
  Iff.intro material_equivalence_2_mp material_equivalence_2_mpr
```

---

### Material Equivalence (3) 🏛️: `→` [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEsCGwxQJZIDYH0wEcBXdAN2zADsBjMHAZngG8AHefeALngAUoJmAvpwBQ8MfAAUrQCmEbAJTxZU%2BIAoieABr8CwOREk9azVbOAXngAjAJ6j4AZ2hQrQA%3D%3D%3D) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEsCGwxQJZIDYH0wEcBXdAN2zADsBjMHAZh1gAd4BvF%2FeALngAUoITAL7cAUPAnwAFC0AphPHwBKeICTCaS0AURPAA1S%2BIHIiads0LlXALzwARgE9x8DBWAD4gC%2FIQ%2BHBABmOJgBp4ECYvX3xAS%2FJ7WxwqJABnMDiglh4mewB2%2BDAADyQqYDcAOnQKLGTA4oooaQ9Qv2TFSIlMqggKOOdCfOh7Zod0AHMQYF7JEucIIPxRiRy8guCakJ8cTg9FUcysMG8RyUk5%2FOTRUVBIGARkVAxsPCJScmpaBmZq9gVuPgFhMX2ZeC0umUhikxgBplU6ng8j0FmsdgkjgmbmCXigOAoEGAq0CIEx2OW6Ii9la7U63SgGXg4xcwVGUFiCSSeKxfjRq3gAHd0KAgvj6gAfKabLK5I5IKxxQhQAAmyT5rLS%2B0yhwW0z6NMmHnpjMSyXZ%2FM43N5iyFLOx6skKrFCyVVtF83gEqlsqmCotJzO0DgiBQaEwuAIxDI2ye9DYHE%2B%2FEEIi4o3%2BMOU8n%2BgL0ILBWlh5nsAElvN5Ksirv7bkGHqGaPRGCxizdA%2FcQ5RKy8mJSgA%3D%3D)


```lean4
theorem material_equivalence_3_mp {p q : Prop} :
    (p ↔ q) → (p ∨ ¬q) ∧ (¬p ∨ q) := by
  rintro ⟨hq_of_p, hp_of_q⟩
  by_cases hp : p
  · exact ⟨.inl hp, .inr (hq_of_p hp)⟩
  · constructor
    · right
      intro hq
      exact hp (hp_of_q hq)
    · left
      exact hp
```

---

### Material Equivalence (3) 🏛️: `←` [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEsCGwxQJZIDYH0wEcBXdAN2zADsBjMHAZngG8AHefeALngAUoJmAvpwBQ8MfAAUrQCmEbAJTxZU%2BIAoieABr8CwOREk9azVbOAXngAjAJ6j4AZ2hQrQA%3D%3D%3D) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEsCGwxQJZIDYH0wEcBXdAN2zADsBjMHAZh1gAd4BvF%2FeALngAUoITAL7cAUPAnwAFC0AphPHwBKeICTCaS0AURPAA1S%2BIHIiads0LlXALzwARgE9x8DBWAD4gC%2FIQ%2BHBABmOJgBp4ECYvX3xAS%2FJ7WxwqJABnMDiglh4mewB2%2BDAADyQqYDcAOnQKLGTA4oooaQ9Qv2TFSIlMqggKOOdCfOh7Zod0AHMQYF7JEucIIPxRiRy8guCakJ8cTg9FUcysMG8RyUk5%2FOTRUVBIGARkVAxsPCJScmpaBmZq9gVuPgFhMX2ZeC0umUhikxgBplU6ng8j0FmsdgkjgmbmCXigOAoEGAq0CIEx2OW6Ii9la7U63SgGXg4xcwVGUFiCSSeKxfjRq3gAHd0KAgvj6gAfKabLK5I5IKxxQhQAAmyT5rLS%2B0yhwW0z6NMmHnpjMSyXZ%2FM43N5iyFLOx6skKrFCyVVtF83gEqlsqmCotJzO0DgiBQaEwuAIxDI2ye9DYHE%2B%2FEEIi4o3%2BMOU8n%2BgL0ILBWlh5nsAElvN5Ksirv7bkGHqGaPRGCxizdA%2FcQ5RKy8mJSgA%3D%3D)


```lean4
theorem material_equivalence_3_mpr {p q : Prop} :
    (p ∨ ¬q) ∧ (¬p ∨ q) → (p ↔ q) := by
  rintro ⟨hp_or_not_q, hnot_p_or_q⟩
  constructor
  · intro hp
    rcases hnot_p_or_q with hnot_p | hq
    · exact absurd hp hnot_p
    · exact hq
  · intro hq
    rcases hp_or_not_q with hp | hnot_q
    · exact hp
    · exact absurd hq hnot_q
```

---

Put both directions together:

```lean4
theorem material_equivalence_3 {p q : Prop} :
    (p ↔ q) ↔ (p ∨ ¬q) ∧ (¬p ∨ q) :=
  Iff.intro material_equivalence_3_mp material_equivalence_3_mpr
```

---

### Exportation [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEYAeAHawCGwCWEB28A3ivAI7xTwBc8AClBCgL7UBQ8H8AFCYOREZ8QEmEFAJRDuJYV3LCoIsVQC88AEYBPdvADO0KBqA%3D%3D%3D) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEYAeAHawCGwCWEB28A3ivAI7xTwBc8AClBCgL7UBQ8H8AFCYOREZ8QEmEFAJRDuJYV3LCoIsVQC88AEYBPdvGx5gDeCCgB9CADNDKQxjwATQ%2BRAkQpTRhQoANmv1HT5yzbtNAGN8AGddAFcg4GhNAHbEJAxo%2FRR4xOTgfWcgA%3D%3D)

```lean4
theorem exportation {p q r : Prop} :
    (p ∧ q → r) → (p → (q → r)) := by
  intro hr_of_p_and_q hp hq
  apply hr_of_p_and_q
  constructor
  · exact hp
  · exact hq
```

---

### Importation [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBLWAHawCGxEQHbwG8V4BHeKeALngAUoIUBfKgKHnfgApjAkwi7L5QAlEPh9u8QOREpMeVGUAvPABGATzbwAztCjqgA) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBLWAHawCGxEQHbwG8V4BHeKeALngAUoIUBfKgKHnfgApjAkwi7L5QAlEPh9u8QOREpMeVGUAvPABGATzblEuYPXggoAfQgAzAyiOmygC%2FIQKADR6SgS%2FINGFCgA2qvYZNmLBiQaAO3wYAAeGADGwHooIWGRMY4sQA%3D)

```lean4
theorem importation {p q r : Prop} :
    (p → (q → r)) → (p ∧ q → r) := by
  rintro hr_of_p_of_q ⟨hp, hq⟩
  apply hr_of_p_of_q
  · exact hp
  · exact hq
```

## Idempotence and Contradiction

<!-- _class: title -->

---

### Idempotence of Disjunction [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBLAJnADhYYB2BjMA%2BhAGYHKIDOAVgK57CITbwDea8AXPAApQRoBfTgCh4Y%2BO0AphBPiAKIhkcAvPABGAT1HwK0KBqA) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBLAJnADhYYB2BjMA%2BhAGYHKIDOAVgK57CITbwDea8AXPAApQRoBfTgCh4Y%2BO0AphBPiAKIhkcAvPABGAT1HxcTCsCg1cwaJoDtSbHojwQaTWIA2YYsDvwwADwCGh67bFmoRAs%2BeAAKG3gAH18ASlczD29gX3i3Lx8bYSA%3D)


```lean4
theorem idempotence_of_disjunction {p : Prop} :
    p ↔ p ∨ p := by
  constructor
  · intro hp
    left
    exact hp
  · rintro (hp | hp)
    · exact hp
    · exact hp
```

---

### Idempotence of Conjunction [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBLAJnADhYYB2BjMA%2BhAGYG4TYBWArnsIhfAN5rwBc8AClBGgL7sAUPBHxWgFMIx8QOREUtgF54AIwCew%2BAGdoUNUA%3D) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEBLAJnADhYYB2BjMA%2BhAGYG4TYBWArnsIhfAN5rwBc8AClBGgL7sAUPBHxWgFMIx8QOREUtgF54AIwCew%2BOWwBnYFGq5g0dQHak2XRHgg06kZp16DR0fFNgAHgEMDVmy7dePtYm8FCI5jzwgBfk1gA08ASAl%2BS28B7ewL6CQA%3D%3D)


```lean4
theorem idempotence_of_conjunction {p : Prop} :
    p ↔ p ∧ p := by
  constructor
  · intro hp
    constructor
    · exact hp
    · exact hp
  · rintro ⟨hp, _⟩
    exact hp
```

---

### Law of Excluded Middle 🏛️ [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEYAeBjANgVwCZiwfVgEsss0x4BvAB3gC54AFKCKgXzoCh5v4bAKIngAamrQC88AEYBPLvADO0KDKA%3D%3D) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEYAeBjANgVwCZiwfVgEsss0x4BvAB3gC54AFKCKgXzoCh5v4bAKIngAamrQC88AEYBPLpKl4UAQwDOYZfBAjesgO3wyAM2CzuyRSmAaqu%2BFEIBzEMZ6Ik5y5o5A)

```lean4
theorem excluded_middle {p : Prop} :
    p ∨ ¬p := by
  by_cases hp : p
  · left
    exact hp
  · right
    exact hp
```

---

### Law of Non-Contradiction [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEA7CiD6BjFwoEMAmAlusASvAN4AO8AXPAApQSUC%2BtAUPF%2FADUAU1QOREvSgEpaAXngAjAJ6d4AZ2hR5QA%3D%3D) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEA7CiD6BjFwoEMAmAlusASvAN4AO8AXPAApQSUC%2BtAUPF%2FADUAU1QOREvSgEpaAXngAjAJ6d4UAomwR4gC%2FIQlADTwQyYKkqBL8gU5KlADay9BowrAAPHMT2V2QA%3D%3D%3D)

```lean4
theorem non_contradiction {p : Prop} :
    ¬(p ∧ ¬p) := by
  rintro ⟨hp, hnot_p⟩
  apply hnot_p
  exact hp
```

---

### Explosion [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEYAeAHANhAzgSwgO3gG8V4BHeALngAUoIUBfSgKHjfhMHIieAGpMCTCMpQC88AEYBPVvEzQoUoA) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEYAeAHANhAzgSwgO3gG8V4BHeALngAUoIUBfSgKHjfhMHIieAGpMCTCMpQC88AEYBPVvCjY8wOvEAX5CBQAaeCDwRgAfRSBL8mnIAZgEM0mCNLMp0Ezdr0pjSMwGNgml0A%3D)

```lean4
theorem explosion {p q : Prop} :
    p ∧ ¬p → q := by
  rintro ⟨hp, hnot_p⟩
  exfalso
  apply hnot_p
  exact hp
```

## Predicate Logic

Tactics also help with the quantifiers `∀` and `∃`.

[↩ Contents](#contents)

---

### Prove a `∀`: `intro`

`intro` introduces the variable, just as for implications:

```lean4
example {α : Type} {p q : α → Prop} :
    (∀ x, p x ∧ q x) → ∀ x, p x := by
  intro h x
  exact (h x).left
```

---

### Use and prove a `∃`: `rintro` and `exists`

`rintro` (or `rcases`) destructures a proof of `∃`, and `exists` provides the
witness:

```lean4
example {α : Type} {p q : α → Prop} :
    (∃ x, p x ∧ q x) → ∃ x, p x := by
  rintro ⟨w, hpw, _⟩
  exists w
```

---

### 🧩 `∃` and `∨` [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvQjcDwFzwCoE8rAL5JTwCO68qgSYTwAKATgPZSFoBQ8H8AFIMBE8IAGnjEQ8QBREpfgEp4gFMJufQcOniF%2FIWRAy0AXngAjbO3gBnBnTpGgA%3D)

Prove with tactics that `∃` distributes over `∨`:

```lean
example {α : Type} {p q : α → Prop} :
    (∃ x, p x ∨ q x) ↔ (∃ x, p x) ∨ (∃ x, q x) := by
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

---

### More examples

Let's do all the examples of the Predicate Logic slides again!

For each of them, follow 🧩 to try it yourself in the playground, and 🔓 to play
with the solution.

---

### Use a `∀`: apply it to a value [🧩](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8Bc8ByYAu9BJhPAAoBOA9lAL7wAUAFmvIABE8AdgDTwosCUDKADGgC88AEYBPAFDx4AZ1LFiUoA) [🔓](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8Bc8ByYAu9BJhPAAoBOA9lAL7wAUAFmvIABE8AdgDTwosCUDKADGgC88AEYBPAFDx4YKLHHxakoA%3D%3D%3D)

```lean4
example {p : Nat → Prop} (h : ∀ n, p n) : p 0 := by
  apply h
```

---

### Prove a `∀`, by definition [🧩](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEAuegAIngOyfAcmALgDQbwDU8ADPALzGI0BGAngFDzwDOA9gE7ctA%3D%3D) [🔓](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEAuegAIngOyfAcmALgDQbwDU8ADPALzGI0BGAngFDzwCW6eATgPYat43AGYxmQA)

```lean4
example : ∀ n : Nat, n + 0 = n := by
  intro n
  rfl
```

---

### `∀` and `∧` [🧩](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvQjcDwFzwCoE8rAL5JTwCO68qgSYTwAKATgPZSFoBQ8H8AFIABE8IAGnjEQ8QOREpfgEp4gFMJufQcOniF%2FIWRAy0AXngAjbO3gBnBnTpGgA%3D) [🔓](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvQjcDwFzwCoE8rAL5JTwCO68qgSYTwAKATgPZSFoBQ8H8AFIABE8IAGnjEQ8QOREpfgEp4gFMJufQcOniF%2FIWRAy0AXngAjbO3gBjBgDsAzgBc6AVxPWGdYwHb4AS3O2G8ABbGHGZWtg5OLpzw7l4%2B%2FIGcoGCO3H7SAHRwAGbW8dHejHGRHInJXKlaaXQeAOZ%2BORzuVfm%2BgBfkflBCfiSAl%2BSFnME29o7OufAl1v4io%2BP%2BmqxAA%3D%3D)


```lean4
example {α : Type} {p q : α → Prop} :
    (∀ x, p x ∧ q x) ↔ (∀ x, p x) ∧ (∀ x, q x) := by
  constructor
  · intro h
    constructor
    · intro x
      exact (h x).left
    · intro x
      exact (h x).right
  · rintro ⟨hp, hq⟩ x
    constructor
    · exact hp x
    · exact hq x
```

---

### Provide a witness [🧩](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEAuehgIngOyfAcmALgDQbwDU8AjPALzwDMSNARgJ4BQ88AzgPYBOvbIA%3D%3D%3D) [🔓](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEAuehgIngOyfAcmALgDQbwDU8AjPALzwDMSNARgJ4BQ88oAlgM54%2FwATKyA)

```lean4
example : ∃ n : Nat, n + 1 = 3 := by
  exists 2
```

---

### `∧` is a special case of `∃` [🧩](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL6bwAUKg5ERoCU8gKYTmDARPAPqlQA0tmAvPACMAngCh48AM75cuUUA%3D) [🔓](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL6bwAUKg5ERoCU8gKYTmDARPAPqlQA0tmAvPACMAngCh48AMb4AdgGcALrgCuE%2Bflxj4Advi4AltMX54gC%2FIAFl3hnUgS%2FJN40HoWyrUTTv2GCpi92t3xcSk5RRU1DUDteFAwVVd7KJi46xEgA%3D%3D)

```lean4
example {p q : Prop} : (p ∧ q) ↔ (∃ _ : p, q) := by
  constructor
  · rintro ⟨hp, hq⟩
    exists hp
  · rintro ⟨hp, hq⟩
    constructor
    · exact hp
    · exact hq
```

---

### `¬∃` is `∀ ¬` [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEA7CwD6YAeBLAzsHqWAZkakdAIYA2Vqyw8A3oI3A8AXPACoCeADmAF8mvdvFaAkwngAFKBF5C2AKHgr4ACgA1gYCJ4GADTwRGAJTxAKYTxAAES6DGo%2BwC88AEbdl8HNChugA%3D%3D%3D) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEA7CwD6YAeBLAzsHqWAZkakdAIYA2Vqyw8A3oI3A8AXPACoCeADmAF8mvdvFaAkwngAFKBF5C2AKHgr4ACgA1gYCJ4GADTwRGAJTxAKYTxAAES6DGo%2BwC88AEbdl8AMYREeKAFcPYGh3AHb4LERgWXgQenQMXRjeDHcVCl5eKm4YuMxU%2BExcfF1Q%2BCgIqIgY6ip4QAvyAHcDEF4GwEvyfPTM7JAa%2BAb8zApApIGgA%3D%3D)


```lean4
theorem not_exists_iff_forall_not {α : Type} {p : α → Prop} :
    (¬∃ x, p x) ↔ ∀ x, ¬p x := by
  constructor
  · intro hnot_ex x hpx
    apply hnot_ex
    exists x
  · rintro hall ⟨w, hpw⟩
    apply hall w
    exact hpw
```

---

### `¬∀` is `∃ ¬` 🏛️ [🧩](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEYAeBLAzsNB9AdhYWEAZrvlkdAIYA218A3oI3A8AXPACoCeADmAL4NureM0BJhPAAKUCNwEsAUPCXwAFABrAAETwkAGnhCkASnjjAwETa9ag6wC88AEadF8NNChOgA%3D) [🔓](https://live.lean-lang.org/#codez=C4Cwpg9gTmC2AEYAeBLAzsNB9AdhYWEAZrvlkdAIYA218A3oI3A8AXPACoCeADmAL4NureM0BJhPAAKUCNwEsAUPCXwAFABrAAETwkAGnhCkASnjjAwETa9ag6wC88AEadF8FDmDT4IPARrVnjrABjSjQwNE9kYXNdeCttZwB2xCRKQOAIpETkoho0CGclSm5uak5PbyxfApc3D0zlB04gkLDPbiRhA2qk5FT0kHbu7Nz8hsLi0ozqpWR0THigA%3D)


```lean4
theorem exists_not_of_not_forall {α : Type} {p : α → Prop} :
    (¬∀ x, p x) → ∃ x, ¬p x := by
  intro hnot_all
  by_cases hex : ∃ x, ¬p x
  · exact hex
  · exfalso
    apply hnot_all
    intro x
    by_cases hpx : p x
    · exact hpx
    · exfalso
      apply hex
      exists x
```

---

### Inclusion of sets: `intro` [🧩](https://live.lean-lang.org/#codez=JYWwDg9gTgLgBAWQIYwBYBtgCMB0ARFJHAZQFMYcAhJAZ2AGMAoR0gDyXHVLgG9BG4DgAuOABUAnmFIBfOAAoaceMLLw%2BASiGM42uAsCURIriAwol1CAvHCxitu6FGtA) [🔓](https://live.lean-lang.org/#codez=JYWwDg9gTgLgBAWQIYwBYBtgCMB0ARFJHAZQFMYcAhJAZ2AGMAoR0gDyXHVLgG9BG4DgAuOABUAnmFIBfOAAoaceMLLw%2BASiGM42uAsCURIriAwol1CAvHCxitcKMAB2MKBDis4gC%2FJUNADRwA%2BoCX5HAAtMGucIAQRKYG8MAKblEKgORE4VEwNmxI9PBejEA%3D%3D%3D)

```lean4
example {α : Type} (s t : Set α) :
    s ∩ t ⊆ s := by
  rintro x ⟨hs, _⟩ -- x ∈ s ∩ t is x ∈ s ∧ x ∈ t
  exact hs
```

---

### Equality of sets: `ext` [🧩](https://live.lean-lang.org/#codez=JYWwDg9gTgLgBAWQIYwBYBtgCMB0ARFJHAZQFMYcAhJAZ2AGMAoR0gDyXHVLgG9BG4DgAuOABUAnmFIBfOAAoaceMLLw%2BASiGM42uAsCURIrgBeQwYWCTWMVt3Qo1oA%3D) [🔓](https://live.lean-lang.org/#codez=JYWwDg9gTgLgBAWQIYwBYBtgCMB0ARFJHAZQFMYcAhJAZ2AGMAoR0gDyXHVLgG9BG4DgAuOABUAnmFIBfOAAoaceMLLw%2BASiGM42uAsCURIrgBeQwYWCTWMVrht4rOAFpHcQEVEcB4AgiXXAPxAKYQecN7wZjb0EAB2NDBQAK70MNA2AO1wUMCRsRBwgBfkqDQANHCoMICX5DbabEiJeaXFBRXaaRlZUDn5MA00TTrVtflFJeWMQA%3D%3D%3D)

```lean4
example {α : Type} (s t : Set α) :
    s ∩ t = t ∩ s := by
  ext x -- ⊢ x ∈ s ∩ t ↔ x ∈ t ∩ s
  constructor
  · rintro ⟨hs, ht⟩
    exact ⟨ht, hs⟩
  · rintro ⟨ht, hs⟩
    exact ⟨hs, ht⟩
```
