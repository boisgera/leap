
```lean4
import Mathlib
```

<!-- frontmatter: frontmatter.yaml -->


Boolean Logic
================================================================================

## Contents

1. [Booleans](#booleans)
2. [Boolean Operators](#boolean-operators)
3. [Derived Operators](#derived-operators)
4. [Are Booleans Enough?](#are-booleans-enough)

**[Appendix](#appendix)**:

- [Boolean Algebras](#appendix---boolean-algebras)

## Booleans

```lean4
#print Bool
-- inductive Bool : Type
-- number of parameters: 0
-- constructors:
-- Bool.false : Bool
-- Bool.true : Bool
```


[↩ Contents](#contents)

## Boolean Operators

The main ones:


```lean4
#check Bool.not -- !
-- Bool.not (x : Bool) : Bool
#check Bool.and -- &&
-- Bool.and (x y : Bool) : Bool
#check Bool.or -- ||
-- Bool.or (x y : Bool) : Bool
```


[↩ Contents](#contents)

---


| `a`     | `b`     | `!a`    | `a && b` | `a \|\| b` |
|---------|---------|---------|----------|------------|
| `false` | `false` | `true`  | `false`  | `false`    |
| `false` | `true`  | `true`  | `false`  | `true`     |
| `true`  | `false` | `false` | `false`  | `true`     |
| `true`  | `true`  | `false` | `true`   | `true`     |

---

### ⚙️ Implementation

If you explore Lean's source code, you will find that these operators are
defined with `Bool.rec`, the **recursor** of `Bool`.

ℹ️ This is **not** crucial! We only explain it "just in case", so that you are
not puzzled if you stumble on it. Pattern matching (coming next) is all you
really need.

---


```lean4
#print Bool.not
-- def Bool.not : Bool → Bool :=
-- fun x => Bool.rec true false x
#print Bool.and
-- def Bool.and : Bool → Bool → Bool :=
-- fun x y => Bool.rec false y x
#print Bool.or
-- def Bool.or : Bool → Bool → Bool :=
-- fun x y => Bool.rec y true x
```


---

The signature of `Bool.rec`:


```lean4
#check @Bool.rec
-- @Bool.rec :
--   {motive : Bool → Sort u_1} →
--   motive false → motive true →
--   (t : Bool) → motive t
```


Give a value for `false` and a value for `true`, get a value for any `t : Bool`.

---

For our operators, the `motive` (the type of the result) is always `Bool`:

```lean
Bool → Bool → Bool → Bool
```

---

`Bool.rec f t x` is "`f` if `x` is `false`, `t` if `x` is `true`":


```lean4
example {f t : Bool} : Bool.rec f t false = f := rfl
example {f t : Bool} : Bool.rec f t true = t := rfl
```


So `x && y`, that is `Bool.rec false y x`, is

  - `false` if `x` is `false`,
  - `y` if `x` is `true`.

---

### 💡 With Pattern Matching

The `Prelude` also has a more readable version of each operator:

```lean
def Bool.Internal.not : Bool → Bool
  | true  => false
  | false => true
```

---

```lean
def Bool.Internal.and (x y : Bool) : Bool :=
  match x with
  | false => false
  | true  => y
```

```lean
def Bool.Internal.or (x y : Bool) : Bool :=
  match x with
  | true  => true
  | false => y
```

---

Both versions are provably equal:


```lean4
#check Bool.not_eq_internalNot
-- Bool.not_eq_internalNot : not = Bool.Internal.not
#check Bool.and_eq_internalAnd
-- Bool.and_eq_internalAnd : and = Bool.Internal.and
#check Bool.or_eq_internalOr
-- Bool.or_eq_internalOr : or = Bool.Internal.or
```


Proofs use the `Bool.rec` version, compiled code the `match` version.

---

### Short-Circuit Evaluation

`y` is only evaluated when `x` is not enough to conclude:


```lean4
def loud (b : Bool) : Bool :=
  dbg_trace "evaluated!"
  b

#eval false && loud true -- false
#eval true || loud true  -- true
#eval true && loud true  -- evaluated! true
```


---

### Secondary Operators

- `a ⇨ b`: (Heyting) implication (`\himp`)

- `a ⇔ b`: (Heyting) bi-implication (`\bihimp`)

- `a ^^ b`: exclusive or (`Bool.xor`).

---

| `a`     | `b`     | `a ⇨ b` | `a ⇔ b` | `a ^^ b` |
|---------|---------|---------|---------|----------|
| `false` | `false` | `true`  | `true`  | `false`  |
| `false` | `true`  | `true`  | `false` | `true`   |
| `true`  | `false` | `false` | `false` | `true`   |
| `true`  | `true`  | `true`  | `true`  | `false`  |


## Derived Operators

<style scoped>
section { font-size: 36px; }
</style>

`!` and `&&` are enough to define all the other operators:

| Operator   | Definition                |
|------------|---------------------------|
| `a \|\| b` | `!(!a && !b)`             |
| `a ⇨ b`    | `!(a && !b)`              |
| `a ⇔ b`    | `(a ⇨ b) && (b ⇨ a)`      |
| `a ^^ b`   | `(a \|\| b) && !(a && b)` |

[↩ Contents](#contents)

---

### Or

"`a` or `b`" means "`a` and `b` are not both false":

| `a`     | `b`     | `!a && !b` | `a \|\| b` |
|---------|---------|------------|------------|
| `false` | `false` | `true`     | `false`    |
| `false` | `true`  | `false`    | `true`     |
| `true`  | `false` | `false`    | `true`     |
| `true`  | `true`  | `false`    | `true`     |

This is one of **De Morgan's laws**.

---

Lean can check the truth table for us: consider every value of `a` and `b`,
then compute.


```lean4
example {a b : Bool} : (a || b) = !(!a && !b) :=
  match a, b with
  | false, false => rfl -- false = false
  | false, true  => rfl -- true = true
  | true,  false => rfl -- true = true
  | true,  true  => rfl -- true = true
```


In each case, both sides compute to the same value: `rfl` is enough.

---

The same proof with tactics: `cases` does the case analysis.


```lean4
example {a b : Bool} : (a || b) = !(!a && !b) := by
  cases a
  · cases b
    · rfl -- a = false, b = false
    · rfl -- a = false, b = true
  · cases b
    · rfl -- a = true, b = false
    · rfl -- a = true, b = true
```


---

`tac₁ <;> tac₂` runs `tac₂` on every goal produced by `tac₁`:


```lean4
example {a b : Bool} : (a || b) = !(!a && !b) := by
  cases a <;> cases b <;> rfl
```


---

### Implication

"`a` implies `b`" means "we never have `a` without `b`":


```lean4
example {a b : Bool} : (a ⇨ b) = !(a && !b) := by
  cases a <;> cases b <;> rfl
```


---

### Bi-implication

Implication, both ways:


```lean4
open scoped symmDiff -- enables the ⇔ notation

example {a b : Bool} : (a ⇔ b) = ((a ⇨ b) && (b ⇨ a)) := by
  cases a <;> cases b <;> rfl

example {a b : Bool} :
    (a ⇔ b) = (!(a && !b) && !(b && !a)) := by
  cases a <;> cases b <;> rfl
```


---

### Exclusive Or

One or the other, but not both:


```lean4
example {a b : Bool} : (a ^^ b) = ((a || b) && !(a && b)) := by
  cases a <;> cases b <;> rfl

example {a b : Bool} :
    (a ^^ b) = (!(!a && !b) && !(a && b)) := by
  cases a <;> cases b <;> rfl
```


---

### Even Fewer Operators?

`!` and `&&` can themselves be derived from a single operator, "not and":


```lean4
def nand (a b : Bool) : Bool := !(a && b)
```


So `nand` alone is enough to define all the operators!

---


```lean4
example {a : Bool} : (!a) = nand a a := by
  cases a <;> rfl

example {a b : Bool} :
    (a && b) = nand (nand a b) (nand a b) := by
  cases a <;> cases b <;> rfl
```


## Are Booleans Enough?

<style scoped>
section { font-size: 36px; }
</style>

Could we represent every logical statement by a `Bool`?

For concrete numbers, it works: a computation gives the answer.


```lean4
#eval Nat.Prime 11 && Nat.Prime 13 -- true
#eval Nat.Prime 13 && Nat.Prime 15 -- false
```


(11, 13) is a pair of **twin primes**, (13, 15) is not.

[↩ Contents](#contents)

---

### ℹ️ `Nat.Prime` Is Not a Boolean Function

It returns a proposition, not a boolean:


```lean4
#check Nat.Prime
-- Nat.Prime (p : ℕ) : Prop
```


But there is an algorithm to check if a given number is prime: try all the
possible divisors. The proposition is **decidable**.

---

Mathlib declares such an algorithm, as an instance of the `Decidable` type class:


```lean4
#synth ∀ (n : Nat), Decidable (Nat.Prime n)
-- Nat.decidablePrime

#check Nat.decidablePrime
-- Nat.decidablePrime (p : ℕ) : Decidable (Nat.Prime p)
```


---

Given this instance, `decide` turns the proposition into a boolean:


```lean4
#eval decide (Nat.Prime 11) -- true
```


Lean inserts `decide` for us when a `Bool` is expected:


```lean4
#check (Nat.Prime 11 && Nat.Prime 13)
-- decide (Nat.Prime 11) && decide (Nat.Prime 13) : Bool
```


---

### Bounded Search

Is there a pair of twin primes between `m` and `m + k`?


```lean4
def twinPrimesIn (m k : Nat) : Bool :=
  (List.range (k + 1)).any fun i =>
    Nat.Prime (m + i) && Nat.Prime (m + i + 2)

#eval twinPrimesIn 90 5  -- false
#eval twinPrimesIn 90 20 -- true (101 and 103)
```


A finite number of checks: still a `Bool`.

---

### The Twin Prime Conjecture

There are infinitely many twin primes: whatever the number `m`,
there is a pair beyond it.


```lean4
def TwinPrimes : Prop :=
  ∀ m, ∃ n ≥ m, Nat.Prime n ∧ Nat.Prime (n + 2)

#check TwinPrimes
-- TwinPrimes : Prop
```


Lean accepts the statement ... but nobody knows if it is true!

---

### No Evaluation

```lean
#eval TwinPrimes
-- ❌ failed to synthesize
--      Decidable TwinPrimes
```

Checking every `m`, and for each one searching among all the `n ≥ m`, would
never end. Lean knows no algorithm to get `true` or `false`.

---

And a proposition is not a boolean:

```lean
def twinPrimes : Bool := TwinPrimes
-- ❌ Type mismatch: `TwinPrimes` has type `Prop`
--    but is expected to have type `Bool`
```

---

### But We Can Reason About It!

If there are infinitely many twin primes, there are infinitely many primes:


```lean4
theorem primes_of_twinPrimes :
    TwinPrimes → ∀ m, ∃ n ≥ m, Nat.Prime n := by
  intro h m
  have ⟨n, n_ge_m, n_prime, _⟩ := h m
  exact ⟨n, n_ge_m, n_prime⟩
```


We don't need to know whether `TwinPrimes` is true to prove this.

---

### `Bool` vs `Prop`

| `Bool`                 | `Prop`                   |
|------------------------|--------------------------|
| a value                | a statement              |
| computed               | proved (or disproved)    |
| `true` or `false`      | maybe still unknown      |
| `!`, `&&`, `\|\|`      | `¬`, `∧`, `∨`, `∀`, `∃`  |

To represent statements and proofs *in general*, we need `Prop`.

---

<!-- _class: title -->

Appendix
================================================================================

[↩ Contents](#contents)

## Appendix - Boolean Algebras

The booleans form a boolean algebra: `Bool` has an instance of the
`BooleanAlgebra` type class:


```lean4
#check BooleanAlgebra
-- BooleanAlgebra.{u} (α : Type u) : Type u
```


[↩ Contents](#contents)

---


```lean4
#check (inferInstance : BooleanAlgebra Bool)
-- inferInstance : BooleanAlgebra Bool
```

---

For any type `α`, the type of sets of elements of `α` is also a boolean algebra.

```lean4
universe u in
#check fun (α : Type u) =>
  (inferInstance : BooleanAlgebra (Set α))
-- fun α => inferInstance :
--   (α : Type u) → BooleanAlgebra (Set α)
```


---

### About `BooleanAlgebra` [▶️](https://live.lean-lang.org/#codez=JYWwDg9gTgLgBAWQIYwBYBtgCMBQODEYUwAdvAEIQToCmSJAgugOY1ZRJA)


```lean4
#print BooleanAlgebra
```


Provides a bunch of new constructs, operator syntax and propositions.

---

### Order

```lean
LE.le : α → α → Prop
```

```lean
LT.lt : α → α → Prop :=
  fun a b => a ≤ b ∧ ¬b ≤ a
```

---

```lean
Preorder.le_refl :
  ∀ (a : α), a ≤ a
Preorder.le_trans :
  ∀ (a b c : α), a ≤ b → b ≤ c → a ≤ c
Preorder.lt_iff_le_not_ge :
  ∀ (a b : α), a < b ↔ a ≤ b ∧ ¬b ≤ a := by
  intros; rfl
```

```lean
PartialOrder.le_antisymm :
  ∀ (a b : α), a ≤ b → b ≤ a → a = b
```

---

### Examples


```lean4
#eval false ≤ true -- true
#eval false < true -- true

example : false ≤ false :=
  Preorder.le_refl false
```

---

### (Semi-)Lattice

```lean
SemilatticeSup.sup : α → α → α
SemilatticeSup.le_sup_left :
  ∀ (a b : α), a ≤ SemilatticeSup.sup a b
SemilatticeSup.le_sup_right :
  ∀ (a b : α), b ≤ SemilatticeSup.sup a b
SemilatticeSup.sup_le :
  ∀ (a b c : α), a ≤ c → b ≤ c → SemilatticeSup.sup a b ≤ c
```

---

### (Semi-)Lattice, continued

```lean
SemilatticeInf.inf : α → α → α
SemilatticeInf.inf_le_left :
  ∀ (a b : α), Lattice.inf a b ≤ a
SemilatticeInf.inf_le_right :
  ∀ (a b : α), Lattice.inf a b ≤ b
SemilatticeInf.le_inf :
  ∀ (a b c : α), a ≤ b → a ≤ c → a ≤ Lattice.inf b c
```

---

```lean
DistribLattice.le_sup_inf :
  ∀ (x y z : α), (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ y ⊓ z
```

---


Operators:

  - `sup` is `⊔` (type `\sup`),
  - `inf` is `⊓` (type `\inf`).

For the booleans:

  - `⊔` is defined as `Bool.or`,
  - `⊓` is defined as `Bool.and`.

---
#### Examples


```lean4
#eval false ⊔ false -- false
#eval false ⊔ true  -- true
#eval true ⊔ false  -- true
#eval true ⊔ true   -- true

#eval false ⊓ false -- false
#eval false ⊓ true  -- false
#eval true ⊓ false  -- false
#eval true ⊓ true   -- true
```


---

### Misc.

```lean
Compl.compl : α → α
```

```lean
SDiff.sdiff : α → α → α := fun x y => x ⊓ yᶜ
```

```lean
HImp.himp : α → α → α := fun x y => y ⊔ xᶜ
```

```lean
Top.top : α
Bot.bot : α
```

---


```lean4
#eval falseᶜ        -- true. Type \, ^ and c to get ᶜ
#eval false \ true  -- false
#eval true ⇨ true   -- true. Type \himp to get ⇨ (Heything implication)
#eval (⊤ : Bool)    -- true. Type \top to get ⊤
#eval (⊥ : Bool)    -- false. Type \bot to get ⊥.
```

---

Note that by definition, the Heyting implication works as expected for booleans:


```lean4
example {a b : Bool} : a ⇨ b = (b || !a) := by rfl
```

---

### Boolean Algebra

The outer layer of the type class provides propositions:

```lean
BooleanAlgebra.inf_compl_le_bot : ∀ (x : α), x ⊓ xᶜ ≤ ⊥
BooleanAlgebra.top_le_sup_compl : ∀ (x : α), ⊤ ≤ x ⊔ xᶜ
BooleanAlgebra.le_top : ∀ (a : α), a ≤ ⊤
BooleanAlgebra.bot_le : ∀ (a : α), ⊥ ≤ a
BooleanAlgebra.sdiff_eq : ∀ (x y : α), x \ y = x ⊓ yᶜ := by
  aesop
BooleanAlgebra.himp_eq : ∀ (x y : α), x ⇨ y = y ⊔ xᶜ := by
  aesop
```

---

### Examples


```lean4
example : (false && !false) ≤ false :=
  BooleanAlgebra.inf_compl_le_bot false
example : true ≤ (false || !false) :=
  BooleanAlgebra.top_le_sup_compl false
example : false ≤ true :=
  BooleanAlgebra.le_top false
example : false ≤ true :=
  BooleanAlgebra.bot_le true
```


---

#### 🧩 `(true && false) = false`

Prove that

```lean
(true && false) = false
```

using
  - the definition of `inf` as `&&` for bools,
  - the propositions in `BooleanAlgebra`.

---

#### Playground [▶️](https://live.lean-lang.org/#codez=JYWwDg9gTgLgBAWQIYwBYBtgCMBQO0Cm0BIcMUArgQPrAB2AZtQ0ugM43o0vsFwBcZSn0DJRHB4c4gEyJxrSfwC8OOHDbQoATzyFipCZxrkqtRszl9B%2B6UKpwxVxctXqt%2BVESgkbNek33UCAEczXgFvO1lQhUj5JRU1KE1td104ACEICHQAOiMaJDoAExCOAOCHOAAKPLgAMlqYggBKOGiHOOdEjSA)

4 steps to the goal:

```lean
theorem true_inf_false_le_false : true ⊓ false ≤ false :=
  sorry

theorem false_le_true_inf_false : false ≤ true ⊓ false :=
  sorry

theorem true_inf_false_eq_false : true ⊓ false = false :=
  sorry

theorem Bool.true_band_false_eq_false : (true && false) = false :=
  sorry
```

---

#### 🔓 Solution [▶️](https://live.lean-lang.org/#codez=JYWwDg9gTgLgBAWQIYwBYBtgCMBQO0Cm0BIcMUArgQPrAB2AZtQ0ugM43o0vsFwBcZSn0DJRHB4c4gEyJxrSfwC8OOHABCECFyR0AgugDmBLFCQA6ekwDGEcOmpdqWCPHJU8hYqQmcarmheY5PkFvaSEqODFQxWU1DS1dAyMTUycYez4ACj9I2V4ASndUIigScP9GQN5qAgBHKvly3NCFPPklFQAFJFhgVgB5KAATAihTB20YYDYATxBSWJVs4Wag%2FLhFtr5Nv1pK7wyG7ZUVA4ddgO8ikrL1TVNd7SGjmvrouGWIgDIvrfXW6Idcp7JgHOpHIA)


```lean4
theorem true_inf_false_le_false : true ⊓ false ≤ false :=
  BooleanAlgebra.inf_compl_le_bot true

theorem false_le_true_inf_false : false ≤ true ⊓ false :=
  BooleanAlgebra.bot_le (true ⊓ false)

theorem true_inf_false_eq_false : true ⊓ false = false :=
  PartialOrder.le_antisymm
    (true ⊓ false)
    false
    true_inf_false_le_false
    false_le_true_inf_false

theorem Bool.true_and_false_eq_false : (true && false) = false :=
  true_inf_false_eq_false
```
