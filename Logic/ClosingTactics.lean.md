
<!-- frontmatter: frontmatter.yaml -->


Closing Tactics
================================================================================

## Contents

<style scoped>
section { font-size: 30px; }
</style>

1. [Closing a Goal](#closing-a-goal)
2. [`rfl`](#rfl)
3. [`decide`](#decide)
4. [`trivial`](#trivial)
5. [`grind`](#grind)
6. [Summary](#summary)

## Closing a Goal

Some tactics transform the goal into simpler ones: `intro`, `apply`,
`constructor`, etc.

Others **close** the goal: they prove it completely, or they fail.
Every branch of a proof ends with one of them.

[↩ Contents](#contents)

---

You already know some closing tactics:

  - `exact h`: here is the proof,

  - `assumption`: the proof is among the assumptions,

  - `contradiction`: the assumptions are contradictory.

Here are four more, which do some work for you: `rfl`, `decide`, `trivial` and
`grind`.

## `rfl`

`rfl` proves that `a = b` when both sides are **definitionally equal**.
(Roughly: when they reduce to the same value.) [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEAueAmeBqV8C88AsSuARgJ4BQ88ATgGYxlmiSwIDeUS8AClQPZQBfTh0AphPA6Ji5SrXpA%3D)

```lean4
example : 2 + 2 = 4 := by
  rfl
```

[↩ Contents](#contents)

---

It also works with some other reflexive relations, such as `↔`:

```lean4
example {p : Prop} : p ↔ p := by
  rfl
```

---

There is also a *term* named `rfl`. For an equality, these proofs are the same:

```lean4
example : 2 + 2 = 4 := by rfl

example : 2 + 2 = 4 := rfl
```

(See the *Equality and Reductions* slides for more on definitional equality.)

---

### What `rfl` cannot prove

Some equalities are true, but not by definition:

```lean
example (n : Nat) : 0 + n = n := by rfl
-- ❌ The left-hand side is not definitionally equal to the right-hand side
```

You need a theorem here, `Nat.zero_add`, or a more powerful tactic.

## `decide`

Some propositions can be settled by an algorithm: they are **decidable**.
`decide` runs this algorithm; if the answer is "true", the goal is closed. [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEAueAmeAeeBmJBeeARgJ7wAmwAxgJbkBQtoksCyANfABQ6DERPAIwAGAJR5CJctTpA%3D)

```lean4
example : 2 < 3 := by decide

example : ¬ (3 ∣ 10) := by decide
```

[↩ Contents](#contents)

---

### Finitely many cases [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEAuegAIngO3gHngRgAwA0G8AVCTgfkgLzwBGAngFDzwAmwAxgJafNA%3D)

`decide` can even check them all, one by one:

```lean4
example : ∀ n < 10, n * n < 100 := by
  decide
```

---

### What `decide` cannot prove

There must be something to compute, so no variables:

```lean
example (n : Nat) : n < n + 1 := by decide
-- ❌ Expected type must not contain free variables
```

And of course, the proposition has to be true:

```lean
example : 2 + 2 = 5 := by decide
-- ❌ `decide` proved that the proposition is false
```

## `trivial`

`trivial` tries a short list of simple tactics, until one of them closes the
goal: [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEAueAVATgVwYgvPARgJ7wAuaAlgG7lgwBQdoksCA3lEvAApoD2UAX3gAKABYdkUAJScJeIqQrVaDJtDicATPAA88AMxJ5xMlRr0gA%3D%3D)

```lean4
example : True := by trivial

example {p : Prop} (hp : p) : p := by trivial

example : 2 < 3 := by trivial
```

[↩ Contents](#contents)

---

### The list

| `trivial` tries           | It works if the goal is                  |
|---------------------------|------------------------------------------|
| `assumption`              | an assumption                            |
| `rfl`                     | true by computation                      |
| `contradiction`           | anything, from contradictory assumptions |
| `decide`                  | decidable, and true                      |
| `apply True.intro`        | `True`                                   |

---

And for `p ∧ q`, it tries `apply And.intro <;> trivial`.

This one is recursive, so `trivial` can handle nested conjunctions: [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL7wAUAFillAJRnnpap3XyDkRPACq4CuCHjALzwARgE8AUPHgAXXAEsAbvLAwJQA%3D)

```lean4
example {p q : Prop} (hp : p) (hq : q) : p ∧ True ∧ q := by
  trivial
```

---

### What `trivial` cannot prove

It doesn't make any choice, and doesn't introduce anything:

```lean
example {p q : Prop} (hp : p) : p ∨ q := by trivial
-- ❌ use `left` first

example {p : Prop} : p → p := by trivial
-- ❌ use `intro` first
```

---

### `trivial` in disguise [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEAuehgIngOyfAcmALgDQbwA88AzEgLzwBGAngFDzygCWAznh%2FAEyONQkWAmRpMyXIWJlKiGg2bwATsABmbdAkAX5LyIB%2BAPqBL8ngBaM%2FEBFRH1IUleZWwBubMDEZA%3D)

`exists 2` provides the witness, and then uses `try trivial`.
That's why it can close the goal:

```lean4
example : ∃ n : Nat, n < 3 := by
  exists 2

example : ∃ n : Nat, n < 3 := by
  refine ⟨2, ?_⟩ -- ⊢ 2 < 3
  trivial
```

---

### ⚠️ Tactic or theorem?

There is also a *theorem* named `trivial`:

```lean4
#check (trivial : True)
-- trivial : True
```

It only proves `True`! So `by trivial` (the tactic) can prove many things that
`trivial` (the theorem) can't.

## `grind`

`grind` is a powerful, general-purpose tactic. It can do many steps
on its own: [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8BO8Bc8AKGA9lAL47wqDkRPABTqAURJgJTyBJhLVWi4zZxi9gC88AEYBPAFDx4AcwwBLAHYATCUA)

```lean4
example {p q r : Prop} : p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r) := by
  grind
```

[↩ Contents](#contents)

---

### How does it work?

`grind` reasons *by contradiction*: it assumes that the goal is false, and
deduces new facts from what it knows, until it finds a contradiction.

It knows about logic, equalities, arithmetic and algebra.
And it splits cases when it needs to.

(So it may use excluded middle 🏛️, even when you could do without it.)

---

### Equalities [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEAKAZvAXPAcmALvQSYRa4CUSY8ARvAMbpE6mIAWYVG5AvJY09WzfC4VSaAFDwJ8VJykC0QgJ7j4AcwBOASwB2AE1FA%3D)

If two terms are equal, `grind` can replace one with the other, anywhere:

```lean4
example (f : Nat → Nat) (a b c : Nat) (hab : a = b) (hcb : c = b) :
    f a = f c := by
  grind
```

---

### Arithmetic and algebra [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEAKM8BG8Bc8CSA7ALgJRIAWm8KAPGsYiQOTnrUoDU8ATMVugLwXx2ARkz9UATwBQ8eAHMATgEtcAE0mTQkWAmRpyeIuV3tUxAHqd4%2FFBY6DLAKgFP0J%2BLdFopMhcrVA)


```lean4
example (a b : Int) (h : a < b) (h' : b < a + 2) : b = a + 1 := by
  grind

example (a b : Int) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  grind
```

---

### Use your definitions [▶️](https://live.lean-lang.org/#codez=CYUwZgBALgTglgBwDYggCgHYQFwQHICGUAlDgLwRYDUlENGAUAyAB4EC2yqmO%2BRpuWIhS0KAZggAqWtgoAjAJ4MIEAObwMwCAG0hXALoQAtEYgADdXE1mIBJAHsMqMAThIAzgyA%3D)

`grind` doesn't look inside your definitions. Ask for it with `grind [...]`:

```lean4
def triple (n : Nat) := n + n + n

example (n : Nat) : triple n = 3 * n := by
  grind [triple] -- `grind` alone fails
```

You can give it some theorems, too.

---

### No induction

`grind` won't do an induction for you. Consider:

```lean4
def sumUpTo : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + sumUpTo n
```

```lean
example (n : Nat) : 2 * sumUpTo n = n * (n + 1) := by
  grind [sumUpTo]
-- ❌ `grind` failed
```

---

But if you start the induction, `grind` deals with each case: [▶️](https://live.lean-lang.org/#codez=CYUwZgBAzgrgtgVQA4BUD2EBcEByBDAFwkCTCXQgKAggB8IAGCAXgD57KaIA7CAaggEYmrABTc%2B%2FAJS9o8ZOi7lyIAB544SADYgIorGQJTsAJggAqGYlQZujLmZ1iBh2wCMAnuwCWnYDADGBJ5o3NwA7p4EABbstABeIABOGCwQAOYJ3sAQANqwlugAujEyfn52npFCaRk%2BOXlyaEVAA)

```lean4
example (n : Nat) : 2 * sumUpTo n = n * (n + 1) := by
  induction n with
  | zero => grind [sumUpTo]
  | succ n ih => grind [sumUpTo]
```

This is a good way to use `grind`: make the important choices yourself, and let
it deal with the details.

## Summary

| Tactic          | Closes the goal when                       |
|-----------------|--------------------------------------------|
| `rfl`           | both sides are definitionally equal        |
| `decide`        | an algorithm finds that it is true         |
| `trivial`       | one simple tactic is enough                |
| `grind`         | it finds a contradiction (many steps)      |

[↩ Contents](#contents)

---

### Which one should I use?

The simplest one that works! It tells the reader why the goal is true:

  - `rfl`: "just compute",

  - `grind`: "there is a proof, but you have to trust me".

And while you are learning, try without `grind` first: it is very good at
solving exercises, but you won't learn much!

---

### 🧩 Which tactic? [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEAueBtAjAGngJgLoDo4A7AcwBcALeAXhyVoCMBPeAZwHsAnTpgKF9CRYCZAHZ4gYiJ4AFmz14zNlx79B0OPADeUJPAAKndlAC%2B8ABQUdyKAEpdOwORE8ACqcAriMYsO3PgPDqCGZgCroAcmBkdha6IQA8CnbIcgBU8CEA1PBo8AmpoYheSr68QA)

Close each goal with `rfl`, `decide`, `trivial` or `grind`:

```lean
example : [1, 2].length = 2 := by sorry

example : 7 ∣ 42 := by sorry

example {p : Prop} (hp : p) : p ∧ True := by sorry

example (a b : Nat) (h : a < b) : 2 * a + 1 < 2 * b := by sorry
```

---

### 🔓 [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEAueBtAjAGngJgLoDo4A7AcwBcALeAXhyVoCMBPeAJwDMYAoL0SWBMgDs8QMRE8ACzZ68ZvAAmwAMYBLRTz7Q48AN5Qk8AAqsA9lAC%2B8ABQV9yKAEoD%2BwORE8ACqsAroMYsyrCoAbipg3LzgWghWYLIGAHJgZE42BrEAPLJOyNIAVPCxANTwaPCZeXGIfvAkgUTyXEA)


```lean4
example : [1, 2].length = 2 := by rfl

example : 7 ∣ 42 := by decide

example {p : Prop} (hp : p) : p ∧ True := by trivial

example (a b : Nat) (h : a < b) : 2 * a + 1 < 2 * b := by grind
```
