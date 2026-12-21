
```lean4
import Mathlib
```

<!--
theme: uncover
headingDivider: [2]
style: |
  @import url('https://fonts.googleapis.com/css2?family=Fira+Code:wght@400;500&display=swap');
  section code,
  section pre,
  section :is(pre, marp-pre) > code {
    font-family: 'Fira Code', monospace;
  }
  section { text-align: left; }
  section.title { text-align: center; }
  section.title :is(pre, marp-pre) { display: none; }
_class: title
-->

Rewrite rules
================================================================================

Rewrite equalities
--------------------------------------------------------------------------------

The `rewrite` tactic uses an equality to perform a substitution:

```lean4
example {n : ℕ} (hn : n = 1) : n + 1 = 2 := by
  rewrite [hn] -- new goal: ⊢ 1 + 1 = 2
  rfl
```


(The `rfl` tactic then checks if the left-hand side and the right-hand are
**definitionally equal**, which is true.)

---

The `rw` tactic is usually preferred to `rewrite`:

```lean4
example {n : ℕ} (hn : n = 1) : n + 1 = 2 := by
  rw [hn] -- ⊢ 1 + 1 = 2, which is automatically closed.
```


---

 - `rw` has the same syntax than `rewrite`,
 - but applies automatically a weak version of `rfl` afterwards.

(`with_reducible rfl`, which only expands
definition marked explicitly as `@[reducible]`;
by default, definitions are only semi-reducible).

---

By default, rewrites use an equality `a = b` to transform `a` into `b`.
To perform the converse substitution, we can use the symmetry
of the equality :

```lean4
example {n : ℕ} (hn : 1 = n) : n + 1 = 2 := by
  -- 🙁 doesn't work as expected
  rw [hn] -- ⊢ n + n = 2
  sorry

#check Eq.symm
-- Eq.symm.{u} {α : Sort u} {a b : α} (h : a = b) : b = a

example {n : ℕ} (hn : 1 = n) : n + 1 = 2 := by
  rw [hn.symm]
```

---

However `rw` has a simpler syntax to do that:

```lean4
example {n : ℕ} (hn : 1 = n) : n + 1 = 2 := by
  rw [← hn]
```

---

The equality used in `rw` can depend on parameters.

---

For example, theorems `Nat.add_zero` and `Nat.mul_one` provide
equalities given a natural number `n`:

```lean4
#check Nat.add_zero
-- Nat.add_zero (n : ℕ) : n + 0 = n

#check Nat.mul_one
-- Nat.mul_one (n : ℕ) : n * 1 = n
```

---

So we could already use `Nat.add_zero n` and `Nat.mul_one n` with `rw`:

```lean4
example {n : ℕ} : (n + 0) * 1 = n := by
  rw [Nat.add_zero n] -- ⊢ n * 1 = n
  rw [Nat.mul_one n]  -- Goals accomplished!
```

---

Equivalently:

```lean4
example {n : ℕ} : (n + 0) * 1 = n := by
  rw [Nat.mul_one (n + 0)] -- ⊢ n + 0 = n
  rw [Nat.add_zero n]      -- Goals accomplished!
```

---

You can also use the hole `_` argument to let Lean try to infer from the
context what the argument of the theorem should be:

```lean4
example {n : ℕ} : (n + 0) * 1 = n := by
  rw [Nat.add_zero _] -- ⊢ n * 1 = n
  rw [Nat.mul_one _]  -- Goals accomplished!

example {n : ℕ} : (n + 0) * 1 = n := by
  rw [Nat.mul_one _]  -- ⊢ n + 0 = n
  rw [Nat.add_zero _] -- Goals accomplished!
```

---

Equivalently, don't mention the argument at all:

```lean4
example {n : ℕ} : (n + 0) * 1 = n := by
  rw [Nat.add_zero] -- ⊢ n * 1 = n
  rw [Nat.mul_one]  -- Goals accomplished!

example {n : ℕ} : (n + 0) * 1 = n := by
  rw [Nat.mul_one]  -- ⊢ n + 0 = n
  rw [Nat.add_zero] -- Goals accomplished!
```

---

These rewrite sequence has a terser form:

```lean4
example {n : ℕ} : (n + 0) * 1 = n := by
  rw [Nat.add_zero, Nat.mul_one] -- Goals accomplished!

example {n : ℕ} : (n + 0) * 1 = n := by
  rw [Nat.mul_one, Nat.add_zero] -- Goals accomplished!
```

---

You can still see the stage of the proof if you put your cursor between
two terms between the brackets. It's even more obvious with the following
indendation:

```lean4
example {n : ℕ} : (n + 0) * 1 = n := by
  rw [
    Nat.add_zero, -- ⊢ n * 1 = n
    Nat.mul_one   -- Goals accomplished!
  ]

example {n : ℕ} : (n + 0) * 1 = n := by
  rw [
    Nat.mul_one, -- ⊢ n + 0 = n
    Nat.add_zero -- Goals accomplished!
  ]
```

---

  - By default a rewrite will target the goal.

  - Target an hypothesis `h` instead with:

    ```lean
    rw [...] at h
    ```

---


```lean4
example {n : ℕ} (hn : n + 0 = 1) : n + 1 = 2 := by
  rw [Nat.add_zero] at hn -- hn : n = 1
  rw [hn]                 -- Goals accomplished!
```

---

The bare `rw` is actually a shortcurt for `rw ... at ⊢`:

```lean4
example {n : ℕ} (hn : n + 0 = 1) : n + 1 = 2 := by
  rw [Nat.add_zero] at hn -- hn : n = 1
  rw [hn] at ⊢            -- Goals accomplished!
```


**Turnstile.** To get  `⊢`, type `\ | -`.

---

You can perform rewrites at several places at once:

```lean4
example {n : ℕ} (hn : n + 0 = 1) : (n + 1) + 0 = 2 := by
  rw [Nat.add_zero] at hn ⊢ -- hn : n = 1, ⊢ n + 1 = 2
  rw [hn]                   -- Goals accomplished!
```

---

You can target all assumptions and the goal at once:

```lean4
example {n : ℕ} (hn : n + 0 = 1) : (n + 1) + 0 = 2 := by
  rw [Nat.add_zero] at * -- hn : n = 1, ⊢ n + 1 = 2
  rw [hn]                -- Goals accomplished!
```

---

You can combine this with several rewrites:

```lean4
example {n : ℕ} (hn : n + 0 = 1) : (n + 1) + 0 = 2 := by
  rw [Nat.add_zero, hn] at * -- Goals accomplished!
```

---

With an explicit list of places, the rewrite must work at **every** place.
With `at *`, places where it doesn't apply are skipped: it only has to work
**somewhere**.

```lean4
example {n : ℕ} (hn : n = 1) : n + 0 = 1 := by
  rw [Nat.add_zero] at hn ⊢ -- ❌ won't work: no `?n + 0` in hn
  exact hn

example {n : ℕ} (hn : n = 1) : n + 0 = 1 := by
  rw [Nat.add_zero] at * -- hn is skipped, ⊢ n = 1
  exact hn
```



Rewrite definitions
--------------------------------------------------------------------------------



You can rewrite global definitions:

```lean4
def answer := 42

example : answer + 1 = 43 := by
  rw [answer]
```

---

That works in simple cases but often, you need to actually
using the generated equations `eq_def` associated to the definition:

```lean4
#print answer.eq_def
-- @[backward_defeq] theorem answer.eq_def : answer = 42 :=
-- Eq.refl answer

example : answer + 1 = 43 := by
  rw [answer.eq_def]
```

---

When a definition is a pattern match, several equations are generated

```lean4
def fact : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * fact n
```

---

```lean4
#check fact.eq_def
-- fact.eq_def (x✝ : ℕ) :
--   fact x✝ =
--     match x✝ with
--     | 0 => 1
--     | n.succ => (n + 1) * fact n

#check fact.eq_1
-- fact.eq_1 : fact 0 = 1

#check fact.eq_2
-- fact.eq_2 (n : ℕ) : fact n.succ = (n + 1) * fact n
```

---
Example in a proof:


```lean4
example (n : ℕ) : fact (n + 2) = (n + 2) * (n + 1) * fact n := by
  rw [fact]
  -- ⊢ (n + 1 + 1) * fact (n + 1) = (n + 2) * (n + 1) * fact n
  rw [fact]
  -- ⊢ (n + 1 + 1) * ((n + 1) * fact n) = (n + 2) * (n + 1) * fact n
  grind
```

---

This is equivalent to the more targetted:

```lean4
example (n : ℕ) : fact (n + 2) = (n + 2) * (n + 1) * fact n := by
  rw [fact.eq_2 (n + 1)]
  -- ⊢ (n + 1 + 1) * fact (n + 1) = (n + 2) * (n + 1) * fact n
  rw [fact.eq_2 n]
  -- ⊢ (n + 1 + 1) * ((n + 1) * fact n) = (n + 2) * (n + 1) * fact n
  grind
```

---

We can also conclude the proof with manual rewrites
instead of the general-purpose tactic `grind`.

---

To do this, we declare and prove a local proposition `hn` that
states that `n + 1 + 1 = n + 2`, then perform rewrites with this
equality.


```lean4
example (n : ℕ) : fact (n + 2) = (n + 2) * (n + 1) * fact n := by
  rw [fact.eq_2 (n + 1)]
  -- ⊢ (n + 1 + 1) * fact (n + 1) = (n + 2) * (n + 1) * fact n
  rw [fact.eq_2 n]
  -- ⊢ (n + 1 + 1) * ((n + 1) * fact n) = (n + 2) * (n + 1) * fact n
  have hn : n + 1 + 1 = n + 2 := by rfl
  rw [hn]
  -- ⊢ (n + 2) * ((n + 1) * fact n) = (n + 2) * (n + 1) * fact n
  rw [Nat.mul_assoc]
```

---

The compact version where we "inline" the intermediate lemma:

```lean4
example (n : ℕ) :  fact (n + 2) = (n + 2) * (n + 1) * fact n := by
  rw [fact, fact, show n + 1 + 1 = n + 2 from by rfl, Nat.mul_assoc]
```

---

Rewrite won't work with local definitions with `let`, which do not generate
equations.

You can however state the equation and prove it (`rfl` always works here!), then use it instead
of the definition.

```lean4
example (m n : ℕ) (hmn : m + n = 1) : (m + n) ^ 2 + (m + n) = 2 := by
  let p := m + n
  have hp : m + n = p := by rfl
  rw [hp] at hmn ⊢
  -- hmn : p = 1
  -- ⊢ p ^ 2 + p = 2
  rw [hmn] -- ⊢ 1 ^ 2 + 1 = 2
  rfl
```

---

Alternatively, you can use

```lean
set p := ... with hp
```
that

  - rewrites all occurrences `...` as `p` in the context,
  - generates a proof `hp` of `p = ...`.

---

```lean4
example (m n : ℕ) (hmn : m + n = 1) : (m + n) ^ 2 + (m + n) = 2 := by
  -- m n : ℕ
  -- hmn : m + n = 1
  -- ⊢ (m + n) ^ 2 + (m + n) = 2
  set p := m + n with hp
  -- m n : ℕ
  -- p : ℕ := m + n
  -- hmn : p = 1
  -- hp : p = m + n
  -- ⊢ p ^ 2 + p = 2
  rw [hmn]
  rfl
```

Sub-expressions
--------------------------------------------------------------------------------

Rewrite performs a substitution **once** in an expression:

```lean4
example {m n p : ℕ} : m + n + p = p + (m + n) := by
  rw [Nat.add_comm]
```

---

If there are several matching subexpressions, the first one that appears
in a top-down, depth-first traversal of the expression tree is selected.
Warning: this selection does not match the criteria "first complete
matching subexpression in the text". When in doubt, rewrite the expression
as a tree first. In the above example, `m + n` matches and `(m + n) + p`
both matches the left-hand side of the equality provided by `Nat.add_comm`,
but `(m + n) + p` is encountered first in the tree traversal.

---

```text
      +
     / \
    +   p
   / \
  m   n
```

```lean4
example {m n p q: ℕ} : (1 * (m + n)) * (p + q) = (1 * (n + m)) * (p + q) := by
  rw [Nat.add_comm]
```

---

To perform a substitution of another sub-expression, use `nth_rw`,
with the index if the matching subexpression in the tree traversal
(the convention is 1-indexing).

```lean4
example {m n p : ℕ} : m + n + p = n + m + p := by
  nth_rw 2 [Nat.add_comm]

example {m n p q : ℕ} : (m + n) + (p + q) = (m + n) + (q + p) := by
  nth_rw 3 [Nat.add_comm]
```

---

Alternatively, use the `conv` tactic to navigate the expression tree
until you reach the proper location, and apply `rw` there:

```lean4
example {m n p q : ℕ} : (m + n) + (p + q) = (m + n) + (q + p) := by
  conv =>             --  m + n + (p + q) = m + n + (q + p)
    right             --  m + n + (q + p)
    right             -- q + p
    rw [Nat.add_comm] -- p + q
```

---

Note that `rw` doesn't work under "binders" (function abstraction, that
introduce new variables):

```lean4
example : (fun n => n + 1) = (fun n => 1 + n) := by
  rw [Nat.add_comm]
  -- ❌ Tactic `rewrite` failed: Did not find an occurrence of the pattern
  --   ?n + ?m
  -- in the target expression
  --   (fun n => n + 1) = fun n => 1 + n
```

---

The `conv` tactic can also help in this context:

```lean4
example : (fun n => n + 1) = (fun n => 1 + n) := by
  conv =>
    left  -- fun n => n + 1
    ext n -- n + 1
    rw [Nat.add_comm]
```

Simplify
--------------------------------------------------------------------------------

TODO:
  - simp ([...]) (at ...), explain all targets, under binders, simp set.
  - simp? and simp only, with or without []
  - order and simp_rw, see intermediate goals.


---

The `simp` tactic often works with much less ceremony than `rw`:

```lean4
example : (fun n => n + 0 + 0) = (fun n => n) := by
  simp
```

---

The above proof works because

 1. `Nat.add_zero` has been flagged by a simp attribute and thus
    belongs to the default set of equations implictly used by simp
    to perform rewrites.

    ```lean
    @[simp] protected theorem Nat.add_zero (n : Nat) : n + 0 = n := rfl
    ```

 2. `simp` rewrites all matching sub-expressions and not merely one.

 3. It works under binders.

---

Like `rw`, you can target hypotheses or the goal with the `at` keyword:

```lean4
example {m n : ℕ} (hn : m = n + 0) : m = n := by
  simp at hn
  exact hn
```

---

You can add some rewrite rules to the default simp set,
listed in brackets, which make the tactic even more similar to rewrite.

```lean4
example {m n : ℕ} (hn : m = n) : m + 0 = n + 0 := by
  simp [hn]
```

---

You can also disable the default simp set with `simp only`,
and allow only a custom list of rewrite rules, listed in brackets:

```lean4
example (a b : Nat) : a + 0 + 0 * b = a := by
  simp

example (a b : Nat) : a + 0 + 0 * b = a := by
  simp only [Nat.add_zero, Nat.zero_mul]
```

---

Note however that you cannot examine the state of the proof "between"
the application of the two rules since this is not how it works: they
are added to a simp set and may be applied several times, not necessarily
in the order in which they appear inside the brackets.

---

If you want to apply `simp_only` sequentially instead, and be able to
examine the state of the proof at each stage, use `simp_rw` instead:

```lean4
example (a b : Nat) : a + 0 + 0 * b = a := by
  simp_rw [       -- ⊢ a + 0 + 0 * b = a
    Nat.add_zero, -- ⊢ a + 0 * b = a
    Nat.zero_mul, -- ⊢ a + 0 = a
    Nat.add_zero  -- Goals accomplished!
  ]
```

---

If you're uneasy with a bare `simp` because you don't know what simp rules
are applied, you can use `simp?` instead to query what simp rules would be
applied. You'll end up with a suggestion of a `simp only [...]` command
that list explictly the simp rules to use.

```lean4
example (a b : Nat) : a + 0 + 0 * b = a := by
  simp?
  -- Try this:
  -- [apply] simp only [add_zero, zero_mul]
```

---

The bare `simp only` only applies a small set of reductions, following
the basic reduction rules of the lambda calculus. With respect to
δ-reduction, it does *not* unfold semi-reducible or irreducible definition,
which include most of the global definitions you will use. Here, you
have to be explicit and add their definitional equations to the simp set
if you want the substitution to be performed.

---

```lean4
def s (n : ℕ) : ℕ :=
  n + 1

example {n : ℕ} : s n = n + 1 := by
  simp only -- ❌ won't work

example {n : ℕ} : s n = n + 1 := by
  simp only [s] -- the explicit version does
```
