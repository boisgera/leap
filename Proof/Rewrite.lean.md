
```lean4
import Mathlib
```

<!--
theme: uncover
headingDivider: [2]
style: |
  section { text-align: left; }
  section.title { text-align: center; }
  section.title :is(pre, marp-pre) { display: none; }
_class: title
-->

Rewrite rules
================================================================================

Pre-requisite: definitional equality

---

The `rewrite` tactic uses an equality to perform a substitution:

```lean4
example {n : ℕ} (hn : n = 1) : n + 1 = 2 := by
  rewrite [hn] -- new goal: ⊢ 1 + 1 = 2
  rfl
```

---

The `rfl` tactic check if the left-hand side and the right-hand are
**definitionally equal**, which is true.

---

The `rewrite` tactic is rarely used; instead one uses `rw`, which has the
same syntax but applies automatically a weak version of `rfl` to try and
close the goal automatically (`with_reducible rfl`, which only expands
definition marked explicitly as `@[reducible]`; by default, definitions are
only semi-reducible).

```lean4
example {n : ℕ} (hn : n = 1) : n + 1 = 2 := by
  rw [hn] -- ⊢ 1 + 1 = 2, which is automatically closed.
```

---

By default, rewrites use an equality `a = b` to transform `a` into `b`.
If we want to perform the converse substitution, we can use the symmetry
of the equality :

```lean4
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

The equality can be parametrized, i.e. the output value of a function.
For example, the theorem `Nat.add_zero` and `Nat.mul_one` provide
equalities given a natural number `n`:

```lean4
#check Nat.add_zero
-- Nat.add_zero (n : ℕ) : n + 0 = n

#check Nat.mul_one
-- Nat.mul_one (n : ℕ) : n * 1 = n
```

---

So we can use them to prove that `(n + 0) * 1 = n`:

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

These sequence of rewrites can be rewritten in a terser form:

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

By default a rewrite will target the goal.
You can target an hypothesis instead with the syntax `rw [...] at ...` syntax:

```lean4
example {n : ℕ} (hn : n + 0 = 1) : n + 1 = 2 := by
  rw [Nat.add_zero] at hn -- hn : n = 1
  rw [hn]                 -- Goals accomplished!
```

---

The bare `rw` is actually a shortcurt for `rw ... at ⊢` (the turnstile
symbol `⊢` can be typed as the sequence `\|-`, slash-pipe-minus):

```lean4
example {n : ℕ} (hn : n + 0 = 1) : n + 1 = 2 := by
  rw [Nat.add_zero] at hn -- hn : n = 1
  rw [hn] at ⊢            -- Goals accomplished!
```

---

You can also try and perform some rewriting at several places at once:

```lean4
example {n : ℕ} (hn : n + 0 = 1) : (n + 1) + 0 = 2 := by
  rw [Nat.add_zero] at hn ⊢ -- hn : n = 1, ⊢ n + 1 = 2
  rw [hn]                   -- Goals accomplished!
```

---

You can even try to target all assumptions and the goal at once:

```lean4
example {n : ℕ} (hn : n + 0 = 1) : (n + 1) + 0 = 2 := by
  rw [Nat.add_zero] at * -- hn : n = 1, ⊢ n + 1 = 2
  rw [hn]                -- Goals accomplished!
```

---

You can even go crazy and try to rewrite all targets at each step:

```lean4
example {n : ℕ} (hn : n + 0 = 1) : (n + 1) + 0 = 2 := by
  rw [Nat.add_zero, hn] at * -- Goals accomplished!
```

---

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

When your definition is a pattern match, several equations are generated:

```lean4
def fact : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * fact n


#check fact.eq_def
-- fact.eq_def (x✝ : ℕ) :
--   fact x✝ =
--     match x✝ with
--     | 0 => 1
--     | n.succ => (n + 1) * fact n
```

---

```lean4
#check fact.eq_1
-- fact.eq_1 : fact 0 = 1

#check fact.eq_2
-- fact.eq_2 (n : ℕ) : fact n.succ = (n + 1) * fact n

example (n : ℕ) : fact (n + 2) = (n + 2) * (n + 1) * fact n := by
  rw [fact] -- ⊢ (n + 1 + 1) * fact (n + 1) = (n + 2) * (n + 1) * fact n
  rw [fact] -- ⊢ (n + 1 + 1) * ((n + 1) * fact n) = (n + 2) * (n + 1) * fact n
  grind
```

---

Which is equivalent to the more targetted:

```lean4
example (n : ℕ) : fact (n + 2) = (n + 2) * (n + 1) * fact n := by
  rw [fact.eq_2 (n + 1)] -- ⊢ (n + 1 + 1) * fact (n + 1) = (n + 2) * (n + 1) * fact n
  rw [fact.eq_2 n]       -- ⊢ (n + 1 + 1) * ((n + 1) * fact n) = (n + 2) * (n + 1) * fact n
  grind
```

---

If you don't like `grind` and wish to conclude the proof with elementary rewrites:

```lean4
example (n : ℕ) : fact (n + 2) = (n + 2) * (n + 1) * fact n := by
  rw [fact.eq_2 (n + 1)] -- ⊢ (n + 1 + 1) * fact (n + 1) = (n + 2) * (n + 1) * fact n
  rw [fact.eq_2 n]       -- ⊢ (n + 1 + 1) * ((n + 1) * fact n) = (n + 2) * (n + 1) * fact n
  have hn : n + 1 + 1 = n + 2 := by rfl
  rw [hn]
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
equations. You can however state the equation and prove it (which is
easy since it holds by definition, so `rfl` works!), then use it instead
of the definition.

```lean4
example (m n : ℕ) (hmn : m + n = 1) : (m + n) ^ 2 + (m + n) = 2 := by
  let p := m + n
  have hp : m + n = p := by rfl
  rw [hp] at hmn ⊢
  rw [hmn]
  rfl
```

---

Alternatively, you can use `set p := ... with hp` that will automatically
perform the rewrite for all occurrences of the right-hand side in this
definition:

```lean4
example (m n : ℕ) (hmn : m + n = 1) : (m + n) ^ 2 + (m + n) = 2 := by
  set p := m + n with hp
  rw [hmn]
  rfl
```

Sub-expressions
--------------------------------------------------------------------------------

Rewrite only performs a substitution once in an expression:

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
  -- Tactic `rewrite` failed: Did not find an occurrence of the pattern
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
  simp only -- won't work

example {n : ℕ} : s n = n + 1 := by
  simp only [s] -- the explicit version does
```
