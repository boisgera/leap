
<!-- frontmatter: frontmatter.yaml -->


Tactics
================================================================================

## Why Tactics?

Writing every proof term by hand gets painful when proofs become complex.

*Tactics* are tools that build these terms for us, step by step.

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

Not very useful here: we already had the full term! But it shows that `by` and
`exact` are inverses of each other:

  - `by` lets you use tactics where a term is expected,

  - `exact` lets you use a term where a tactic is expected.

So at any point of a tactic proof, you can go back to terms with `exact`.

---

Now, since our final goal has the structure `a ↔ b`,
we know that there it is sufficient to have proofs of

- `a → b` and
- `b → a`,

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

### Do we need the `sorry`s?

In term mode, we do: `Iff.intro` needs two arguments. Without them, we don't have
a term of the right type.

In tactic mode, a proof can be left unfinished. Lean runs what you wrote, and
then tells you what is missing.

---

```lean
example {p q r : Prop} : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) := by
  apply Iff.intro
-- ❌ unsolved goals
--   case mp : p ∨ q ∧ r → (p ∨ q) ∧ (p ∨ r)
--   case mpr : (p ∨ q) ∧ (p ∨ r) → p ∨ q ∧ r
```

`sorry` is a tactic that closes any goal, by cheating! The error becomes a mere
warning: we can postpone this subgoal and work on the other one.

---

### Do we need the dots?

No! The tactics work on the *first* goal; when it is closed, the next one becomes
the first:


```lean4
example {p q r : Prop} : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) := by
  apply Iff.intro
  sorry -- closes the first subgoal
  sorry -- closes the second one
```


---

But the dots `·` (type `\.`) are good practice. Each one *focuses* on a
single subgoal:

  - the infoview only displays this subgoal,

  - the structure of the proof is visible,

  - Lean complains at the right place if the subgoal is not closed
    at the end of the block.

---

### 💡 Subgoals are assumptions

When you `apply` a theorem, its *conclusion* has to match the goal. What is
left to prove, the **subgoals**, are the *assumptions* of the theorem:


```lean4
#check Iff.intro
-- Iff.intro {a b : Prop}
--   (mp : a → b)  -- subgoal 1
--   (mpr : b → a) -- subgoal 2
--   : a ↔ b       -- goal
```


No assumption, no subgoal: the proof is over!

---

### `apply` works backwards

`apply` starts from the **goal**, not from what you already know:

  - "I want `b`. I have a theorem `a → b`. So it is enough to prove `a`."

It replaces the goal with new ones; your assumptions are left untouched.

A proof with `apply` thus reads in reverse order: from the conclusion, back to
the assumptions.

---

### ⚠️ Sufficient, not necessary

The subgoals are *sufficient* conditions: if you prove them, you are done.
But they may be harder to prove than the goal ... or even impossible!


```lean4
example {p q : Prop} (hq : q) : p ∨ q := by
  apply Or.inl -- new goal: p
  sorry        -- 😱 stuck!
```


---

The goal `p ∨ q` was provable, but the new one is not:

```lean4
p q : Prop
hq : q
⊢ p
```

`apply Or.inl` was legal, but it was the wrong choice. Lean won't warn you!

---

When you are stuck, go back and try something else:


```lean4
example {p q : Prop} (hq : q) : p ∨ q := by
  apply Or.inr -- new goal: q
  exact hq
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

Now in the first subproof the goal is a function type:

```lean4
p ∨ q ∧ r → (p ∨ q) ∧ (p ∨ r)
```

To prove it, we need a function that turns any proof of `p ∨ q ∧ r` into a proof
of `(p ∨ q) ∧ (p ∨ r)`.

---

We can transfer its input argument, the proof of `p ∨ q ∧ r`, into our assumptions with `intro`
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

---

### Automation

All the cases look alike: choose the proper side of the `∨`, then use the
assumptions. Can we let Lean do that for us?

We need three new tools:

  - `assumption`: search the goal among the assumptions,

  - `first`: try several tactics,

  - `<;>`: run a tactic on all the subgoals.

---

### `assumption`

It closes the goal if it is one of the assumptions. No need to name it!


```lean4
example {p q : Prop} (hq : q) : p ∨ q := by
  apply Or.inr
  assumption -- finds hq
```


But we still have to choose between `Or.inl` and `Or.inr` ourselves.

---

### `first`

`first | tac₁ | tac₂` runs `tac₁`; if it fails, it undoes its effects and runs
`tac₂` instead.


```lean4
example {p q : Prop} (hq : q) : p ∨ q := by
  first
  | apply Or.inl; assumption -- fails: no proof of p
  | apply Or.inr; assumption -- works!
```


Lean now makes (and fixes) the wrong choices for us!

---

### `<;>`

`tac₁ <;> tac₂` runs `tac₁`, then `tac₂` on *every* subgoal that it produces:


```lean4
example {p q : Prop} (hp : p) (hq : q) : p ∧ q := by
  constructor <;> assumption
```


---

It replaces:

```lean
constructor
· assumption
· assumption
```

---

### First implication


```lean4
example {p q r : Prop} : p ∨ (q ∧ r) → (p ∨ q) ∧ (p ∨ r) := by
  rintro (hp | ⟨hq, hr⟩) <;> constructor <;>
  first
  | apply Or.inl; assumption
  | apply Or.inr; assumption
```


`rintro` yields 2 cases, `constructor` splits each of them in 2, and `first`
deals with the 4 resulting subgoals.

---

### Second implication

To prove `p ∨ (q ∧ r)`, the right side needs an extra `constructor`:


```lean4
example {p q r : Prop} : (p ∨ q) ∧ (p ∨ r) → p ∨ (q ∧ r) := by
  rintro ⟨hp | hq, hp' | hr⟩ <;>
  first
  | apply Or.inl; assumption
  | apply Or.inr; constructor <;> assumption
```


---

### Putting it all together

<style scoped>
section { font-size: 30px; }
</style>

```lean4
example {p q r : Prop} : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) := by
  constructor
  · rintro (hp | ⟨hq, hr⟩) <;> constructor <;>
    first
    | apply Or.inl; assumption
    | apply Or.inr; assumption
  · rintro ⟨hp | hq, hp' | hr⟩ <;>
    first
    | apply Or.inl; assumption
    | apply Or.inr; constructor <;> assumption
```

## Propositional Logic, Revisited

Many proofs of the propositional logic slides get simpler with tactics.

Let's do some of them again!

---

### `left` and `right`

When the goal is `a ∨ b`, choose the side that you want to prove:

  - `left` is `apply Or.inl`,

  - `right` is `apply Or.inr`.

---


```lean4
example {p q : Prop} : p ∨ q → q ∨ p := by
  intro hp_or_q
  cases hp_or_q with
  | inl hp =>
    right
    exact hp
  | inr hq =>
    left
    exact hq
```


---

### `intro`, `apply` and `assumption`

`intro` can name several assumptions at once:


```lean4
example {p q r : Prop} : (p ∧ q → r) → (p → q → r) := by
  intro hr_of_p_and_q hp hq
  apply hr_of_p_and_q -- new goal: p ∧ q
  constructor
  · exact hp
  · exact hq
```


---

The last two subgoals are already among the assumptions: here too, `assumption`
can find them for us.


```lean4
example {p q r : Prop} : (p ∧ q → r) → (p → q → r) := by
  intro hr_of_p_and_q hp hq
  apply hr_of_p_and_q
  constructor
  · assumption
  · assumption
```


---

### Prove a negation: `intro`

`¬p` is defined as `p → False`: to prove it, assume `p` with `intro`,
then prove `False`.


```lean4
example {p : Prop} : ¬(p ∧ ¬p) := by
  intro hp_and_not_p
  sorry
```


---

```lean4
p : Prop
hp_and_not_p : p ∧ ¬p
⊢ False
```

`rintro` can also destructure the assumption on the fly:


```lean4
example {p : Prop} : ¬(p ∧ ¬p) := by
  rintro ⟨hp, hnot_p⟩
  exact hnot_p hp
```


---

### Use a negation: `apply`

If the goal is `False` and `hnot_p : ¬p`, then `apply hnot_p` changes
the goal to `p`:


```lean4
example {p : Prop} : ¬(p ∧ ¬p) := by
  rintro ⟨hp, hnot_p⟩
  apply hnot_p -- new goal: p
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

### 🔓

`¬¬p` is `¬p → False`, so we can also introduce `hnot_p`:


```lean4
example {p : Prop} : p → ¬¬p := by
  intro hp hnot_p
  apply hnot_p
  exact hp
```


---

### 🧩 Contraposition [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8CO8Bc8AKAnA9lAL6bwAUKgSYRoCU81ZANetY1HRgLzwBGAngCh48AM75cuQUA%3D)

Prove with the same tactics:

```lean
example {p q : Prop} : (p → q) → (¬q → ¬p) := by
  sorry
```

---

### 🔓

We work *backwards*, from the goal to the assumptions:


```lean4
example {p q : Prop} : (p → q) → (¬q → ¬p) := by
  intro hq_of_p hnot_q hp
  apply hnot_q  -- new goal: q
  apply hq_of_p -- new goal: p
  exact hp
```


---

### `exfalso`

From falsehood, anything follows: whatever the goal is, `exfalso` replaces it
with `False`.


```lean4
example {p q : Prop} (hp : p) (hnot_p : ¬p) : q := by
  exfalso -- new goal: False
  apply hnot_p
  exact hp
```


---

### `contradiction`

It closes any goal when the assumptions are obviously contradictory:


```lean4
example {p q : Prop} (hp : p) (hnot_p : ¬p) : q := by
  contradiction

example {p : Prop} : False → p := by
  intro hf
  contradiction
```


---

### `by_cases`

The law of excluded middle, as a tactic: `by_cases hp : p` creates two subgoals,
one with `hp : p`, the other with `hp : ¬p`.

---

### 🧩 Double negation elimination [▶️](https://live.lean-lang.org/#codez=KYDwhgtgDgNsAEBvK8Bc8AKAnA9lAvmvADXEqBJhPCqgLzwBGAngFDzwDOOWWLQA)

Prove with `by_cases`:

```lean
example {p : Prop} : ¬¬p → p := by
  sorry
```

---

### 🔓


```lean4
example {p : Prop} : ¬¬p → p := by
  intro hnot_not_p
  by_cases hp : p
  · exact hp
  · contradiction -- hp : ¬p and hnot_not_p : ¬¬p
```


---

### Prove a goal

| Goal           | Tactic                     |
|----------------|----------------------------|
| `p → q`, `¬p`  | `intro`, `rintro`          |
| `p ∧ q`, `p ↔ q` | `constructor`            |
| `p ∨ q`        | `left`, `right`            |
| anything       | `exact`, `apply`, `assumption` |

---

### Use an assumption `h`

| Assumption     | Tactic                     |
|----------------|----------------------------|
| `p → q`, `¬p`  | `apply h`                  |
| `p ∧ q`, `p ∨ q` | `cases h`, `rcases h`    |
| `False`        | `contradiction`, `cases h` |

## Predicate Logic

Tactics also help with the quantifiers `∀` and `∃`.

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

## Appendix - De Morgan's laws

Two implications between `¬ (p ∨ q)` and `¬ p ∧ ¬ q`, proven with tactics:

```lean4
theorem de_morgan_2' {p q : Prop} : ¬ (p ∨ q) → ¬ p ∧ ¬ q := by
  intro hnot_p_or_q
  constructor
  · intro hp
    apply hnot_p_or_q
    left
    exact hp
  · intro hq
    apply hnot_p_or_q
    right
    exact hq
```

---

```lean4
theorem de_morgan_1 {p q : Prop} : ¬ p ∧ ¬ q → ¬ (p ∨ q) := by
  rintro ⟨hnot_p, hnot_q⟩ (hp | hq)
  · exact hnot_p hp
  · exact hnot_q hq

#print de_morgan_1
```
