import Mathlib

/-!
TODO:
  - Brouwer ordinals def,
  - conversions from Nat (ofNat, NatCast)
  - LT, (LE ?)
  - Operations? +, *, etc?
  - Quotient?
  - Recipe for generated σ-field and proof that its the minimal stable superset?

-/

namespace Brouwer

inductive Tree where
| zero
| succ (n : Tree)
| sup (ns : ℕ → Tree)

def Tree.ofNat (n : ℕ) : Tree :=
  match n with
  | 0 => zero
  | n + 1 => (ofNat n).succ

scoped instance (n : ℕ) : OfNat Tree n where
  ofNat := Tree.ofNat n

scoped instance : NatCast Tree where
  natCast := Tree.ofNat

/-!
The natural definition of `le`:
```lean
def Tree.le (m n : Tree) : Prop :=
  match m, n with
  | zero, _ => True
  | succ m, zero => False
  | succ m, succ n => le m n
  | succ m, sup ns => ∃ i, le (succ m) (ns i)
    -- won't work, not structural recursive wrt m 😢. So either
    --   - refactor using `le m` and another, inner recursion, or
    --   - keep the code "as is", prove that the def is well-founded.
  | sup ms, n => ∀ i, le (ms i) n
```
Every recursive call decreases `(m, n)` lexicographically, for the direct
subterm relation on trees. The default `sizeOf` measure can't see that,
since it ignores function-typed fields (`sizeOf (sup ns) = 1`).
-/

/-- Direct subterm relation. -/
inductive Tree.Sub : Tree → Tree → Prop
| succ (n : Tree) : Sub n (.succ n)
| sup (ns : ℕ → Tree) (i : ℕ) : Sub (ns i) (.sup ns)

theorem Tree.Sub.wf : WellFounded Tree.Sub := by
  constructor
  intro t
  induction t with
  | zero => exact ⟨_, fun _ h => nomatch h⟩
  | succ n ih => exact ⟨_, fun _ h => by cases h; exact ih⟩
  | sup ns ih => exact ⟨_, fun _ h => by cases h; exact ih _⟩

instance : WellFoundedRelation Tree := ⟨Tree.Sub, Tree.Sub.wf⟩

def Tree.le (m n : Tree) : Prop :=
  match m, n with
  | .zero, _ => True
  | .succ _, .zero => False
  | .succ m, .succ n => le m n
  | .succ m, .sup ns => ∃ i, le (.succ m) (ns i)
  | .sup ms, n => ∀ i, le (ms i) n
termination_by (m, n)
decreasing_by
  · exact Prod.Lex.left _ _ (.succ _)    -- m shrinks
  · exact Prod.Lex.right _ (.sup _ _)    -- m same, n shrinks
  · exact Prod.Lex.left _ _ (.sup _ _)   -- m shrinks

#check Tree.le.induct
-- Brouwer.Tree.le.induct (motive : Tree → Tree → Prop)
--   (case1 : ∀ (n : Tree), motive Tree.zero n)
--   (case2 : ∀ (n : Tree), motive n.succ Tree.zero)
--   (case3 : ∀ (m n : Tree), motive m n → motive m.succ n.succ)
--   (case4 : ∀ (m : Tree) (ns : ℕ → Tree), (∀ (i : ℕ), motive m.succ (ns i)) →
--     motive m.succ (Tree.sup ns))
--   (case5 : ∀ (ms : ℕ → Tree) (n : Tree), (∀ (i : ℕ), motive (ms i) n) →
--     motive (Tree.sup ms) n) (m n : Tree) :
--   motive m n

def Tree.lt (m n : Tree) : Prop := Tree.le m.succ n

/-!
Interface: the defining clauses of `le`, as `simp` lemmas.
Further developments should rely on these (and `Tree.le.induct`)
rather than on the definition itself.
-/

namespace Tree

variable {m n : Tree} {ms ns : ℕ → Tree}

@[simp] theorem zero_le (n : Tree) : zero.le n := by
  simp [Tree.le]

@[simp] theorem not_succ_le_zero (m : Tree) : ¬m.succ.le zero := by
  simp [Tree.le]

@[simp] theorem succ_le_succ_iff : m.succ.le n.succ ↔ m.le n := by
  simp [Tree.le]

@[simp] theorem succ_le_sup_iff : m.succ.le (sup ns) ↔ ∃ i, m.succ.le (ns i) := by
  simp [Tree.le]

@[simp] theorem sup_le_iff : (sup ms).le n ↔ ∀ i, (ms i).le n := by
  rw [Tree.le]

theorem lt_iff_succ_le : m.lt n ↔ m.succ.le n := Iff.rfl

end Tree


namespace StructuralRecursion
/-!
For information: an alternative, structurally recursive definition of `le`.

`succ m ≤ n` is defined by an inner recursion on `n`, which uses not `m`
but the predicate `(m ≤ ·)`. It unfolds definitionally (`rfl` works),
but its functional induction principle `le.induct` has no induction
hypothesis in the `succ` case: the recursive call `le m` is passed as an
argument, not applied. Proofs about it are therefore harder to write.
-/

-- `succ m ≤ n`, defined recursively on `n`, using not `m` but `(m ≤ ·)`.
def succ_m_le (m_le : Tree → Prop) (n : Tree) : Prop :=
  match n with
  | .zero => False
  | .succ n => m_le n
  | .sup ns => ∃ i, succ_m_le m_le (ns i) -- m + 1 ≤ sup ns iff ∃ i, m + 1 ≤ ns i

def le (m n : Tree) : Prop :=
  match m with
  | .zero => True
  | .succ m => succ_m_le (le m) n
  | .sup ms => ∀ i, le (ms i) n

/-- Both definitions agree. -/
theorem le_iff (m n : Tree) : le m n ↔ m.le n := by
  induction m, n using Tree.le.induct with
  | case1 n => simp [le]
  | case2 m => simp [le, succ_m_le]
  | case3 m n ih => simpa [le, succ_m_le] using ih
  | case4 m ns ih =>
    simp only [Tree.succ_le_sup_iff, ← ih]
    rfl
  | case5 ms n ih => simp [le, ih]

end StructuralRecursion

end Brouwer
