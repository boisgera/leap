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


/-!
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
-/

namespace WellFoundedRecursion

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
-- Brouwer.WellFoundedRecursion.Tree.le.induct (motive : Tree → Tree → Prop) (case1 : ∀ (n : Tree), motive Tree.zero n)
--   (case2 : ∀ (n : Tree), motive n.succ Tree.zero) (case3 : ∀ (m n : Tree), motive m n → motive m.succ n.succ)
--   (case4 : ∀ (m : Tree) (ns : ℕ → Tree), (∀ (i : ℕ), motive m.succ (ns i)) → motive m.succ (Tree.sup ns))
--   (case5 : ∀ (ms : ℕ → Tree) (n : Tree), (∀ (i : ℕ), motive (ms i) n) → motive (Tree.sup ms) n) (m n : Tree) :
--   motive m n


end WellFoundedRecursion


namespace StructuralRecursion
/-!
Alternative, non-obvious but structurally recursive, definition.
Easier to work with in proof, since rfl works.
-/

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

-- `succ m ≤ n`, defined recursively on `n`, using not `m` but `(m ≤ ·)`.
def Tree.succ_m_le (m_le : Tree → Prop) (n : Tree) : Prop :=
  match n with
  | .zero => False
  | .succ n => m_le n
  | .sup ns => ∃ i, succ_m_le m_le (ns i) -- m + 1 ≤ sup ns iff ∃ i, m + 1 ≤ ns i

def Tree.le (m n : Tree) : Prop :=
  match m with
  | .zero => True
  | .succ m => succ_m_le m.le n
  | .sup ms => ∀ i, le (ms i) n


def Tree.lt (m n : Tree) : Prop := Tree.le m.succ n


end StructuralRecursion

end Brouwer
