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

instance (n : ℕ) : OfNat Tree n where
  ofNat := Tree.ofNat n

instance : NatCast Tree where
  natCast := Tree.ofNat

/-!
```lean
def Tree.le (m n : Tree) : Prop :=
  match m, n with
  | zero, _ => True
  | succ m, zero => False
  | succ m, succ n => le m n
  | succ m, sup ns => ∃ i, le (succ m) (ns i)
    -- won't work, not structural recursive wrt m which is the plan 😢
    -- we can't use `le (succ m)`, but we can use `le m` -> refactor!
    -- ⚠️ we need another, inner recursion here to make it work.
  | sup ms, n => ∀ i, le (ms i) n
```
-/

-- `succ m ≤ n`, defined recursively on `n`, using not `m` but `(m ≤ ·)`.
def Tree.succ_m_le (m_le : Tree → Prop) (n : Tree) : Prop :=
  match n with
  | zero => False
  | succ n => m_le n
  | sup ns => ∃ i, succ_m_le m_le (ns i) -- m < sup ns iff ∃ i, m < ns i

def Tree.le (m n : Tree) : Prop :=
  match m with
  | zero => True
  | succ m => succ_m_le m.le n
  | sup ms => ∀ i, le (ms i) n

def Tree.lt (m n : Tree) : Prop := Tree.le m.succ n

-- TODO: LE and LT typeclasses

end Brouwer
