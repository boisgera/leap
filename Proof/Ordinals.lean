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

-- `m < n`, defined recursively on `n`, using not `m` but `(m ≤ ·)`.
def Tree.ltAux (le_m : Tree → Prop) (n : Tree) : Prop :=
  match n with
  | zero => False                    -- nope.
  | succ n => le_m n                 -- m < n + 1 iff m ≤ n.
  | sup ns => ∃ i, ltAux le_m (ns i) -- m < sup ns iff ∃ i, m < ns i

def Tree.le (m n : Tree) : Prop :=
  match m, n with
  | zero, _ => True
  | succ m, n => ltAux (le m) n -- m + 1 ≤ n iff m < n
  | sup ms, n => ∀ i, le (ms i) n

def Tree.lt (m n : Tree) : Prop := Tree.le m.succ n

-- TODO: LE and LT typeclasses

end Brouwer
