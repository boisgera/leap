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
| lim (ns : ℕ → Tree)

def Tree.ofNat (n : ℕ) : Tree :=
  match n with
  | 0 => zero
  | n + 1 => (ofNat n).succ

instance (n : ℕ) : OfNat Tree n where
  ofNat := Tree.ofNat n

instance : NatCast Tree where
  natCast := Tree.ofNat

/-!
All the sorry represent termination issues
-/
-- def Tree.lt (m n : Tree) : Prop :=
--   match m, n with
--   | .zero, .zero => False
--   | .zero, .succ _ => True
--   | .zero, .lim ns => sorry -- ∃ (i : ℕ), lt zero (ns i)
--   | .succ _, .zero => False
--   | .succ m, .succ n => lt m n
--   | .succ m, lim ns => sorry -- ∃ (i : ℕ), lt m.succ (ns i)
--   | .lim ns, .zero => False
--   | .lim ns, succ m => ∀ i, lt (ns i) m.succ
--   | .lim ms, .lim ns => sorry -- ∃ j, lt (.lim ms) (ns j)

-- leVia P m  :≡  m ≤ n, given P = (· < n)
def Tree.leVia (P : Tree → Prop) : Tree → Prop
  | .zero   => True
  | .succ x => P x                    -- succ x ≤ n :≡ x < n
  | .lim f  => ∀ i, leVia P (f i)     -- lim f ≤ n :≡ ∀ i, f i ≤ n

def Tree.ltAt : Tree → Tree → Prop    -- ltAt n m  :≡  m < n
  | .zero   => fun _ => False
  | .succ n => Tree.leVia (Tree.ltAt n)   -- m < succ n :≡ m ≤ n
  | .lim ns => fun m => ∃ i, Tree.ltAt (ns i) m

def Tree.lt (m n : Tree) : Prop := Tree.ltAt n m

end Brouwer
