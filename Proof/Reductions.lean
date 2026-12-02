import Mathlib
import Lean
open Lean Meta Elab Command Term

/-!
Reductions
================================================================================

TODO: move the reflexivity stuff below.
-/

/-!
Typology
--------------------------------------------------------------------------------

The `#reduce` command fully normalizes a term, in depth, computing the
weak head normal of each of its subterms. The computation of whnfs relies
on a set of elementary reductions. Among those reductions, the main ones
are listed below.

-/

/-!
### $δ$ and $ζ$-reductions

$δ$ and $ζ$-reductions refer to the substitutions of global and local
definitions in expression respectively:

-/

def n := 7

#reduce n -- 7

#reduce (let m := 3; m) -- 3

/-!
### $β$-reduction

$β$-reduction is function application:
-/

#reduce (fun n => n + 1) 42 -- 43


/-!
### $ι$-reduction

$ι$-reduction refers to the elimination of pattern matches when the
matched term is in constructor form:

-/

#reduce match true with
  | false => "not OK"
  | true => "OK"
-- "OK"

#reduce match 0 with
  | 0 => false
  | _ + 1 => true
-- false

#reduce fun n => match n + 1 with
  | 0 => false
  | _ + 1 => true
-- fun n => true

/-! The match term needs in constructor form for the reduction to happen:
-/

#reduce fun n => match 1 + n with
  | 0 => false
  | _ + 1 => true
-- fun n =>
--   Nat.rec false (fun n n_ih => true)
--     ((Nat.rec ⟨fun x => x, PUnit.unit⟩ (fun n n_ih => ⟨fun x => (n_ih.1 x).succ, n_ih⟩) n).1 1)

#reduce (smartUnfolding := True) fun n => match 1 + n with
  | 0 => false
  | _ + 1 => true
-- fun n =>
--   (fun motive x h_1 h_2 => Nat.rec (h_1 PUnit.unit) (fun n n_ih => h_2 n) x) (fun x => Bool) (Nat.add 1 n)
--     (fun _ => false) fun n => true

/-!
### Projection
-/

structure Point2D where
  x : ℕ
  y : ℕ

#reduce {x := 3, y := 5 : Point2D}.y -- 5

/-!
### Quotient

The quotient reduction rule turns `Quot.lift f h (Quot.mk r a)` into `f a`.

-/
#print Multiset
-- def Multiset.{u} : Type u → Type u :=
-- fun α => Quotient (List.isSetoid α)

#print List.isSetoid
-- @[instance_reducible] def List.isSetoid.{u_1} : (α : Type u_1) → Setoid (List α) :=
-- fun α => { r := List.Perm, iseqv := ⋯ }

#print List.Perm
-- inductive List.Perm.{u} : {α : Type u} → List α → List α → Prop
-- number of parameters: 1
-- constructors:
-- List.Perm.nil : ∀ {α : Type u}, [].Perm []
-- List.Perm.cons : ∀ {α : Type u} (x : α) {l₁ l₂ : List α}, l₁.Perm l₂ → (x :: l₁).Perm (x :: l₂)
-- List.Perm.swap : ∀ {α : Type u} (x y : α) (l : List α), (y :: x :: l).Perm (x :: y :: l)
-- List.Perm.trans : ∀ {α : Type u} {l₁ l₂ l₃ : List α}, l₁.Perm l₂ → l₂.Perm l₃ → l₁.Perm l₃

#check Quotient.mk
-- Quotient.mk.{u} {α : Sort u} (s : Setoid α) (a : α) : Quotient s

def listNatSetoid : Setoid (List ℕ) := inferInstance

def ms1 := (Quotient.mk listNatSetoid [1, 1, 3])

def ms2 := Multiset.ofList [1, 1, 3]

#check Quotient.lift
-- Quotient.lift.{u, v} {α : Sort u} {β : Sort v} {s : Setoid α} (f : α → β) :
--   (∀ (a b : α), a ≈ b → f a = f b) → Quotient s → β

-- Mmm even the most trivial example requires some work.
def insertZero (list : List ℕ) : List ℕ := 0 :: list



namespace Sandbox

#check Quotient
-- Quotient.{u} {α : Sort u} (s : Setoid α) : Sort u

#print Setoid
-- class Setoid.{u} (α : Sort u) : Sort (max 1 u)
-- number of parameters: 1
-- fields:
--   Setoid.r : α → α → Prop
--   Setoid.iseqv : Equivalence ⇑self
-- constructor:
--   Setoid.mk.{u} {α : Sort u} (r : α → α → Prop) (iseqv : Equivalence r) : Setoid α

#print Equivalence
-- structure Equivalence.{u} {α : Sort u} (r : α → α → Prop) : Prop
-- number of parameters: 2
-- fields:
--   Equivalence.refl : ∀ (x : α), r x x
--   Equivalence.symm : ∀ {x y : α}, r x y → r y x
--   Equivalence.trans : ∀ {x y z : α}, r x y → r y z → r x z
-- constructor:
--   Equivalence.mk.{u} {α : Sort u} {r : α → α → Prop} (refl : ∀ (x : α), r x x) (symm : ∀ {x y : α}, r x y → r y x)
--     (trans : ∀ {x y z : α}, r x y → r y z → r x z) : Equivalence r

def Nat.r (m n : Nat) : Prop :=
  (m = 0 ∧ n = 0) ∨ (m > 0 ∧ n > 0)

theorem Nat.r_iseqv : Equivalence r := {
  refl := by
    intro x
    rw [r]
    grind
  symm := by
    intro x y rxy
    rw [r] at *
    grind
  trans := by
    intro x y z rxy ryz
    rw [r] at *
    grind
}

instance : Setoid Nat where
  r := Nat.r
  iseqv := Nat.r_iseqv

def Nat.Bool := Quotient (inferInstance : Setoid Nat)


/-!
Weak Head Normal Form
--------------------------------------------------------------------------------

-/

/-!
Reflexivity and weak head normal forms
--------------------------------------------------------------------------------

The `rfl` tactic proves obvious equalities like `0 = 0` but it also normalizes
each side of the equation into a weak head normal form before it performs the
obvious comparison between terms: it applies the sequence of classic reduction
*at the top-level of the expression* until it reaches something that it cannot
reduce: a constructor. Note that the arguments of the constructors may well
not be reduced.

-/

/-!
Need to talk about what rfl is doing? (-> whnf)?
What `simp only` is doing? (or done later?)
what `dsimp only` is doing?

AT THE VERY LEAST RFL, what it means, what it covers.
-/


/-- Reduce any `Expr` to weak head normal form (default transparency). -/
def whnfExpr (e : Expr) : MetaM Expr := whnf e

-- /-- Same, but unfolding everything, including `@[irreducible]` definitions. -/
def whnfAll (e : Expr) : MetaM Expr :=
  withTransparency .all (whnf e)

/-- `#whnf t` elaborates `t` and prints its weak head normal form. -/
elab "#whnf " t:term : command => liftTermElabM do
  let e ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  logInfo m!"{e} ⟶ {← whnf e}"

#whnf (fun x => x + 1) 2
-- (fun x => x + 1) 2 ⟶ 3
#whnf List.map (· + 1) [1, 2, 3]
-- List.map (fun x => x + 1) [1, 2, 3] ⟶ (fun x => x + 1) 1 :: List.map (fun x => x + 1) [2, 3]
#whnf 1 + 2
-- 1 + 2 ⟶ 3


/-!
TODO: compare with the kind of reduction that `simp only` is doing?
And the #reduce?
-/

def deepWhnfCore (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    let e' ← whnfCore e
    if e' == e then return .done e else return .visit e')

elab "#simp_only " t:term : command => Elab.Command.liftTermElabM do
  let e ← Elab.Term.elabTerm t none
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  logInfo m!"{e} ⟶ {← deepWhnfCore e}"

#simp_only (fun x => x + 1) 2
-- (fun x => x + 1) 2 ⟶ 2 + 1
#simp_only List.map (· + 1) [1, 2, 3]
-- List.map (fun x => x + 1) [1, 2, 3] ⟶ List.map (fun x => x + 1) [1, 2, 3]
#simp_only 1 + 2
-- 1 + 2 ⟶ 1 + 2

#reduce (fun x => x + 1) 2
-- 3
#reduce List.map (· + 1) [1, 2, 3]
-- [2, 3, 4]
#reduce 1 + 2
-- 3

/-!
Concretely, reduce is the cbv stuff?
-/


/-!
Reflexivity
--------------------------------------------------------------------------------
-/

example : 1 + 1 = 2 := by rfl

example : some (1 + 1) = some 2 := by rfl

/-! Arf, rfl actually does not apply some whnf, it goes through a formal
"definition equality" test
-/

#check isDefEq
-- Lean.Meta.isDefEq (t s : Expr) : MetaM Bool


example : (fun x => x + 1) 2 = 2 + 1 := rfl        -- beta
def double (n : Nat) := n + n
example : double 3 = 6 := rfl                      -- delta, then Nat arithmetic
example : (let x := 5; x + 1) = 5 + 1 := rfl       -- zeta
example : [1, 2].length = 2 := rfl                 -- iota: the recursor fires on constructors
example (n : Nat) : n + 0 = n := rfl               -- Nat.add recurses on its 2nd argument; 0 is a constructor
example (xs : List Nat) : [] ++ xs = xs := rfl     -- append recurses on its 1st argument; [] is a constructor
example (f : Nat → Nat) : f = fun x => f x := rfl  -- eta (functions)
example (p : Nat × Nat) : p = (p.1, p.2) := rfl    -- eta (structures)
example (P : Prop) (h₁ h₂ : P) : h₁ = h₂ := rfl    -- proof irrelevance

example (n : Nat) : 0 + n = n := rfl                         -- stuck: recursion is on n, which is a variable, not a constructor
example (n : Nat) : n + 1 = 1 + n := rfl                     -- `1 + n` is stuck on the variable n
example (xs : List Nat) : xs ++ [] = xs := rfl               -- stuck: recursion is on xs
example : (fun n : Nat => 0 + n) = (fun n => n + 0) := rfl   -- the two functions agree on every input but are not definitionally equal
example : 2 + 2 = 5 := rfl                                   -- both sides reduce to different literals
example : some 1 = none := rfl


example (ns : List ℕ) : ([1, 2] ++ ns).length = ns.length + 2 := by rfl
