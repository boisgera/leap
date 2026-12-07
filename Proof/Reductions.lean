import Mathlib
import Lean
open Lean Meta Elab Command Term

/-!
Reductions
================================================================================
-/

/-!
Typology
--------------------------------------------------------------------------------

The `#reduce` command fully normalizes a term, in depth, computing the
weak head normal of each of its subterms. The computation of whnfs relies
on a set of elementary reductions. Among those reductions, the main ones
are listed below. The result of each reduction is *definitionally equal*
(equal by definition) to the original term.

**TODO.** Sometimes #reduce does too much to illustrate what I need.

-/

/-!
### $δ$ and $ζ$-reductions

The term $δ$-reduction refers to the substitution of global definitions in
expressions respectively:

-/

def n := 7

#reduce n -- 7

/-!
The term $ζ$-reduction refers to the same substitution done for a local
definition:
-/

#reduce (let m := 3; m) -- 3

/-!
### $β$-reduction

A $β$-reduction simplifies function abstraction combine with function application:
-/

#reduce (fun n => n + 1) 42 -- 43


/-!
### $ι$-reduction

The $ι$-reduction refers to the elimination of pattern matches when the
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

/-!
The match term needs in constructor form for the reduction to happen:
-/

#reduce fun n => match 0 + n with
  | 0 => false
  | _ + 1 => false
-- fun n =>
--   Nat.rec false (fun n n_ih => false)
--     ((Nat.rec ⟨fun x => x, PUnit.unit⟩ (fun n n_ih => ⟨fun x => (n_ih.1 x).succ, n_ih⟩) n).1 1)


/-!
### Projection reduction
-/

/-!
To some extent, assuming a custom definition of the projectors by pattern
matching, this is a combination of $δ$-reduction, $β$-reduction and,
crucially, $ι$-reduction.
-/

structure Point2D where
  x : ℕ
  y : ℕ

#reduce {x := 3, y := 5 : Point2D}.y -- 5


/-!
### Quotient reduction

A *setoid* `s` is a type (or proposition) `α` endowed with an *equivalence relation* `r`.

-/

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

/-!
Any setoid can be quotiented:
-/

#check Quotient
-- Quotient.{u} {α : Sort u} (s : Setoid α) : Sort u

/-!
To any term `a` of type `α` we may associate a term `Quotient.mk a` of type
`Quotient α`: its equivalence class ; the terser notation `⟦a⟧` can be used.
-/

#check Quotient.mk
-- Quotient.mk.{u} {α : Sort u} (s : Setoid α) (a : α) : Quotient s

/-!
To any function `f` of type `α → β`, we may associate a function of type
`Quotient s → β` **if all equivalent terms of `α` map to the same value in `β`.**
If `h` is a proof of this, the new function is given by `Quotient.lift f h`.
-/

#check Quotient.lift
-- Quotient.lift.{u, v} {α : Sort u} {β : Sort v} {s : Setoid α} (f : α → β) :
--   (∀ (a b : α), a ≈ b → f a = f b) → Quotient s → β

/-!
The quotient reduction rule simplifies `Quotient.lift f h (Quotient.mk s a)`
into `f a`.
-/

/-!
Consider for example `Multiset α` which denotes the type of unordered lists
of type `α`.
The associated instance of setoid is `isList.Setoid α`.
It is based on the equivalence relation `List.Perm α`:
two lists of elements of type `α` satisfy this relation
iff there is a permutation from one to the other.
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

/-!
`Multiset.ofList` associates to a list the corresponding equivalence class:
-/

#print Multiset.ofList
-- def Multiset.ofList.{u_1} : {α : Type u_1} → List α → Multiset α :=
-- fun {α} => Quot.mk ⇑(List.isSetoid α)

/-!
Now let's consider `Multiset.card` which counts the number of elements of a
multiset, taking into account the multiplicities. This function is defined
by `Quotient.lift` applied to `List.length`:
-/

#print Multiset.card
-- def Multiset.card.{u_1} : {α : Type u_1} → Multiset α → ℕ :=
-- fun {α} => Quot.lift List.length ...

/-!
From the source `Defs.lean`, we get more details:
```lean
def card : Multiset α → ℕ := Quot.lift length fun _l₁ _l₂ => Perm.length_eq
```
-/

#check List.Perm.length_eq
-- List.Perm.length_eq.{u_1} {α : Type u_1} {l₁ l₂ : List α} (p : l₁.Perm l₂) :
-- l₁.length = l₂.length

/-!
So if we apply
-/

#reduce fun {α} (list : List α) => Multiset.card (Multiset.ofList list)
-- fun {α} list => (List.rec ⟨0, PUnit.unit⟩ (fun head tail tail_ih => ⟨Nat.succ tail_ih.1, tail_ih⟩) list).1

/-!
Reflexivity
--------------------------------------------------------------------------------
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
