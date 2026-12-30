import Mathlib

/-!
A (binary) relation r on α is well-founded iff every term of α is accessible.
The proposition `r x y` is interpreted as "x is below y".
-/
#print WellFounded
-- inductive WellFounded.{u} : {α : Sort u} → (α → α → Prop) → Prop
-- number of parameters: 2
-- constructors:
-- WellFounded.intro : ∀ {α : Sort u} {r : α → α → Prop},
--   (∀ (a : α), Acc r a) → WellFounded r

/-!
A term x of α is accessible if every y below x is accessible.
Acc is defined inductively as the closure of this rule.
-/
#print Acc
-- inductive Acc.{u} : {α : Sort u} → (α → α → Prop) → α → Prop
-- number of parameters: 2
-- constructors:
-- Acc.intro : ∀ {α : Sort u} {r : α → α → Prop}
--   (x : α), (∀ (y : α), r y x → Acc r y) → Acc r x

/-!
Accessible terms are build layer by layer, inductively.
The inductive starts with the terms "at the bottom" (with no term below)
which are accessible.
-/

example {α} (r : α → α → Prop) (x : α) (hxy : ∀ y, ¬r y x) : Acc r x := by
  apply Acc.intro
  intro y
  specialize hxy y
  intro hxy'
  exact absurd hxy' hxy

/-!
The "lose mental model" for r can be an order, as suggests the terminology of
"below" but none of the properties of orders are really required. And in
this context, that should be a strict order, since the assumption that
r is reflexive leads to no accessible term. A moe targetted results is that
no term "below itself" can be accessible. And actually not only is reflexive
an issue for well-foundedness but we actually need irreflexivity
("stricness") to make it work.
-/

theorem not_acc_of_refl {α} (r : α → α → Prop) {x : α} (hrfl : r x x) : ¬Acc r x := by
  intro hacc
  match hacc with
  | Acc.intro x hxy =>
    specialize hxy x hrfl
    exact (not_acc_of_refl r hrfl) hxy
  -- Alternatively:
  -- induction hacc with
  -- | intro x hxy ih =>
  --   specialize ih x hrfl
  --   exact ih hrfl

#print Std.Refl
-- class Std.Refl.{u} {α : Sort u} (r : α → α → Prop) : Prop
-- number of parameters: 2
-- fields:
--   Std.Refl.refl : ∀ (a : α), r a a
-- constructor:
--   Std.Refl.mk.{u} {α : Sort u} {r : α → α → Prop} (refl : ∀ (a : α), r a a) : Std.Refl r

example {α} (r : α → α → Prop) (hrfl: Std.Refl r) : ∀ x, ¬Acc r x := by
  intro x
  apply not_acc_of_refl
  exact hrfl.refl x

#print Std.Irrefl
-- class Std.Irrefl.{u} {α : Sort u} (r : α → α → Prop) : Prop
-- number of parameters: 2
-- fields:
--   Std.Irrefl.irrefl : ∀ (a : α), ¬r a a
-- constructor:
--   Std.Irrefl.mk.{u} {α : Sort u} {r : α → α → Prop} (irrefl : ∀ (a : α), ¬r a a) : Std.Irrefl r

theorem acc_irrefl_of_wellfounded {α} (r : α → α → Prop) (wfr : WellFounded r) :
    Std.Irrefl r := by
  constructor
  have ⟨hwfr⟩ := wfr
  intro a hraa
  have := not_acc_of_refl r hraa
  specialize hwfr a
  exact this hwfr

/-!
A relation also needs to be asymmetric (in the sense of Std.Asymm:
r a b → ¬r b a for every a and b) to be well-founded, since when `r x y` and
`r y x` both hold, neither `x` nor `y` are accessible.
-/

#print Std.Asymm
-- class Std.Asymm.{u} {α : Sort u} (r : α → α → Prop) : Prop
-- number of parameters: 2
-- fields:
--   Std.Asymm.asymm : ∀ (a b : α), r a b → ¬r b a
-- constructor:
--   Std.Asymm.mk.{u} {α : Sort u} {r : α → α → Prop} (asymm : ∀ (a b : α), r a b → ¬r b a) : Std.Asymm r

#check Acc.intro
-- Acc.intro.{u} {α : Sort u} {r : α → α → Prop}
-- (x : α) (h : ∀ (y : α), r y x → Acc r y) : Acc r x

theorem not_acc_of_rel_of_rel {α} (r : α → α → Prop) {x y : α}
    (rxy : r x y) (ryx : r y x) : ¬Acc r x := by
  intro acc_rx
  match acc_rx with
  | Acc.intro _ hx =>
    exact not_acc_of_rel_of_rel r ryx rxy (hx y ryx : Acc r y)

/-!
And transitivity does not matter since Acc is the same for r and its
transitive closure.
-/

#check acc_transGen_iff
-- acc_transGen_iff.{u_1} {α✝ : Sort u_1} {r : α✝ → α✝ → Prop} {a : α✝} :
-- Acc (Relation.TransGen r) a ↔ Acc r a

#print Relation.TransGen
-- inductive Relation.TransGen.{u} : {α : Sort u} → (α → α → Prop) → α → α → Prop
-- number of parameters: 3
-- constructors:
-- Relation.TransGen.single : ∀ {α : Sort u} {r : α → α → Prop} {a b : α}, r a b → Relation.TransGen r a b
-- Relation.TransGen.tail : ∀ {α : Sort u} {r : α → α → Prop} {a b c : α},
--   Relation.TransGen r a b → r b c → Relation.TransGen r a c
