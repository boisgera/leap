
import Mathlib

/-!
Set theory
--------------------------------------------------------------------------------
-/

theorem Set.setOf_eq_or_eq_eq_pair {α} (y z : α) :
    {x | x = y ∨ x = z} = {y, z} := by grind

theorem Set.setOf_eq_or_eq_eq_pair.alt {α} (y z : α) :
    {x | x = y ∨ x = z} = {y, z} := by
  ext x
  simp_rw [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]

theorem Set.setOf_eq_symm_or_eq_symm_eq_pair {α} (y z : α) :
    {x | y = x ∨ z = x} = {y, z} := by grind

theorem Set.setOf_eq_symm_or_eq_symm_eq_pair.alt {α} (y z : α) :
    {x | y = x ∨ z = x} = {y, z} := by
  rw [← Set.setOf_eq_or_eq_eq_pair y z]
  ext x
  simp only [mem_ofPred_eq]
  constructor
  · intro h
    cases h with
    | inl y_eq_x =>
      apply Or.inl
      rw [y_eq_x]
    | inr z_eq_x =>
      apply Or.inr
      rw [z_eq_x]
  · intro h
    cases h with
    | inl x_eq_y =>
      apply Or.inl
      rw [x_eq_y]
    | inr x_eq_z =>
      apply Or.inr
      rw [x_eq_z]


/-!
Linear order
--------------------------------------------------------------------------------
-/

#print min
-- def Min.min.{u} : {α : Type u} → [self : Min α] → α → α → α :=
-- fun α [self : Min α] => self.1

/-!
This is from the type class `Min`, there is no semantics attached,
this definition is useless for us.
-/

#print Min
-- class Min.{u} (α : Type u) : Type u
-- number of parameters: 1
-- fields:
--   Min.min : α → α → α
-- constructor:
--   Min.mk.{u} {α : Type u} (min : α → α → α) : Min α

/-!
What we need instead is a definition that works in linear orders:
-/

#print min_def
-- theorem min_def.{u_1} : ∀ {α : Type u_1} [inst : LinearOrder α] (a b : α), min a b = if a ≤ b then a else b :=
-- fun {α} [LinearOrder α] a b => LinearOrder.min_def a b

theorem min_of_le {α} [LinearOrder α] {a b : α}
    (h : a ≤ b) : min a b = a := by grind

theorem min_of_le.alt {α} [LinearOrder α] {a b : α}
    (h : a ≤ b) : min a b = a := by
  simp_rw [min_def, h, ite_true]


/-!
TODO : lattice and inf
-/


/-!
Complete linear order
--------------------------------------------------------------------------------

A linear ordered type where the infimum (and supremum) of any set is defined.

The infimum satisfies the two following theorems:
-/

#check le_sInf_iff
-- le_sInf_iff.{u_1} {α : Type u_1} [CompleteSemilatticeInf α] {s : Set α} {a : α} :
-- a ≤ sInf s ↔ ∀ b ∈ s, a ≤ b

#check sInf_le_iff
-- sInf_le_iff.{u_1} {α : Type u_1} [CompleteSemilatticeInf α] {s : Set α} {a : α} :
-- sInf s ≤ a ↔ ∀ b ∈ lowerBounds s, b ≤ a

#print lowerBounds
-- def lowerBounds.{u_1} : {α : Type u_1} → [LE α] → Set α → Set α :=
-- fun {α} [LE α] s => {x | ∀ ⦃a : α⦄, a ∈ s → x ≤ a}

theorem sInf_Ici {α} [CompleteLinearOrder α]
    (a : α) : sInf {x | a ≤ x} = a := by
  apply le_antisymm
  · -- ⊢ sInf {x | a ≤ x} ≤ a
    rw [sInf_le_iff]
    rw [lowerBounds]
    simp only [Set.mem_ofPred_eq]
    intro b hb
    apply hb
    exact le_refl a
  · -- ⊢ a ≤ sInf {x | a ≤ x}
    rw [le_sInf_iff]
    intro b hb
    simp only [Set.mem_ofPred_eq] at hb
    exact hb

/-!
Alternatively, we can use the classic definition of `sInf` as the greatest
of the lower bounds instead of the two theorems `sInf_le_iff` and `le_sInf_iff.
Note that the definition of `sInf` is only a signature, it has no semantics.
-/
#print sInf
-- def InfSet.sInf.{u_1} : {α : Type u_1} → [self : InfSet α] → Set α → α :=
-- fun α [self : InfSet α] => self.1

#print InfSet
-- class InfSet.{u_1} (α : Type u_1) : Type u_1
-- number of parameters: 1
-- fields:
--   InfSet.sInf : Set α → α
-- constructor:
--   InfSet.mk.{u_1} {α : Type u_1} (sInf : Set α → α) : InfSet α

/-!
The semantics is associated to the `CompleteSemilatticeInf` type class
(where the previous theorems also lived)
-/

#print CompleteSemilatticeInf
-- class CompleteSemilatticeInf.{u_8} (α : Type u_8) : Type u_8
-- ...
--   CompleteSemilatticeInf.isGLB_sInf : ∀ (s : Set α), IsGLB s (sInf s)
-- ...

#print CompleteLinearOrder

#print IsGLB
-- def IsGLB.{u_1} : {α : Type u_1} → [LE α] → Set α → α → Prop :=
-- fun {α} [LE α] s => IsGreatest (lowerBounds s)

#print IsGreatest
-- def IsGreatest.{u_1} : {α : Type u_1} → [LE α] → Set α → α → Prop :=
-- fun {α} [LE α] s a => a ∈ s ∧ a ∈ upperBounds s

#print lowerBounds
-- def lowerBounds.{u_1} : {α : Type u_1} → [LE α] → Set α → Set α :=
-- fun {α} [LE α] s => {x | ∀ ⦃a : α⦄, a ∈ s → x ≤ a}

#print upperBounds
-- def upperBounds.{u_1} : {α : Type u_1} → [LE α] → Set α → Set α :=
-- fun {α} [LE α] s => {x | ∀ ⦃a : α⦄, a ∈ s → a ≤ x}

/-!
Note that "being the greatest lower bound" uniquely characterizes `sInf`:
-/

#check IsGreatest.unique
-- IsGreatest.unique.{u_1} {α : Type u_1} [PartialOrder α] {s : Set α} {a b : α}
-- (Ha : IsGreatest s a) (Hb : IsGreatest s b) : a = b

theorem sInf_Ici.alt {α} [CompleteLinearOrder α]
    (a : α) : sInf {x | a ≤ x} = a := by
  have h1: IsGLB {x | a ≤ x} a := by
    simp [IsGLB, IsGreatest, lowerBounds, upperBounds]
    intro x hx
    have : a ≤ a := le_refl a
    specialize hx this
    exact hx
  have h2 : IsGLB {x | a ≤ x} (sInf {x | a ≤ x}) :=
    CompleteSemilatticeInf.isGLB_sInf {x | a ≤ x}
  apply (IsGreatest.unique h1 h2).symm


namespace Galois

def sInfHom {α β} [CompleteLinearOrder α] [CompleteLinearOrder β] (f : α → β)
    : Prop :=
  ∀ (s : Set α), f (sInf s) = sInf {f x | x ∈ s} -- i.e. = sInf (f '' s)

def leftAdjoint {α β} [CompleteLinearOrder α] [CompleteLinearOrder β]
    (f : α → β) (y : β) : α := sInf {x | y ≤ f x}

theorem monotone_of_sInfHom
    {α β} [CompleteLinearOrder α] [CompleteLinearOrder β]
    (f : α → β) (fm : sInfHom f) : Monotone f := by
  rw [Monotone]
  intro a b a_le_b
  rw [sInfHom] at fm
  specialize fm {a, b}
  simp_rw [sInf_insert, sInf_singleton, min_of_le a_le_b] at fm
  simp_rw [
    Set.mem_insert_iff,
    Set.mem_singleton_iff,
    exists_eq_or_imp,
    existsAndEq,
    true_and
  ] at fm
  rw [Set.setOf_eq_symm_or_eq_symm_eq_pair] at fm
  simp_rw [sInf_insert, sInf_singleton, left_eq_inf] at fm
  exact fm

theorem galois
    {α β} [CompleteLinearOrder α] [CompleteLinearOrder β]
    (f : α → β) (fm : sInfHom f) (g : β → α) :
    (∀ (x : α), ∀ (y : β), y ≤ f x ↔ g y ≤ x)
    ↔
    g = leftAdjoint f := by
  apply Iff.intro
  · intro h
    ext y
    rw [leftAdjoint]
    have h1 : sInf {x | g y ≤ x} = g y := sInf_Ici (g y)
    rw [← h1]
    have h2 : {x | g y ≤ x} = {x | y ≤ f x} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      rw [← h x y]
    have h3 : sInf {x | g y ≤ x} = sInf {x | y ≤ f x} := by
      rw [h2]
    exact h3
  · intro g_eq
    rw [g_eq]
    intro x y
    rw [leftAdjoint]
    constructor
    · intro hxy
      rw [sInf_le_iff]
      rw [lowerBounds]
      simp only [Set.mem_ofPred_eq]
      intro a ha
      apply ha
      assumption
    · -- ⊢ sInf {x | y ≤ f x} ≤ x → y ≤ f x
      -- Nota: this is where we need (fm : sInfHom f).
      intro hxy
      have : f (sInf {x | y ≤ f x}) ≤ f x := by
        apply monotone_of_sInfHom
        apply fm
        exact hxy
      rw [fm] at this
      rw [sInf_le_iff] at this
      simp [lowerBounds] at this
      specialize this y
      apply this
      intro a ha
      assumption


end Galois
