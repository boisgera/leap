
module

import Mathlib

namespace Sorting

/-!
  - [X] define the classic `insert` and `sort` used for insertion sort.
-/

def insert.{u} {α : Type u} [LinearOrder α] (a : α) (as : List α) : List α :=
  match as with
  | [] => [a]
  | b :: as => if a ≤ b then
      a :: b :: as
    else
      b :: (insert a as)


def sort.{u} {α : Type u} [LinearOrder α] (as : List α) : List α :=
  match as with
  | [] => []
  | a :: as => insert a (sort as)


/-!
TODO:
  - [X] see what `List.Perm` is about (a list being a permutation of another).
    Have a look at the statement that `List.perm_iff_count` proves if you want
    a more "high-level" characterization.
    NO? REDO WITHOUT PERM. Go from scratch, define List.count and then prove
    the 4 lemmas that build the standard Perm.
    +1: add Perm.refl, that's handy afterwards.
  - [X] prove that `insert a as` is a `permutation of a :: as`
  - [X] prove that `sort as` is a permutation of `as`
-/

/-!
Nota: `LinearOrder α` provides `DecidableEq α`.
-/
def count.{u} {α : Type u} [DecidableEq α] (as : List α) (a : α) : Nat :=
  match as with
  | [] => 0
  | a' :: as => (count as a) + (if a = a' then 1 else 0)

def Perm.{u} {α : Type u} [DecidableEq α] (as bs : List α) : Prop :=
  ∀ (a : α), count as a = count bs a

theorem Perm.nil.{u} {α : Type u} [DecidableEq α] : Perm ([] : List α) [] := by
  rw [Perm]
  intro a
  rfl

theorem Perm.cons.{u} {α : Type u} [DecidableEq α] (a : α) {as bs : List α} :
  Perm as bs → Perm (a :: as) (a :: bs) := by
  intro h
  rw [Perm]
  intro b
  simp only [count]
  simp only [Nat.add_right_cancel_iff]
  rw [Perm] at h
  specialize h b
  exact h

theorem Perm.swap.{u} {α : Type u} [DecidableEq α] (a b : α) (as : List α) :
    Perm (a :: b :: as) (b :: a :: as) := by
  simp only [Perm]
  intro c
  simp only [count]
  by_cases h₁ : c = a <;> by_cases h₂ : c = b
  · simp [h₁] ; grind
  · simp [h₂]
  · simp [h₂] ; grind
  · simp [h₁]

theorem Perm.refl.{u} {α : Type u} [DecidableEq α] {as : List α} :
    Perm as as := by
  match as with
  | [] => exact Perm.nil
  | a :: as =>
    apply Perm.cons
    apply Perm.refl

theorem Perm.trans.{u} {α : Type u} [DecidableEq α] {as bs cs : List α} :
    Perm as bs → Perm bs cs → Perm as cs := by
  intro h₁ h₂
  simp [Perm] at *
  intro a
  specialize h₁ a
  specialize h₂ a
  exact Eq.trans h₁ h₂

theorem insert_perm {α} [LinearOrder α] (a : α) (as : List α) :
    Perm (a :: as) (insert a as) := by
  cases as with
  | nil =>
    rw [insert]
    apply Perm.refl
  | cons b as =>
    by_cases h : a ≤ b
    · rw [insert]
      simp only [h, ite_true]
      apply Perm.refl
    · rw [insert]
      simp [h]
      have h' : Perm (a :: as) (insert a as) := -- by induction
        insert_perm a as
      have h'' : Perm (b :: a :: as) (b :: insert a as) := by
        apply Perm.cons
        apply h'
      have h''' : Perm (a :: b :: as) (b :: a :: as) := by
        apply Perm.swap
      exact Perm.trans h''' h''

theorem sort_perm {α} [LinearOrder α] (as : List α) : Perm as (sort as) := by
  rw [sort.eq_def]
  split
  · apply Perm.nil
  · rename_i as b bs
    have h₁ : Perm (b :: bs) (b :: sort bs) := by
      apply Perm.cons
      apply sort_perm
    have h₂ := insert_perm b (sort bs)
    exact Perm.trans h₁ h₂


/-
TODO:
  - [X] define a custom `Sorted` prop.
  - [ ] prove that if `as` is sorted then `insert a as` is sorted.
  - [X] prove that `Sorted (sort as)`
-/


def Sorted.{u} {α : Type u} [LinearOrder α] (as : List α) : Prop :=
  match as with
  | [] | [_] => True
  | a₁ :: a₂ :: as => a₁ ≤ a₂ ∧ Sorted (a₂ :: as)

#print And

theorem sorted_insert.{u} {α : Type u} [LinearOrder α] (a : α) (as : List α) :
    Sorted as → Sorted (insert a as) := by
  intro sorted_as
  cases as
  · rw [insert]
    simp only [Sorted]
  · rename_i b as
    rw [insert]
    by_cases a_le_b : a ≤ b
    · simp only [a_le_b, ite_true]
      rw [Sorted]
      apply And.intro
      repeat assumption
    · simp only [a_le_b, ite_false]
      push Not at a_le_b
      have b_le_a : b ≤ a := by
        exact ((Preorder.lt_iff_le_not_ge b a).mp a_le_b).left
      rename' sorted_as => sorted_b_as
      have sorted_as : Sorted as := by
        cases as
        · simp only [Sorted]
        · rename_i head tail
          rw [Sorted] at sorted_b_as
          exact sorted_b_as.right
      have sorted_insert_a_as : Sorted (insert a as) := by
        apply sorted_insert
        exact sorted_as
      rw [Sorted.eq_def]
      split
      · trivial
      · trivial
      · rename_i a₁ a₂ bs h
        have h₁ : b = a₁ := by
          simp only [List.cons.injEq] at h
          exact h.1
        have h₂ : insert a as = a₂ :: bs := by
          simp only [List.cons.injEq] at h
          exact h.2
        clear h
        have h₃ : a₁ ≤ a₂ := by
          rw [← h₁]
          rw [insert.eq_def] at h₂
          cases as
          · simp only [List.cons.injEq] at h₂
            have h₃ : a = a₂ := h₂.left
            rw [← h₃]
            exact b_le_a
          · rename_i c as
            simp only at h₂
            by_cases h : a ≤ c
            · simp only [h, ite_true] at h₂
              simp only [List.cons.injEq] at h₂
              rw [← h₂.left]
              exact b_le_a
            · simp only [h, ite_false] at h₂
              simp only [List.cons.injEq] at h₂
              rw [← h₂.left]
              rw [Sorted] at sorted_b_as
              exact sorted_b_as.left
        have h₄ : Sorted (a₂ :: bs) := by
          rw [← h₂]
          apply sorted_insert
          apply sorted_as
        exact And.intro h₃ h₄

theorem sorted_insert'.{u} {α : Type u} [LinearOrder α] (a : α) :
    (as : List α) → Sorted as → Sorted (insert a as)
  | [], _ => trivial
  | [b], _ => by
    by_cases a_le_b : a ≤ b
    · simp only [insert, a_le_b, ite_true]; exact ⟨a_le_b, trivial⟩
    · simp only [insert, a_le_b, ite_false]; exact ⟨le_of_not_ge a_le_b, trivial⟩
  | b :: c :: as, ⟨b_le_c, sorted_c_as⟩ => by
    have ih := sorted_insert' a (c :: as) sorted_c_as
    by_cases a_le_b : a ≤ b
    · simp only [insert, a_le_b, ite_true]; exact ⟨a_le_b, b_le_c, sorted_c_as⟩
    · simp only [insert, a_le_b, ite_false]
      by_cases a_le_c : a ≤ c
      · simp only [insert, a_le_c, ite_true] at ih ⊢; exact ⟨le_of_not_ge a_le_b, ih⟩
      · simp only [insert, a_le_c, ite_false] at ih ⊢; exact ⟨b_le_c, ih⟩

theorem sorted_sort.{u} {α : Type u} [LinearOrder α] (as : List α) :
    Sorted (sort as) := by
  cases as
  · rw [sort, Sorted.eq_def]
    simp only
  · rename_i a as
    rw [sort]
    apply sorted_insert
    apply sorted_sort


end Sorting

/-!

-- About the "proper way" with Mathlib: use List.Perm and List.Pairwise

-- open List -- if you want to replace `l₁.Perm l₂` with `l₁ ~ l₂`.


#print List.Perm
-- inductive List.Perm.{u} : {α : Type u} → List α → List α → Prop
-- number of parameters: 1
-- constructors:
-- List.Perm.nil : ∀ {α : Type u}, [].Perm []
-- List.Perm.cons : ∀ {α : Type u} (x : α) {l₁ l₂ : List α}, l₁.Perm l₂ → (x :: l₁).Perm (x :: l₂)
-- List.Perm.swap : ∀ {α : Type u} (x y : α) (l : List α), (y :: x :: l).Perm (x :: y :: l)
-- List.Perm.trans : ∀ {α : Type u} {l₁ l₂ l₃ : List α}, l₁.Perm l₂ → l₂.Perm l₃ → l₁.Perm l₃

#check List.perm_iff_count
-- List.perm_iff_count.{u_1} {α : Type u_1} [BEq α] [LawfulBEq α] {l₁ l₂ : List α} :
--   l₁.Perm l₂ ↔ ∀ (a : α), List.count a l₁ = List.count a l₂

/-!
-/
-/
