import Mathlib

/-
Program
--------------------------------------------------------------------------------

TODO: main.

-/

def compress (bytes : List UInt8) (byte : UInt8 := 0) (length : UInt8 := 0) : List UInt8 :=
  match bytes with
  | [] => if length = 0 then [] else [byte, length]
  | newByte :: bytes =>
    if newByte = byte ∧ length < 255 then
      compress bytes byte (length + 1)
    else
      [byte, length] ++ compress bytes newByte 1

#check List.replicate

/- Note: we could ask for a witness of byte.length % 2 = 0 -/
def decompress (bytes : List UInt8) : List UInt8 :=
  -- Note: keeping the matches distincts works better in proofs
  match bytes with
  | [] => []
  | [_] => [] -- junk value, should/could be unreachable!
  | byte :: length :: bytes =>
    List.replicate length.toNat byte ++ decompress bytes

namespace Buggy

/- First attempt, without the `length < 255` guard: lengths overflow. -/
def compress (bytes : List UInt8) (byte : UInt8 := 0) (length : UInt8 := 0) : List UInt8 :=
  match bytes with
  | [] => if length = 0 then [] else [byte, length]
  | newByte :: bytes =>
    if newByte = byte then
      compress bytes byte (length + 1)
    else
      [byte, length] ++ compress bytes newByte 1

/- 256 zero bytes: the length counter wraps around to 0, so nothing is emitted. -/
theorem not_decompress_compress :
    ∃ (bytes : List UInt8), decompress (compress bytes) != bytes :=
  ⟨List.replicate 256 0, by decide +kernel⟩

end Buggy

def roundTrip (bytes : List UInt8) (byte : UInt8 := 0) (length : UInt8 := 0) :=
  decompress (compress bytes byte length)

/-
Proofs
--------------------------------------------------------------------------------
-/

#check List.length_append
-- List.length_append.{u} {α : Type u} {as bs : List α} : (as ++ bs).length = as.length + bs.length

#check Nat.add_mod
-- Nat.add_mod (a b n : ℕ) : (a + b) % n = (a % n + b % n) % n

theorem compress_length_even (bytes : List UInt8)
    (byte length : UInt8) :
    (compress bytes byte length).length % 2 = 0 := by
  -- rw [compress.eq_def]
  cases bytes with
  | nil =>
    simp only [compress]
    by_cases h : length = 0
    · simp only [h, ite_true]
      rfl
    . simp only [h, ite_false]
      have : [byte, length].length = 2 := rfl
      rw [this]
  | cons b bytes =>
    simp only [compress]
    by_cases h : (b = byte ∧ length < 255)
    · simp only [h, and_self, ite_true]
      apply compress_length_even
    · simp only [h, ite_false]
      rw [List.length_append]
      rw [Nat.add_mod]
      simp -- simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Nat.mod_self, dvd_refl, Nat.mod_mod_of_dvd]
      apply compress_length_even

theorem decompress_compress_eq_replicate_append (bytes : List UInt8) (byte length : UInt8) :
    roundTrip bytes byte length =
    List.replicate length.toNat byte ++ bytes := by
  rw [roundTrip, compress.eq_def]
  simp
  cases bytes with
  | nil =>
    by_cases h' : length = 0
    · simp only [h', ite_true]
      simp only [UInt8.toNat_zero, List.replicate_zero, List.append_nil]
      simp only [decompress]
    · push Not at h'
      rw [ite_eq_right h']
      simp only [List.append_nil]
      repeat simp only [decompress, List.append_nil]
  | cons head tail =>
    simp only
    by_cases h : head = byte ∧ length < 255
    · have ⟨h1, h2⟩ := h
      simp_rw [h1, true_and]
      simp only [h2, ite_true]
      rw [
        ← List.singleton_append,
        ← List.append_assoc,
        ← List.replicate_one,
        List.replicate_append_replicate
      ]
      rw [← roundTrip.eq_def]
      have : length.toNat + 1 = (length + 1).toNat := by grind
      rw [this]
      apply decompress_compress_eq_replicate_append
    · simp only [h, ite_false]
      rw [decompress, ← roundTrip]
      have hcongr {x y : List UInt8} (k : x = y) :
        List.replicate length.toNat byte ++ x = List.replicate length.toNat byte ++ y := by
        rw [k]
      apply hcongr
      rw [← List.singleton_append, ← List.replicate_one]
      apply decompress_compress_eq_replicate_append

theorem roundTrip_eq_id (bytes : List UInt8) : roundTrip bytes = bytes := by
  have h := decompress_compress_eq_replicate_append bytes 0 0
  simp only [UInt8.toNat_zero, List.replicate_zero, List.nil_append] at h
  assumption

theorem roundTrip_eq_id' : roundTrip = id := by
  funext bytes
  rw [id]
  apply roundTrip_eq_id
