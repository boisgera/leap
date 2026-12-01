import Mathlib

/-!
TODO:
  - run length encoding implementation (compress, decompress,
    main fun for files, extension based? or "-u / -z" option?)
  - prove compress ∘ decompress = id
  - add skip sections (use "0" repeats which is a useless code),
    imple + proof
  - go from there to LZ77 encoding? (backref, repeat)
-/


-- A *run* is a (byte, length) pair

def decompress (bytes : List UInt8) : List UInt8 :=
  -- Keeping the matches distincts work better in proofs
  match bytes with
  | [] => []
  | byte :: length :: bytes =>
    List.replicate length.toNat byte ++ decompress bytes
  | [_] => default -- should be unreachable!

#eval (default : UInt8 × UInt8) -- (0, 0)

/-!
TODO: rewrite this with an explicit "flush needed detection" (either on
end of stream, 255 or new byte and do not push (_, 1) but a new (0, 0) and
repush the current token on the stream is needed?)
-/

def compress (bytes : List UInt8) (run : UInt8 × UInt8 := (0, 0)) : List UInt8 :=
  let (byte, length) := run
  match bytes with
  | [] => if length = 0 then [] else [byte, length]
  | newByte :: bytes =>
    if newByte = byte ∧ length < 255 then
      compress bytes (byte, length + 1)
    else
      [byte, length] ++ compress bytes (newByte, 1)

/-!
Arf the definition with explicit flush is complex, not obvious that the mutual
definitions terminate anymore!
-/
namespace Sandbox

mutual

def flush (bytes : List UInt8) (run : UInt8 × UInt8)
    (h : 0 < run.2) : List UInt8 :=
  let (byte, length) := run
  [byte, length] ++ compress bytes (byte, 0)
termination_by
  (bytes.length, run.2.toNat, 0)

def compress (bytes : List UInt8) (run : UInt8 × UInt8 := (0, 0)) : List UInt8 :=
  let (byte, length) := run
  match bytes with
  | [] => if h : length = 0 then [] else flush [] (byte, length) (by grind)
  | newByte :: bytes =>
    -- start/extend the run or flush it
    if h : length = 0 ∨ newByte = byte ∧ length < 255 then
      compress bytes (newByte, length + 1)
    else
      flush (newByte :: bytes) (byte, length) (by grind)
termination_by
  (bytes.length, run.2.toNat, 1)

end

end Sandbox

/-!
Steps / lemma breaking?

  - no data
  - need a wider theorem that takes into account the run state actually...
    a "step-by-step" one to begin with?
-/


def roundTrip (bytes : List UInt8) (run : UInt8 × UInt8 := (0, 0)) :=
  decompress (compress bytes run)

-- What this the general theorem that integrates the initial run?
example (bytes : List UInt8) : decompress (compress bytes) = bytes := by
  sorry -- TODO: start the proof, see that we get stuff that is specialized
  -- to (0, 0) being the run, that we can somehow work a bit around that
  -- but after we merely exhibit the general case. Easier to state in terms
  -- of general case!!!


/-!
That would be "obviously" proof by induction on n, except that its doesn't
go that way. The key point is the "distance to the flush" (?).
We flush when either:
  - we read a new byte, different from the current one,
  - we reach a run length of 255,
  - we arrive at the end of the byte stream.

So, we may/need to introduce the min of (distance to new byte), 255 - run length,
byte length. "Merge" the part 1 and 3 first maybe, since that can avoid
to use ∞ (if no new byte until the end).

-/
theorem aux_prelim (bytes : List UInt8) (byte n : UInt8) :
    roundTrip bytes (byte, n) =
    (List.replicate n.toNat byte) ++ (roundTrip bytes (byte, 0)) := by
  rw [roundTrip, compress.eq_def]
  simp
  by_cases h : bytes = []
  · simp only [h]
    by_cases h' : n = 0
    · simp only [h', ite_true]
      simp only [UInt8.toNat_zero, List.replicate_zero, List.append_nil]
      simp only [decompress]
      simp only [List.nil_append, List.nil_eq]
      sorry
    · push Not at h'
      rw [ite_eq_right h']
      sorry
  . sorry


theorem aux (bytes : List UInt8) (byte n : UInt8) :
    roundTrip bytes (byte, n) =
    List.replicate n.toNat byte ++ bytes := by
  rw [roundTrip, compress.eq_def]
  simp
  cases bytes with
  | nil =>
    by_cases h' : n = 0
    · simp only [h', ite_true]
      simp only [UInt8.toNat_zero, List.replicate_zero, List.append_nil]
      simp only [decompress]
    · push Not at h'
      rw [ite_eq_right h']
      simp only [List.append_nil]
      repeat simp only [decompress, List.append_nil]
  | cons head tail =>
    simp only
  -- ⊢ decompress (
  --     if head = byte ∧ n < 255 then
  --       compress tail (byte, n + 1)
  --     else
  --       byte :: n :: compress tail (head, 1)
  --   ) = List.replicate n.toNat byte ++ head :: tail
    by_cases h : head = byte ∧ n < 255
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
      have : n.toNat + 1 = (n + 1).toNat := by grind
      rw [this]
      apply aux
    · simp only [h, ite_false]
      rw [decompress, ← roundTrip]
      have hcongr {x y : List UInt8} (k : x = y) :
        List.replicate n.toNat byte ++ x = List.replicate n.toNat byte ++ y := by
        rw [k]
      apply hcongr
      rw [← List.singleton_append, ← List.replicate_one]
      apply aux

/-! OK, if we have aux that's game over -/
example (bytes : List UInt8) : decompress (compress bytes) = bytes := by
  have h := aux bytes 0 0
  simp only [UInt8.toNat_zero, List.replicate_zero, List.nil_append] at h
  assumption
