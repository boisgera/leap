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

def compress (bytes : List UInt8) (run : UInt8 × UInt8 := (0, 0)) : List UInt8 :=
  let (byte, length) := run
  match bytes with
  | [] => if run = (0, 0) then [] else [byte, length]
  | newByte :: bytes =>
    if newByte = byte ∧ length < 255 then
      compress bytes (byte, length + 1)
    else
      [byte, length] ++ compress bytes (newByte, 1)

/-!
Steps / lemma breaking?

  - no data
  - need a wider theorem that takes into account the run state actually...
    a "step-by-step" one to begin with?
-/

-- TODO: define roundTrip (as compress + decompress with data and run args)

-- What this the general theorem that integrates the initial run?
example (bytes : List UInt8) : decompress (compress bytes) = bytes := by
  sorry -- TODO: start the proof, see that we get stuff that is specialized
  -- to (0, 0) being the run, that we can somehow work a bit around that
  -- but after we merely exhibit the general case. Easier to state in terms
  -- of general case!!!

def roundTrip (bytes : List UInt8) (byte n : UInt8) :=
  decompress (compress bytes (byte, n))

/-! TODO: lemma that `decompress ∘ compress bytes (byte, n)`
is the same as `List.replicate n byte :: (decompress ∘ compress bytes)`
(???). MMm actually maybe something along the line that
`decompress [(byte, m), (byte, n), tail] is the same as
`decompress [(byte, m + n), tail] (if no overflow?).
Actually I'd like to show that the stupid "write once at a time"
[(1, byte), (1, byte'), (...)] decompresses like our impl.
But how would it help?
-/

theorem aux (bytes : List UInt8) (byte n : UInt8) :
    decompress (compress bytes (byte, n)) =
    List.replicate n.toNat byte ++ bytes := by
  rw [compress.eq_def]
  simp
  sorry

/-! OK, if we have aux that's game over -/
example (bytes : List UInt8) : decompress (compress bytes) = bytes := by
  have h := aux bytes 0 0
  simp only [UInt8.toNat_zero, List.replicate_zero, List.nil_append] at h
  assumption
