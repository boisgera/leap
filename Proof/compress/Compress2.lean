/-!
TODO: buggy, work with a length array that is the length of the longest
sequence starting at 0 between the data so far and itself shifted k steps.
-/


/--
We start with a complete memorization of all the past values and all the
possible slice matches in the past wrt the current sequence. At the same
index i, we get the past datum i steps back and the length the the matching
sequence that starts there (can be 0).

-/
structure History where
  data : List UInt8 := []
  length : List Nat := []
deriving Repr

def step (datum : UInt8) (h : History) : History :=
  let matchDatum (i length : Nat) : Bool :=
    -- is it ok when i = 0 and length = 1? i = 1 and length = 2?
    -- (then i - length is clipped to 0)
    -- AFAICT this is super weird but works (and I don't know why
    -- at the deepest level there is this special case)
    let seqDatum := h.data[i - length]!
    seqDatum = datum
  let length := h.length.mapIdx
    fun i l => if (matchDatum i l) then (l + 1) else 0
  let data := datum :: h.data
  let length := 1 :: length
  { data, length }

def trackRef (data : List UInt8) (h : History := {}) : History :=
  match data with
  | [] => h
  | datum :: data =>
    let history := step datum h
    trackRef data history

#eval trackRef ([1, 2, 4, 8, 16])
-- { data := [16, 8, 4, 2, 1], length := [1, 0, 0, 0, 0] }

#eval trackRef (List.replicate 5 (0 : UInt8))
-- { data := [0, 0, 0, 0, 0], length := [1, 2, 3, 4, 5] }

#eval trackRef ([1, 2, 3, 1, 2, 3, 1, 2, 3])
-- {
--   data := [3, 2, 1, 3, 2, 1, 3, 2, 1],
--   length := [1, 0, 0, 1, 2, 3, 4, 5, 6]
-- }

/-!
We (seem to) have an interesting structure in the length: starts with a 1,
the next is 0 or +1. Can we exploit that somehow? (smaller data
structure, recursive implementation without random access? Maybe?)
-/

/-!
Caveats: we need to have a limited memory History instead so that the
length can be encoded with UInt8. It should support a cons-like push front,
random access and slicing (array-based ring buffers should do it).
And when we flush the current sequence we need to to invalidate all the
offsets.
-/
