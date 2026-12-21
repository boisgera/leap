/-!
Lempel-Ziv compression
================================================================================

For every new datum,

  - we store its value with the previous ones (most recent value first),
  - we compute and store the length of the longest matching sequence
    starting i items in the past for all valid offsets i (the first value
    of the buffer with index 0, corresponds to an offset i of 1)

TODO: table with numbers in two rows where one is shifted and some match.

-/

namespace V0

-- By construction:
--   - the lists `data` and `length` have the same length `n`,
--   - for any valid index `i`, `length[i] ≤ n - (i + 1)`.

structure Buffer where
  data : List UInt8 := []
  length : List Nat := []
deriving Repr

def input (b : Buffer) (datum : UInt8) : Buffer :=
  let length := List.zipWith
    (fun d l => if d = datum then l + 1 else 0)
    b.data b.length
  { data := datum :: b.data, length := length ++ [0]}

def process (data : List UInt8) (buffer : Buffer := {}) : Buffer :=
  data.foldl input buffer

#eval process ([1, 2, 4, 8, 16])
-- { data := [16, 8, 4, 2, 1], length := [0, 0, 0, 0, 0] }

#eval process (List.replicate 5 (0 : UInt8))
-- { data := [0, 0, 0, 0, 0], length := [4, 3, 2, 1, 0] }

#eval process ([1, 2, 3, 1, 2, 3, 1, 2, 3])
-- {
--   data := [3, 2, 1, 3, 2, 1, 3, 2, 1],
--   length := [0, 0, 6, 0, 0, 3, 0, 0, 0]
-- }

/-!
Caveats: we need to have a limited memory Buffer instead so that the
length can be encoded with UInt8. It should support push front and push back
(the last zero length?) and random access; array-based ring buffers should work.
And when we flush the current sequence we need to to invalidate all the
offsets.
-/

end V0
