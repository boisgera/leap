---
marp: true
theme: uncover
paginate: true
style: |
  @import url('https://fonts.googleapis.com/css2?family=Fira+Code:wght@400;500&display=swap');

  section code,
  section pre,
  section :is(pre, marp-pre) > code {
    font-family: 'Fira Code', monospace;
  }
---

# Run-length encoding

Programs and proofs

---

## Compression

```lean
def compress 
    (bytes : List UInt8) 
    (byte : UInt8 := 0) (length : UInt8 := 0) : 
    List UInt8 :=
  match bytes with
  | [] => 
    if length = 0 then 
      [] 
    else 
      [byte, length]
  | newByte :: bytes =>
    if newByte = byte ∧ length < 255 then
      compress bytes byte (length + 1)
    else
      [byte, length] ++ compress bytes newByte 1
```

---

## Decompression

```lean
def decompress (bytes : List UInt8) : List UInt8 :=
  match bytes with
  | [] => []
  | [_] => [] -- junk value, should/could be unreachable!
  | byte :: length :: bytes =>
    List.replicate length.toNat byte ++ decompress bytes
```

---

## Round trip

```lean
theorem roundTrip_eq_id' : roundTrip = id := by
  funext bytes
  rw [id]
  apply roundTrip_eq_id
```
