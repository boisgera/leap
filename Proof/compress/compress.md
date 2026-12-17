---
marp: true
theme: uncover
style: |
  @import url('https://fonts.googleapis.com/css2?family=Fira+Code:wght@400;500&display=swap');

  section code,
  section pre,
  section :is(pre, marp-pre) > code {
    font-family: 'Fira Code', monospace;
  }

  /* Left-align content slides; keep the title slide centered. */
  section {
    text-align: left;
  }
  section.title {
    text-align: center;
  }
---

<!-- _class: title -->

# Run-length encoding

Programs and proofs

---

## Introduction

- Run-length encoding is a compression method for binary data.

- It represents consecutive sequences of identical bytes in a compact way.

- Such sequences are replaced by the sequence length followed by the value itself.

---

### Example

- 🔢 Consider the sequence of bytes

`ff ff ff ff ff ff ff ff 00`

- 🔍 It is made of 8 `ff` followed by 1 `00`.

- 🗜️ Run-length encoding turns it into
  
`08 ff 01 00`

---

### `List.replicate`

Creates a list that contains `n` copies of `a`.

```lean
List.replicate 5 "five" = ["five", "five", "five", "five", "five"]
List.replicate 0 "zero" = []
List.replicate 2 ' ' = [' ', ' ']
```

```lean4
@[implicit_reducible]
def replicate : (n : Nat) → (a : α) → List α
  | 0,   _ => []
  | n+1, a => a :: replicate n a
```

---


## Decompression

```lean
def decompress (bytes : List UInt8) : List UInt8 :=
  match bytes with
  | [] => []
  | [_] => [] -- junk value
  | byte :: length :: bytes =>
    List.replicate length.toNat byte ++ decompress bytes
```

By construction the `bytes` that we feed to `decompress` are of even length.

---

## Compression

The implementation of compression is a bit more tricky. At the end of the day
we want something with the signature:

```lean
def compress (bytes : List UInt8) : List UInt8 :=
  sorry
```

---

But to implement it in a functional style using recursion, we will need
either an auxiliary function, or to augment this function with additional
arguments that have default values. We chose the latter strategy.

---

The information that we need to transmit in the recursive call is 
  - the value of the byte in the current sequence,
  - the length of the current sequence.

When we start the compression, the length is `0` and therefore the value of
the byte doesn't matter (we pick `0` by default).

```lean
def compress 
    (bytes : List UInt8) 
    (byte : UInt8 := 0) (length : UInt8 := 0) : 
    List UInt8 :=
  sorry
```

---

When there is no more binary data to compress, output the info about the
current sequence (unless it's empty!):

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
    sorry
```

---

Otherwise, if the new byte is the same as the one in the current sequence,
increment the count by `1`, else flush the current sequence and start a new
one:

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
    if newByte = byte then
      compress bytes byte (length + 1)
    else
      [byte, length] ++ compress bytes newByte 1
```

---

This is almost ok, but there is a bug! 

```lean
theorem not_decompress_compress : 
    ∃ (bytes : List UInt8), decompress (compress bytes) != bytes :=
  sorry
```

---
If we have a sequence of 256 identical bytes, since the length is stored as a `UInt8`, the length 256 will be stored
as 0. 

```lean
theorem not_decompress_compress : 
    ∃ (bytes : List UInt8), decompress (compress bytes) != bytes := by
  let bytes := List.replicate 256 0
  apply Exists.intro bytes
  set_option maxRecDepth 10_000 in decide
```

**TODO.** Explain how to avoid the heavy-handed increase of the
recursion limit. (answer : lemma that shows how it works up to
255)

---

To prevent that, we split a sequence larger than 255 identical bytes into
chuncks of sequences of length 255.

---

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

## Even length

I have a proof of

```lean
theorem compress_length_even 
    (bytes : List UInt8) 
    (byte length : UInt8) :
    (compress bytes byte length).length % 2 = 0 := by
  sorry
```

---

```lean
theorem compress_length_even 
    (bytes : List UInt8) 
    (byte length : UInt8) :
    (compress bytes byte length).length % 2 = 0 := by
  rw [compress.eq_def]
  cases bytes with
  | nil =>
    simp only
    by_cases h : length = 0
    · simp only [h, ite_true]
      rfl
    . simp only [h, ite_false]
      have : [byte, length].length = 2 := rfl
      rw [this]
  | cons b bytes =>
    simp only
    by_cases h : (b = byte ∧ length < 255)
    · simp only [h, and_self, ite_true]
      apply compress_length_even
    · simp only [h, ite_false]
      rw [List.length_append]
      rw [Nat.add_mod]
      simp -- simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Nat.mod_self, dvd_refl, Nat.mod_mod_of_dvd]
      apply compress_length_even
```

---

```lean
theorem compress_length_even 
    (bytes : List UInt8) 
    (byte length : UInt8) :
    (compress bytes byte length).length % 2 = 0 := by
  fun_induction compress <;> grind
```

---

So given this, we *could* have `compress` output the data and a witness
of this property, packaged in a subtype and symmetrically have `decompress` consume data on the condition that the length is correct
(and the "junk value" clause would disappear).

The subtype would be something like

```lean
{ bytes : List UInt8 // bytes.length % 2 = 0 }
```

**TODO.** Make some "primed" versions of `compress` and `decompress`
that do just that.


---

## Round trip

```lean
theorem decompress_compress (bytes : List UInt8) : 
    decompress (compress bytes) = bytes := by
  sorry
```

---

## Auxiliary theorem

```lean
theorem decompress_compress_eq_replicate_append 
    (bytes : List UInt8) (byte length : UInt8) :
    decompress (compress bytes byte length) =
      sorry := by
  sorry
```

---

```lean
theorem decompress_compress_eq_replicate_append 
    (bytes : List UInt8) (byte length : UInt8) :
    decompress (compress bytes byte length) =
      List.replicate length.toNat byte ++ bytes := by
  sorry
```