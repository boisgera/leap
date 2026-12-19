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


### Decompression [▶️](https://live.lean-lang.org/#codez=CYUwZgBKDGD2C2AHATiAzmiAKARgTwBd0IAuCAGQEs0CIBVASQDsCAOASlIutsZddIBeAFAQI8AIYFoACwj4imAO6UCM0RAA%2BEANoBdCIIB8uvRu06A%2BgeOmIAWnsQAVgFcmAawgA3CQBtXEHN5QhBSMj8QJgBzNXCQxUMjDTEqGgA6VEQ%2FSmgpMMiYtXSCWAA5KQSwgGpqqBA4JFQMKrRhIA)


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

### Compression [▶️](https://live.lean-lang.org/#codez=CYUwZgBKDGD2C2AHATiAzmiAKARgTwBd0IAuCAGQEs0CIBVASQDsCAOASlIutsZddIBeAFAQI8AIYFoACwj4imAO6UCM0RAA%2BEANoBdCIIB8uvRu06A%2BgeOmIAWnsQAVgFcmAawgA3CQBtXEHN5QhBSMj8QJgBzNXCQxUMjDTEqGgA6VEQ%2FSmgpMMiYtXSCWAA5KQSwgGpqqBA4JFQMKrRhYVBIRpR0TFxQzDI03mY2TiGeelGBEhExNFhkZDxhIA)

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
the byte doesn't matter (we also pick `0` since this is the default `UInt8` value).

---

### Compression, extended [▶️](https://live.lean-lang.org/#codez=CYUwZgBKDGD2C2AHATiAzmiAKARgTwBd0IAuCAGQEs0CIBVASQDsCAOASlIutsZddIBeAFAQI8AIYFoACwj4imAO6UCM0RAA%2BEANoBdCIIB8uvRu06A%2BgeOmIAWnsQAVgFcmAawgA3CQBtXEHN5QhBSMj8QJgBzNXCQxUMjDTEqGgA6VEQ%2FSmgpMMiYtXSCWAA5KQSwgGpqqBA4JFQMKrRhYVBIRpR0TFxQzDI03mY2ThTsBTCyPjYhCAAGTixC2LkZ0YESQUXOMgnh%2Bk2hDTRYZGQ8YSA)

```lean
def compress (bytes : List UInt8) 
    (byte : UInt8 := 0) (length : UInt8 := 0) : 
    List UInt8 :=
  sorry
```

---

### End of data [▶️](https://live.lean-lang.org/#codez=CYUwZgBKDGD2C2AHATiAzmiAKARgTwBd0IAuCAGQEs0CIBVASQDsCAOASlIutsZddIBeAFAQI8AIYFoACwj4imAO6UCM0RAA%2BEANoBdCIIB8uvRu06A%2BgeOmIAWnsQAVgFcmAawgA3CQBtXEHN5QhBSMj8QJgBzNXCQxUMjDTEqGgA6VEQ%2FSmgpMMiYtXSCWAA5KQSwgGpqqBA4JFQMKrRhYVBIRpR0TFxQzDI03mY2ThTsBTCyPjYhCAAGTixC2LkZ0YESQUXOMgnh%2Bk2hDUlpOSnlVXUxCxsTSkhVuJ2FiDUouxA%2FNDCdKYANBBnjIzLcIEwQEoAEKheKXJIQCZoWDIZB4YRAA)

When there is no more binary data to compress, output the info about the
current sequence (unless it's empty!):

```lean
def compress (bytes : List UInt8) 
    (byte : UInt8 := 0) (length : UInt8 := 0) : 
    List UInt8 :=
  match bytes with
  | [] => if length = 0 then [] else [byte, length]
  | newByte :: bytes => 
    sorry
```

---

### General case [▶️](https://live.lean-lang.org/#codez=CYUwZgBKDGD2C2AHATiAzmiAKARgTwBd0IAuCAGQEs0CIBVASQDsCAOASlIutsZddIBeAFAQI8AIYFoACwj4imAO6UCM0RAA%2BEANoBdCIIB8uvRu06A%2BgeOmIAWnsQAVgFcmAawgA3CQBtXEHN5QhBSMj8QJgBzNXCQxUMjDTEqGgA6VEQ%2FSmgpMMiYtXSCWAA5KQSwgGpqqBA4JFQMKrRhYVBIRpR0TFxQzDI03mY2ThTsBTCyPjYhCAAGTixC2LkZ0YESQUXOMgnh%2Bk2hDUlpOSnlVXUxCxsTSkhVuJ2FiDUouxA%2FNDCdKYANBBnjIzLcIEwQEoAEKheKXJITR4QqGwoiGKrvGRRCZibrNTAIqbYEEQOoARnYE2%2Bv1xukBwKiawMtQg%2BN6rRRMLh5PaQA) 

Otherwise, if the new byte is the same as the one in the current sequence,
increment the count by `1`, else flush the current sequence and start a new
one:

```lean
def compress (bytes : List UInt8) 
    (byte : UInt8 := 0) (length : UInt8 := 0) : 
    List UInt8 :=
  match bytes with
  | [] => if length = 0 then [] else [byte, length]
  | newByte :: bytes =>
    if newByte = byte then
      compress bytes byte (length + 1)
    else
      [byte, length] ++ compress bytes newByte 1
```

---

### A bug [▶️](https://live.lean-lang.org/#codez=CYUwZgBKDGD2C2AHATiAzmiAKARgTwBd0IAuCAGQEs0CIBVASQDsCAOASlIutsZddIBeAFAQI8AIYFoACwj4imAO6UCM0RAA%2BEANoBdCIIB8uvRu06A%2BgeOmIAWnsQAVgFcmAawgA3CQBtXEHN5QhBSMj8QJgBzNXCQxUMjDTEqGgA6VEQ%2FSmgpMMiYtXSCWAA5KQSwgGpqqBA4JFQMKrRhYVBIRpR0TFxQzDI03mY2dhTsBTCyPjYhCAAGTixC2LkZ0YESQUXOEgnh%2Bk2hDUlpOSnlVXUxCxsTSkhVuJ2FiDUouxA%2FNDCdKYANBBnjIzLcIEwQEoAEKheKXJITR4QqGwoiGKrvGRRCZibrNTAIqbYEEQOoARnGYjE31%2BuN0gOBUTWBlqEHxvVaKJhcPJ7U6EAASrB3MACMhKIh5oAAIkmAy4h1mHABGhgCB6LSwHJal04O0u7Q%2BsFQ8AhsAIlmQIqYYolUrIABrhaLxZL5vgNGhjcg8MIgA)

This is almost ok, but there is a bug! I can prove that the property

```lean
def Roundtrip := ∀ (bytes : List UInt8), 
  decompress (compress bytes) = bytes
```

does **not** hold. In other words, I have a proof of:

```lean
theorem not_roundtrip : ¬Roundtrip := by
  sorry
```

---

### The proof [▶️](https://live.lean-lang.org/#codez=JYWwDg9gTgLgBAWQIYwBYBtgCM4ChcAmApgGZzEDGE4URAznXABRYCeM9cAXHADLB14AVQCSAOxgAOAJTc%2BA4eKncAvLjhwQKCqjhsOjAO7A06uAB84AbQC6cFQD5rNs5asB9O4%2BdwAtL7gAKwBXMQBrOAA3JHRgolc9diJuHnQiMQBzNBTEg3sHMw1%2BQQA6WjBMChRktMy0EpgIADkUXOSAanbyIioaekZ9enxiMl6wWgZmQcYeYsUJGUKppLlRBdU4AAZZJlqs3R415S4VLdkuJbm4I8lVMy0YHTajE1QE23y4YDI97NPNuBodI%2BIjoOjJKyDAA0cF%2BqBcGksYiIhgAQisuDxpvklt84Mi0StToNAah0ksNGMJgMkjSOMw4XAugBGaRLUHginWaGw9L7OydOBU%2FrPfEo9H05nDUhwABKEFCBBgUGAYA2gAAiZZ5WYKa5KGRQsyUajjEVMYWTaayYm0%2FBA6BEED4iAwdxQBViJUqtU8AA18sVytVGzYZjooDVEDE6FY1gDnqDYARcDAwTouiaLr8AUARURwQDARM8Yca%2BpNzSbqc9ZIADImeZjS8GxJ3kpXKlWqcAATABWABszABh31bI0SDAFVjAFEAB4KOglYASd11jSUYDEJlhIhQZHofAaXBAA) 

If we have a sequence of 256 identical bytes, since the length is stored as a `UInt8`, the length 256 will be stored
as 0. 

WARNING: `push Not` requires Mathlib. Avoid that? How?

```lean
theorem not_roundtrip : ¬Roundtrip := by
  simp only [Roundtrip]
  push Not -- ⊢ ∃ bytes, decompress (compress bytes) ≠ bytes
  let bytes := List.replicate 256 (0 : UInt8)
  apply Exists.intro bytes
  decide +kernel
```

---

**TODO.** Explain how to avoid the heavy-handed increase of the
recursion limit. (answer : lemma that shows how it works up to
255)

---

To prevent that, we split a sequence larger than 255 identical bytes into
chuncks of sequences of length 255.

---

### Bug solved [▶️](https://live.lean-lang.org/#codez=JYWwDg9gTgLgBAWQIYwBYBtgCM4ChcAmApgGZzEDGE4URAznXABRYCeM9cAXHADLB14AVQCSAOxgAOAJTc%2BA4eKncAvLjhwQKCqjhsOjAO7A06uAB84AbQC6cFQD5rNs5asB9O4%2BdwAtL7gAKwBXMQBrOAA3JHRgolc9diJuHnQiMQBzNBTEg3sHMw1%2BQQA6WjBMChRktMy0EpgIADkUXOSAanbyIioaekZ9enxiMl6wWgZmQcYeYsUJGTwNDRYkuVEF1TgABlkmWqzdHg3lLhUd2R5C%2BUE4E8lVMy0YHTajE1QE23y4YDID7LnbZwNDpHxEdB0ZJWQYAGjgANQLg0ljEREMACE1lweNN8tc%2FnA0Zi1udBnBAORECPShzgAB44AAmACszJBqHS1w0YwmAySfI4zERcC6AEZpNcIVCudY4dS6kiRV0ef03kT0VjBaL8EA)

```lean
def compress (bytes : List UInt8) 
    (byte : UInt8 := 0) (length : UInt8 := 0) : 
    List UInt8 :=
  match bytes with
  | [] => if length = 0 then [] else [byte, length]
  | newByte :: bytes =>
    if newByte = byte ∧ length < 255 then
      compress bytes byte (length + 1)
    else
      [byte, length] ++ compress bytes newByte 1
```

---

## Even length [▶️](https://live.lean-lang.org/#codez=JYWwDg9gTgLgBAWQIYwBYBtgCM4ChcAmApgGZzEDGE4URAznXABRYCeM9cAXHADLB14AVQCSAOxgAOAJTc%2BA4eKncAvLjhwQKCqjhsOjAO7A06uAB84AbQC6cFQD5rNs5asB9O4%2BdwAtL7gAKwBXMQBrOAA3JHRgolc9diJuHnQiMQBzNBTEg3sHMw1%2BQQA6WjBMChRktMy0EpgIADkUXOSAanbyIioaekZ9enxiMl6wWgZmQcYeYsUJGTwNDRYkuVEF1TgABlkmWqzdHg3lLhUd2R5C%2BUE4E8lVMy0YHTajE1QE23y4YDID7LnbZwNDpHxEdB0ZJWQYAGjgANQLg0ljEREMACE1lweNN8tc%2FnA0Zi1udBnBAORECPShzgAB44AAmACszJBqHS1w0YwmAySfI4zERcC6AEZpNcIVCudY4dS6kiRV0ef03kT0VjBaL8KDoEQQHAVQx3Ij3ERImDVnlZgo7kpFtcrTUadljvbLo6jQLOOTEdISsKAKRM%2Bw7LZsMx0aBQVj4IA)

I have a proof of

```lean
theorem compress_length_even (bytes : List UInt8) 
    (byte length : UInt8) :
    (compress bytes byte length).length % 2 = 0 := by
  sorry
```

---

We expand the definition of compress then follow the structure of the
definition: we do a case analysis on `bytes` first (either `[]` or non-empty) and then do a case analysis on the condition of the if-then-else present in each clause and do a `simp only` with the 
if condition afterwards to simplify the match accordingly.

---

### The proof so far [▶️](https://live.lean-lang.org/#codez=JYWwDg9gTgLgBAWQIYwBYBtgCM4ChcAmApgGZzEDGE4URAznXABRYCeM9cAXHADLB14AVQCSAOxgAOAJTc%2BA4eKncAvLjhwQKCqjhsOjAO7A06uAB84AbQC6cFQD5rNs5asB9O4%2BdwAtL7gAKwBXMQBrOAA3JHRgolc9diJuHnQiMQBzNBTEg3sHMw1%2BQQA6WjBMChRktMy0EpgIADkUXOSAanbyIioaekZ9enxiMl6wWgZmQcYeYsUJGTwNDRYkuVEF1TgABlkmWqzdHg3lLhUd2R5C%2BUE4E8lVMy0YHTajE1QE23y4YDID7LnbZwNDpHxEdB0ZJWQYAGjgANQLg0ljEREMACE1lweNN8tc%2FnA0Zi1udBnBAORECPShzgAB44AAmACszJBqHS1w0YwmAySfI4zERcC6AEZpNcIVCudY4dS6kiRV0ef03kT0VjBaL8KDoEQQHAVQx3Ij3ERImDVnlZgo7koZNcrTUadljvbLo6jQLOOTEdISsKAKRM%2Bw7LZsMxQQzWL0lIgAR3cI2RhqQUO971MKKJwHQ%2BOWiXcVXTcCO8tpQOuAHa4HRQGA4BAxOhWNYkTK6NAoKxriVa%2FXG83W1Z2wWNJ2oN2ElQxAM1Y5rmwi2nOGWWKHyVThQyWcyJQWa3XwIOW22UwWJ92lstDwOm6eR%2Bflpee7ggA)

```lean
theorem compress_length_even (bytes : List UInt8)
    (byte length : UInt8) :
    (compress bytes byte length).length % 2 = 0 := by
  rw [compress.eq_def]
  cases bytes with
  | nil =>
    by_cases h : length = 0
    · simp only [h]
      sorry
    . simp only [h]
      sorry
  | cons b bytes =>
    by_cases h : (b = byte ∧ length < 255)
    · simp only [h]
      sorry
    · simp only [h]
      sorry
```

---

The first two subgoals are:

```lean
byte length : UInt8
h : length = 0
⊢ (if True then [] else [byte, 0]).length % 2 = 0
```

```lean
byte length : UInt8
h : ¬length = 0
⊢ (if False then [] else [byte, length]).length % 2 = 0
```

Pretty easy to conclude using

```lean
ite_true.{u_1} {α : Sort u_1} {x✝ : Decidable True} (a b : α) : (if True then a else b) = a
```

```lean
ite_false.{u_1} {α : Sort u_1} {x✝ : Decidable False} (a b : α) : (if False then a else b) = b
```

and the definition of `List.length`.

---

[STATE](https://live.lean-lang.org/#codez=JYWwDg9gTgLgBAWQIYwBYBtgCM4ChcAmApgGZzEDGE4URAznXABRYCeM9cAXHADLB14AVQCSAOxgAOAJTc%2BA4eKncAvLjhwQKCqjhsOjAO7A06uAB84AbQC6cFQD5rNs5asB9O4%2BdwAtL7gAKwBXMQBrOAA3JHRgolc9diJuHnQiMQBzNBTEg3sHMw1%2BQQA6WjBMChRktMy0EpgIADkUXOSAanbyIioaekZ9enxiMl6wWgZmQcYeYsUJGTwNDRYkuVEF1TgABlkmWqzdHg3lLhUd2R5C%2BUE4E8lVMy0YHTajE1QE23y4YDID7LnbZwNDpHxEdB0ZJWQYAGjgANQLg0ljEREMACE1lweNN8tc%2FnA0Zi1udBnBAORECPShzgAB44AAmACszJBqHS1w0YwmAySfI4zERcC6AEZpNcIVCudY4dS6kiRV0ef03kT0VjBaL8KDoEQQHAVQx3Ij3ERImDVnlZgo7koZNcrTUadljvbLo6jQLOOTEdISsKAKRM%2Bw7LZsMxQQzWL0lIgAR3cI2RhqQUO971MKKJwHQ%2BOWiXcVXTcCO8tpQOuAHa4HRQGA4BAxOhWNZUPCTER3DAoHF4XMAy6kdcSrX643m62rO3fhx3CQYlD%2BwpBwqU5YqGIBmrHNc2EW05wyyxQ%2BSqcKGSzmRKCzW6%2BAJy22ymC3RoFBW9Wxw%2Bm0%2Fpy%2FljfKAP3wXAgA)

---

For

```lean
byte length b : UInt8
bytes : List UInt8
h : b = byte ∧ length < 255
⊢ (if True ∧ True then compress bytes byte (length + 1) else [byte, length] ++ compress bytes byte 1).length % 2 = 0
```

we may use `simp?` to lead use to `and_self`.

```lean
and_self (p : Prop) : (p ∧ p) = p
```

Combined with `ite_true`, this simplify the goal to

```lean
byte length b : UInt8
bytes : List UInt8
h : b = byte ∧ length < 255
⊢ (compress bytes byte (length + 1)).length % 2 = 0
```

we only have to apply recursively the `compress_length_even` to conclude.

---

Similarly, the last one, 

```lean
byte length b : UInt8
bytes : List UInt8
h : ¬(b = byte ∧ length < 255)
⊢ (if False then compress bytes byte (length + 1) else [byte, length] ++ compress bytes b 1).length % 2 = 0
```

simlified with `ite_false`, yields

```lean
byte length b : UInt8
bytes : List UInt8
h : ¬(b = byte ∧ length < 255)
⊢ ([byte, length] ++ compress bytes b 1).length % 2 = 0
```

We cannot directly apply `compress_length_even` to conclude, the goal
doesn't have the appropriate shape. Instead we can simplify the computation of the length first. 

---

First we can do

```lean
simp only [HAppend.hAppend, Append.append, List.append]
```

to replace the `++` with `List.cons`:

```lean
byte length b : UInt8
bytes : List UInt8
h : ¬(b = byte ∧ length < 255)
⊢ (byte :: length :: compress bytes b 1).length % 2 = 0
```
---

Then use the definition of `List.length` (twice), to get

```
⊢ ((compress bytes b 1).length + 1 + 1) % 2 = 0
```

We can use `Nat.add_assoc` and a post `simp` to get to:

```
⊢ (compress bytes b 1).length % 2 = 0
```

and now `apply compress_length_even` works!

---

### `compress_length_even` proof [▶️](https://live.lean-lang.org/#codez=JYWwDg9gTgLgBAWQIYwBYBtgCM4ChcAmApgGZzEDGE4URAznXABRYCeM9cAXHADLB14AVQCSAOxgAOAJTc%2BA4eKncAvLjhwQKCqjhsOjAO7A06uAB84AbQC6cFQD5rNs5asB9O4%2BdwAtL7gAKwBXMQBrOAA3JHRgolc9diJuHnQiMQBzNBTEg3sHMw1%2BQQA6WjBMChRktMy0EpgIADkUXOSAanbyIioaekZ9enxiMl6wWgZmQcYeYsUJGTwNDRYkuVEF1TgABlkmWqzdHg3lLhUd2R5C%2BUE4E8lVMy0YHTajE1QE23y4YDID7LnbZwNDpHxEdB0ZJWQYAGjgANQLg0ljEREMACE1lweNN8tc%2FnA0Zi1udBnBAORECPShzgAB44AAmACszJBqHS1w0YwmAySfI4zERcC6AEZpNcIVCudY4dS6kiRV0ef03kT0VjBaL8KDoEQQHAVQx3Ij3ERImDVnlZgo7koZNcrTUadljvbLo6jQLOOTEdISsKAKRM%2Bw7LZsMxQQzWL0lIgAR3cI2RhqQUO971MKKJwHQ%2BOWiXcVXTcCO8tpQOuAHa4HRQGA4BAxOhWNZUPCTER3DAoHF4XMAy6kdcSrX643m62rO3fhx3CQYlD%2BwpBwqU5YqGIBmrHNc2EW05wyyxQ%2BSqcKGSzmRKCzW6%2BAJy22%2FCkGICO4oegSB25z24imCyQMAKlbL0TSHM0LTEasxwfJsn2nH8uwXSEiAA5Z7wbeCpwACQAQWA9ICBKVACLAIj4TIoiSiA8i32XUpaIom4YFXQ50I0TDHynFpWKQAh3zTOgIAoeFeLKIgCGCCgiDwgSxJQGiBPcEAIHfKBgAyVAYA4uBaKfMDTXNTkgA)


```lean
theorem compress_length_even (bytes : List UInt8)
    (byte length : UInt8) :
    (compress bytes byte length).length % 2 = 0 := by
  rw [compress.eq_def]
  cases bytes with
  | nil =>
    by_cases h : length = 0
    · simp only [h, ite_true, List.length]
    . simp only [h, ite_false, List.length]
  | cons b bytes =>
    by_cases h : (b = byte ∧ length < 255)
    · simp only [h, and_self, ite_true]
      apply compress_length_even
    · simp only [h, ite_false]
      simp only [HAppend.hAppend, Append.append, List.append, List.length]
      simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_mod_right]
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