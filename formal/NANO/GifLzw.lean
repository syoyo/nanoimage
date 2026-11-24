/-
  Specification of the GIF LZW decoder (`ni_gif_lzw_decode` in the future
  `src/nanoimage_gif_core.c`), operating on the contiguous byte stream the
  shell collects from the image data sub-blocks.

  `gifLzw` returns the palette-index stream (`outSize = width*height` entries).
  The dictionary is modelled as two lists grown by append (index = nextCode):
  `dictPrefix : List Nat`, `dictSuffix : List UInt8`. The stack is a list whose head is
  the top (so its head-first order is the C's LIFO emit order).

  Error codes mirror NI_GIF_ERR_*: 12 truncated stream, 13 ended early,
  14 invalid code, 15 invalid dictionary chain, 16 stack overflow,
  17 output overflow, 18 invalid parameters.
-/
import NANO.Basic
import NANO.Gif

namespace NANO

/-- Read one LZW code (little-endian bit order, up to 3 bytes) at `bitPos`.
    Returns `(code, nextBitPos)` or `none` on truncation. Missing bytes past the
    end of `data` read as 0, matching the C's guarded `byte_pos + i < size`. -/
def gifReadCode (data : List UInt8) (bitPos codeSize : Nat) : Option (Nat × Nat) :=
  if codeSize = 0 ∨ codeSize > 12 then none
  else if bitPos + codeSize > data.length * 8 then none
  else
    let bytePos := bitPos / 8
    let shift := bitPos % 8
    let bits := byteAt data bytePos + byteAt data (bytePos + 1) * 256 +
      byteAt data (bytePos + 2) * 65536
    some ((bits / 2 ^ shift) % 2 ^ codeSize, bitPos + codeSize)

/-- The LZW decoder state (mirrors the C locals). -/
structure GifLzwSt where
  bitPos : Nat
  codeSize : Nat
  dictPrefix : List Nat
  dictSuffix : List UInt8
  oldCode : Nat
  firstChar : UInt8
  nextCode : Nat
  haveOld : Bool
  out : List Nat
  deriving Repr

/-- Walk the dictionary chain from `code` while `code ≥ cle`, pushing dictSuffixes.
    Returns `(stack, baseCode)`; head of `stack` is the top. -/
def gifWalk (dictPrefix : List Nat) (dictSuffix : List UInt8) (nextCode cle : Nat) :
    Nat → Nat → List UInt8 → Except Nat (List UInt8 × Nat)
  | 0, _, _ => .error 15
  | fuel + 1, code, stack =>
    if cle ≤ code then
      if nextCode ≤ code ∨ 4096 ≤ stack.length then .error 15
      else gifWalk dictPrefix dictSuffix nextCode cle fuel (dictPrefix.getD code 0)
        (dictSuffix.getD code 0 :: stack)
    else .ok (stack, code)

/-- The LZW code loop. `fuel` bounds iterations (every step reads ≥1 code). -/
def gifLzwLoop (data : List UInt8) (mcs cle endc outSize : Nat) :
    Nat → GifLzwSt → Except Nat (List Nat)
  | 0, _ => .error 12
  | fuel + 1, st =>
    if st.out.length < outSize then
      match gifReadCode data st.bitPos st.codeSize with
      | none => .error 12
      | some (code, bp) =>
        if code = cle then
          gifLzwLoop data mcs cle endc outSize fuel
            { st with bitPos := bp, nextCode := endc + 1, codeSize := mcs + 1, haveOld := false }
        else if code = endc then
          if st.out.length = outSize then .ok st.out else .error 13
        else if code > st.nextCode ∨ (code = st.nextCode ∧ !st.haveOld) then .error 14
        else
          let stack0 := if code = st.nextCode then [st.firstChar] else []
          let code0 := if code = st.nextCode then st.oldCode else code
          match gifWalk st.dictPrefix st.dictSuffix st.nextCode cle
              (data.length * 8 + outSize + 1) code0 stack0 with
          | .error e => .error e
          | .ok (stk, base) =>
            if 4096 ≤ stk.length then .error 16
            else
              let firstChar' : UInt8 := UInt8.ofNat base
              let full : List UInt8 := firstChar' :: stk
              if st.out.length + full.length > outSize then .error 17
              else
                let out' : List Nat := st.out ++ full.map (fun b => b.toNat)
                if st.haveOld ∧ st.nextCode < 4096 then
                  let nc := st.nextCode + 1
                  let cs := if nc = 2 ^ st.codeSize ∧ st.codeSize < 12
                    then st.codeSize + 1 else st.codeSize
                  gifLzwLoop data mcs cle endc outSize fuel
                    { bitPos := bp, codeSize := cs,
                      dictPrefix := st.dictPrefix ++ [st.oldCode],
                      dictSuffix := st.dictSuffix ++ [firstChar'],
                      oldCode := code, firstChar := firstChar', nextCode := nc,
                      haveOld := true, out := out' }
                else
                  gifLzwLoop data mcs cle endc outSize fuel
                    { bitPos := bp, codeSize := st.codeSize,
                      dictPrefix := st.dictPrefix, dictSuffix := st.dictSuffix,
                      oldCode := code, firstChar := firstChar',
                      nextCode := st.nextCode, haveOld := true, out := out' }
    else .ok st.out

/-- Decode the LZW stream into `outSize` palette indices (or an error code). -/
def gifLzw (data : List UInt8) (mcs outSize : Nat) : Except Nat (List Nat) :=
  if mcs < 2 ∨ mcs > 8 then .error 18
  else
    let cle := 2 ^ mcs
    let endc := cle + 1
    gifLzwLoop data mcs cle endc outSize (data.length * 8 + outSize + 1)
      { bitPos := 0, codeSize := mcs + 1,
        dictPrefix := List.replicate (endc + 1) 0, dictSuffix := List.replicate (endc + 1) 0,
        oldCode := 0, firstChar := 0, nextCode := endc + 1, haveOld := false,
        out := [] }

/-- End-to-end spec decode: header, collect the sub-block stream, LZW, then
    place the indices into the RGBA buffer. Returns `(pixels, outputSize)`. -/
def gifDecode (size : Nat) (d : List UInt8) : Except Nat (List UInt8 × Nat) := do
  let h ← gifHeader size d
  let (data, _) ← gifCollectSubblocks size d size h.dataOffset
  let idxs ← gifLzw data h.minCodeSize (h.width * h.height)
  pure (gifPixels d h idxs, h.outputSize)

end NANO
