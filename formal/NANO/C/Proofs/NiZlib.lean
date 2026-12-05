/-
  Adapter from nanoimage's byte-list PNG inputs to `lean-zip`.

  Scope: formal replacement of the *inflate* trust boundary only.  We keep the
  C runtime separate; this module does not re-translate `nanoimage_zlib.c` or
  `nanoimage_png.c`, and it does not model system zlib.

  We use `Zip.Native.Inflate.inflateReference` (raw DEFLATE, RFC1951) and
  `Zip.Native.Adler32`.  We do *not* `import Zip`, and we do not import
  `Zip.Native.Gzip`, because `Zip.Native.Wide` defines `ByteArray.size_set`,
  which collides with Batteries/Mathlib in nanoimage's proof modules.  We also
  avoid `Zip.Spec.InflateBufCorrect`, whose `InflateBuf.inflate_eq` carries
  `native.bv_decide` axioms outside nanoimage's allowed axiom set.  RFC1950
  zlib framing around raw DEFLATE is small and checked here explicitly.

  lean-zip is whole-buffer: span collection is explicit because it has no
  streaming API.
-/
import Zip.Native.Inflate
import Zip.Native.Adler32

namespace NANO.C.Proofs.NiZlib

/-- nanoimage uses `List UInt8`; `lean-zip` uses `ByteArray`. -/
def listToByteArray (xs : List UInt8) : ByteArray := ByteArray.mk xs.toArray

/-- Inverse projection back to nanoimage's byte lists. -/
def byteArrayToList (a : ByteArray) : List UInt8 := a.data.toList

@[simp] theorem byteArrayToList_listToByteArray (xs : List UInt8) :
    byteArrayToList (listToByteArray xs) = xs := by
  simp [listToByteArray, byteArrayToList]

@[simp] theorem listToByteArray_byteArrayToList (a : ByteArray) :
    listToByteArray (byteArrayToList a) = a := by
  simp [listToByteArray, byteArrayToList]

/-- Concatenate collected IDAT spans.  PNG compressed data may span chunks. -/
def concatSpans : List (List UInt8) → List UInt8
  | [] => []
  | xs :: rest => xs ++ concatSpans rest

/-- Concatenate byte-array spans for `lean-zip`. -/
def concatByteArraySpans (spans : List ByteArray) : ByteArray :=
  listToByteArray (concatSpans (spans.map byteArrayToList))

/-- RFC1951 raw DEFLATE via `lean-zip`. -/
def niZlibInflateRaw (idat : List UInt8) (maxOutputSize : Nat) : Except String (List UInt8) :=
  match Zip.Native.Inflate.inflateReference (listToByteArray idat) maxOutputSize with
  | .ok out => .ok (byteArrayToList out)
  | .error e => .error e

/-- Raw DEFLATE is `lean-zip`'s verified `Inflate.inflateReference`. -/
theorem niZlibInflateRaw_eq_inflateReference (idat : List UInt8) (maxOutputSize : Nat) :
    niZlibInflateRaw idat maxOutputSize =
      match Zip.Native.Inflate.inflateReference (listToByteArray idat) maxOutputSize with
      | .ok out => .ok (byteArrayToList out)
      | .error e => .error e := by
  unfold niZlibInflateRaw
  cases h : Zip.Native.Inflate.inflateReference (listToByteArray idat) maxOutputSize with
  | ok out => simp only [h]
  | error e => simp only [h]

/-- Formal replacement for CgBI raw-DEFLATE inflate (`ni_zlib_inflate_raw*`). -/
def niZlibInflateRawSpans (spans : List (List UInt8)) (maxOutputSize : Nat) : Except String (List UInt8) :=
  niZlibInflateRaw (concatSpans spans) maxOutputSize

/-- Formal replacement for ordinary PNG inflate (`ni_zlib_inflate_stored*`).

  `ni_zlib_inflate_stored*` names are historical: non-raw form is zlib
  RFC1950 framing, not necessarily stored/uncompressed DEFLATE blocks.  Set
  `maxOutputSize` to `info.raw_size`; `lean-zip` has no unlimited mode.  The
  caller must also prove `raw.size = info.raw_size`.
-/
def niZlibInflateStored (idat : List UInt8) (maxOutputSize : Nat) : Except String (List UInt8) :=
  let d := listToByteArray idat
  if d.size < 6 then .error "Zlib: input too short"
  else
    let cmf := d[0]!
    let flg := d[1]!
    let check := cmf.toUInt16 * 256 + flg.toUInt16
    if check % 31 != 0 then .error "Zlib: header check failed"
    else if cmf &&& 0x0F != 8 then .error "Zlib: unsupported compression method"
    else if cmf >>> 4 > 7 then .error "Zlib: invalid window size"
    else if flg &&& 0x20 != 0 then .error "Zlib: preset dictionaries not supported"
    else
      let stream := d.extract 2 (d.size - 4)
      match Zip.Native.Inflate.inflateReference stream maxOutputSize with
      | .error e => .error e
      | .ok out =>
        let b0 := d[d.size - 4]!.toUInt32
        let b1 := d[d.size - 3]!.toUInt32
        let b2 := d[d.size - 2]!.toUInt32
        let b3 := d[d.size - 1]!.toUInt32
        let expectedAdler := (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3
        if Adler32.Native.adler32 1 out != expectedAdler then .error "Zlib: Adler32 mismatch"
        else .ok (byteArrayToList out)

/-- Span form of ordinary PNG inflate.  Concatenate first; lean-zip is non-streaming. -/
def niZlibInflateStoredSpans (spans : List (List UInt8)) (maxOutputSize : Nat) : Except String (List UInt8) :=
  niZlibInflateStored (concatSpans spans) maxOutputSize

end NANO.C.Proofs.NiZlib
