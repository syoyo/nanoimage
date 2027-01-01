/-
  The 16-store epilogue of `ni_png_header` (PNG M4).
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Png
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiPngHeaderInv
import NANO.C.Proofs.NiPngInfoBlock
import NANO.C.Proofs.NiPngHeaderTop
import NANO.C.Proofs.NiPngHeaderArith
import NANO.C.Proofs.NiPngHeaderGeom
import NANO.C.Proofs.NiJpegHeaderSpec

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 16000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- `encodeLE k` only looks at the low `k` bytes. -/
theorem png_encodeLE_mod_self (k n : Nat) : encodeLE k (n % 256 ^ k) = encodeLE k n := by
  induction k generalizing n with
  | zero => simp [encodeLE]
  | succ k ih =>
    simp only [encodeLE]
    have hpow : 256 ^ (k + 1) = 256 ^ k * 256 := by rw [Nat.pow_succ]
    have hmod : n % 256 ^ (k + 1) = n % (256 ^ k * 256) := by rw [hpow]
    have hbyte : (n % 256 ^ (k + 1)) % 256 = n % 256 := by
      rw [hmod, Nat.mul_comm (256 ^ k) 256]
      exact Nat.mod_mul_right_mod n 256 (256 ^ k)
    have hdiv : (n % 256 ^ (k + 1)) / 256 = (n / 256) % 256 ^ k := by
      rw [hmod, Nat.mul_comm (256 ^ k) 256]
      exact Nat.mod_mul_right_div_self n 256 (256 ^ k)
    rw [hbyte, hdiv, ih (n / 256)]

private theorem png_jbrPatch_length {buf : List UInt8} {off : Nat} {bs : List UInt8}
    (h : off + bs.length ≤ buf.length) :
    (jbrPatch buf off bs).length = buf.length := by
  unfold jbrPatch
  simp [List.length_append, List.length_take, List.length_drop]
  rw [Nat.min_eq_left (by omega)]
  omega

private theorem png_jbrPatch_adjacent (buf : List UInt8) (off : Nat) (bs1 bs2 : List UInt8)
    (h : off + bs1.length + bs2.length ≤ buf.length) :
    jbrPatch (jbrPatch buf off bs1) (off + bs1.length) bs2 =
      jbrPatch buf off (bs1 ++ bs2) := by
  have h1 : off + bs1.length ≤ buf.length := by omega
  have hP : (List.take off buf ++ bs1).length = off + bs1.length := by
    rw [List.length_append, List.length_take, Nat.min_eq_left (by omega)]
  have htake : (List.take off buf ++ bs1 ++ List.drop (off + bs1.length) buf).take (off + bs1.length)
      = List.take off buf ++ bs1 := by
    rw [List.take_append_of_le_length (i := off + bs1.length) (by rw [hP])]
    exact List.take_of_length_le (by rw [hP])
  have hdrop : (List.take off buf ++ bs1 ++ List.drop (off + bs1.length) buf).drop (off + bs1.length + bs2.length)
      = List.drop (off + (bs1.length + bs2.length)) buf := by
    rw [← List.drop_drop (i := bs2.length) (j := off + bs1.length)]
    have hstep : (List.take off buf ++ bs1 ++ List.drop (off + bs1.length) buf).drop (off + bs1.length)
        = List.drop (off + bs1.length) buf := by
      rw [List.drop_append_of_le_length (i := off + bs1.length) (by rw [hP])]
      rw [List.drop_of_length_le (by rw [hP])]
      simp
    rw [hstep]
    rw [List.drop_drop]
    rw [Nat.add_assoc]
  unfold jbrPatch
  rw [htake, hdrop]
  simp [List.append_assoc]

private def pngApplyPatches (off : Nat) (blk : List UInt8) : List (List UInt8) → List UInt8
  | [] => blk
  | bs :: rest => pngApplyPatches (off + bs.length) (jbrPatch blk off bs) rest

private theorem pngApplyPatches_eq (buf : List UInt8) (off : Nat) (bs : List (List UInt8))
    (h : off + bs.flatten.length ≤ buf.length) :
    pngApplyPatches off buf bs = jbrPatch buf off bs.flatten := by
  induction bs generalizing off buf with
  | nil => simp [pngApplyPatches, jbrPatch]
  | cons b rest ih =>
    simp only [List.flatten_cons, List.length_append] at h
    have hb : off + b.length ≤ buf.length := by omega
    have hlenpat : (jbrPatch buf off b).length = buf.length := png_jbrPatch_length hb
    have hrec : (off + b.length) + rest.flatten.length ≤ (jbrPatch buf off b).length := by
      rw [hlenpat]; omega
    simp only [pngApplyPatches, List.flatten_cons]
    rw [ih (jbrPatch buf off b) (off + b.length) hrec]
    rw [png_jbrPatch_adjacent buf off b rest.flatten (by omega)]

/-- The `ni_png_info` record the header spec constructs from a `PngSt`. -/
def pngInfoOfSt (st : PngSt) (bc : Nat) : PngInfo where
  width := st.width
  height := st.height
  bitDepth := st.bitDepth
  colorType := st.colorType
  interlace := st.interlace
  paletteOffset := st.palOff
  paletteEntries := st.palEntries
  trnsOffset := st.trnsOff
  trnsEntries := st.trnsCount
  cgbi := (if st.cgbi then 1 else 0)
  outChannels := pngOutChannels st.colorType bc (if st.trnsCount > 0 then 1 else 0)
  outSampleBytes := pngOutSampleBytes st.bitDepth
  outputSize := pngOutputSize st.width st.height
    (pngOutChannels st.colorType bc (if st.trnsCount > 0 then 1 else 0))
    (pngOutSampleBytes st.bitDepth)
  bytesPerPixel := pngBytesPerFilter (pngBitsPerPixel bc st.bitDepth)
  rowBytes := pngRowBytes st.width (pngBitsPerPixel bc st.bitDepth)
  rawSize := pngRawSize st.width st.height (pngBitsPerPixel bc st.bitDepth) st.interlace

private theorem png_store64_exs {s : State} {ob off v : Nat} {blk : List UInt8} {e : Expr}
    (h2 : s.locals 2 = some (.ptr ob 0))
    (hmem : s.mem ob = some blk) (hoff : off + 8 ≤ blk.length)
    (hro : s.ro = false) (hv : v < 18446744073709551616)
    (he : EvE Gen.prog s e (.int ⟨64, false⟩ v)) :
    ExS Gen.prog s (.store (.int ⟨64, false⟩) (.field (.var 2) off) e) .normal
      { s with mem := s.mem.upd ob (jbrPatch blk off (encodeLE 8 v)) } := by
  have ha : EvE Gen.prog s (.field (.var 2) off) (.ptr ob off) := by
    refine EvE.field (EvE.var h2) ?_
    unfold ptrAddN
    simp only [hmem]
    rw [if_pos (by omega)]
    simp
  have hs := jhStoreU64 (m := s.mem) (b := ob) (off := off) (v := v) (blk := blk)
    hmem (by omega) hv
  exact ExS.store ha he hro hs

private theorem png_store32_exs {s : State} {ob off v : Nat} {blk : List UInt8} {e : Expr}
    (h2 : s.locals 2 = some (.ptr ob 0))
    (hmem : s.mem ob = some blk) (hoff : off + 4 ≤ blk.length)
    (hro : s.ro = false) (hv : v < 4294967296)
    (he : EvE Gen.prog s e (.int ⟨32, false⟩ v)) :
    ExS Gen.prog s (.store (.int ⟨32, false⟩) (.field (.var 2) off) e) .normal
      { s with mem := s.mem.upd ob (jbrPatch blk off (encodeLE 4 v)) } := by
  have ha : EvE Gen.prog s (.field (.var 2) off) (.ptr ob off) := by
    refine EvE.field (EvE.var h2) ?_
    unfold ptrAddN
    simp only [hmem]
    rw [if_pos (by omega)]
    simp
  have hs := jhStoreU32 (m := s.mem) (b := ob) (off := off) (v := v) (blk := blk)
    hmem (by omega) hv
  exact ExS.store ha he hro hs

private theorem png_store8_exs {s : State} {ob off v : Nat} {blk : List UInt8} {e : Expr}
    (h2 : s.locals 2 = some (.ptr ob 0))
    (hmem : s.mem ob = some blk) (hoff : off + 1 ≤ blk.length)
    (hro : s.ro = false) (hv : v < 256)
    (he : EvE Gen.prog s e (.int ⟨8, false⟩ v)) :
    ExS Gen.prog s (.store (.int ⟨8, false⟩) (.field (.var 2) off) e) .normal
      { s with mem := s.mem.upd ob (jbrPatch blk off (encodeLE 1 v)) } := by
  have ha : EvE Gen.prog s (.field (.var 2) off) (.ptr ob off) := by
    refine EvE.field (EvE.var h2) ?_
    unfold ptrAddN
    simp only [hmem]
    rw [if_pos (by omega)]
    simp
  have hs := jhStoreU8 (m := s.mem) (b := ob) (off := off) (v := v) (blk := blk)
    hmem (by omega) hv
  exact ExS.store ha he hro hs

private theorem png_encodeLE_mod64 (n : Nat) :
    encodeLE 8 (n % 18446744073709551616) = encodeLE 8 n := by
  have h : (256 : Nat) ^ 8 = 18446744073709551616 := by decide
  rw [← h]
  exact png_encodeLE_mod_self 8 n

private theorem png_encodeLE_mod8 (n : Nat) :
    encodeLE 1 (n % 256) = encodeLE 1 n := by
  simpa using png_encodeLE_mod_self 1 n

/-- Executing the 16 stores of `phase_stores` writes `pngInfoBlock` into
    the output buffer. -/
theorem png_stores_phase_exs {s : State} {st : PngSt} {off bc ob bd : Nat}
    {d infoBlk : List UInt8}
    (hm : PngLocalsMatch off st s)
    (h2 : s.locals 2 = some (.ptr ob 0))
    (hmemBd : s.mem bd = some d) (hmemOb : s.mem ob = some infoBlk)
    (hne : bd ≠ ob) (hinfoLen : infoBlk.length = 64) (hinfoPad : infoBlk.drop 63 = [0])
    (h22 : s.locals 22 = some (.int ⟨32, false⟩ (pngBytesPerFilter (pngBitsPerPixel bc st.bitDepth))))
    (h23 : s.locals 23 = some (.int ⟨32, false⟩ (pngOutChannels st.colorType bc (if st.trnsCount > 0 then 1 else 0))))
    (h24 : s.locals 24 = some (.int ⟨32, false⟩ (pngOutSampleBytes st.bitDepth)))
    (h25 : s.locals 25 = some (.int ⟨64, false⟩ (pngOutputSize st.width st.height (pngOutChannels st.colorType bc (if st.trnsCount > 0 then 1 else 0)) (pngOutSampleBytes st.bitDepth) % 18446744073709551616)))
    (h26 : s.locals 26 = some (.int ⟨64, false⟩ (pngRowBytes st.width (pngBitsPerPixel bc st.bitDepth))))
    (h27 : s.locals 27 = some (.int ⟨64, false⟩ (pngRawSize st.width st.height (pngBitsPerPixel bc st.bitDepth) st.interlace % 18446744073709551616)))
    (hbpp64 : pngBitsPerPixel bc st.bitDepth ≤ 64)
    (hr : PngRanges st) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s Gen.ni_png_header_phase_stores .normal s' ∧
      s'.mem ob = some (pngInfoBlock (pngInfoOfSt st bc)) ∧
      s'.mem bd = some d ∧ s'.ro = false ∧
      s'.mem = s.mem.upd ob (pngInfoBlock (pngInfoOfSt st bc)) := by
  have hrow_small : (pngRowBytes st.width (pngBitsPerPixel bc st.bitDepth)) ≤ 4294967295 * 64 + 7 := by
    unfold pngRowBytes
    apply le_trans (Nat.div_le_self _ _)
    have hmul : st.width * pngBitsPerPixel bc st.bitDepth ≤ 4294967295 * 64 :=
      Nat.mul_le_mul (by have := hr.width32; omega) hbpp64
    omega
  have hrow_lt : (pngRowBytes st.width (pngBitsPerPixel bc st.bitDepth)) < 18446744073709551616 := by omega
  let bs0 : List UInt8 := encodeLE 8 (pngOutputSize st.width st.height (pngOutChannels st.colorType bc (if st.trnsCount > 0 then 1 else 0)) (pngOutSampleBytes st.bitDepth) % 18446744073709551616)
  let bs1 : List UInt8 := encodeLE 8 (pngRowBytes st.width (pngBitsPerPixel bc st.bitDepth))
  let bs2 : List UInt8 := encodeLE 8 (pngRawSize st.width st.height (pngBitsPerPixel bc st.bitDepth) st.interlace % 18446744073709551616)
  let bs3 : List UInt8 := encodeLE 8 st.palOff
  let bs4 : List UInt8 := encodeLE 8 st.trnsOff
  let bs5 : List UInt8 := encodeLE 4 st.width
  let bs6 : List UInt8 := encodeLE 4 st.height
  let bs7 : List UInt8 := encodeLE 4 st.palEntries
  let bs8 : List UInt8 := encodeLE 4 st.trnsCount
  let bs9 : List UInt8 := encodeLE 1 (st.bitDepth % 256)
  let bs10 : List UInt8 := encodeLE 1 (st.colorType % 256)
  let bs11 : List UInt8 := encodeLE 1 (st.interlace % 256)
  let bs12 : List UInt8 := encodeLE 1 (if st.cgbi then 1 else 0)
  let bs13 : List UInt8 := encodeLE 1 ((pngOutChannels st.colorType bc (if st.trnsCount > 0 then 1 else 0)) % 256)
  let bs14 : List UInt8 := encodeLE 1 ((pngOutSampleBytes st.bitDepth) % 256)
  let bs15 : List UInt8 := encodeLE 1 ((pngBytesPerFilter (pngBitsPerPixel bc st.bitDepth)) % 256)
  let blk1 : List UInt8 := jbrPatch infoBlk 0 bs0
  let blk2 : List UInt8 := jbrPatch blk1 8 bs1
  let blk3 : List UInt8 := jbrPatch blk2 16 bs2
  let blk4 : List UInt8 := jbrPatch blk3 24 bs3
  let blk5 : List UInt8 := jbrPatch blk4 32 bs4
  let blk6 : List UInt8 := jbrPatch blk5 40 bs5
  let blk7 : List UInt8 := jbrPatch blk6 44 bs6
  let blk8 : List UInt8 := jbrPatch blk7 48 bs7
  let blk9 : List UInt8 := jbrPatch blk8 52 bs8
  let blk10 : List UInt8 := jbrPatch blk9 56 bs9
  let blk11 : List UInt8 := jbrPatch blk10 57 bs10
  let blk12 : List UInt8 := jbrPatch blk11 58 bs11
  let blk13 : List UInt8 := jbrPatch blk12 59 bs12
  let blk14 : List UInt8 := jbrPatch blk13 60 bs13
  let blk15 : List UInt8 := jbrPatch blk14 61 bs14
  let blk16 : List UInt8 := jbrPatch blk15 62 bs15
  let s1 : State := { s with mem := s.mem.upd ob blk1 }
  let s2 : State := { s1 with mem := s1.mem.upd ob blk2 }
  let s3 : State := { s2 with mem := s2.mem.upd ob blk3 }
  let s4 : State := { s3 with mem := s3.mem.upd ob blk4 }
  let s5 : State := { s4 with mem := s4.mem.upd ob blk5 }
  let s6 : State := { s5 with mem := s5.mem.upd ob blk6 }
  let s7 : State := { s6 with mem := s6.mem.upd ob blk7 }
  let s8 : State := { s7 with mem := s7.mem.upd ob blk8 }
  let s9 : State := { s8 with mem := s8.mem.upd ob blk9 }
  let s10 : State := { s9 with mem := s9.mem.upd ob blk10 }
  let s11 : State := { s10 with mem := s10.mem.upd ob blk11 }
  let s12 : State := { s11 with mem := s11.mem.upd ob blk12 }
  let s13 : State := { s12 with mem := s12.mem.upd ob blk13 }
  let s14 : State := { s13 with mem := s13.mem.upd ob blk14 }
  let s15 : State := { s14 with mem := s14.mem.upd ob blk15 }
  let s16 : State := { s15 with mem := s15.mem.upd ob blk16 }
  have hmem1 : s1.mem ob = some blk1 := by simp [s1]
  have hlen0 : infoBlk.length = 64 := hinfoLen
  have hlen1 : blk1.length = 64 := by
    rw [show blk1 = jbrPatch infoBlk 0 bs0 from rfl]
    rw [png_jbrPatch_length (by rw [hlen0]; simp [bs0, encodeLE_length])]
    exact hlen0
  have hmem2 : s2.mem ob = some blk2 := by simp [s2]
  have hlen2 : blk2.length = 64 := by
    rw [show blk2 = jbrPatch blk1 8 bs1 from rfl]
    rw [png_jbrPatch_length (by rw [hlen1]; simp [bs1, encodeLE_length])]
    exact hlen1
  have hmem3 : s3.mem ob = some blk3 := by simp [s3]
  have hlen3 : blk3.length = 64 := by
    rw [show blk3 = jbrPatch blk2 16 bs2 from rfl]
    rw [png_jbrPatch_length (by rw [hlen2]; simp [bs2, encodeLE_length])]
    exact hlen2
  have hmem4 : s4.mem ob = some blk4 := by simp [s4]
  have hlen4 : blk4.length = 64 := by
    rw [show blk4 = jbrPatch blk3 24 bs3 from rfl]
    rw [png_jbrPatch_length (by rw [hlen3]; simp [bs3, encodeLE_length])]
    exact hlen3
  have hmem5 : s5.mem ob = some blk5 := by simp [s5]
  have hlen5 : blk5.length = 64 := by
    rw [show blk5 = jbrPatch blk4 32 bs4 from rfl]
    rw [png_jbrPatch_length (by rw [hlen4]; simp [bs4, encodeLE_length])]
    exact hlen4
  have hmem6 : s6.mem ob = some blk6 := by simp [s6]
  have hlen6 : blk6.length = 64 := by
    rw [show blk6 = jbrPatch blk5 40 bs5 from rfl]
    rw [png_jbrPatch_length (by rw [hlen5]; simp [bs5, encodeLE_length])]
    exact hlen5
  have hmem7 : s7.mem ob = some blk7 := by simp [s7]
  have hlen7 : blk7.length = 64 := by
    rw [show blk7 = jbrPatch blk6 44 bs6 from rfl]
    rw [png_jbrPatch_length (by rw [hlen6]; simp [bs6, encodeLE_length])]
    exact hlen6
  have hmem8 : s8.mem ob = some blk8 := by simp [s8]
  have hlen8 : blk8.length = 64 := by
    rw [show blk8 = jbrPatch blk7 48 bs7 from rfl]
    rw [png_jbrPatch_length (by rw [hlen7]; simp [bs7, encodeLE_length])]
    exact hlen7
  have hmem9 : s9.mem ob = some blk9 := by simp [s9]
  have hlen9 : blk9.length = 64 := by
    rw [show blk9 = jbrPatch blk8 52 bs8 from rfl]
    rw [png_jbrPatch_length (by rw [hlen8]; simp [bs8, encodeLE_length])]
    exact hlen8
  have hmem10 : s10.mem ob = some blk10 := by simp [s10]
  have hlen10 : blk10.length = 64 := by
    rw [show blk10 = jbrPatch blk9 56 bs9 from rfl]
    rw [png_jbrPatch_length (by rw [hlen9]; simp [bs9, encodeLE_length])]
    exact hlen9
  have hmem11 : s11.mem ob = some blk11 := by simp [s11]
  have hlen11 : blk11.length = 64 := by
    rw [show blk11 = jbrPatch blk10 57 bs10 from rfl]
    rw [png_jbrPatch_length (by rw [hlen10]; simp [bs10, encodeLE_length])]
    exact hlen10
  have hmem12 : s12.mem ob = some blk12 := by simp [s12]
  have hlen12 : blk12.length = 64 := by
    rw [show blk12 = jbrPatch blk11 58 bs11 from rfl]
    rw [png_jbrPatch_length (by rw [hlen11]; simp [bs11, encodeLE_length])]
    exact hlen11
  have hmem13 : s13.mem ob = some blk13 := by simp [s13]
  have hlen13 : blk13.length = 64 := by
    rw [show blk13 = jbrPatch blk12 59 bs12 from rfl]
    rw [png_jbrPatch_length (by rw [hlen12]; simp [bs12, encodeLE_length])]
    exact hlen12
  have hmem14 : s14.mem ob = some blk14 := by simp [s14]
  have hlen14 : blk14.length = 64 := by
    rw [show blk14 = jbrPatch blk13 60 bs13 from rfl]
    rw [png_jbrPatch_length (by rw [hlen13]; simp [bs13, encodeLE_length])]
    exact hlen13
  have hmem15 : s15.mem ob = some blk15 := by simp [s15]
  have hlen15 : blk15.length = 64 := by
    rw [show blk15 = jbrPatch blk14 61 bs14 from rfl]
    rw [png_jbrPatch_length (by rw [hlen14]; simp [bs14, encodeLE_length])]
    exact hlen14
  have hmem16 : s16.mem ob = some blk16 := by simp [s16]
  have hlen16 : blk16.length = 64 := by
    rw [show blk16 = jbrPatch blk15 62 bs15 from rfl]
    rw [png_jbrPatch_length (by rw [hlen15]; simp [bs15, encodeLE_length])]
    exact hlen15
  have hstep0 : ExS Gen.prog s (.store (.int ⟨64, false⟩) (.field (.var 2) 0) (.var 25)) .normal s1 := by
    have he : EvE Gen.prog s (.var 25) (.int ⟨64, false⟩ ((pngOutputSize st.width st.height (pngOutChannels st.colorType bc (if st.trnsCount > 0 then 1 else 0)) (pngOutSampleBytes st.bitDepth)) % 18446744073709551616)) := EvE.var (by exact h25)
    exact png_store64_exs (s := s) (ob := ob) (off := 0) (v := (pngOutputSize st.width st.height (pngOutChannels st.colorType bc (if st.trnsCount > 0 then 1 else 0)) (pngOutSampleBytes st.bitDepth)) % 18446744073709551616) (blk := infoBlk)
      (by exact h2) hmemOb (by rw [hlen0]; omega) hro (Nat.mod_lt _ (by decide)) he
  have hstep1 : ExS Gen.prog s1 (.store (.int ⟨64, false⟩) (.field (.var 2) 8) (.var 26)) .normal s2 := by
    have he : EvE Gen.prog s1 (.var 26) (.int ⟨64, false⟩ (pngRowBytes st.width (pngBitsPerPixel bc st.bitDepth))) := EvE.var (by exact h26)
    exact png_store64_exs (s := s1) (ob := ob) (off := 8) (v := pngRowBytes st.width (pngBitsPerPixel bc st.bitDepth)) (blk := blk1)
      (by exact h2) hmem1 (by rw [hlen1]; omega) hro (hrow_lt) he
  have hstep2 : ExS Gen.prog s2 (.store (.int ⟨64, false⟩) (.field (.var 2) 16) (.var 27)) .normal s3 := by
    have he : EvE Gen.prog s2 (.var 27) (.int ⟨64, false⟩ (pngRawSize st.width st.height (pngBitsPerPixel bc st.bitDepth) st.interlace % 18446744073709551616)) := EvE.var (by exact h27)
    exact png_store64_exs (s := s2) (ob := ob) (off := 16) (v := pngRawSize st.width st.height (pngBitsPerPixel bc st.bitDepth) st.interlace % 18446744073709551616) (blk := blk2)
      (by exact h2) hmem2 (by rw [hlen2]; omega) hro (Nat.mod_lt _ (by decide)) he
  have hstep3 : ExS Gen.prog s3 (.store (.int ⟨64, false⟩) (.field (.var 2) 24) (.var 15)) .normal s4 := by
    have he : EvE Gen.prog s3 (.var 15) (.int ⟨64, false⟩ (st.palOff)) := EvE.var (by exact hm.palOff)
    exact png_store64_exs (s := s3) (ob := ob) (off := 24) (v := st.palOff) (blk := blk3)
      (by exact h2) hmem3 (by rw [hlen3]; omega) hro (hr.palOff64) he
  have hstep4 : ExS Gen.prog s4 (.store (.int ⟨64, false⟩) (.field (.var 2) 32) (.var 17)) .normal s5 := by
    have he : EvE Gen.prog s4 (.var 17) (.int ⟨64, false⟩ (st.trnsOff)) := EvE.var (by exact hm.trnsOff)
    exact png_store64_exs (s := s4) (ob := ob) (off := 32) (v := st.trnsOff) (blk := blk4)
      (by exact h2) hmem4 (by rw [hlen4]; omega) hro (hr.trnsOff64) he
  have hstep5 : ExS Gen.prog s5 (.store (.int ⟨32, false⟩) (.field (.var 2) 40) (.var 10)) .normal s6 := by
    have he : EvE Gen.prog s5 (.var 10) (.int ⟨32, false⟩ (st.width)) := EvE.var (by exact hm.width)
    exact png_store32_exs (s := s5) (ob := ob) (off := 40) (v := st.width) (blk := blk5)
      (by exact h2) hmem5 (by rw [hlen5]; omega) hro (hr.width32) he
  have hstep6 : ExS Gen.prog s6 (.store (.int ⟨32, false⟩) (.field (.var 2) 44) (.var 11)) .normal s7 := by
    have he : EvE Gen.prog s6 (.var 11) (.int ⟨32, false⟩ (st.height)) := EvE.var (by exact hm.height)
    exact png_store32_exs (s := s6) (ob := ob) (off := 44) (v := st.height) (blk := blk6)
      (by exact h2) hmem6 (by rw [hlen6]; omega) hro (hr.height32) he
  have hstep7 : ExS Gen.prog s7 (.store (.int ⟨32, false⟩) (.field (.var 2) 48) (.var 16)) .normal s8 := by
    have he : EvE Gen.prog s7 (.var 16) (.int ⟨32, false⟩ (st.palEntries)) := EvE.var (by exact hm.palEntries)
    exact png_store32_exs (s := s7) (ob := ob) (off := 48) (v := st.palEntries) (blk := blk7)
      (by exact h2) hmem7 (by rw [hlen7]; omega) hro (hr.palEntries32) he
  have hstep8 : ExS Gen.prog s8 (.store (.int ⟨32, false⟩) (.field (.var 2) 52) (.var 18)) .normal s9 := by
    have he : EvE Gen.prog s8 (.var 18) (.int ⟨32, false⟩ (st.trnsCount)) := EvE.var (by exact hm.trnsCount)
    exact png_store32_exs (s := s8) (ob := ob) (off := 52) (v := st.trnsCount) (blk := blk8)
      (by exact h2) hmem8 (by rw [hlen8]; omega) hro (hr.trnsCount32) he
  have hstep9 : ExS Gen.prog s9 (.store (.int ⟨8, false⟩) (.field (.var 2) 56) (.cast ⟨8, false⟩ (.var 12))) .normal s10 := by
    have he : EvE Gen.prog s9 (.cast ⟨8, false⟩ (.var 12)) (.int ⟨8, false⟩ (st.bitDepth % 256)) :=
      EvE.cast (v := .int ⟨8, false⟩ (st.bitDepth % 256)) (EvE.var (by exact hm.bitDepth)) (png_cast_u32_u8 st.bitDepth)
    exact png_store8_exs (s := s9) (ob := ob) (off := 56) (v := (st.bitDepth % 256)) (blk := blk9)
      (by exact h2) hmem9 (by rw [hlen9]; omega) hro (Nat.mod_lt _ (by decide)) he
  have hstep10 : ExS Gen.prog s10 (.store (.int ⟨8, false⟩) (.field (.var 2) 57) (.cast ⟨8, false⟩ (.var 13))) .normal s11 := by
    have he : EvE Gen.prog s10 (.cast ⟨8, false⟩ (.var 13)) (.int ⟨8, false⟩ (st.colorType % 256)) :=
      EvE.cast (v := .int ⟨8, false⟩ (st.colorType % 256)) (EvE.var (by exact hm.colorType)) (png_cast_u32_u8 st.colorType)
    exact png_store8_exs (s := s10) (ob := ob) (off := 57) (v := (st.colorType % 256)) (blk := blk10)
      (by exact h2) hmem10 (by rw [hlen10]; omega) hro (Nat.mod_lt _ (by decide)) he
  have hstep11 : ExS Gen.prog s11 (.store (.int ⟨8, false⟩) (.field (.var 2) 58) (.cast ⟨8, false⟩ (.var 14))) .normal s12 := by
    have he : EvE Gen.prog s11 (.cast ⟨8, false⟩ (.var 14)) (.int ⟨8, false⟩ (st.interlace % 256)) :=
      EvE.cast (v := .int ⟨8, false⟩ (st.interlace % 256)) (EvE.var (by exact hm.interlace)) (png_cast_u32_u8 st.interlace)
    exact png_store8_exs (s := s11) (ob := ob) (off := 58) (v := (st.interlace % 256)) (blk := blk11)
      (by exact h2) hmem11 (by rw [hlen11]; omega) hro (Nat.mod_lt _ (by decide)) he
  have hstep12 : ExS Gen.prog s12 (.store (.int ⟨8, false⟩) (.field (.var 2) 59) (.cast ⟨8, false⟩ (.var 9))) .normal s13 := by
    have he : EvE Gen.prog s12 (.cast ⟨8, false⟩ (.var 9)) (.int ⟨8, false⟩ (if st.cgbi then 1 else 0)) := by
      by_cases hcg : st.cgbi
      · have hl : s12.locals 9 = some (.int ⟨32, true⟩ 1) := by
          have := hm.isCgbi; simpa [hcg] using this
        have hc := EvE.cast (p := Gen.prog) (v := .int ⟨8, false⟩ 1) (EvE.var hl) png_cast_i32_u8_one
        simpa [hcg] using hc
      · have hl : s12.locals 9 = some (.int ⟨32, true⟩ 0) := by
          have := hm.isCgbi; simpa [hcg] using this
        have hc := EvE.cast (p := Gen.prog) (v := .int ⟨8, false⟩ 0) (EvE.var hl) png_cast_i32_u8_zero
        simpa [hcg] using hc
    exact png_store8_exs (s := s12) (ob := ob) (off := 59) (v := (if st.cgbi then 1 else 0)) (blk := blk12)
      (by exact h2) hmem12 (by rw [hlen12]; omega) hro (by by_cases h : st.cgbi <;> simp [h]) he
  have hstep13 : ExS Gen.prog s13 (.store (.int ⟨8, false⟩) (.field (.var 2) 60) (.cast ⟨8, false⟩ (.var 23))) .normal s14 := by
    have he : EvE Gen.prog s13 (.cast ⟨8, false⟩ (.var 23)) (.int ⟨8, false⟩ ((pngOutChannels st.colorType bc (if st.trnsCount > 0 then 1 else 0)) % 256)) :=
      EvE.cast (v := .int ⟨8, false⟩ ((pngOutChannels st.colorType bc (if st.trnsCount > 0 then 1 else 0)) % 256)) (EvE.var (by exact h23)) (png_cast_u32_u8 (pngOutChannels st.colorType bc (if st.trnsCount > 0 then 1 else 0)))
    exact png_store8_exs (s := s13) (ob := ob) (off := 60) (v := ((pngOutChannels st.colorType bc (if st.trnsCount > 0 then 1 else 0)) % 256)) (blk := blk13)
      (by exact h2) hmem13 (by rw [hlen13]; omega) hro (Nat.mod_lt _ (by decide)) he
  have hstep14 : ExS Gen.prog s14 (.store (.int ⟨8, false⟩) (.field (.var 2) 61) (.cast ⟨8, false⟩ (.var 24))) .normal s15 := by
    have he : EvE Gen.prog s14 (.cast ⟨8, false⟩ (.var 24)) (.int ⟨8, false⟩ ((pngOutSampleBytes st.bitDepth) % 256)) :=
      EvE.cast (v := .int ⟨8, false⟩ ((pngOutSampleBytes st.bitDepth) % 256)) (EvE.var (by exact h24)) (png_cast_u32_u8 (pngOutSampleBytes st.bitDepth))
    exact png_store8_exs (s := s14) (ob := ob) (off := 61) (v := ((pngOutSampleBytes st.bitDepth) % 256)) (blk := blk14)
      (by exact h2) hmem14 (by rw [hlen14]; omega) hro (Nat.mod_lt _ (by decide)) he
  have hstep15 : ExS Gen.prog s15 (.store (.int ⟨8, false⟩) (.field (.var 2) 62) (.cast ⟨8, false⟩ (.var 22))) .normal s16 := by
    have he : EvE Gen.prog s15 (.cast ⟨8, false⟩ (.var 22)) (.int ⟨8, false⟩ ((pngBytesPerFilter (pngBitsPerPixel bc st.bitDepth)) % 256)) :=
      EvE.cast (v := .int ⟨8, false⟩ ((pngBytesPerFilter (pngBitsPerPixel bc st.bitDepth)) % 256)) (EvE.var (by exact h22)) (png_cast_u32_u8 (pngBytesPerFilter (pngBitsPerPixel bc st.bitDepth)))
    exact png_store8_exs (s := s15) (ob := ob) (off := 62) (v := ((pngBytesPerFilter (pngBitsPerPixel bc st.bitDepth)) % 256)) (blk := blk15)
      (by exact h2) hmem15 (by rw [hlen15]; omega) hro (Nat.mod_lt _ (by decide)) he
  have hall : ExS Gen.prog s Gen.ni_png_header_phase_stores .normal s16 := by
    unfold Gen.ni_png_header_phase_stores
    exact ExS.seq hstep0 (ExS.seq hstep1 (ExS.seq hstep2 (ExS.seq hstep3 (ExS.seq hstep4 (ExS.seq hstep5 (ExS.seq hstep6 (ExS.seq hstep7 (ExS.seq hstep8 (ExS.seq hstep9 (ExS.seq hstep10 (ExS.seq hstep11 (ExS.seq hstep12 (ExS.seq hstep13 (ExS.seq hstep14 (hstep15)))))))))))))))
  have hmem16_eq : s16.mem = s.mem.upd ob blk16 := by
    simp [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Mem.upd_upd]
  have hmem16 : s16.mem ob = some blk16 := by
    rw [hmem16_eq]; simp
  have hmem16_bd : s16.mem bd = some d := by
    rw [hmem16_eq]
    simp [Mem.upd, hne, hmemBd]
  have hblkapp : blk16 = pngApplyPatches 0 infoBlk [bs0, bs1, bs2, bs3, bs4, bs5, bs6, bs7, bs8, bs9, bs10, bs11, bs12, bs13, bs14, bs15] := by
    simp [blk1, blk2, blk3, blk4, blk5, blk6, blk7, blk8, blk9, blk10, blk11, blk12, blk13, blk14, blk15, blk16,
      pngApplyPatches, bs0, bs1, bs2, bs3, bs4, bs5, bs6, bs7, bs8, bs9, bs10, bs11, bs12, bs13, bs14, bs15, encodeLE_length]
  have hflatten_len : ([bs0, bs1, bs2, bs3, bs4, bs5, bs6, bs7, bs8, bs9, bs10, bs11, bs12, bs13, bs14, bs15] : List (List UInt8)).flatten.length = 63 := by
    simp [bs0, bs1, bs2, bs3, bs4, bs5, bs6, bs7, bs8, bs9, bs10, bs11, bs12, bs13, bs14, bs15, encodeLE_length]
  have happly := pngApplyPatches_eq infoBlk 0
    [bs0, bs1, bs2, bs3, bs4, bs5, bs6, bs7, bs8, bs9, bs10, bs11, bs12, bs13, bs14, bs15]
    (by rw [hflatten_len]; omega)
  have hflatten_eq : ([bs0, bs1, bs2, bs3, bs4, bs5, bs6, bs7, bs8, bs9, bs10, bs11, bs12, bs13, bs14, bs15] : List (List UInt8)).flatten
      = pngInfoBytes (pngInfoOfSt st bc) := by
    simp [pngInfoBytes, pngInfoFields, pngInfoOfSt, bs0, bs1, bs2, bs3, bs4, bs5, bs6, bs7, bs8, bs9,
      bs10, bs11, bs12, bs13, bs14, bs15, png_encodeLE_mod64, png_encodeLE_mod8]
  have hfinalPatch : jbrPatch infoBlk 0 (pngInfoBytes (pngInfoOfSt st bc))
      = pngInfoBlock (pngInfoOfSt st bc) := by
    unfold jbrPatch pngInfoBlock
    rw [List.take_zero, List.nil_append]
    have hlenBytes : (pngInfoBytes (pngInfoOfSt st bc)).length = 63 := by simp
    rw [show 0 + (pngInfoBytes (pngInfoOfSt st bc)).length = 63 from by omega, hinfoPad]
  have hfinalMem : s16.mem ob = some (pngInfoBlock (pngInfoOfSt st bc)) := by
    rw [hmem16, hblkapp, happly, hflatten_eq, hfinalPatch]
  have hro16 : s16.ro = false := hro
  have hfinalEq : s16.mem = s.mem.upd ob (pngInfoBlock (pngInfoOfSt st bc)) := by
    rw [hmem16_eq, hblkapp, happly, hflatten_eq, hfinalPatch]
  exact ⟨s16, hall, hfinalMem, hmem16_bd, hro16, hfinalEq⟩

end NANO.C.Proofs
