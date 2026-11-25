/-
  Top-level refinement of the generated SOF0 helper `ni_jpeg_header_sof`
  (fid 50).  This file is additive: the gate lemmas, the loop induction and
  the patch/cast helpers are imported from the existing SOF files.

  The statement below covers the truncation gate (21), the precision/geometry
  gate (22), the component-count gate (6), the component-length gate (23), and
  the successful path (including the conditional `channels` store).  The
  component loop is assumed to pass its per-component validation gate (24);
  that hypothesis is spelled out explicitly as `hgood`.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiJpegHeaderSpec
import NANO.C.Proofs.NiJpegHeaderSof
import NANO.C.Proofs.NiJpegHeaderSofFull
import NANO.C.Proofs.NiJpegHeaderSofLoop2

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ### Block and input slices -/

theorem sf2_patch_drop (buf : List UInt8) (off : Nat) (bs : List UInt8)
    (h : off ≤ buf.length) :
    (jbrPatch buf off bs).drop off = bs ++ buf.drop (off + bs.length) := by
  rw [jbrPatch, List.drop_append]
  have hlen : (buf.take off).length = off := by simp [Nat.min_eq_left h]
  have happ : (buf.take off ++ bs).length = off + bs.length := by simp [hlen]
  rw [happ]
  simp [hlen]

theorem sf2_patch_at_u32 (buf : List UInt8) (off v : Nat) (h : off ≤ buf.length)
    (hv : v < 4294967296) :
    ((jbrPatch buf off (encodeLE 4 v)).drop off).take 4 = encodeLE 4 v := by
  rw [sf2_patch_drop buf off (encodeLE 4 v) h]
  simp [encodeLE_length]

theorem sf2_patch_at_u8 (buf : List UInt8) (off v : Nat) (h : off ≤ buf.length)
    (hv : v < 256) :
    ((jbrPatch buf off (encodeLE 1 v)).drop off).take 1 = [v.toUInt8] := by
  rw [sf2_patch_drop buf off (encodeLE 1 v) h]
  simp [encodeLE, Nat.mod_eq_of_lt hv]

theorem sf2_before_u8 (buf : List UInt8) (off k : Nat) (v : Nat)
    (hoff : off ≤ buf.length) (hkn : k + 1 ≤ off) :
    ((sfSet buf off v).drop k).take 1 = (buf.drop k).take 1 :=
  sfSet_before buf off k 1 v hoff (by omega)

theorem sf2_after_u32 (buf : List UInt8) (off k : Nat) (v : Nat)
    (hoff : off + 4 ≤ buf.length) (hkn : off + 4 ≤ k) :
    ((jbrPatch buf off (encodeLE 4 v)).drop k).take 4 = (buf.drop k).take 4 :=
  sfPatch_after buf off (encodeLE 4 v) k 4 hoff hkn

/-! ### Prologue and final block shapes -/

def sof2PrologueBlock (blk : List UInt8) (prec hgt wid ncomp : Nat) : List UInt8 :=
  jbrPatch (jbrPatch (jbrPatch (sfSet blk 19 prec) 12 (encodeLE 4 hgt))
    8 (encodeLE 4 wid)) 22 (encodeLE 1 ncomp)

def sof2FinalBlock (blk : List UInt8) (mh mv ncomp chan : Nat) : List UInt8 :=
  let b := jbrPatch (jbrPatch blk 20 (encodeLE 1 mh)) 21 (encodeLE 1 mv)
  if chan = 0 then jbrPatch b 18 (encodeLE 1 ncomp) else b

theorem sof2_prologue_lengths (blk : List UInt8) (prec hgt wid ncomp : Nat)
    (hlen : blk.length = 3328) :
    (sfSet blk 19 prec).length = 3328 ∧
    (jbrPatch (sfSet blk 19 prec) 12 (encodeLE 4 hgt)).length = 3328 ∧
    (jbrPatch (jbrPatch (sfSet blk 19 prec) 12 (encodeLE 4 hgt)) 8 (encodeLE 4 wid)).length = 3328 ∧
    (sof2PrologueBlock blk prec hgt wid ncomp).length = 3328 := by
  have h1 : (sfSet blk 19 prec).length = 3328 := by
    rw [sfSet_length _ _ _ (by rw [hlen]; omega)]
    exact hlen
  have h2 : (jbrPatch (sfSet blk 19 prec) 12 (encodeLE 4 hgt)).length = 3328 := by
    rw [sfPatch_length _ _ _ (by rw [h1]; simp [encodeLE_length])]
    exact h1
  have h3 : (jbrPatch (jbrPatch (sfSet blk 19 prec) 12 (encodeLE 4 hgt))
      8 (encodeLE 4 wid)).length = 3328 := by
    rw [sfPatch_length _ _ _ (by rw [h2]; simp [encodeLE_length])]
    exact h2
  have h4 : (sof2PrologueBlock blk prec hgt wid ncomp).length = 3328 := by
    dsimp [sof2PrologueBlock]
    rw [sfPatch_length _ _ _ (by rw [h3]; simp [encodeLE_length])]
    exact h3
  exact ⟨h1, h2, h3, h4⟩

theorem sof2_prologue_slice19 (blk : List UInt8) (prec hgt wid ncomp : Nat)
    (hlen : blk.length = 3328) (hprec : prec < 256) :
    ((sof2PrologueBlock blk prec hgt wid ncomp).drop 19).take 1 = [prec.toUInt8] := by
  obtain ⟨h1, h2, h3, h4⟩ := sof2_prologue_lengths blk prec hgt wid ncomp hlen
  dsimp [sof2PrologueBlock]
  rw [sfPatch_before _ 22 (encodeLE 1 ncomp) 19 1 (by rw [h3]; omega) (by omega)]
  rw [sfPatch_after _ 8 (encodeLE 4 wid) 19 1 (by rw [h2]; simp [encodeLE_length]) (by simp [encodeLE_length])]
  rw [sfPatch_after _ 12 (encodeLE 4 hgt) 19 1 (by rw [h1]; simp [encodeLE_length]) (by simp [encodeLE_length])]
  exact sfSet_at blk 19 prec (by rw [hlen]; omega) hprec

theorem sof2_prologue_slice8 (blk : List UInt8) (prec hgt wid ncomp : Nat)
    (hlen : blk.length = 3328) (hwid : wid < 4294967296) :
    ((sof2PrologueBlock blk prec hgt wid ncomp).drop 8).take 4 = encodeLE 4 wid := by
  obtain ⟨h1, h2, h3, h4⟩ := sof2_prologue_lengths blk prec hgt wid ncomp hlen
  dsimp [sof2PrologueBlock]
  rw [sfPatch_before _ 22 (encodeLE 1 ncomp) 8 4 (by rw [h3]; omega) (by omega)]
  rw [sf2_patch_at_u32 (jbrPatch (sfSet blk 19 prec) 12 (encodeLE 4 hgt)) 8 wid
    (by rw [h2]; omega) hwid]

theorem sof2_prologue_slice12 (blk : List UInt8) (prec hgt wid ncomp : Nat)
    (hlen : blk.length = 3328) (hwid : wid < 4294967296) (hhgt : hgt < 4294967296) :
    ((sof2PrologueBlock blk prec hgt wid ncomp).drop 12).take 4 = encodeLE 4 hgt := by
  obtain ⟨h1, h2, h3, h4⟩ := sof2_prologue_lengths blk prec hgt wid ncomp hlen
  dsimp [sof2PrologueBlock]
  rw [sfPatch_before _ 22 (encodeLE 1 ncomp) 12 4 (by rw [h3]; omega) (by omega)]
  rw [sfPatch_after _ 8 (encodeLE 4 wid) 12 4 (by rw [h2]; simp [encodeLE_length]) (by simp [encodeLE_length])]
  rw [sf2_patch_at_u32 (sfSet blk 19 prec) 12 hgt (by rw [h1]; omega) hhgt]

theorem sof2_prologue_slice22 (blk : List UInt8) (prec hgt wid ncomp : Nat)
    (hlen : blk.length = 3328) (hncomp : ncomp < 256) :
    ((sof2PrologueBlock blk prec hgt wid ncomp).drop 22).take 1 = [ncomp.toUInt8] := by
  obtain ⟨h1, h2, h3, h4⟩ := sof2_prologue_lengths blk prec hgt wid ncomp hlen
  dsimp [sof2PrologueBlock]
  exact sf2_patch_at_u8 _ 22 ncomp (by rw [h3]; omega) hncomp

/-! ### The prologue stores -/

def sof2Prologue : Stmt :=
  .seq (.store (.int sfU8) (.field (.var 1) 19)
      (.load (.int sfU8) (.index (.var 0) (.var 2) 1)))
  (.seq (.store (.int sfU32) (.field (.var 1) 12)
      (.cast sfU32 (.call 3 [(.index (.var 0)
        (.bin .add (some sfU64) (.var 2) (.cast sfU64 (.const (.int sfU32 1)))) 1)])))
    (.seq (.store (.int sfU32) (.field (.var 1) 8)
      (.cast sfU32 (.call 3 [(.index (.var 0)
        (.bin .add (some sfU64) (.var 2) (.cast sfU64 (.const (.int sfU32 3)))) 1)])))
      (.store (.int sfU8) (.field (.var 1) 22)
        (.load (.int sfU8) (.index (.var 0)
          (.bin .add (some sfU64) (.var 2) (.cast sfU64 (.const (.int sfU32 5)))) 1)))))

theorem sof2_prologue_exs (s : State) (bd ip off : Nat) (prec hgt wid ncomp : Nat)
    (d blk : List UInt8)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.ptr ip 0))
    (hl2 : s.locals 2 = some (.int sfU64 off))
    (hmD : s.mem bd = some d) (hmI : s.mem ip = some blk)
    (hro : s.ro = false) (hbdne : bd ≠ ip)
    (hblklen : blk.length = 3328)
    (hdlen : d.length < 18446744073709551616)
    (hD6 : off + 6 ≤ d.length)
    (hp : (d.drop off).take 1 = [prec.toUInt8]) (hprec : prec < 256)
    (hh : rd16be d (off + 1) = hgt) (hh16 : hgt < 65536)
    (hw : rd16be d (off + 3) = wid) (hw16 : wid < 65536)
    (hn : (d.drop (off + 5)).take 1 = [ncomp.toUInt8]) (hncomp : ncomp < 256) :
    ∃ s', ExS Gen.prog s sof2Prologue .normal s' ∧
      s'.mem = s.mem.upd ip (sof2PrologueBlock blk prec hgt wid ncomp) ∧
      s'.ro = s.ro ∧ s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 ∧
      s'.locals 2 = s.locals 2 ∧ s'.locals 3 = s.locals 3 := by
  have hf19 : EvE Gen.prog s (.field (.var 1) 19) (.ptr ip 19) :=
    sf_field s ip 19 blk hl1 hmI (by rw [hblklen]; omega)
  have hi0 : EvE Gen.prog s (.index (.var 0) (.var 2) 1) (.ptr bd off) := by
    exact EvE.index (EvE.var hl0) (EvE.var hl2) (by simp [ptrAddN, hmD]; omega)
  have hpE : EvE Gen.prog s (.load (.int sfU8) (.index (.var 0) (.var 2) 1))
      (.int sfU8 prec) := EvE.load hi0 (jhLoadU8 hmD hp (by omega) hprec)
  let b1 := sfSet blk 19 prec
  let s1 : State := { s with mem := s.mem.upd ip b1 }
  have hs1 : ExS Gen.prog s
      (.store (.int sfU8) (.field (.var 1) 19)
        (.load (.int sfU8) (.index (.var 0) (.var 2) 1))) .normal s1 := by
    dsimp [s1, b1, sfSet]
    exact ExS.store hf19 hpE hro (jhStoreU8 hmI (by rw [hblklen]; omega) hprec)
  have hmD1 : s1.mem bd = some d := by dsimp [s1, Mem.upd]; simp [hbdne, hmD]
  have hmI1 : s1.mem ip = some b1 := by dsimp [s1, Mem.upd]; simp [hmI]
  have hl0_1 : s1.locals 0 = some (.ptr bd 0) := hl0
  have hl1_1 : s1.locals 1 = some (.ptr ip 0) := hl1
  have hl2_1 : s1.locals 2 = some (.int sfU64 off) := hl2
  have hl3_1 : s1.locals 3 = s.locals 3 := rfl
  have hro1 : s1.ro = false := hro
  have hb1len : b1.length = 3328 := by
    dsimp [b1]
    rw [sfSet_length _ _ _ (by rw [hblklen]; omega)]
    exact hblklen
  -- height
  have hi1 : EvE Gen.prog s1 (.index (.var 0)
      (.bin .add (some sfU64) (.var 2) (.cast sfU64 (.const (.int sfU32 1)))) 1)
      (.ptr bd (off + 1)) := sf_index_bytes s1 bd off 1 d hl0_1 hl2_1 hmD1 (by omega) (by omega) (by omega)
  have hf12 : EvE Gen.prog s1 (.field (.var 1) 12) (.ptr ip 12) :=
    sf_field s1 ip 12 b1 hl1_1 hmI1 (by rw [hb1len]; omega)
  have hcH : EvE Gen.prog s1
      (.cast sfU32 (.call 3 [(.index (.var 0)
        (.bin .add (some sfU64) (.var 2) (.cast sfU64 (.const (.int sfU32 1)))) 1)]))
      (.int sfU32 hgt) := by
    have hcallE : EvE Gen.prog s1
        (.call 3 [(.index (.var 0)
          (.bin .add (some sfU64) (.var 2) (.cast sfU64 (.const (.int sfU32 1)))) 1)])
        (.int sfU16 hgt) := by
      have hbody0 := ni_read_u16be_exs s1.mem bd d hmD1 (off + 1) (by omega) hdlen true
      have hbody : ExS Gen.prog
          ⟨frameLocals Gen.ni_read_u16be.params [.ptr bd (off + 1)], s1.mem, true⟩
          Gen.ni_read_u16be.body (.ret (some (.int sfU16 (rd16be d (off + 1)))))
          ⟨frameLocals Gen.ni_read_u16be.params [.ptr bd (off + 1)], s1.mem, true⟩ := by
        change ExS Gen.prog
          ⟨frameLocals [0] [.ptr bd (off + 1)], s1.mem, true⟩
          Gen.ni_read_u16be.body (.ret (some (.int u16 (rd16be d (off + 1)))))
          ⟨frameLocals [0] [.ptr bd (off + 1)], s1.mem, true⟩
        exact hbody0
      simpa [hh, sfU16, u16] using (EvE.call (EvArgs.cons hi1 EvArgs.nil) rfl rfl hbody)
    exact EvE.cast hcallE (sf_cast_u16_u32 hh16)
  let b2 := jbrPatch b1 12 (encodeLE 4 hgt)
  let s3 : State := { s1 with mem := s1.mem.upd ip b2 }
  have hs2 : ExS Gen.prog s1
      (.store (.int sfU32) (.field (.var 1) 12)
        (.cast sfU32 (.call 3 [(.index (.var 0)
          (.bin .add (some sfU64) (.var 2) (.cast sfU64 (.const (.int sfU32 1)))) 1)])))
      .normal s3 := by
    dsimp [s3, b2]
    exact ExS.store hf12 hcH hro1
      (jhStoreU32 hmI1 (by rw [hb1len]; omega) (by omega : hgt < 4294967296))
  have hmI3 : s3.mem ip = some b2 := by dsimp [s3, Mem.upd]; simp [hmI1]
  have hb2len : b2.length = 3328 := by
    dsimp [b2]
    rw [sfPatch_length _ _ _ (by rw [hb1len]; simp [encodeLE_length])]
    exact hb1len
  have hmD3 : s3.mem bd = some d := by
    simp [s3, s1, Mem.upd, hbdne, hmD]
  have hl0_3 : s3.locals 0 = some (.ptr bd 0) := hl0_1
  have hl1_3 : s3.locals 1 = some (.ptr ip 0) := hl1_1
  have hl2_3 : s3.locals 2 = some (.int sfU64 off) := hl2_1
  have hro3 : s3.ro = false := hro1
  -- width
  have hi3 : EvE Gen.prog s3 (.index (.var 0)
      (.bin .add (some sfU64) (.var 2) (.cast sfU64 (.const (.int sfU32 3)))) 1)
      (.ptr bd (off + 3)) := sf_index_bytes s3 bd off 3 d hl0_3 hl2_3 hmD3 (by omega) (by omega) (by omega)
  have hf8 : EvE Gen.prog s3 (.field (.var 1) 8) (.ptr ip 8) :=
    sf_field s3 ip 8 b2 hl1_3 hmI3 (by rw [hb2len]; omega)
  have hcW : EvE Gen.prog s3
      (.cast sfU32 (.call 3 [(.index (.var 0)
        (.bin .add (some sfU64) (.var 2) (.cast sfU64 (.const (.int sfU32 3)))) 1)]))
      (.int sfU32 wid) := by
    have hcallE : EvE Gen.prog s3
        (.call 3 [(.index (.var 0)
          (.bin .add (some sfU64) (.var 2) (.cast sfU64 (.const (.int sfU32 3)))) 1)])
        (.int sfU16 wid) := by
      have hbody0 := ni_read_u16be_exs s3.mem bd d hmD3 (off + 3) (by omega) hdlen true
      have hbody : ExS Gen.prog
          ⟨frameLocals Gen.ni_read_u16be.params [.ptr bd (off + 3)], s3.mem, true⟩
          Gen.ni_read_u16be.body (.ret (some (.int sfU16 (rd16be d (off + 3)))))
          ⟨frameLocals Gen.ni_read_u16be.params [.ptr bd (off + 3)], s3.mem, true⟩ := by
        change ExS Gen.prog
          ⟨frameLocals [0] [.ptr bd (off + 3)], s3.mem, true⟩
          Gen.ni_read_u16be.body (.ret (some (.int u16 (rd16be d (off + 3)))))
          ⟨frameLocals [0] [.ptr bd (off + 3)], s3.mem, true⟩
        exact hbody0
      simpa [hw, sfU16, u16] using (EvE.call (EvArgs.cons hi3 EvArgs.nil) rfl rfl hbody)
    exact EvE.cast hcallE (sf_cast_u16_u32 hw16)
  let b3 := jbrPatch b2 8 (encodeLE 4 wid)
  let s5 : State := { s3 with mem := s3.mem.upd ip b3 }
  have hs3 : ExS Gen.prog s3
      (.store (.int sfU32) (.field (.var 1) 8)
        (.cast sfU32 (.call 3 [(.index (.var 0)
          (.bin .add (some sfU64) (.var 2) (.cast sfU64 (.const (.int sfU32 3)))) 1)])))
      .normal s5 := by
    dsimp [s5, b3]
    exact ExS.store hf8 hcW hro3
      (jhStoreU32 hmI3 (by rw [hb2len]; omega) (by omega : wid < 4294967296))
  have hmI5 : s5.mem ip = some b3 := by dsimp [s5, Mem.upd]; simp [hmI3]
  have hb3len : b3.length = 3328 := by
    dsimp [b3]
    rw [sfPatch_length _ _ _ (by rw [hb2len]; simp [encodeLE_length])]
    exact hb2len
  have hmD5 : s5.mem bd = some d := by
    simp [s5, s3, s1, Mem.upd, hbdne, hmD]
  have hl0_5 : s5.locals 0 = some (.ptr bd 0) := hl0_3
  have hl1_5 : s5.locals 1 = some (.ptr ip 0) := hl1_3
  have hl2_5 : s5.locals 2 = some (.int sfU64 off) := hl2_3
  have hro5 : s5.ro = false := hro3
  -- ncomp
  have hi5 : EvE Gen.prog s5 (.index (.var 0)
      (.bin .add (some sfU64) (.var 2) (.cast sfU64 (.const (.int sfU32 5)))) 1)
      (.ptr bd (off + 5)) := sf_index_bytes s5 bd off 5 d hl0_5 hl2_5 hmD5 (by omega) (by omega) (by omega)
  have hnE : EvE Gen.prog s5
      (.load (.int sfU8) (.index (.var 0)
        (.bin .add (some sfU64) (.var 2) (.cast sfU64 (.const (.int sfU32 5)))) 1))
      (.int sfU8 ncomp) := EvE.load hi5 (jhLoadU8 hmD5 hn (by omega) hncomp)
  have hf22 : EvE Gen.prog s5 (.field (.var 1) 22) (.ptr ip 22) :=
    sf_field s5 ip 22 b3 hl1_5 hmI5 (by rw [hb3len]; omega)
  let b4 := sfSet b3 22 ncomp
  let s6 : State := { s5 with mem := s5.mem.upd ip b4 }
  have hs4 : ExS Gen.prog s5
      (.store (.int sfU8) (.field (.var 1) 22)
        (.load (.int sfU8) (.index (.var 0)
          (.bin .add (some sfU64) (.var 2) (.cast sfU64 (.const (.int sfU32 5)))) 1)))
      .normal s6 := by
    dsimp [s6, b4, sfSet]
    exact ExS.store hf22 hnE hro5 (jhStoreU8 hmI5 (by rw [hb3len]; omega) hncomp)
  have hbody : ExS Gen.prog s sof2Prologue .normal s6 := by
    dsimp [sof2Prologue]
    exact ExS.seq hs1 (ExS.seq hs2 (ExS.seq hs3 hs4))
  have hmem : s6.mem = s.mem.upd ip (sof2PrologueBlock blk prec hgt wid ncomp) := by
    dsimp [s6, s5, s3, s1, b4, b3, b2, b1, sof2PrologueBlock, sfSet]
    repeat rw [sf_mem_upd_upd]
  refine ⟨s6, hbody, hmem, ?_, ?_, ?_, ?_, ?_⟩
  · change s6.ro = s.ro
    rfl
  · change s6.locals 0 = s.locals 0
    rfl
  · change s6.locals 1 = s.locals 1
    rfl
  · change s6.locals 2 = s.locals 2
    rfl
  · change s6.locals 3 = s.locals 3
    rfl

theorem sof2_prologue_slice18 (blk : List UInt8) (prec hgt wid ncomp chan : Nat)
    (hlen : blk.length = 3328) (hchan : (blk.drop 18).take 1 = [chan.toUInt8]) :
    ((sof2PrologueBlock blk prec hgt wid ncomp).drop 18).take 1 = [chan.toUInt8] := by
  obtain ⟨h1, h2, h3, h4⟩ := sof2_prologue_lengths blk prec hgt wid ncomp hlen
  dsimp [sof2PrologueBlock]
  rw [sfPatch_before _ 22 (encodeLE 1 ncomp) 18 1 (by rw [h3]; omega) (by simp [encodeLE_length])]
  rw [sfPatch_after _ 8 (encodeLE 4 wid) 18 1 (by rw [h2]; simp [encodeLE_length]) (by simp [encodeLE_length])]
  rw [sfPatch_after _ 12 (encodeLE 4 hgt) 18 1 (by rw [h1]; simp [encodeLE_length]) (by simp [encodeLE_length])]
  rw [sfSet_before _ 19 18 1 prec (by rw [hlen]; omega) (by omega)]
  exact hchan

/-! ### The three final stores and the return -/

def sof2FinalStores : Stmt :=
  .seq (.store (.int sfU8) (.field (.var 1) 20) (.var 5))
  (.seq (.store (.int sfU8) (.field (.var 1) 21) (.var 6))
    (.seq (.ite (.bin .eq (some sfU32)
        (.cast sfU32 (.load (.int sfU8) (.field (.var 1) 18)))
        (.const (.int sfU32 0)))
        (.store (.int sfU8) (.field (.var 1) 18)
          (.load (.int sfU8) (.field (.var 1) 22))) .skip)
      (.ret (some (.const (.int sfI32 0))))))

theorem sof2_final_stores_exs (s : State) (ip : Nat) (blk : List UInt8)
    (mh mv ncomp chan : Nat)
    (hl1 : s.locals 1 = some (.ptr ip 0))
    (hl5 : s.locals 5 = some (.int sfU8 mh))
    (hl6 : s.locals 6 = some (.int sfU8 mv))
    (hmI : s.mem ip = some blk) (hro : s.ro = false)
    (hblklen : blk.length = 3328)
    (hmh8 : mh < 256) (hmv8 : mv < 256) (hncomp8 : ncomp < 256)
    (hchan : (blk.drop 18).take 1 = [chan.toUInt8]) (hchan8 : chan < 256)
    (hncompSlice : (blk.drop 22).take 1 = [ncomp.toUInt8]) :
    ∃ s', ExS Gen.prog s sof2FinalStores (.ret (some (.int sfI32 0))) s' ∧
      s'.mem = s.mem.upd ip (sof2FinalBlock blk mh mv ncomp chan) ∧
      s'.ro = s.ro ∧ s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 ∧
      s'.locals 2 = s.locals 2 ∧ s'.locals 3 = s.locals 3 := by
  have hf20 : EvE Gen.prog s (.field (.var 1) 20) (.ptr ip 20) :=
    sf_field s ip 20 blk hl1 hmI (by rw [hblklen]; omega)
  let b1 := jbrPatch blk 20 (encodeLE 1 mh)
  let s1 : State := { s with mem := s.mem.upd ip b1 }
  have hs1 : ExS Gen.prog s (.store (.int sfU8) (.field (.var 1) 20) (.var 5))
      .normal s1 := by
    dsimp [s1, b1]
    exact ExS.store hf20 (EvE.var hl5) hro
      (jhStoreU8 hmI (by rw [hblklen]; omega) hmh8)
  have hb1len : b1.length = 3328 := by
    dsimp [b1]
    rw [sfPatch_length _ _ _ (by rw [hblklen]; simp [encodeLE_length])]
    exact hblklen
  have hmI1 : s1.mem ip = some b1 := by dsimp [s1, Mem.upd]; simp [hmI]
  have hl1_1 : s1.locals 1 = some (.ptr ip 0) := hl1
  have hro1 : s1.ro = false := hro
  have hf21 : EvE Gen.prog s1 (.field (.var 1) 21) (.ptr ip 21) :=
    sf_field s1 ip 21 b1 hl1_1 hmI1 (by rw [hb1len]; omega)
  let b2 := jbrPatch b1 21 (encodeLE 1 mv)
  let s2 : State := { s1 with mem := s1.mem.upd ip b2 }
  have hs2 : ExS Gen.prog s1 (.store (.int sfU8) (.field (.var 1) 21) (.var 6))
      .normal s2 := by
    dsimp [s2, b2]
    exact ExS.store hf21 (EvE.var hl6) hro1
      (jhStoreU8 hmI1 (by rw [hb1len]; omega) hmv8)
  have hb2len : b2.length = 3328 := by
    dsimp [b2]
    rw [sfPatch_length _ _ _ (by rw [hb1len]; simp [encodeLE_length])]
    exact hb1len
  have hmI2 : s2.mem ip = some b2 := by dsimp [s2, Mem.upd]; simp [hmI1]
  have hl1_2 : s2.locals 1 = some (.ptr ip 0) := hl1_1
  have hro2 : s2.ro = false := hro1
  -- The two loads used by the conditional store.
  have hf18 : EvE Gen.prog s2 (.field (.var 1) 18) (.ptr ip 18) :=
    sf_field s2 ip 18 b2 hl1_2 hmI2 (by rw [hb2len]; omega)
  have hf22 : EvE Gen.prog s2 (.field (.var 1) 22) (.ptr ip 22) :=
    sf_field s2 ip 22 b2 hl1_2 hmI2 (by rw [hb2len]; omega)
  have hslice18 : ((b2.drop 18).take 1) = [chan.toUInt8] := by
    dsimp [b2, b1]
    rw [sfPatch_before _ 21 (encodeLE 1 mv) 18 1
      (by rw [hb1len]; omega) (by simp [encodeLE_length])]
    rw [sfPatch_before _ 20 (encodeLE 1 mh) 18 1
      (by rw [hblklen]; omega) (by simp [encodeLE_length])]
    exact hchan
  have hslice22 : ((b2.drop 22).take 1) = [ncomp.toUInt8] := by
    dsimp [b2, b1]
    rw [sfPatch_after _ 21 (encodeLE 1 mv) 22 1
      (by rw [hb1len]; simp [encodeLE_length]) (by simp [encodeLE_length])]
    rw [sfPatch_after _ 20 (encodeLE 1 mh) 22 1
      (by rw [hblklen]; simp [encodeLE_length]) (by simp [encodeLE_length])]
    exact hncompSlice
  have hld18 : EvE Gen.prog s2 (.load (.int sfU8) (.field (.var 1) 18))
      (.int sfU8 chan) := EvE.load hf18 (jhLoadU8 hmI2 hslice18 (by rw [hb2len]; omega) hchan8)
  have hld22 : EvE Gen.prog s2 (.load (.int sfU8) (.field (.var 1) 22))
      (.int sfU8 ncomp) := EvE.load hf22 (jhLoadU8 hmI2 hslice22 (by rw [hb2len]; omega) hncomp8)
  have hc18 : EvE Gen.prog s2
      (.cast sfU32 (.load (.int sfU8) (.field (.var 1) 18))) (.int sfU32 chan) :=
    EvE.cast hld18 (sf_cast_u8_u32 hchan8)
  have heq0 : EvE Gen.prog s2
      (.bin .eq (some sfU32) (.cast sfU32 (.load (.int sfU8) (.field (.var 1) 18)))
        (.const (.int sfU32 0))) (boolVal (decide (chan = 0))) :=
    EvE.bin hc18 (EvE.const _) (by rw [bin_u32_eq])
  have hcond : ∃ s', ExS Gen.prog s2
      (.ite (.bin .eq (some sfU32) (.cast sfU32 (.load (.int sfU8) (.field (.var 1) 18)))
        (.const (.int sfU32 0)))
        (.store (.int sfU8) (.field (.var 1) 18)
          (.load (.int sfU8) (.field (.var 1) 22))) .skip)
      .normal s' ∧ s'.mem = s1.mem.upd ip (if chan = 0 then jbrPatch b2 18 (encodeLE 1 ncomp) else b2) ∧
      s'.ro = s2.ro ∧ s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 ∧
      s'.locals 2 = s.locals 2 ∧ s'.locals 3 = s.locals 3 := by
    by_cases hzero : chan = 0
    · have heqT : EvE Gen.prog s2
          (.bin .eq (some sfU32) (.cast sfU32 (.load (.int sfU8) (.field (.var 1) 18)))
            (.const (.int sfU32 0))) (boolVal true) := by simpa [hzero] using heq0
      let b3 := jbrPatch b2 18 (encodeLE 1 ncomp)
      let s3 : State := { s2 with mem := s2.mem.upd ip b3 }
      have hst : ExS Gen.prog s2
          (.store (.int sfU8) (.field (.var 1) 18)
            (.load (.int sfU8) (.field (.var 1) 22))) .normal s3 := by
        dsimp [s3, b3]
        exact ExS.store hf18 hld22 hro2
          (jhStoreU8 hmI2 (by rw [hb2len]; omega) hncomp8)
      refine ⟨s3, ExS.ite heqT (truthy_boolVal true) hst, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [s3, s2, b3, hzero]
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    · have heqF : EvE Gen.prog s2
          (.bin .eq (some sfU32) (.cast sfU32 (.load (.int sfU8) (.field (.var 1) 18)))
            (.const (.int sfU32 0))) (boolVal false) := by simpa [hzero] using heq0
      refine ⟨s2, ExS.ite heqF (truthy_boolVal false) ExS.skip, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hzero, s2]
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
  obtain ⟨s3, hcond', hmem3, hro3, hl0_3, hl1_3, hl2_3, hl3_3⟩ := hcond
  have hret : ExS Gen.prog s3 (.ret (some (.const (.int sfI32 0))))
      (.ret (some (.int sfI32 0))) s3 := ExS.ret (EvE.const _)
  refine ⟨s3, ?_, ?_, hro3, hl0_3, hl1_3, hl2_3, hl3_3⟩
  · dsimp [sof2FinalStores]
    exact ExS.seq hs1 (ExS.seq hs2 (ExS.seq hcond' hret))
  · dsimp [sof2FinalBlock]
    rw [hmem3]
    dsimp [s1, b1]
    repeat rw [sf_mem_upd_upd]

end NANO.C.Proofs
