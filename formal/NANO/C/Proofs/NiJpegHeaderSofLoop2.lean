/-
  Component-loop induction for the generated SOF0 helper `ni_jpeg_header_sof`.

  Additive to `NiJpegHeaderSofFull.lean`: that file provides the statement
  aliases (`sfCond`, `sfLoopBody`, `sfLoopStep`), the info-block patch helpers
  and the cast/evaluation helpers.  Here we prove one loop iteration and then
  the fuel-indexed induction over the component count.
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

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ### Patch-slice helpers -/

theorem sfCompPatch_before (blk : List UInt8) (i id h v q k n : Nat)
    (hlen : blk.length = 3328) (hi : i < 3) (hkn : k + n ≤ 23 + i) :
    ((sfCompPatch blk i id h v q).drop k).take n = (blk.drop k).take n := by
  have hlen1 : (sfSet blk (23 + i) id).length = 3328 := by
    rw [sfSet_length _ _ _ (by rw [hlen]; omega)]
    exact hlen
  have hlen2 : (sfSet (sfSet blk (23 + i) id) (26 + i) h).length = 3328 := by
    rw [sfSet_length _ _ _ (by rw [hlen1]; omega)]
    exact hlen1
  have hlen3 : (sfSet (sfSet (sfSet blk (23 + i) id) (26 + i) h) (29 + i) v).length = 3328 := by
    rw [sfSet_length _ _ _ (by rw [hlen2]; omega)]
    exact hlen2
  dsimp [sfCompPatch]
  calc
    ((sfSet (sfSet (sfSet (sfSet blk (23 + i) id) (26 + i) h) (29 + i) v)
        (32 + i) q).drop k).take n
        = ((sfSet (sfSet (sfSet blk (23 + i) id) (26 + i) h) (29 + i) v).drop k).take n :=
      sfSet_before _ (32 + i) k n q (by rw [hlen3]; omega) (by omega)
    _ = ((sfSet (sfSet blk (23 + i) id) (26 + i) h).drop k).take n :=
      sfSet_before _ (29 + i) k n v (by rw [hlen2]; omega) (by omega)
    _ = ((sfSet blk (23 + i) id).drop k).take n :=
      sfSet_before _ (26 + i) k n h (by rw [hlen1]; omega) (by omega)
    _ = (blk.drop k).take n :=
      sfSet_before _ (23 + i) k n id (by rw [hlen]; omega) (by omega)

theorem sfCompPatch_slices (blk : List UInt8) (i id h v q : Nat)
    (hlen : blk.length = 3328) (hi : i < 3)
    (hid : id < 256) (hh : h < 256) (hv : v < 256) (hq : q < 256) :
    ((sfCompPatch blk i id h v q).drop (23 + i)).take 1 = [id.toUInt8] ∧
    ((sfCompPatch blk i id h v q).drop (26 + i)).take 1 = [h.toUInt8] ∧
    ((sfCompPatch blk i id h v q).drop (29 + i)).take 1 = [v.toUInt8] ∧
    ((sfCompPatch blk i id h v q).drop (32 + i)).take 1 = [q.toUInt8] := by
  have hlen1 : (sfSet blk (23 + i) id).length = 3328 := by
    rw [sfSet_length _ _ _ (by rw [hlen]; omega)]
    exact hlen
  have hlen2 : (sfSet (sfSet blk (23 + i) id) (26 + i) h).length = 3328 := by
    rw [sfSet_length _ _ _ (by rw [hlen1]; omega)]
    exact hlen1
  have hlen3 : (sfSet (sfSet (sfSet blk (23 + i) id) (26 + i) h) (29 + i) v).length = 3328 := by
    rw [sfSet_length _ _ _ (by rw [hlen2]; omega)]
    exact hlen2
  dsimp [sfCompPatch]
  constructor
  · calc
      ((sfSet (sfSet (sfSet (sfSet blk (23 + i) id) (26 + i) h) (29 + i) v)
          (32 + i) q).drop (23 + i)).take 1
          = ((sfSet (sfSet (sfSet blk (23 + i) id) (26 + i) h) (29 + i) v).drop (23 + i)).take 1 :=
        sfSet_before _ (32 + i) (23 + i) 1 q (by rw [hlen3]; omega) (by omega)
      _ = ((sfSet (sfSet blk (23 + i) id) (26 + i) h).drop (23 + i)).take 1 :=
        sfSet_before _ (29 + i) (23 + i) 1 v (by rw [hlen2]; omega) (by omega)
      _ = ((sfSet blk (23 + i) id).drop (23 + i)).take 1 :=
        sfSet_before _ (26 + i) (23 + i) 1 h (by rw [hlen1]; omega) (by omega)
      _ = [id.toUInt8] := sfSet_at blk (23 + i) id (by rw [hlen]; omega) hid
  constructor
  · calc
      ((sfSet (sfSet (sfSet (sfSet blk (23 + i) id) (26 + i) h) (29 + i) v)
          (32 + i) q).drop (26 + i)).take 1
          = ((sfSet (sfSet (sfSet blk (23 + i) id) (26 + i) h) (29 + i) v).drop (26 + i)).take 1 :=
        sfSet_before _ (32 + i) (26 + i) 1 q (by rw [hlen3]; omega) (by omega)
      _ = ((sfSet (sfSet blk (23 + i) id) (26 + i) h).drop (26 + i)).take 1 :=
        sfSet_before _ (29 + i) (26 + i) 1 v (by rw [hlen2]; omega) (by omega)
      _ = [h.toUInt8] :=
        sfSet_at (sfSet blk (23 + i) id) (26 + i) h (by rw [hlen1]; omega) hh
  constructor
  · calc
      ((sfSet (sfSet (sfSet (sfSet blk (23 + i) id) (26 + i) h) (29 + i) v)
          (32 + i) q).drop (29 + i)).take 1
          = ((sfSet (sfSet (sfSet blk (23 + i) id) (26 + i) h) (29 + i) v).drop (29 + i)).take 1 :=
        sfSet_before _ (32 + i) (29 + i) 1 q (by rw [hlen3]; omega) (by omega)
      _ = [v.toUInt8] :=
        sfSet_at (sfSet (sfSet blk (23 + i) id) (26 + i) h) (29 + i) v
          (by rw [hlen2]; omega) hv
  · exact sfSet_at (sfSet (sfSet (sfSet blk (23 + i) id) (26 + i) h) (29 + i) v)
      (32 + i) q (by rw [hlen3]; omega) hq

theorem sfCompsFrom_before (blk : List UInt8) (c : Nat) (id h v q : Nat → Nat)
    (hlen : blk.length = 3328) (hc : c ≤ 3) (k n : Nat) (hkn : k + n ≤ 23) :
    ((sfCompsFrom blk c id h v q).drop k).take n = (blk.drop k).take n := by
  induction c with
  | zero => simpa [sfCompsFrom] using hkn
  | succ c ih =>
      rw [sfCompsFrom_succ]
      rw [sfCompPatch_before (blk := sfCompsFrom blk c id h v q) (i := c)
        (id := id c) (h := h c) (v := v c) (q := q c) (k := k) (n := n)
        (sfCompsFrom_length blk c id h v q hlen (by omega)) (by omega) (by omega)]
      exact ih (by omega)

/-! ### Max accumulator -/

def sfMaxAcc (init : Nat) (f : Nat → Nat) (c : Nat) : Nat :=
  (List.range c).foldl (fun m j => max m (f j)) init

theorem sfMaxAcc_succ (init : Nat) (f : Nat → Nat) (c : Nat) :
    sfMaxAcc init f (c + 1) = max (sfMaxAcc init f c) (f c) := by
  simp [sfMaxAcc, List.range_succ, List.foldl_append]

/-! The validation predicate: no error 24 is raised. -/
def sfGood (raw q : Nat → Nat) (i : Nat) : Prop :=
  q i ≤ 3 ∧ raw i / 16 ≠ 0 ∧ raw i % 16 ≠ 0 ∧ raw i / 16 ≤ 2 ∧ raw i % 16 ≤ 2

theorem sf_index_field (s : State) (ip c off : Nat) (blk : List UInt8)
    (hl1 : s.locals 1 = some (.ptr ip 0)) (hl4 : s.locals 4 = some (.int sfU8 c))
    (hinfo : s.mem ip = some blk) (h : off + c ≤ blk.length) :
    EvE Gen.prog s (.index (.field (.var 1) off) (.var 4) 1) (.ptr ip (off + c)) := by
  refine EvE.index (sf_field s ip off blk hl1 hinfo (by omega)) (EvE.var hl4) ?_
  simp [ptrAddN, hinfo, ite_eq_left_iff]
  omega

/-! ### One iteration of the component loop -/

theorem sf_component_step_exs
    (s : State) (bd ip off c mh mv bh : Nat) (d blk : List UInt8)
    (id h v q : Nat → Nat)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.ptr ip 0))
    (hl2 : s.locals 2 = some (.int sfU64 off))
    (hl4 : s.locals 4 = some (.int sfU8 c))
    (hl5 : s.locals 5 = some (.int sfU8 mh))
    (hl6 : s.locals 6 = some (.int sfU8 mv))
    (hmD : s.mem bd = some d)
    (hmI : s.mem ip = some (sfCompsFrom blk c id h v q))
    (hro : s.ro = false) (hbdne : bd ≠ ip)
    (hc8 : c < 256) (hc3 : c < 3)
    (hid8 : id c < 256) (hb8 : bh < 256) (hq8 : q c < 256)
    (hmh8 : mh < 256) (hmv8 : mv < 256)
    (hh : h c = bh / 16) (hv' : v c = bh % 16)
    (hgood : sfGood (fun _ => bh) q c)
    (hdlen : d.length < 18446744073709551616)
    (hD6 : off + 6 + c * 3 + 1 ≤ d.length)
    (hD7 : off + 7 + c * 3 + 1 ≤ d.length)
    (hD8 : off + 8 + c * 3 + 1 ≤ d.length)
    (hId : (d.drop (off + 6 + c * 3)).take 1 = [(id c).toUInt8])
    (hBh : (d.drop (off + 7 + c * 3)).take 1 = [bh.toUInt8])
    (hQ : (d.drop (off + 8 + c * 3)).take 1 = [(q c).toUInt8])
    (hblklen : blk.length = 3328) :
    ∃ sB, ExS Gen.prog s sfLoopBody .normal sB ∧
      sB.mem = s.mem.upd ip (sfCompsFrom blk (c + 1) id h v q) ∧
      sB.locals 4 = s.locals 4 ∧
      sB.locals 5 = some (.int sfU8 (max mh (h c))) ∧
      sB.locals 6 = some (.int sfU8 (max mv (v c))) ∧
      sB.ro = s.ro ∧
      sB.locals 0 = s.locals 0 ∧ sB.locals 1 = s.locals 1 ∧
      sB.locals 2 = s.locals 2 ∧ sB.locals 3 = s.locals 3 ∧
      (∀ j, j ≠ 5 → j ≠ 6 → sB.locals j = s.locals j) := by
  -- The info block before this iteration, and the four successive patches.
  let blkC := sfCompsFrom blk c id h v q
  have hlenBlkC : blkC.length = 3328 := sfCompsFrom_length blk c id h v q hblklen (by omega)
  let b1 := sfSet blkC (23 + c) (id c)
  let b2 := sfSet b1 (26 + c) (h c)
  let b3 := sfSet b2 (29 + c) (v c)
  let b4 := sfSet b3 (32 + c) (q c)
  have hlen1 : b1.length = 3328 := by
    dsimp [b1]
    rw [sfSet_length _ _ _ (by rw [hlenBlkC]; omega)]
    exact hlenBlkC
  have hlen2 : b2.length = 3328 := by
    dsimp [b2]
    rw [sfSet_length _ _ _ (by rw [hlen1]; omega)]
    exact hlen1
  have hlen3 : b3.length = 3328 := by
    dsimp [b3]
    rw [sfSet_length _ _ _ (by rw [hlen2]; omega)]
    exact hlen2
  have hlen4 : b4.length = 3328 := by
    dsimp [b4]
    rw [sfSet_length _ _ _ (by rw [hlen3]; omega)]
    exact hlen3
  have hhh8 : h c < 256 := by rw [hh]; omega
  have hvv8 : v c < 256 := by rw [hv']; omega
  -- Addresses of the four info-block fields.
  have hf23 : EvE Gen.prog s (.index (.field (.var 1) 23) (.var 4) 1) (.ptr ip (23 + c)) :=
    sf_index_field s ip c 23 blkC hl1 hl4 hmI (by rw [hlenBlkC]; omega)
  have hf26 : EvE Gen.prog s (.index (.field (.var 1) 26) (.var 4) 1) (.ptr ip (26 + c)) :=
    sf_index_field s ip c 26 blkC hl1 hl4 hmI (by rw [hlenBlkC]; omega)
  have hf29 : EvE Gen.prog s (.index (.field (.var 1) 29) (.var 4) 1) (.ptr ip (29 + c)) :=
    sf_index_field s ip c 29 blkC hl1 hl4 hmI (by rw [hlenBlkC]; omega)
  have hf32 : EvE Gen.prog s (.index (.field (.var 1) 32) (.var 4) 1) (.ptr ip (32 + c)) :=
    sf_index_field s ip c 32 blkC hl1 hl4 hmI (by rw [hlenBlkC]; omega)
  -- Source bytes in the segment buffer.
  have ha6 : EvE Gen.prog s (sfAddrExpr 6) (.ptr bd (off + 6 + c * 3)) :=
    sf_addrE s bd off c 6 d hl0 hl2 hl4 hmD hc8 (by omega) (by omega) (by omega)
  have ha7 : EvE Gen.prog s (sfAddrExpr 7) (.ptr bd (off + 7 + c * 3)) :=
    sf_addrE s bd off c 7 d hl0 hl2 hl4 hmD hc8 (by omega) (by omega) (by omega)
  have ha8 : EvE Gen.prog s (sfAddrExpr 8) (.ptr bd (off + 8 + c * 3)) :=
    sf_addrE s bd off c 8 d hl0 hl2 hl4 hmD hc8 (by omega) (by omega) (by omega)
  have hld6 : EvE Gen.prog s (.load (.int sfU8) (sfAddrExpr 6)) (.int sfU8 (id c)) :=
    EvE.load ha6 (jhLoadU8 hmD hId (by omega) hid8)
  have hld7 : EvE Gen.prog s (.load (.int sfU8) (sfAddrExpr 7)) (.int sfU8 bh) :=
    EvE.load ha7 (jhLoadU8 hmD hBh (by omega) hb8)
  have hld8 : EvE Gen.prog s (.load (.int sfU8) (sfAddrExpr 8)) (.int sfU8 (q c)) :=
    EvE.load ha8 (jhLoadU8 hmD hQ (by omega) hq8)
  -- Store 1: component id.
  let s1 : State := { s with mem := s.mem.upd ip b1 }
  have hs1 : ExS Gen.prog s
      (.store (.int sfU8) (.index (.field (.var 1) 23) (.var 4) 1) (.load (.int sfU8) (sfAddrExpr 6)))
      .normal s1 := by
    dsimp [s1, b1, sfSet]
    exact ExS.store hf23 hld6 hro (jhStoreU8 hmI (by rw [hlenBlkC]; omega) hid8)
  have hmD1 : s1.mem bd = some d := by
    dsimp [s1, Mem.upd]
    simp [hbdne, hmD]
  have hmI1 : s1.mem ip = some b1 := by
    dsimp [s1, Mem.upd]
    simp [hmI]
  have hl0_1 : s1.locals 0 = some (.ptr bd 0) := by change s.locals 0 = some (.ptr bd 0); exact hl0
  have hl1_1 : s1.locals 1 = some (.ptr ip 0) := by change s.locals 1 = some (.ptr ip 0); exact hl1
  have hl2_1 : s1.locals 2 = some (.int sfU64 off) := by change s.locals 2 = some (.int sfU64 off); exact hl2
  have hl4_1 : s1.locals 4 = some (.int sfU8 c) := by change s.locals 4 = some (.int sfU8 c); exact hl4
  have hl5_1 : s1.locals 5 = some (.int sfU8 mh) := by change s.locals 5 = some (.int sfU8 mh); exact hl5
  have hl6_1 : s1.locals 6 = some (.int sfU8 mv) := by change s.locals 6 = some (.int sfU8 mv); exact hl6
  have hro1 : s1.ro = false := by change s.ro = false; exact hro
  -- Store 2: sampling factor (raw byte >> 4).
  have ha7_1 : EvE Gen.prog s1 (sfAddrExpr 7) (.ptr bd (off + 7 + c * 3)) :=
    sf_addrE s1 bd off c 7 d hl0_1 hl2_1 hl4_1 hmD1 hc8 (by omega) (by omega) (by omega)
  have hld7_1 : EvE Gen.prog s1 (.load (.int sfU8) (sfAddrExpr 7)) (.int sfU8 bh) :=
    EvE.load ha7_1 (jhLoadU8 hmD1 hBh (by omega) hb8)
  have hf26_1 : EvE Gen.prog s1 (.index (.field (.var 1) 26) (.var 4) 1) (.ptr ip (26 + c)) :=
    sf_index_field s1 ip c 26 b1 hl1_1 hl4_1 hmI1 (by rw [hlen1]; omega)
  have he2 : EvE Gen.prog s1
      (.cast sfU8 (.bin .shr (some sfI32) (.cast sfI32 (.load (.int sfU8) (sfAddrExpr 7)))
        (Expr.const (.int sfU32 4)))) (.int sfU8 (h c)) := by
    have hcI : EvE Gen.prog s1 (.cast sfI32 (.load (.int sfU8) (sfAddrExpr 7))) (.int sfI32 bh) :=
      EvE.cast hld7_1 (sf_cast_u8_i32 hb8)
    have hbin : EvE Gen.prog s1
        (.bin .shr (some sfI32) (.cast sfI32 (.load (.int sfU8) (sfAddrExpr 7)))
          (Expr.const (.int sfU32 4))) (.int sfI32 (bh / 16)) :=
      EvE.bin hcI (EvE.const _) (sf_shr_i32_4 bh hb8)
    have hcu : evalCast sfU8 (.int sfI32 (bh / 16)) = .ok (.int sfU8 (bh / 16)) :=
      sf_cast_i32_u8 (by omega)
    simpa [← hh] using (EvE.cast hbin hcu)
  let s2 : State := { s1 with mem := s1.mem.upd ip b2 }
  have hs2 : ExS Gen.prog s1
      (.store (.int sfU8) (.index (.field (.var 1) 26) (.var 4) 1)
        (.cast sfU8 (.bin .shr (some sfI32) (.cast sfI32 (.load (.int sfU8) (sfAddrExpr 7)))
          (Expr.const (.int sfU32 4))))) .normal s2 := by
    dsimp [s2, b2, sfSet]
    exact ExS.store hf26_1 he2 hro1 (jhStoreU8 hmI1 (by rw [hlen1]; omega) hhh8)
  have hmD2 : s2.mem bd = some d := by
    dsimp [s2, Mem.upd]
    simp [hbdne, hmD1]
  have hmI2 : s2.mem ip = some b2 := by
    dsimp [s2, Mem.upd]
    simp [hmI1]
  have hl0_2 : s2.locals 0 = some (.ptr bd 0) := by change s1.locals 0 = some (.ptr bd 0); exact hl0_1
  have hl1_2 : s2.locals 1 = some (.ptr ip 0) := by change s1.locals 1 = some (.ptr ip 0); exact hl1_1
  have hl2_2 : s2.locals 2 = some (.int sfU64 off) := by change s1.locals 2 = some (.int sfU64 off); exact hl2_1
  have hl4_2 : s2.locals 4 = some (.int sfU8 c) := by change s1.locals 4 = some (.int sfU8 c); exact hl4_1
  have hl5_2 : s2.locals 5 = some (.int sfU8 mh) := by change s1.locals 5 = some (.int sfU8 mh); exact hl5_1
  have hl6_2 : s2.locals 6 = some (.int sfU8 mv) := by change s1.locals 6 = some (.int sfU8 mv); exact hl6_1
  have hro2 : s2.ro = false := by change s1.ro = false; exact hro1
  -- Store 3: sampling factor (raw byte & 15).
  have ha7_2 : EvE Gen.prog s2 (sfAddrExpr 7) (.ptr bd (off + 7 + c * 3)) :=
    sf_addrE s2 bd off c 7 d hl0_2 hl2_2 hl4_2 hmD2 hc8 (by omega) (by omega) (by omega)
  have hld7_2 : EvE Gen.prog s2 (.load (.int sfU8) (sfAddrExpr 7)) (.int sfU8 bh) :=
    EvE.load ha7_2 (jhLoadU8 hmD2 hBh (by omega) hb8)
  have hf29_2 : EvE Gen.prog s2 (.index (.field (.var 1) 29) (.var 4) 1) (.ptr ip (29 + c)) :=
    sf_index_field s2 ip c 29 b2 hl1_2 hl4_2 hmI2 (by rw [hlen2]; omega)
  have he3 : EvE Gen.prog s2
      (.cast sfU8 (.bin .band (some sfU32) (.cast sfU32 (.load (.int sfU8) (sfAddrExpr 7)))
        (Expr.const (.int sfU32 15)))) (.int sfU8 (v c)) := by
    have hcU : EvE Gen.prog s2 (.cast sfU32 (.load (.int sfU8) (sfAddrExpr 7))) (.int sfU32 bh) :=
      EvE.cast hld7_2 (sf_cast_u8_u32 hb8)
    have hbin : EvE Gen.prog s2
        (.bin .band (some sfU32) (.cast sfU32 (.load (.int sfU8) (sfAddrExpr 7)))
          (Expr.const (.int sfU32 15))) (.int sfU32 (bh % 16)) :=
      EvE.bin hcU (EvE.const _) (sf_band_u32_15 bh hb8)
    have hcu : evalCast sfU8 (.int sfU32 (bh % 16)) = .ok (.int sfU8 (bh % 16)) :=
      sf_cast_u32_u8 (by omega)
    simpa [← hv'] using (EvE.cast hbin hcu)
  let s3 : State := { s2 with mem := s2.mem.upd ip b3 }
  have hs3 : ExS Gen.prog s2
      (.store (.int sfU8) (.index (.field (.var 1) 29) (.var 4) 1)
        (.cast sfU8 (.bin .band (some sfU32) (.cast sfU32 (.load (.int sfU8) (sfAddrExpr 7)))
          (Expr.const (.int sfU32 15))))) .normal s3 := by
    dsimp [s3, b3, sfSet]
    exact ExS.store hf29_2 he3 hro2 (jhStoreU8 hmI2 (by rw [hlen2]; omega) hvv8)
  have hmD3 : s3.mem bd = some d := by
    dsimp [s3, Mem.upd]
    simp [hbdne, hmD2]
  have hmI3 : s3.mem ip = some b3 := by
    dsimp [s3, Mem.upd]
    simp [hmI2]
  have hl0_3 : s3.locals 0 = some (.ptr bd 0) := by change s2.locals 0 = some (.ptr bd 0); exact hl0_2
  have hl1_3 : s3.locals 1 = some (.ptr ip 0) := by change s2.locals 1 = some (.ptr ip 0); exact hl1_2
  have hl2_3 : s3.locals 2 = some (.int sfU64 off) := by change s2.locals 2 = some (.int sfU64 off); exact hl2_2
  have hl4_3 : s3.locals 4 = some (.int sfU8 c) := by change s2.locals 4 = some (.int sfU8 c); exact hl4_2
  have hl5_3 : s3.locals 5 = some (.int sfU8 mh) := by change s2.locals 5 = some (.int sfU8 mh); exact hl5_2
  have hl6_3 : s3.locals 6 = some (.int sfU8 mv) := by change s2.locals 6 = some (.int sfU8 mv); exact hl6_2
  have hro3 : s3.ro = false := by change s2.ro = false; exact hro2
  -- Store 4: quantization-table selector.
  have ha8_3 : EvE Gen.prog s3 (sfAddrExpr 8) (.ptr bd (off + 8 + c * 3)) :=
    sf_addrE s3 bd off c 8 d hl0_3 hl2_3 hl4_3 hmD3 hc8 (by omega) (by omega) (by omega)
  have hld8_3 : EvE Gen.prog s3 (.load (.int sfU8) (sfAddrExpr 8)) (.int sfU8 (q c)) :=
    EvE.load ha8_3 (jhLoadU8 hmD3 hQ (by omega) hq8)
  have hf32_3 : EvE Gen.prog s3 (.index (.field (.var 1) 32) (.var 4) 1) (.ptr ip (32 + c)) :=
    sf_index_field s3 ip c 32 b3 hl1_3 hl4_3 hmI3 (by rw [hlen3]; omega)
  let s4 : State := { s3 with mem := s3.mem.upd ip b4 }
  have hs4 : ExS Gen.prog s3
      (.store (.int sfU8) (.index (.field (.var 1) 32) (.var 4) 1) (.load (.int sfU8) (sfAddrExpr 8)))
      .normal s4 := by
    dsimp [s4, b4, sfSet]
    exact ExS.store hf32_3 hld8_3 hro3 (jhStoreU8 hmI3 (by rw [hlen3]; omega) hq8)
  have hmI4 : s4.mem ip = some b4 := by
    dsimp [s4, Mem.upd]
    simp [hmI3]
  have hl0_4 : s4.locals 0 = some (.ptr bd 0) := by change s3.locals 0 = some (.ptr bd 0); exact hl0_3
  have hl1_4 : s4.locals 1 = some (.ptr ip 0) := by change s3.locals 1 = some (.ptr ip 0); exact hl1_3
  have hl2_4 : s4.locals 2 = some (.int sfU64 off) := by change s3.locals 2 = some (.int sfU64 off); exact hl2_3
  have hl4_4 : s4.locals 4 = some (.int sfU8 c) := by change s3.locals 4 = some (.int sfU8 c); exact hl4_3
  have hl5_4 : s4.locals 5 = some (.int sfU8 mh) := by change s3.locals 5 = some (.int sfU8 mh); exact hl5_3
  have hl6_4 : s4.locals 6 = some (.int sfU8 mv) := by change s3.locals 6 = some (.int sfU8 mv); exact hl6_3
  have hro4 : s4.ro = false := by change s3.ro = false; exact hro3
  have hb4eq : b4 = sfCompPatch blkC c (id c) (h c) (v c) (q c) := by
    dsimp [b4, b3, b2, b1, sfSet, sfCompPatch]
  have hmI4' : s4.mem ip = some (sfCompPatch blkC c (id c) (h c) (v c) (q c)) := by
    rw [hmI4, hb4eq]
  have hlen4' : (sfCompPatch blkC c (id c) (h c) (v c) (q c)).length = 3328 := by
    rw [← hb4eq]
    exact hlen4
  obtain ⟨slId, slH, slV, slQ⟩ :=
    sfCompPatch_slices blkC c (id c) (h c) (v c) (q c) hlenBlkC hc3 hid8 hhh8 hvv8 hq8
  have hf32_4 : EvE Gen.prog s4 (.index (.field (.var 1) 32) (.var 4) 1) (.ptr ip (32 + c)) :=
    sf_index_field s4 ip c 32 (sfCompPatch blkC c (id c) (h c) (v c) (q c))
      hl1_4 hl4_4 hmI4' (by rw [hlen4']; omega)
  have hf26_4 : EvE Gen.prog s4 (.index (.field (.var 1) 26) (.var 4) 1) (.ptr ip (26 + c)) :=
    sf_index_field s4 ip c 26 (sfCompPatch blkC c (id c) (h c) (v c) (q c))
      hl1_4 hl4_4 hmI4' (by rw [hlen4']; omega)
  have hld32_4 : EvE Gen.prog s4
      (.load (.int sfU8) (.index (.field (.var 1) 32) (.var 4) 1)) (.int sfU8 (q c)) :=
    EvE.load hf32_4 (jhLoadU8 hmI4' slQ (by rw [hlen4']; omega) hq8)
  have hld26_4 : EvE Gen.prog s4
      (.load (.int sfU8) (.index (.field (.var 1) 26) (.var 4) 1)) (.int sfU8 (h c)) :=
    EvE.load hf26_4 (jhLoadU8 hmI4' slH (by rw [hlen4']; omega) hhh8)
  -- Gate 24: the validation disjunction is false.
  have hcQ32 : EvE Gen.prog s4
      (.cast sfU32 (.load (.int sfU8) (.index (.field (.var 1) 32) (.var 4) 1))) (.int sfU32 (q c)) :=
    EvE.cast hld32_4 (sf_cast_u8_u32 hq8)
  have hcH26 : EvE Gen.prog s4
      (.cast sfU32 (.load (.int sfU8) (.index (.field (.var 1) 26) (.var 4) 1))) (.int sfU32 (h c)) :=
    EvE.cast hld26_4 (sf_cast_u8_u32 hhh8)
  have hc1 : EvE Gen.prog s4
      (.bin .gt (some sfU32) (.cast sfU32 (.load (.int sfU8) (.index (.field (.var 1) 32) (.var 4) 1)))
        (Expr.const (.int sfU32 3))) (boolVal false) :=
    EvE.bin hcQ32 (EvE.const _) (by
      rw [sf_bin_u32_gt]
      have hqle : q c ≤ 3 := hgood.1
      simp [show ¬ 3 < q c from by omega])
  have hc2 : EvE Gen.prog s4
      (.bin .eq (some sfU32) (.cast sfU32 (.load (.int sfU8) (.index (.field (.var 1) 26) (.var 4) 1)))
        (Expr.const (.int sfU32 0))) (boolVal false) :=
    EvE.bin hcH26 (EvE.const _) (by rw [bin_u32_eq]; simp [hh, hgood.2.1])
  have hf29_4 : EvE Gen.prog s4 (.index (.field (.var 1) 29) (.var 4) 1) (.ptr ip (29 + c)) :=
    sf_index_field s4 ip c 29 (sfCompPatch blkC c (id c) (h c) (v c) (q c))
      hl1_4 hl4_4 hmI4' (by rw [hlen4']; omega)
  have hld29_4 : EvE Gen.prog s4
      (.load (.int sfU8) (.index (.field (.var 1) 29) (.var 4) 1)) (.int sfU8 (v c)) :=
    EvE.load hf29_4 (jhLoadU8 hmI4' slV (by rw [hlen4']; omega) hvv8)
  have hcV29 : EvE Gen.prog s4
      (.cast sfU32 (.load (.int sfU8) (.index (.field (.var 1) 29) (.var 4) 1))) (.int sfU32 (v c)) :=
    EvE.cast hld29_4 (sf_cast_u8_u32 hvv8)
  have hc3' : EvE Gen.prog s4
      (.bin .eq (some sfU32) (.cast sfU32 (.load (.int sfU8) (.index (.field (.var 1) 29) (.var 4) 1)))
        (Expr.const (.int sfU32 0))) (boolVal false) :=
    EvE.bin hcV29 (EvE.const _) (by rw [bin_u32_eq]; simp [hv', hgood.2.2.1])
  have hc4' : EvE Gen.prog s4
      (.bin .gt (some sfU32) (.cast sfU32 (.load (.int sfU8) (.index (.field (.var 1) 26) (.var 4) 1)))
        (Expr.const (.int sfU32 2))) (boolVal false) :=
    EvE.bin hcH26 (EvE.const _) (by
      rw [sf_bin_u32_gt]
      have hhle : bh / 16 ≤ 2 := hgood.2.2.2.1
      simp [hh, show ¬ 2 < bh / 16 from by omega])
  have hc5' : EvE Gen.prog s4
      (.bin .gt (some sfU32) (.cast sfU32 (.load (.int sfU8) (.index (.field (.var 1) 29) (.var 4) 1)))
        (Expr.const (.int sfU32 2))) (boolVal false) :=
    EvE.bin hcV29 (EvE.const _) (by
      rw [sf_bin_u32_gt]
      have hvle : bh % 16 ≤ 2 := hgood.2.2.2.2
      simp [hv', show ¬ 2 < bh % 16 from by omega])
  have hgate : EvE Gen.prog s4
      (.lor (.lor (.lor (.lor
        (.bin .gt (some sfU32) (.cast sfU32 (.load (.int sfU8) (.index (.field (.var 1) 32) (.var 4) 1)))
          (Expr.const (.int sfU32 3)))
        (.bin .eq (some sfU32) (.cast sfU32 (.load (.int sfU8) (.index (.field (.var 1) 26) (.var 4) 1)))
          (Expr.const (.int sfU32 0))))
        (.bin .eq (some sfU32) (.cast sfU32 (.load (.int sfU8) (.index (.field (.var 1) 29) (.var 4) 1)))
          (Expr.const (.int sfU32 0))))
        (.bin .gt (some sfU32) (.cast sfU32 (.load (.int sfU8) (.index (.field (.var 1) 26) (.var 4) 1)))
          (Expr.const (.int sfU32 2))))
        (.bin .gt (some sfU32) (.cast sfU32 (.load (.int sfU8) (.index (.field (.var 1) 29) (.var 4) 1)))
          (Expr.const (.int sfU32 2)))) (boolVal false) := by
    exact EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false hc1 (truthy_boolVal false)
      hc2 (truthy_boolVal false)) (truthy_boolVal false) hc3' (truthy_boolVal false))
      (truthy_boolVal false) hc4' (truthy_boolVal false)) (truthy_boolVal false) hc5'
      (truthy_boolVal false)
  have hvalid : ExS Gen.prog s4
      (.ite (.lor (.lor (.lor (.lor
        (.bin .gt (some sfU32) (.cast sfU32 (.load (.int sfU8) (.index (.field (.var 1) 32) (.var 4) 1)))
          (Expr.const (.int sfU32 3)))
        (.bin .eq (some sfU32) (.cast sfU32 (.load (.int sfU8) (.index (.field (.var 1) 26) (.var 4) 1)))
          (Expr.const (.int sfU32 0))))
        (.bin .eq (some sfU32) (.cast sfU32 (.load (.int sfU8) (.index (.field (.var 1) 29) (.var 4) 1)))
          (Expr.const (.int sfU32 0))))
        (.bin .gt (some sfU32) (.cast sfU32 (.load (.int sfU8) (.index (.field (.var 1) 26) (.var 4) 1)))
          (Expr.const (.int sfU32 2))))
        (.bin .gt (some sfU32) (.cast sfU32 (.load (.int sfU8) (.index (.field (.var 1) 29) (.var 4) 1)))
          (Expr.const (.int sfU32 2)))) (.ret (some (Expr.const (.int sfI32 24)))) .skip)
      .normal s4 := ExS.ite hgate (truthy_boolVal false) ExS.skip
  -- Max-h update, as an existential so that the skip branch keeps `s4`.
  have hgtHcond : EvE Gen.prog s4
      (.bin .gt (some sfI32) (.cast sfI32 (.load (.int sfU8) (.index (.field (.var 1) 26) (.var 4) 1)))
        (.cast sfI32 (.var 5))) (boolVal (decide (h c > mh))) := by
    have hcHi : EvE Gen.prog s4
        (.cast sfI32 (.load (.int sfU8) (.index (.field (.var 1) 26) (.var 4) 1))) (.int sfI32 (h c)) :=
      EvE.cast hld26_4 (sf_cast_u8_i32 hhh8)
    have hcMi : EvE Gen.prog s4 (.cast sfI32 (.var 5)) (.int sfI32 mh) :=
      EvE.cast (EvE.var hl5_4) (sf_cast_u8_i32 hmh8)
    exact EvE.bin hcHi hcMi (by
      rw [bin_i32_gt]
      simp [toInt_i32_small (by omega : h c < 2147483648),
        toInt_i32_small (by omega : mh < 2147483648)])
  have hsetMaxH : ∃ s5, ExS Gen.prog s4
      (.ite (.bin .gt (some sfI32) (.cast sfI32 (.load (.int sfU8) (.index (.field (.var 1) 26) (.var 4) 1)))
        (.cast sfI32 (.var 5))) (.set 5 (.load (.int sfU8) (.index (.field (.var 1) 26) (.var 4) 1))) .skip)
      .normal s5 ∧
      s5.locals 5 = some (.int sfU8 (max mh (h c))) ∧
      s5.mem = s4.mem ∧ s5.ro = s4.ro ∧ (∀ j, j ≠ 5 → s5.locals j = s4.locals j) := by
    by_cases hgt : h c > mh
    · have hcondT : EvE Gen.prog s4
          (.bin .gt (some sfI32) (.cast sfI32 (.load (.int sfU8) (.index (.field (.var 1) 26) (.var 4) 1)))
            (.cast sfI32 (.var 5))) (boolVal true) := by simpa [hgt] using hgtHcond
      let s5 : State := { s4 with locals := s4.locals.upd 5 (.int sfU8 (h c)) }
      have hset : ExS Gen.prog s4
          (.set 5 (.load (.int sfU8) (.index (.field (.var 1) 26) (.var 4) 1))) .normal s5 := by
        dsimp [s5]
        exact ExS.set hld26_4
      refine ⟨s5, ExS.ite hcondT (truthy_boolVal true) hset, ?_, rfl, rfl, ?_⟩
      · simp [s5, Nat.max_eq_right (by omega : mh ≤ h c)]
      · intro j hj
        simp [s5, Locals.upd, hj]
    · have hcondF : EvE Gen.prog s4
          (.bin .gt (some sfI32) (.cast sfI32 (.load (.int sfU8) (.index (.field (.var 1) 26) (.var 4) 1)))
            (.cast sfI32 (.var 5))) (boolVal false) := by simpa [hgt] using hgtHcond
      refine ⟨s4, ExS.ite hcondF (truthy_boolVal false) ExS.skip, ?_, rfl, rfl, ?_⟩
      · rw [hl5_4]
        simp [Nat.max_eq_left (by omega : h c ≤ mh)]
      · intro j hj
        rfl
  obtain ⟨s5, hmaxH, hl5_5, hmem5, hro5, hloc5⟩ := hsetMaxH
  have hmI5' : s5.mem ip = some (sfCompPatch blkC c (id c) (h c) (v c) (q c)) := by
    rw [hmem5]
    exact hmI4'
  have hl0_5 : s5.locals 0 = some (.ptr bd 0) := by rw [hloc5 0 (by omega)]; exact hl0_4
  have hl1_5 : s5.locals 1 = some (.ptr ip 0) := by rw [hloc5 1 (by omega)]; exact hl1_4
  have hl2_5 : s5.locals 2 = some (.int sfU64 off) := by rw [hloc5 2 (by omega)]; exact hl2_4
  have hl4_5 : s5.locals 4 = some (.int sfU8 c) := by rw [hloc5 4 (by omega)]; exact hl4_4
  have hl6_5 : s5.locals 6 = some (.int sfU8 mv) := by rw [hloc5 6 (by omega)]; exact hl6_4
  -- Max-v update.
  have hf29_5 : EvE Gen.prog s5 (.index (.field (.var 1) 29) (.var 4) 1) (.ptr ip (29 + c)) :=
    sf_index_field s5 ip c 29 (sfCompPatch blkC c (id c) (h c) (v c) (q c))
      hl1_5 hl4_5 hmI5' (by rw [hlen4']; omega)
  have hld29_5 : EvE Gen.prog s5
      (.load (.int sfU8) (.index (.field (.var 1) 29) (.var 4) 1)) (.int sfU8 (v c)) :=
    EvE.load hf29_5 (jhLoadU8 hmI5' slV (by rw [hlen4']; omega) hvv8)
  have hgtVcond : EvE Gen.prog s5
      (.bin .gt (some sfI32) (.cast sfI32 (.load (.int sfU8) (.index (.field (.var 1) 29) (.var 4) 1)))
        (.cast sfI32 (.var 6))) (boolVal (decide (v c > mv))) := by
    have hcVi : EvE Gen.prog s5
        (.cast sfI32 (.load (.int sfU8) (.index (.field (.var 1) 29) (.var 4) 1))) (.int sfI32 (v c)) :=
      EvE.cast hld29_5 (sf_cast_u8_i32 hvv8)
    have hcMi : EvE Gen.prog s5 (.cast sfI32 (.var 6)) (.int sfI32 mv) :=
      EvE.cast (EvE.var hl6_5) (sf_cast_u8_i32 hmv8)
    exact EvE.bin hcVi hcMi (by
      rw [bin_i32_gt]
      simp [toInt_i32_small (by omega : v c < 2147483648),
        toInt_i32_small (by omega : mv < 2147483648)])
  have hsetMaxV : ∃ s6, ExS Gen.prog s5
      (.ite (.bin .gt (some sfI32) (.cast sfI32 (.load (.int sfU8) (.index (.field (.var 1) 29) (.var 4) 1)))
        (.cast sfI32 (.var 6))) (.set 6 (.load (.int sfU8) (.index (.field (.var 1) 29) (.var 4) 1))) .skip)
      .normal s6 ∧
      s6.locals 6 = some (.int sfU8 (max mv (v c))) ∧
      s6.mem = s5.mem ∧ s6.ro = s5.ro ∧ (∀ j, j ≠ 6 → s6.locals j = s5.locals j) := by
    by_cases hgt : v c > mv
    · have hcondT : EvE Gen.prog s5
          (.bin .gt (some sfI32) (.cast sfI32 (.load (.int sfU8) (.index (.field (.var 1) 29) (.var 4) 1)))
            (.cast sfI32 (.var 6))) (boolVal true) := by simpa [hgt] using hgtVcond
      let s6 : State := { s5 with locals := s5.locals.upd 6 (.int sfU8 (v c)) }
      have hset : ExS Gen.prog s5
          (.set 6 (.load (.int sfU8) (.index (.field (.var 1) 29) (.var 4) 1))) .normal s6 := by
        dsimp [s6]
        exact ExS.set hld29_5
      refine ⟨s6, ExS.ite hcondT (truthy_boolVal true) hset, ?_, rfl, rfl, ?_⟩
      · simp [s6, Nat.max_eq_right (by omega : mv ≤ v c)]
      · intro j hj
        simp [s6, Locals.upd, hj]
    · have hcondF : EvE Gen.prog s5
          (.bin .gt (some sfI32) (.cast sfI32 (.load (.int sfU8) (.index (.field (.var 1) 29) (.var 4) 1)))
            (.cast sfI32 (.var 6))) (boolVal false) := by simpa [hgt] using hgtVcond
      refine ⟨s5, ExS.ite hcondF (truthy_boolVal false) ExS.skip, ?_, rfl, rfl, ?_⟩
      · rw [hl6_5]
        simp [Nat.max_eq_left (by omega : v c ≤ mv)]
      · intro j hj
        rfl
  obtain ⟨s6, hmaxV, hl6_6, hmem6, hro6', hloc6⟩ := hsetMaxV
  have hbody : ExS Gen.prog s sfLoopBody .normal s6 := by
    dsimp [sfLoopBody]
    exact ExS.seq hs1 (ExS.seq hs2 (ExS.seq hs3 (ExS.seq hs4
      (ExS.seq hvalid (ExS.seq hmaxH hmaxV)))))
  have hmem4full : s4.mem = s.mem.upd ip b4 := by
    dsimp [s4, s3, s2, s1]
    rw [sf_mem_upd_upd, sf_mem_upd_upd, sf_mem_upd_upd]
  have hmemNext : s6.mem = s.mem.upd ip (sfCompsFrom blk (c + 1) id h v q) := by
    rw [hmem6, hmem5, hmem4full]
    change s.mem.upd ip b4 = s.mem.upd ip (sfCompsFrom blk (c + 1) id h v q)
    rw [sfCompsFrom_succ]
    dsimp [b4, b3, b2, b1, sfSet, sfCompPatch]
  have hl5_6 : s6.locals 5 = some (.int sfU8 (max mh (h c))) := by
    rw [hloc6 5 (by omega)]
    exact hl5_5
  have hl4_6 : s6.locals 4 = s.locals 4 := by
    rw [hloc6 4 (by omega), hloc5 4 (by omega)]
  have hl0_6 : s6.locals 0 = s.locals 0 := by rw [hloc6 0 (by omega), hloc5 0 (by omega)]
  have hl1_6 : s6.locals 1 = s.locals 1 := by rw [hloc6 1 (by omega), hloc5 1 (by omega)]
  have hl2_6 : s6.locals 2 = s.locals 2 := by rw [hloc6 2 (by omega), hloc5 2 (by omega)]
  have hl3_6 : s6.locals 3 = s.locals 3 := by rw [hloc6 3 (by omega), hloc5 3 (by omega)]
  have hro6 : s6.ro = s.ro := by
    rw [hro6', hro5, hro4]
  have hlOthers : ∀ j, j ≠ 5 → j ≠ 6 → s6.locals j = s.locals j := by
    intro j hj5 hj6
    rw [hloc6 j hj6, hloc5 j hj5]
  exact ⟨s6, hbody, hmemNext, hl4_6, hl5_6, hl6_6, hro6,
    hl0_6, hl1_6, hl2_6, hl3_6, hlOthers⟩

/-! ### Fuel-indexed loop induction -/

theorem sfMaxAcc_lt_256 (init : Nat) (f : Nat → Nat) (c : Nat)
    (hinit : init < 256) (hf : ∀ j, j < c → f j < 256) :
    sfMaxAcc init f c < 256 := by
  induction c with
  | zero => simpa [sfMaxAcc] using hinit
  | succ c ih =>
      rw [sfMaxAcc_succ]
      have h1 : sfMaxAcc init f c < 256 := ih (fun j hj => hf j (by omega))
      have h2 : f c < 256 := hf c (by omega)
      omega

theorem sof_components_from_exs_fuel
    (s : State) (bd ip off sdl ncomp c fuel : Nat) (d blk : List UInt8)
    (id raw q : Nat → Nat) (h v : Nat → Nat) (mh0 mv0 : Nat)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.ptr ip 0))
    (hl2 : s.locals 2 = some (.int sfU64 off))
    (hl3 : s.locals 3 = some (.int sfU64 sdl))
    (hl4 : s.locals 4 = some (.int sfU8 c))
    (hl5 : s.locals 5 = some (.int sfU8 (sfMaxAcc mh0 h c)))
    (hl6 : s.locals 6 = some (.int sfU8 (sfMaxAcc mv0 v c)))
    (hmD : s.mem bd = some d)
    (hmI : s.mem ip = some (sfCompsFrom blk c id h v q))
    (hro : s.ro = false) (hbdne : bd ≠ ip)
    (hncomp8 : ncomp < 256) (hncomp3 : ncomp ≤ 3)
    (hc : c ≤ ncomp) (hcf : c + fuel = ncomp)
    (hblklen : blk.length = 3328)
    (hcnt : (blk.drop 22).take 1 = [ncomp.toUInt8])
    (hid8 : ∀ j, j < ncomp → id j < 256)
    (hraw8 : ∀ j, j < ncomp → raw j < 256)
    (hq8 : ∀ j, j < ncomp → q j < 256)
    (hmh0 : mh0 < 256) (hmv0 : mv0 < 256)
    (hhAll : ∀ j, h j = raw j / 16) (hvAll : ∀ j, v j = raw j % 16)
    (hgood : ∀ j, j < ncomp → sfGood raw q j)
    (hdlen : d.length < 18446744073709551616)
    (hD : ∀ j, j < ncomp → off + 8 + j * 3 + 1 ≤ d.length)
    (hId : ∀ j, j < ncomp → (d.drop (off + 6 + j * 3)).take 1 = [(id j).toUInt8])
    (hRaw : ∀ j, j < ncomp → (d.drop (off + 7 + j * 3)).take 1 = [(raw j).toUInt8])
    (hQ : ∀ j, j < ncomp → (d.drop (off + 8 + j * 3)).take 1 = [(q j).toUInt8]) :
    ∃ s', ExS Gen.prog s Gen.ni_jpeg_header_sof_loop0 .normal s' ∧
      s'.locals 4 = some (.int sfU8 ncomp) ∧
      s'.locals 5 = some (.int sfU8 (sfMaxAcc mh0 h ncomp)) ∧
      s'.locals 6 = some (.int sfU8 (sfMaxAcc mv0 v ncomp)) ∧
      s'.mem = s.mem.upd ip (sfCompsFrom blk ncomp id h v q) ∧
      s'.ro = s.ro ∧
      s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 ∧
      s'.locals 2 = s.locals 2 ∧ s'.locals 3 = s.locals 3 := by
  induction fuel generalizing s c with
  | zero =>
      have hcEq : c = ncomp := by omega
      subst c
      have hlenBlkC : (sfCompsFrom blk ncomp id h v q).length = 3328 :=
        sfCompsFrom_length blk ncomp id h v q hblklen hncomp3
      have hcntC : ((sfCompsFrom blk ncomp id h v q).drop 22).take 1 = [ncomp.toUInt8] := by
        rw [sfCompsFrom_before blk ncomp id h v q hblklen hncomp3 22 1 (by omega)]
        exact hcnt
      have hcond : EvE Gen.prog s sfCond (boolVal false) := by
        dsimp [sfCond]
        have hcI : EvE Gen.prog s (.cast sfI32 (.var 4)) (.int sfI32 ncomp) :=
          EvE.cast (EvE.var hl4) (sf_cast_u8_i32 hncomp8)
        have hnE : EvE Gen.prog s (.load (.int sfU8) (.field (.var 1) 22)) (.int sfU8 ncomp) :=
          EvE.load (sf_field s ip 22 (sfCompsFrom blk ncomp id h v q) hl1 hmI (by rw [hlenBlkC]; omega))
            (jhLoadU8 hmI hcntC (by rw [hlenBlkC]; omega) hncomp8)
        have hnI : EvE Gen.prog s (.cast sfI32 (.load (.int sfU8) (.field (.var 1) 22)))
            (.int sfI32 ncomp) := EvE.cast hnE (sf_cast_u8_i32 hncomp8)
        exact EvE.bin hcI hnI (by
          rw [bin_i32_lt]
          simp [toInt_i32_small (by omega : ncomp < 2147483648)])
      have hbrk : ExS Gen.prog s (.ite sfCond sfLoopBody .brk) .brk s :=
        ExS.ite hcond (truthy_boolVal false) ExS.brk
      refine ⟨s, ?_, hl4, hl5, hl6, ?_, rfl, rfl, rfl, rfl, rfl⟩
      · rw [sf_loop_eq]
        exact ExS.loop_brk hbrk
      · simp [sf_mem_upd_self s.mem ip (sfCompsFrom blk ncomp id h v q) hmI]
  | succ fuel ih =>
      have hclt : c < ncomp := by omega
      have hc1lt : c + 1 < 256 := by omega
      have hmhc : sfMaxAcc mh0 h c < 256 :=
        sfMaxAcc_lt_256 mh0 h c hmh0 (fun j hj => by
          rw [hhAll j]
          have hle : raw j / 16 ≤ raw j := Nat.div_le_self _ _
          have hr : raw j < 256 := hraw8 j (by omega)
          omega)
      have hmvc : sfMaxAcc mv0 v c < 256 :=
        sfMaxAcc_lt_256 mv0 v c hmv0 (fun j hj => by
          rw [hvAll j]
          have hmod : raw j % 16 < 16 := Nat.mod_lt _ (by omega)
          omega)
      have hlenBlkC : (sfCompsFrom blk c id h v q).length = 3328 :=
        sfCompsFrom_length blk c id h v q hblklen (by omega)
      have hcntC : ((sfCompsFrom blk c id h v q).drop 22).take 1 = [ncomp.toUInt8] := by
        rw [sfCompsFrom_before blk c id h v q hblklen (by omega) 22 1 (by omega)]
        exact hcnt
      have hcond : EvE Gen.prog s sfCond (boolVal true) := by
        dsimp [sfCond]
        have hcI : EvE Gen.prog s (.cast sfI32 (.var 4)) (.int sfI32 c) :=
          EvE.cast (EvE.var hl4) (sf_cast_u8_i32 (by omega : c < 256))
        have hnE : EvE Gen.prog s (.load (.int sfU8) (.field (.var 1) 22)) (.int sfU8 ncomp) :=
          EvE.load (sf_field s ip 22 (sfCompsFrom blk c id h v q) hl1 hmI (by rw [hlenBlkC]; omega))
            (jhLoadU8 hmI hcntC (by rw [hlenBlkC]; omega) hncomp8)
        have hnI : EvE Gen.prog s (.cast sfI32 (.load (.int sfU8) (.field (.var 1) 22)))
            (.int sfI32 ncomp) := EvE.cast hnE (sf_cast_u8_i32 hncomp8)
        exact EvE.bin hcI hnI (by
          rw [bin_i32_lt]
          simp [toInt_i32_small (by omega : c < 2147483648),
            toInt_i32_small (by omega : ncomp < 2147483648), hclt])
      obtain ⟨sB, hbody, hmemB, hl4B, hl5B, hl6B, hroB,
        hl0B, hl1B, hl2B, hl3B, hlocB⟩ :=
        sf_component_step_exs s bd ip off c (sfMaxAcc mh0 h c) (sfMaxAcc mv0 v c)
          (raw c) d blk id h v q
          hl0 hl1 hl2 hl4 hl5 hl6 hmD hmI hro hbdne
          (by omega) (by omega) (hid8 c hclt) (hraw8 c hclt) (hq8 c hclt)
          hmhc hmvc (hhAll c) (hvAll c) (by simpa [sfGood] using hgood c hclt)
          hdlen (by have := hD c hclt; omega) (by have := hD c hclt; omega)
          (by have := hD c hclt; omega)
          (hId c hclt) (hRaw c hclt) (hQ c hclt) hblklen
      have hl4B' : sB.locals 4 = some (.int sfU8 c) := by rw [hl4B]; exact hl4
      have hmDB : sB.mem bd = some d := by
        rw [hmemB]
        simp [Mem.upd, hbdne, hmD]
      have haddE : EvE Gen.prog sB
          (.bin .add (some sfI32) (.cast sfI32 (.var 4)) (.const (.int sfI32 1)))
          (.int sfI32 (c + 1)) := by
        refine EvE.bin (EvE.cast (EvE.var hl4B') (sf_cast_u8_i32 (by omega))) (EvE.const _) ?_
        simpa only [Int.natCast_one] using sf_i32_add_one_u8 c hc1lt
      let sC : State := { sB with locals := sB.locals.upd 4 (.int sfU8 (c + 1)) }
      have hstepC : ExS Gen.prog sB sfLoopStep .normal sC := by
        dsimp [sfLoopStep]
        exact ExS.set (EvE.cast haddE (sf_cast_i32_u8 hc1lt))
      have hmIC : sC.mem ip = some (sfCompsFrom blk (c + 1) id h v q) := by
        change sB.mem ip = some (sfCompsFrom blk (c + 1) id h v q)
        rw [hmemB, sfCompsFrom_succ]
        simp [Mem.upd, hmI]
      have hl0C : sC.locals 0 = some (.ptr bd 0) := by
        change sB.locals 0 = some (.ptr bd 0)
        rw [hlocB 0 (by omega) (by omega)]
        exact hl0
      have hl1C : sC.locals 1 = some (.ptr ip 0) := by
        change sB.locals 1 = some (.ptr ip 0)
        rw [hlocB 1 (by omega) (by omega)]
        exact hl1
      have hl2C : sC.locals 2 = some (.int sfU64 off) := by
        change sB.locals 2 = some (.int sfU64 off)
        rw [hlocB 2 (by omega) (by omega)]
        exact hl2
      have hl3C : sC.locals 3 = some (.int sfU64 sdl) := by
        change sB.locals 3 = some (.int sfU64 sdl)
        rw [hlocB 3 (by omega) (by omega)]
        exact hl3
      have hl4C : sC.locals 4 = some (.int sfU8 (c + 1)) := by
        simp [sC, Locals.upd]
      have hl5C : sC.locals 5 = some (.int sfU8 (sfMaxAcc mh0 h (c + 1))) := by
        change sB.locals 5 = some (.int sfU8 (sfMaxAcc mh0 h (c + 1)))
        rw [hl5B, sfMaxAcc_succ]
      have hl6C : sC.locals 6 = some (.int sfU8 (sfMaxAcc mv0 v (c + 1))) := by
        change sB.locals 6 = some (.int sfU8 (sfMaxAcc mv0 v (c + 1)))
        rw [hl6B, sfMaxAcc_succ]
      have hroC : sC.ro = false := by change sB.ro = false; rw [hroB]; exact hro
      obtain ⟨sfin, hrest, hf4, hf5, hf6, hmemfin, hrofin, hf0, hf1, hf2, hf3⟩ :=
        ih sC (c + 1) hl0C hl1C hl2C hl3C hl4C hl5C hl6C hmDB hmIC hroC
          (by omega) (by omega)
      have hmemSC : sC.mem = s.mem.upd ip (sfCompsFrom blk (c + 1) id h v q) := by
        change sB.mem = s.mem.upd ip (sfCompsFrom blk (c + 1) id h v q)
        exact hmemB
      have hf0' : sfin.locals 0 = s.locals 0 := by rw [hf0, hl0C, hl0]
      have hf1' : sfin.locals 1 = s.locals 1 := by rw [hf1, hl1C, hl1]
      have hf2' : sfin.locals 2 = s.locals 2 := by rw [hf2, hl2C, hl2]
      have hf3' : sfin.locals 3 = s.locals 3 := by rw [hf3, hl3C, hl3]
      refine ⟨sfin, ?_, hf4, hf5, hf6, ?_, ?_, hf0', hf1', hf2', hf3'⟩
      · rw [sf_loop_eq]
        exact ExS.loop_next (ExS.ite hcond (truthy_boolVal true) hbody)
          (Or.inl rfl) hstepC hrest
      · rw [hmemfin, hmemSC]
        rw [sf_mem_upd_upd]
      · rw [hrofin, hroC, hro]

end NANO.C.Proofs
