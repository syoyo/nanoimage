/-
  Final stores and whole-function composition for `ni_jpeg_header_dht` (fid 51).

  Uses the verified count loop, value-copy loop and min/max loop refinements.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiJpegBrFill
import NANO.C.Proofs.NiPngUnfilter
import NANO.C.Proofs.NiJpegHeaderSpec
import NANO.C.Proofs.NiJpegHeaderDht
import NANO.C.Proofs.NiJpegHeaderDhtLoop
import NANO.C.Proofs.NiJpegHeaderDhtValues
import NANO.C.Proofs.NiJpegHeaderDhtMinMax

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- `huff_max[idx][17] = 0xffff` and `have_huff[idx] = 1`. -/
def dhtMaxEndExpr : Expr :=
  .index (.index (.field (.var 1) 2752) (.var 10) 36) (.const (.int dhtI32 17)) 2

def dhtHaveExpr : Expr := .index (.field (.var 1) 295) (.var 10) 1

def dhtFinalStores : Stmt :=
  .seq (.store (.int dhtU16) dhtMaxEndExpr
    (.cast dhtU16 (.const (.int dhtU32 65535))))
    (.store (.int dhtU8) dhtHaveExpr (.cast dhtU8 (.const (.int dhtI32 1))))

def dhtFinalBlock (blk : List UInt8) (idx : Nat) : List UInt8 :=
  let a := dhtMaxAddr idx 17
  ((blk.set a (255 : Nat).toUInt8).set (a + 1) (255 : Nat).toUInt8).set (295 + idx)
    (1 : Nat).toUInt8

private theorem dht_encodeLE2_set (blk : List UInt8) (off v : Nat)
    (h : off + 2 ≤ blk.length) (hv : v < 65536) :
    jbrPatch blk off (encodeLE 2 v) =
      (blk.set off ((v % 256).toUInt8)).set (off + 1) ((v / 256).toUInt8) := by
  have hmod : (v / 256) % 256 = v / 256 := Nat.mod_eq_of_lt (by omega)
  have hset2 := set_eq_take_cons_drop (blk.set off ((v % 256).toUInt8)) (off + 1)
      ((v / 256).toUInt8) (by simp [List.length_set]; omega)
  rw [hset2]
  rw [set_eq_take_cons_drop blk off ((v % 256).toUInt8) (by omega)]
  simp [jbrPatch, encodeLE, hmod, List.take_append, List.drop_append,
    Nat.min_eq_left (by omega : off ≤ blk.length)]
  have h2 : off + 1 + 1 = off + 2 := by omega
  rw [h2]
  simp [List.take_take]

private theorem dht_store2_set (t : IntTy) (ht : t.bytes = 2)
    (m : Mem) (b off v : Nat) (blk : List UInt8)
    (hm : m b = some blk) (ho : off + 2 ≤ blk.length) (hv : v < 65536) :
    store m (.int t) (.ptr b off) (.int t v) =
      .ok (m.upd b ((blk.set off ((v % 256).toUInt8)).set (off + 1) ((v / 256).toUInt8))) := by
  simp [store, writeBytes, hm, ht, encodeLE_length, ho]
  rw [show List.take off blk ++ (encodeLE 2 v ++ List.drop (off + 2) blk) =
      jbrPatch blk off (encodeLE 2 v) by simp [jbrPatch, ← List.append_assoc]]
  rw [dht_encodeLE2_set blk off v ho hv]

theorem dht_final_stores_exs (s : State) (ip idx : Nat) (blk : List UInt8)
    (hlen : blk.length = 3328)
    (hl1 : s.locals 1 = some (.ptr ip 0))
    (hl10 : s.locals 10 = some (.int dhtU8 idx))
    (hro : s.ro = false) (hinfo : s.mem ip = some blk) (hidx : idx < 8) :
    ExS Gen.prog s dhtFinalStores .normal
      { s with mem := s.mem.upd ip (dhtFinalBlock blk idx) } := by
  let a : Nat := dhtMaxAddr idx 17
  let b : Nat := 295 + idx
  have ha_cap : 2752 + idx * 36 + 17 * 2 ≤ 3328 := by
    simp [dhtMaxAddr, a]
    omega
  have ha_len : a + 2 ≤ blk.length := by
    simp [a, dhtMaxAddr, hlen]
    omega
  have hb_len : b + 1 ≤ blk.length := by
    simp [b, hlen]
    omega
  have hf : EvE Gen.prog s (.field (.var 1) 2752) (.ptr ip 2752) :=
    EvE.field (EvE.var hl1) (by simp [ptrAddN, hinfo, hlen])
  have hd : EvE Gen.prog s (.var 10) (.int dhtU8 idx) := EvE.var hl10
  have hidxE : EvE Gen.prog s (.index (.field (.var 1) 2752) (.var 10) 36)
      (.ptr ip (2752 + idx * 36)) := by
    refine EvE.index hf hd ?_
    simp [ptrAddN, hinfo]
    omega
  have hc : EvE Gen.prog s (.const (.int dhtI32 17)) (.int dhtI32 17) := EvE.const _
  have haE : EvE Gen.prog s dhtMaxEndExpr (.ptr ip a) := by
    dsimp [dhtMaxEndExpr, a, dhtMaxAddr]
    refine EvE.index hidxE hc ?_
    simp only [IntTy.signed, Bool.true_eq, if_true]
    rw [toInt_i32_small (by omega : 17 < 2147483648)]
    have hcond : 0 ≤ (2752 + idx * 36 : Int) + 34 ∧
        (2752 + idx * 36 : Int) + 34 ≤ (blk.length : Int) := by
      rw [hlen]
      omega
    simp [ptrAdd, hinfo]
    rw [if_pos hcond]
    apply congrArg (fun v : Val => Res.ok v)
    apply congrArg (fun off : Nat => Val.ptr ip off)
    omega
  have hvMax : EvE Gen.prog s (.cast dhtU16 (.const (.int dhtU32 65535)))
      (.int dhtU16 65535) :=
    EvE.cast (EvE.const _) (by
      simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : 65535 < 4294967296)])
  have hmemMax : store s.mem (.int dhtU16) (.ptr ip a) (.int dhtU16 65535) =
      .ok (s.mem.upd ip ((blk.set a (65535 % 256).toUInt8).set (a + 1) (65535 / 256).toUInt8)) := by
    simpa using dht_store2_set dhtU16 rfl s.mem ip a 65535 blk hinfo ha_len (by omega)
  have hstMax : ExS Gen.prog s
      (.store (.int dhtU16) dhtMaxEndExpr (.cast dhtU16 (.const (.int dhtU32 65535))))
      .normal { s with mem := s.mem.upd ip ((blk.set a (65535 % 256).toUInt8).set (a + 1) (65535 / 256).toUInt8) } := by
    exact ExS.store (p := Gen.prog) (s := s) (ty := .int dhtU16) (a := dhtMaxEndExpr)
      (e := .cast dhtU16 (.const (.int dhtU32 65535))) (pa := .ptr ip a)
      (v := .int dhtU16 65535)
      (m' := s.mem.upd ip ((blk.set a (65535 % 256).toUInt8).set (a + 1) (65535 / 256).toUInt8))
      haE hvMax hro hmemMax
  let s1 := { s with mem := s.mem.upd ip ((blk.set a (65535 % 256).toUInt8).set (a + 1) (65535 / 256).toUInt8) }
  let blk1 := (blk.set a (65535 % 256).toUInt8).set (a + 1) (65535 / 256).toUInt8
  have hinfo1 : s1.mem ip = some blk1 := by simp [s1, blk1, Mem.upd]
  have hl11 : s1.locals 1 = some (.ptr ip 0) := by simpa [s1] using hl1
  have hl1_10 : s1.locals 10 = some (.int dhtU8 idx) := by simpa [s1] using hl10
  have hro1 : s1.ro = false := by simpa [s1] using hro
  have hlen1 : blk1.length = 3328 := by simp [blk1, hlen]
  have hf2 : EvE Gen.prog s1 (.field (.var 1) 295) (.ptr ip 295) :=
    EvE.field (EvE.var hl11) (by simp [ptrAddN, hinfo1, hlen1])
  have hHaveE : EvE Gen.prog s1 dhtHaveExpr (.ptr ip b) := by
    dsimp [dhtHaveExpr, b]
    refine EvE.index hf2 (EvE.var hl1_10) ?_
    simp [ptrAddN, hinfo1, hlen1]
    omega
  have hvHave : EvE Gen.prog s1 (.cast dhtU8 (.const (.int dhtI32 1))) (.int dhtU8 1) :=
    EvE.cast (EvE.const _) (by
      simp [evalCast, IntTy.modulus, IntTy.wrap,
        toInt_i32_small (by omega : 1 < 2147483648),
        Nat.mod_eq_of_lt (by omega : 1 < 4294967296), Nat.mod_eq_of_lt (by omega : 1 < 256)])
  have hmemHave : store s1.mem (.int dhtU8) (.ptr ip b) (.int dhtU8 1) =
      .ok (s1.mem.upd ip (blk1.set b (1 : Nat).toUInt8)) := by
    have hb_len1 : b + 1 ≤ blk1.length := by simp [b, hlen1]; omega
    simpa using store_u8_set s1.mem ip b blk1 hinfo1 hb_len1 1 (by omega)
  have hstHave : ExS Gen.prog s1
      (.store (.int dhtU8) dhtHaveExpr (.cast dhtU8 (.const (.int dhtI32 1))))
      .normal { s1 with mem := s1.mem.upd ip (blk1.set b (1 : Nat).toUInt8) } := by
    exact ExS.store (p := Gen.prog) (s := s1) (ty := .int dhtU8) (a := dhtHaveExpr)
      (e := .cast dhtU8 (.const (.int dhtI32 1))) (pa := .ptr ip b)
      (v := .int dhtU8 1) (m' := s1.mem.upd ip (blk1.set b (1 : Nat).toUInt8))
      hHaveE hvHave hro1 hmemHave
  dsimp [dhtFinalStores]
  have hseq := ExS.seq (p := Gen.prog) (s := s)
    (a := .store (.int dhtU16) dhtMaxEndExpr (.cast dhtU16 (.const (.int dhtU32 65535))))
    (b := .store (.int dhtU8) dhtHaveExpr (.cast dhtU8 (.const (.int dhtI32 1))))
    (s1 := s1) (r := .normal)
    (s2 := { s1 with mem := s1.mem.upd ip (blk1.set b (1 : Nat).toUInt8) })
    hstMax hstHave
  simpa [s1, blk1, dhtFinalBlock, a, b, Mem.upd] using hseq

end NANO.C.Proofs
