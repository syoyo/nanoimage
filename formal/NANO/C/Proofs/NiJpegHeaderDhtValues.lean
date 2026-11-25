/-
  Value-copy loop (`ni_jpeg_header_dht_loop1`) refinement.

  Copies `count` bytes from `bytes[off+p+i]` into `info->huff_vals[idx][i]`.
  The fuel induction mirrors the code-length loop, with exact post-state and
  preservation of every byte outside the `huff_vals` row and of other blocks.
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
import NANO.C.Proofs.NiJpegHeaderDht
import NANO.C.Proofs.NiJpegHeaderDhtLoop

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 3000000

namespace NANO.C.Proofs
open NANO NANO.C

def dhtValsAddr (idx i : Nat) : Nat := 431 + idx * 256 + i

private theorem dht_val_set_byteAt_eq (blk : List UInt8) (base j : Nat) (v : UInt8)
    (hj : j < blk.length) (h : j = base) :
    byteAt (blk.set base v) j = v.toNat := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hj)]
  rw [List.getElem_set (by rw [List.length_set]; exact hj)]
  rw [if_pos (by omega)]
  rfl

private theorem dht_val_set_byteAt_ne (blk : List UInt8) (base j : Nat) (v : UInt8)
    (hj : j < blk.length) (h : j ≠ base) :
    byteAt (blk.set base v) j = byteAt blk j := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hj)]
  rw [List.getElem_set (by rw [List.length_set]; exact hj)]
  rw [if_neg (by omega)]
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem hj]

private theorem dht_cast_u32_i32 {n : Nat} (hn : n < 2147483648) :
    evalCast dhtI32 (.int dhtU32 n) = .ok (.int dhtI32 n) := by
  simp [evalCast, IntTy.modulus, toInt_i32_small hn, wrap_i32_ofNat hn,
    Nat.mod_eq_of_lt (by omega : n < 4294967296)]

/-! ### Statement aliases -/

def dhtValCond : Expr := .bin .lt (some dhtI32) (.var 9) (.cast dhtI32 (.var 8))

def dhtValsExpr : Expr :=
  .index (.index (.field (.var 1) 431) (.var 10) 256) (.var 9) 1

def dhtValByteLoad : Expr :=
  .load (.int dhtU8)
    (.index (.var 0)
      (.bin .add (some dhtU64)
        (.bin .add (some dhtU64) (.var 2) (.var 4))
        (.cast dhtU64 (.var 9))) 1)

def dhtValStore : Stmt := .store (.int dhtU8) dhtValsExpr dhtValByteLoad

def dhtValBody : Stmt := .ite dhtValCond dhtValStore .brk

def dhtValLoop : Stmt := .loop dhtValBody dhtStep

theorem dhtValLoop_eq : dhtValLoop = Gen.ni_jpeg_header_dht_loop1 := rfl

def dhtValOutside (idx j : Nat) : Prop :=
  j < dhtValsAddr idx 0 ∨ dhtValsAddr idx 256 ≤ j

/-! ### Expression evaluations -/

private theorem dht_vals_index {s : State} {ip idx i : Nat} {blk : List UInt8}
    (hm : s.mem ip = some blk) (hl1 : s.locals 1 = some (.ptr ip 0))
    (hl10 : s.locals 10 = some (.int dhtU8 idx))
    (hl9 : s.locals 9 = some (.int dhtI32 i))
    (hlen : blk.length = 3328) (hidx : idx < 8) (hi : i < 256) :
    EvE Gen.prog s dhtValsExpr (.ptr ip (dhtValsAddr idx i)) := by
  have hf : EvE Gen.prog s (.field (.var 1) 431) (.ptr ip 431) :=
    EvE.field (EvE.var hl1) (by simp [ptrAddN, hm, hlen])
  have hd : EvE Gen.prog s (.var 10) (.int dhtU8 idx) := EvE.var hl10
  have hiE : EvE Gen.prog s (.var 9) (.int dhtI32 i) := EvE.var hl9
  have hidxE : EvE Gen.prog s
      (.index (.field (.var 1) 431) (.var 10) 256) (.ptr ip (431 + idx * 256)) := by
    refine EvE.index hf hd ?_
    simp [ptrAddN, hm]
    omega
  refine EvE.index hidxE hiE ?_
  simp only [IntTy.signed, Bool.true_eq, if_true]
  rw [toInt_i32_small (by omega : i < 2147483648)]
  have hcond : 0 ≤ (431 + idx * 256 : Int) + (i : Int) ∧
      (431 + idx * 256 : Int) + (i : Int) ≤ (blk.length : Int) := by
    rw [hlen]
    omega
  simp [ptrAdd, hm]
  rw [if_pos hcond]
  simp [dhtValsAddr]
  omega

private theorem dht_val_cond_true {s : State} {i count : Nat}
    (hl9 : s.locals 9 = some (.int dhtI32 i))
    (hl8 : s.locals 8 = some (.int dhtU32 count))
    (hi31 : i < 2147483648) (hcnt31 : count < 2147483648) (hi : i < count) :
    EvE Gen.prog s dhtValCond (boolVal true) := by
  refine EvE.bin (EvE.var hl9) (EvE.cast (EvE.var hl8) (dht_cast_u32_i32 hcnt31)) ?_
  rw [bin_i32_lt, toInt_i32_small hi31, toInt_i32_small hcnt31]
  simp [show (i : Int) < (count : Int) from by omega]

private theorem dht_val_cond_false {s : State} {i count : Nat}
    (hl9 : s.locals 9 = some (.int dhtI32 i))
    (hl8 : s.locals 8 = some (.int dhtU32 count))
    (hi31 : i < 2147483648) (hcnt31 : count < 2147483648) (hi : i = count) :
    EvE Gen.prog s dhtValCond (boolVal false) := by
  subst i
  refine EvE.bin (EvE.var hl9) (EvE.cast (EvE.var hl8) (dht_cast_u32_i32 hcnt31)) ?_
  rw [bin_i32_lt, toInt_i32_small hcnt31]
  simp

private theorem dht_val_bytes_index {s : State} {bd off p i : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl2 : s.locals 2 = some (.int dhtU64 off))
    (hl4 : s.locals 4 = some (.int dhtU64 p))
    (h9 : s.locals 9 = some (.int dhtI32 i))
    (hsrc : off + p + i < d.length)
    (hoffpi : off + p + i < 18446744073709551616)
    (hi31 : i < 2147483648) :
    EvE Gen.prog s dhtValByteLoad (.int dhtU8 (byteAt d (off + p + i))) := by
  have hcast : EvE Gen.prog s (.cast dhtU64 (.var 9)) (.int dhtU64 i) :=
    EvE.cast (EvE.var h9) (i32_u64_cast_small i hi31)
  have hadd1 : EvE Gen.prog s
      (.bin .add (some dhtU64) (.var 2) (.var 4)) (.int dhtU64 (off + p)) :=
    EvE.bin (EvE.var hl2) (EvE.var hl4) (by rw [bin_u64_add off p]; omega)
  have hadd2 : EvE Gen.prog s
      (.bin .add (some dhtU64)
        (.bin .add (some dhtU64) (.var 2) (.var 4)) (.cast dhtU64 (.var 9)))
      (.int dhtU64 (off + p + i)) :=
    EvE.bin hadd1 hcast (by rw [bin_u64_add (off + p) i]; omega)
  have hidx : EvE Gen.prog s
      (.index (.var 0)
        (.bin .add (some dhtU64)
          (.bin .add (some dhtU64) (.var 2) (.var 4)) (.cast dhtU64 (.var 9))) 1)
      (.ptr bd (off + p + i)) := by
    refine EvE.index (EvE.var hl0) hadd2 ?_
    simp [ptrAddN, hm]
    omega
  exact EvE.load hidx (load_u8_at s.mem bd (off + p + i) d hm hsrc)

/-! ### One exact iteration -/

theorem dht_value_copy_body (s : State) (bd ip off p i idx count : Nat)
    (d blk : List UInt8)
    (hmd : s.mem bd = some d)
    (hlen_d : d.length < 18446744073709551616)
    (hsrc : off + p + i < d.length)
    (hoffpi : off + p + i < 18446744073709551616)
    (hlen : blk.length = 3328)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.ptr ip 0))
    (hl2 : s.locals 2 = some (.int dhtU64 off))
    (hl4 : s.locals 4 = some (.int dhtU64 p))
    (hl8 : s.locals 8 = some (.int dhtU32 count))
    (hl9 : s.locals 9 = some (.int dhtI32 i))
    (hl10 : s.locals 10 = some (.int dhtU8 idx))
    (hro : s.ro = false) (hinfo : s.mem ip = some blk)
    (hidx : idx < 8) (hcnt31 : count < 2147483648) (hcnt256 : count ≤ 256)
    (hi : i < count) :
    ExS Gen.prog s dhtValBody .normal
      { s with mem := s.mem.upd ip (blk.set (dhtValsAddr idx i)
        (byteAt d (off + p + i)).toUInt8) } := by
  let b : Nat := byteAt d (off + p + i)
  let offA : Nat := dhtValsAddr idx i
  let s1 : State := { s with mem := s.mem.upd ip (blk.set offA b.toUInt8) }
  have hi31 : i < 2147483648 := by omega
  have hi256 : i < 256 := by omega
  have hcT : EvE Gen.prog s dhtValCond (boolVal true) :=
    dht_val_cond_true hl9 hl8 hi31 hcnt31 hi
  have hAddr : EvE Gen.prog s dhtValsExpr (.ptr ip offA) := by
    simpa [dhtValsExpr, offA] using
      (dht_vals_index (s := s) (ip := ip) (idx := idx) (i := i) (blk := blk)
        hinfo hl1 hl10 hl9 hlen hidx hi256)
  have hLoad : EvE Gen.prog s dhtValByteLoad (.int dhtU8 b) := by
    simpa [b] using
      (dht_val_bytes_index (s := s) (bd := bd) (off := off) (p := p) (i := i) (d := d)
        hmd hl0 hl2 hl4 hl9 hsrc hoffpi hi31)
  have hoffA_lt : offA < blk.length := by
    simp [offA, dhtValsAddr, hlen]
    omega
  have hStoreMem : store s.mem (.int dhtU8) (.ptr ip offA) (.int dhtU8 b) =
      .ok (s.mem.upd ip (blk.set offA b.toUInt8)) := by
    simpa using store_u8_set s.mem ip offA blk hinfo hoffA_lt b
      (by simpa [b] using byteAt_lt d (off + p + i))
  have hStore : ExS Gen.prog s dhtValStore .normal s1 := by
    dsimp [dhtValStore]
    exact ExS.store (p := Gen.prog) (s := s) (ty := .int dhtU8) (a := dhtValsExpr)
      (e := dhtValByteLoad) (pa := .ptr ip offA) (v := .int dhtU8 b)
      (m' := s.mem.upd ip (blk.set offA b.toUInt8)) hAddr hLoad hro hStoreMem
  dsimp [dhtValBody]
  exact ExS.ite (p := Gen.prog) (s := s) (c := dhtValCond) (a := dhtValStore) (b := .brk)
    (vc := boolVal true) (bc := true) (r := .normal) (s' := s1)
    hcT (truthy_boolVal true) hStore

theorem dht_value_copy_iter (s : State) (bd ip off p i idx count : Nat)
    (d blk : List UInt8)
    (hmd : s.mem bd = some d)
    (hlen_d : d.length < 18446744073709551616)
    (hsrc : off + p + i < d.length)
    (hoffpi : off + p + i < 18446744073709551616)
    (hlen : blk.length = 3328)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.ptr ip 0))
    (hl2 : s.locals 2 = some (.int dhtU64 off))
    (hl4 : s.locals 4 = some (.int dhtU64 p))
    (hl8 : s.locals 8 = some (.int dhtU32 count))
    (hl9 : s.locals 9 = some (.int dhtI32 i))
    (hl10 : s.locals 10 = some (.int dhtU8 idx))
    (hro : s.ro = false) (hinfo : s.mem ip = some blk)
    (hidx : idx < 8) (hcnt31 : count < 2147483648) (hcnt256 : count ≤ 256)
    (hi : i < count)
    (s3 : State) (r : Outcome)
    (hcont : ExS Gen.prog
      { s with
          mem := (s.mem.upd ip (blk.set (dhtValsAddr idx i)
            (byteAt d (off + p + i)).toUInt8)),
          locals := s.locals.upd 9 (.int dhtI32 (i + 1)) } dhtValLoop r s3) :
    ExS Gen.prog s dhtValLoop r s3 := by
  let s1 : State :=
    { s with
        mem := (s.mem.upd ip (blk.set (dhtValsAddr idx i)
          (byteAt d (off + p + i)).toUInt8)) }
  let s2 : State :=
    { s with
        mem := (s.mem.upd ip (blk.set (dhtValsAddr idx i)
          (byteAt d (off + p + i)).toUInt8)),
        locals := s.locals.upd 9 (.int dhtI32 (i + 1)) }
  have hBody : ExS Gen.prog s dhtValBody .normal s1 := by
    simpa [s1] using
      (dht_value_copy_body s bd ip off p i idx count d blk hmd hlen_d hsrc hoffpi
        hlen hl0 hl1 hl2 hl4 hl8 hl9 hl10 hro hinfo hidx hcnt31 hcnt256 hi)
  have hl9_s1 : s1.locals 9 = some (.int dhtI32 i) := by simpa [s1] using hl9
  have hNext : ExS Gen.prog s1 dhtStep .normal s2 := by
    simpa [s1, s2] using dht_count_loop_next s1 i hl9_s1 (by omega)
  change ExS Gen.prog s (.loop dhtValBody dhtStep) r s3
  exact ExS.loop_next (p := Gen.prog) (s := s) (body := dhtValBody) (step := dhtStep)
    (s1 := s1) (s2 := s2) (r := r) (o := .normal) hBody (Or.inl rfl) hNext
    (by simpa [dhtValLoop, s2] using hcont)

/-! ### Fuel induction -/

theorem dht_value_copy_exs (m : Mem) (bd ip off p idx count : Nat)
    (d blkOrig : List UInt8)
    (hmd : m bd = some d)
    (hlen_d : d.length < 18446744073709551616)
    (hsrc : off + p + count ≤ d.length)
    (hoffpi : off + p + count < 18446744073709551616)
    (hcnt31 : count < 2147483648) (hcnt256 : count ≤ 256)
    (hlenOrig : blkOrig.length = 3328) (hidx : idx < 8) (hbdne : bd ≠ ip)
    (s : State) (blk : List UInt8) (hro : s.ro = false)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.ptr ip 0))
    (hl2 : s.locals 2 = some (.int dhtU64 off))
    (hl4 : s.locals 4 = some (.int dhtU64 p))
    (hl8 : s.locals 8 = some (.int dhtU32 count))
    (hl10 : s.locals 10 = some (.int dhtU8 idx))
    (hinfo : s.mem ip = some blk) (hlen : blk.length = 3328)
    (hmem : ∀ j, j ≠ ip → s.mem j = m j)
    (i : Nat)
    (hwritten : ∀ j, j < i → byteAt blk (dhtValsAddr idx j) = byteAt d (off + p + j))
    (hout : ∀ j, j < 3328 → dhtValOutside idx j → byteAt blk j = byteAt blkOrig j)
    (f : Nat) (hif : i + f = count)
    (hl9 : s.locals 9 = some (.int dhtI32 i)) :
    ∃ s' blkF, ExS Gen.prog s Gen.ni_jpeg_header_dht_loop1 .normal s' ∧
      s'.locals 9 = some (.int dhtI32 count) ∧
      s'.mem ip = some blkF ∧ blkF.length = 3328 ∧
      (∀ j, j < count → byteAt blkF (dhtValsAddr idx j) = byteAt d (off + p + j)) ∧
      (∀ j, j < 3328 → dhtValOutside idx j → byteAt blkF j = byteAt blkOrig j) ∧
      (∀ j, j ≠ ip → s'.mem j = m j) := by
  induction f generalizing s blk i with
  | zero =>
      have hiCount : i = count := by omega
      subst i
      refine ⟨s, blk, ?_, hl9, hinfo, hlen, hwritten, hout, hmem⟩
      have hcF : EvE Gen.prog s dhtValCond (boolVal false) :=
        dht_val_cond_false hl9 hl8 (by omega) hcnt31 rfl
      have hBodyF : ExS Gen.prog s dhtValBody .brk s := by
        dsimp [dhtValBody]
        exact ExS.ite (p := Gen.prog) (s := s) (c := dhtValCond) (a := dhtValStore) (b := .brk)
          (vc := boolVal false) (bc := false) (r := .brk) (s' := s)
          hcF (truthy_boolVal false) ExS.brk
      change ExS Gen.prog s dhtValLoop .normal s
      exact ExS.loop_brk (p := Gen.prog) (s := s) (body := dhtValBody) (step := dhtStep)
        (s1 := s) hBodyF
  | succ f ih =>
      have hilt : i < count := by omega
      let s1 : State :=
        { s with
            mem := (s.mem.upd ip (blk.set (dhtValsAddr idx i)
              (byteAt d (off + p + i)).toUInt8)),
            locals := s.locals.upd 9 (.int dhtI32 (i + 1)) }
      have hl01 : s1.locals 0 = some (.ptr bd 0) := by simpa [s1] using hl0
      have hl11 : s1.locals 1 = some (.ptr ip 0) := by simpa [s1] using hl1
      have hl21 : s1.locals 2 = some (.int dhtU64 off) := by simpa [s1] using hl2
      have hl41 : s1.locals 4 = some (.int dhtU64 p) := by simpa [s1] using hl4
      have hl81 : s1.locals 8 = some (.int dhtU32 count) := by simpa [s1] using hl8
      have hl101 : s1.locals 10 = some (.int dhtU8 idx) := by simpa [s1] using hl10
      have hl91 : s1.locals 9 = some (.int dhtI32 (i + 1)) := by simp [s1]
      have hro1 : s1.ro = false := by simpa [s1] using hro
      let blk1 : List UInt8 := blk.set (dhtValsAddr idx i)
        (byteAt d (off + p + i)).toUInt8
      have hinfo1 : s1.mem ip = some blk1 := by simp [s1, blk1, Mem.upd]
      have hlen1 : blk1.length = 3328 := by simpa [blk1] using hlen
      have hmem1 : ∀ j, j ≠ ip → s1.mem j = m j := by
        intro j hj
        simp [s1, Mem.upd, hj, hmem j hj]
      have hwritten1 : ∀ j, j < i + 1 → byteAt blk1 (dhtValsAddr idx j) =
          byteAt d (off + p + j) := by
        intro j hj
        by_cases hjEq : j = i
        · subst j
          have hlt : dhtValsAddr idx i < blk.length := by
            simp [dhtValsAddr, hlen]
            omega
          rw [show byteAt blk1 (dhtValsAddr idx i) =
              (byteAt d (off + p + i)).toUInt8.toNat by
            dsimp [blk1]
            rw [dht_val_set_byteAt_eq (blk := blk) (base := dhtValsAddr idx i)
              (j := dhtValsAddr idx i) (v := (byteAt d (off + p + i)).toUInt8) hlt rfl]]
          have hb : byteAt d (off + p + i) < 256 := byteAt_lt d (off + p + i)
          simpa [UInt8.toNat_ofNat, Nat.mod_eq_of_lt hb]
        · have hjlt : j < i := by omega
          have hne : dhtValsAddr idx j ≠ dhtValsAddr idx i := by
            simp [dhtValsAddr]
            omega
          dsimp [blk1]
          rw [dht_val_set_byteAt_ne (blk := blk) (base := dhtValsAddr idx i)
            (j := dhtValsAddr idx j) (v := (byteAt d (off + p + i)).toUInt8)
            (by simp [dhtValsAddr, hlen]; omega) hne]
          exact hwritten j hjlt
      have hout1 : ∀ j, j < 3328 → dhtValOutside idx j → byteAt blk1 j = byteAt blkOrig j := by
        intro j hj hjout
        by_cases hjEq : j = dhtValsAddr idx i
        · subst j
          simp [dhtValOutside, dhtValsAddr] at hjout
          omega
        · dsimp [blk1]
          rw [dht_val_set_byteAt_ne (blk := blk) (base := dhtValsAddr idx i)
            (j := j) (v := (byteAt d (off + p + i)).toUInt8)
            (by simp [dhtValsAddr, hlen]; omega) hjEq]
          exact hout j hj hjout
      have hsbd : s.mem bd = some d := by rw [hmem bd hbdne]; exact hmd
      obtain ⟨sf, blkF, hsf, hlf9, hif, hlenF, hbytesF, houtF, hmemF⟩ :=
        ih (s := s1) (blk := blk1) (i := i + 1)
          hro1 hl01 hl11 hl21 hl41 hl81 hl101 hinfo1 hlen1 hmem1
          hwritten1 hout1 (by omega) hl91
      have hiter := dht_value_copy_iter s bd ip off p i idx count d blk
        hsbd hlen_d (by omega) (by omega) hlen hl0 hl1 hl2 hl4 hl8 hl9 hl10
        hro hinfo hidx hcnt31 hcnt256 hilt sf .normal
        (by change ExS Gen.prog s1 dhtValLoop .normal sf; exact hsf)
      refine ⟨sf, blkF, ?_, hlf9, hif, hlenF, ?_, houtF, hmemF⟩
      · change ExS Gen.prog s dhtValLoop .normal sf
        exact hiter
      · intro j hj
        exact hbytesF j hj

end NANO.C.Proofs
