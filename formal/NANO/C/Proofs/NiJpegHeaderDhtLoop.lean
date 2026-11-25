/-
  Count-loop refinement for the DHT segment helper `ni_jpeg_header_dht` (fid 51).

  This file proves the 16-byte code-length loop `ni_jpeg_header_dht_loop0`:
  one exact iteration (store `bytes[off+p+i]` into `info->huff_bits[idx][i]`,
  read it back, `count += byte`, `i++`) and a fuel-indexed induction showing
  that after 16 iterations `count` is the sum of those 16 bytes and the
  `huff_bits` row has been filled, with every other memory block preserved.

  The address/field lemmas are imported from `NiJpegHeaderDht`.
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

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 3000000

namespace NANO.C.Proofs
open NANO NANO.C

abbrev dhtU8 : IntTy := ⟨8, false⟩
abbrev dhtU32 : IntTy := ⟨32, false⟩
abbrev dhtU64 : IntTy := ⟨64, false⟩
abbrev dhtI32 : IntTy := ⟨32, true⟩

/-- Reading the single byte back after a `jbrPatch` store.  Keeping this as a
    separate lemma stops `simp` from getting stuck on the nested append/drop. -/
private theorem patch_read_self (blk : List UInt8) (off : Nat) (v : UInt8)
    (hoff : off ≤ blk.length) :
    ((jbrPatch blk off [v]).drop off).take 1 = [v] := by
  simp [jbrPatch, hoff]

private theorem dht_set_byteAt_eq (blk : List UInt8) (base j : Nat) (v : UInt8)
    (hj : j < blk.length) (h : j = base) :
    byteAt (blk.set base v) j = v.toNat := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hj)]
  rw [List.getElem_set (by rw [List.length_set]; exact hj)]
  rw [if_pos (by omega)]
  rfl

private theorem dht_set_byteAt_ne (blk : List UInt8) (base j : Nat) (v : UInt8)
    (hj : j < blk.length) (h : j ≠ base) :
    byteAt (blk.set base v) j = byteAt blk j := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hj)]
  rw [List.getElem_set (by rw [List.length_set]; exact hj)]
  rw [if_neg (by omega)]
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem hj]

private theorem dht_cast_u8_u32 {n : Nat} (hn : n < 256) :
    evalCast dhtU32 (.int dhtU8 n) = .ok (.int dhtU32 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : n < 4294967296)]

private theorem dht_cast_i32_i32 {n : Nat} (hn : n < 2147483648) :
    evalCast dhtI32 (.int dhtI32 n) = .ok (.int dhtI32 n) := by
  simp [evalCast, IntTy.modulus, toInt_i32_small hn, wrap_i32_ofNat hn,
    Nat.mod_eq_of_lt (by omega : n < 4294967296)]

private theorem dht_bin_i32_inc {i : Nat} (hi : i + 1 < 2147483648) :
    evalBin .add (some dhtI32) (.int dhtI32 i) (.int dhtI32 1)
      = .ok (.int dhtI32 (i + 1)) := by
  rw [bin_i32_add]
  rw [toInt_i32_small (by omega : i < 2147483648),
      toInt_i32_small (by omega : 1 < 2147483648)]
  change arith IntTy.i32 ((i : Int) + 1) = .ok (.int IntTy.i32 (i + 1))
  rw [arith_i32_small (by omega : 0 ≤ (i : Int) + 1)
    (by omega : (i : Int) + 1 < 2147483648)]
  simpa [Int.natCast_add] using (wrap_i32_ofNat hi)

/-- Sum of the first `i` code-length bytes, starting at `base`. -/
def dhtCount (d : List UInt8) (base : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => dhtCount d base i + byteAt d (base + i)

@[simp] theorem dhtCount_zero (d : List UInt8) (base : Nat) : dhtCount d base 0 = 0 := rfl

@[simp] theorem dhtCount_succ (d : List UInt8) (base i : Nat) :
    dhtCount d base (i + 1) = dhtCount d base i + byteAt d (base + i) := rfl

private theorem dhtCount_mono (d : List UInt8) (base k l : Nat) (hkl : k ≤ l) :
    dhtCount d base k ≤ dhtCount d base l := by
  induction l with
  | zero =>
      have hk : k = 0 := by omega
      subst k
      exact le_rfl
  | succ l ih =>
      by_cases h : k ≤ l
      · exact le_trans (ih h) (Nat.le_add_right _ _)
      · have hk : k = l + 1 := by omega
        subst k
        exact le_rfl

/-! ### Explicit statement aliases for the generated loop -/

def dhtCond : Expr := .bin .lt (some dhtI32) (.var 9) (.const (.int dhtI32 16))

def dhtBitsExpr : Expr :=
  .index (.index (.field (.var 1) 303) (.var 10) 16) (.var 9) 1

def dhtByteLoad : Expr :=
  .load (.int dhtU8)
    (.index (.var 0)
      (.bin .add (some dhtU64)
        (.bin .add (some dhtU64) (.var 2) (.var 4))
        (.cast dhtU64 (.var 9))) 1)

def dhtStore : Stmt := .store (.int dhtU8) dhtBitsExpr dhtByteLoad

def dhtSetCount : Stmt :=
  .set 8 (.cast dhtU32 (.bin .add (some dhtU32) (.cast dhtU32 (.var 8))
    (.cast dhtU32 (.cast dhtU32 (.load (.int dhtU8) dhtBitsExpr)))))

def dhtThen : Stmt := .seq dhtStore dhtSetCount

def dhtBody : Stmt := .ite dhtCond dhtThen .brk

def dhtStep : Stmt :=
  .set 9 (.cast dhtI32 (.bin .add (some dhtI32) (.cast dhtI32 (.var 9))
    (.const (.int dhtI32 1))))

def dhtLoop : Stmt := .loop dhtBody dhtStep

theorem dhtLoop_eq : dhtLoop = Gen.ni_jpeg_header_dht_loop0 := rfl

/-! ### Expression evaluations -/

private theorem dht_cond_true {s : State} {i : Nat}
    (hl9 : s.locals 9 = some (.int dhtI32 i))
    (hi31 : i < 2147483648) (hi : i < 16) :
    EvE Gen.prog s dhtCond (boolVal true) := by
  refine EvE.bin (EvE.var hl9) (EvE.const _) ?_
  rw [bin_i32_lt, toInt_i32_small hi31,
    toInt_i32_small (by omega : 16 < 2147483648)]
  simp [show (i : Int) < 16 from by omega]

private theorem dht_cond_false {s : State}
    (hl9 : s.locals 9 = some (.int dhtI32 16)) :
    EvE Gen.prog s dhtCond (boolVal false) := by
  refine EvE.bin (EvE.var hl9) (EvE.const _) ?_
  rw [bin_i32_lt, toInt_i32_small (by omega : 16 < 2147483648)]
  simp

/-- The generated two-step address is `(var2 + var4) + (i32)i`.  Evaluate the
    inner u64 addition first, then the outer one, and only then index. -/
private theorem dht_bytes_index2 {s : State} {bd off p i : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl2 : s.locals 2 = some (.int dhtU64 off))
    (hl4 : s.locals 4 = some (.int dhtU64 p))
    (h9 : s.locals 9 = some (.int dhtI32 i))
    (hsrc : off + p + i < d.length)
    (hoffpi : off + p + i < 18446744073709551616)
    (hi31 : i < 2147483648) :
    EvE Gen.prog s dhtByteLoad (.int dhtU8 (byteAt d (off + p + i))) := by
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

/-! ### The loop body: store, load back, `count += byte` -/

theorem dht_count_loop_body (s : State) (bd ip off p i idx count : Nat)
    (d blk : List UInt8)
    (hmd : s.mem bd = some d)
    (hlen_d : d.length < 18446744073709551616)
    (hsrc : off + p + i < d.length)
    (hoffpi : off + p + i < 18446744073709551616)
    (hcount : count + byteAt d (off + p + i) < 4294967296)
    (hlen : blk.length = 3328)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.ptr ip 0))
    (hl2 : s.locals 2 = some (.int dhtU64 off))
    (hl4 : s.locals 4 = some (.int dhtU64 p))
    (hl8 : s.locals 8 = some (.int dhtU32 count))
    (hl9 : s.locals 9 = some (.int dhtI32 i))
    (hl10 : s.locals 10 = some (.int dhtU8 idx))
    (hro : s.ro = false) (hinfo : s.mem ip = some blk)
    (hidx : idx < 8) (hi : i < 16) :
    ExS Gen.prog s dhtBody .normal
      { s with
          mem := (s.mem.upd ip (blk.set (dhtBitsAddr idx i)
            (byteAt d (off + p + i)).toUInt8)),
          locals := s.locals.upd 8
            (.int dhtU32 (count + byteAt d (off + p + i))) } := by
  let b : Nat := byteAt d (off + p + i)
  let offA : Nat := dhtBitsAddr idx i
  let s1 : State := { s with mem := s.mem.upd ip (blk.set offA b.toUInt8) }
  let s2 : State := { s1 with locals := s1.locals.upd 8 (.int dhtU32 (count + b)) }
  have hi31 : i < 2147483648 := by omega
  have hcT : EvE Gen.prog s dhtCond (boolVal true) := dht_cond_true hl9 hi31 hi
  have hAddr : EvE Gen.prog s dhtBitsExpr (.ptr ip offA) := by
    simpa [dhtBitsExpr, offA] using
      (dht_field303_index (s := s) (ip := ip) (idx := idx) (i := i) (blk := blk)
        hinfo hl1 hl9 hl10 hlen hidx hi)
  have hLoad : EvE Gen.prog s dhtByteLoad (.int dhtU8 b) := by
    simpa [b] using
      (dht_bytes_index2 (s := s) (bd := bd) (off := off) (p := p) (i := i) (d := d)
        hmd hl0 hl2 hl4 hl9 hsrc hoffpi hi31)
  have hoffA_lt : offA < blk.length := by
    simp [offA, dhtBitsAddr, hlen]
    omega
  have hStoreMem : store s.mem (.int dhtU8) (.ptr ip offA) (.int dhtU8 b) =
      .ok (s.mem.upd ip (blk.set offA b.toUInt8)) := by
    simpa using store_u8_set s.mem ip offA blk hinfo hoffA_lt b
      (by simpa [b] using byteAt_lt d (off + p + i))
  have hStore : ExS Gen.prog s dhtStore .normal s1 := by
    dsimp [dhtStore]
    exact ExS.store (p := Gen.prog) (s := s) (ty := .int dhtU8) (a := dhtBitsExpr)
      (e := dhtByteLoad) (pa := .ptr ip offA) (v := .int dhtU8 b)
      (m' := s.mem.upd ip (blk.set offA b.toUInt8)) hAddr hLoad hro hStoreMem
  have hinfo1 : s1.mem ip = some (blk.set offA b.toUInt8) := by simp [s1, Mem.upd]
  have hAddr1 : EvE Gen.prog s1 dhtBitsExpr (.ptr ip offA) := by
    have hlen1 : (blk.set offA b.toUInt8).length = 3328 := by simpa using hlen
    simpa [dhtBitsExpr, offA] using
      (dht_field303_index (s := s1) (ip := ip) (idx := idx) (i := i)
        (blk := blk.set offA b.toUInt8) hinfo1 (by simpa [s1] using hl1)
        hl9 (by simpa [s1] using hl10) hlen1 hidx hi)
  have hLoadBack : EvE Gen.prog s1 (.load (.int dhtU8) dhtBitsExpr) (.int dhtU8 b) := by
    have hraw : EvE Gen.prog s1 (.load (.int dhtU8) dhtBitsExpr)
        (.int dhtU8 (byteAt (blk.set offA b.toUInt8) offA)) :=
      EvE.load hAddr1 (load_u8_at s1.mem ip offA (blk.set offA b.toUInt8) hinfo1
        (by simpa using hoffA_lt))
    have hbyte : byteAt (blk.set offA b.toUInt8) offA = b := by
      rw [dht_set_byteAt_eq (blk := blk) (base := offA) (j := offA)
        (v := b.toUInt8) hoffA_lt rfl]
      simpa [b] using byteAt_lt d (off + p + i)
    simpa [hbyte] using hraw
  have hcCount : EvE Gen.prog s1 (.cast dhtU32 (.var 8)) (.int dhtU32 count) :=
    EvE.cast (EvE.var (by simpa [s1] using hl8)) (u32_u32_cast count (by omega))
  have hcLoad1 : EvE Gen.prog s1 (.cast dhtU32 (.load (.int dhtU8) dhtBitsExpr))
      (.int dhtU32 b) :=
    EvE.cast hLoadBack (dht_cast_u8_u32 (by simpa [b] using byteAt_lt d (off + p + i)))
  have hcLoad2 : EvE Gen.prog s1
      (.cast dhtU32 (.cast dhtU32 (.load (.int dhtU8) dhtBitsExpr))) (.int dhtU32 b) :=
    EvE.cast hcLoad1 (u32_u32_cast b (by omega))
  have hAddCount : EvE Gen.prog s1
      (.bin .add (some dhtU32) (.cast dhtU32 (.var 8))
        (.cast dhtU32 (.cast dhtU32 (.load (.int dhtU8) dhtBitsExpr))))
      (.int dhtU32 (count + b)) :=
    EvE.bin hcCount hcLoad2 (by rw [bin_u32_add count b]; simpa [b] using hcount)
  have hSetCount : ExS Gen.prog s1 dhtSetCount .normal s2 := by
    dsimp [dhtSetCount]
    exact ExS.set (EvE.cast hAddCount (u32_u32_cast (count + b) (by omega)))
  have hThen : ExS Gen.prog s dhtThen .normal s2 := by
    dsimp [dhtThen]
    exact ExS.seq (p := Gen.prog) (s := s) (a := dhtStore) (b := dhtSetCount)
      (s1 := s1) (r := .normal) (s2 := s2) hStore hSetCount
  dsimp [dhtBody]
  exact ExS.ite (p := Gen.prog) (s := s) (c := dhtCond) (a := dhtThen) (b := .brk)
    (vc := boolVal true) (bc := true) (r := .normal) (s' := s2)
    hcT (truthy_boolVal true) hThen

/-- The loop step `i++`. -/
theorem dht_count_loop_next (s : State) (i : Nat)
    (hl9 : s.locals 9 = some (.int dhtI32 i))
    (hi : i + 1 < 2147483648) :
    ExS Gen.prog s dhtStep .normal
      { s with locals := s.locals.upd 9 (.int dhtI32 (i + 1)) } := by
  have hcI : EvE Gen.prog s (.cast dhtI32 (.var 9)) (.int dhtI32 i) :=
    EvE.cast (EvE.var hl9) (dht_cast_i32_i32 (by omega))
  have hBin : EvE Gen.prog s
      (.bin .add (some dhtI32) (.cast dhtI32 (.var 9)) (.const (.int dhtI32 1)))
      (.int dhtI32 (i + 1)) :=
    EvE.bin hcI (EvE.const _) (dht_bin_i32_inc hi)
  have hcOut : EvE Gen.prog s
      (.cast dhtI32 (.bin .add (some dhtI32) (.cast dhtI32 (.var 9))
        (.const (.int dhtI32 1)))) (.int dhtI32 (i + 1)) :=
    EvE.cast hBin (dht_cast_i32_i32 (by omega))
  dsimp [dhtStep]
  exact ExS.set hcOut

/-- One exact iteration of `.loop dhtBody dhtStep`, with the continuation of the
    loop supplied as a hypothesis.  The two intermediate states are explicit. -/
theorem dht_count_loop_step (s : State) (bd ip off p i idx count : Nat)
    (d blk : List UInt8)
    (hmd : s.mem bd = some d)
    (hlen_d : d.length < 18446744073709551616)
    (hsrc : off + p + i < d.length)
    (hoffpi : off + p + i < 18446744073709551616)
    (hcount : count + byteAt d (off + p + i) < 4294967296)
    (hlen : blk.length = 3328)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.ptr ip 0))
    (hl2 : s.locals 2 = some (.int dhtU64 off))
    (hl4 : s.locals 4 = some (.int dhtU64 p))
    (hl8 : s.locals 8 = some (.int dhtU32 count))
    (hl9 : s.locals 9 = some (.int dhtI32 i))
    (hl10 : s.locals 10 = some (.int dhtU8 idx))
    (hro : s.ro = false) (hinfo : s.mem ip = some blk)
    (hidx : idx < 8) (hi : i < 16)
    (s3 : State) (r : Outcome)
    (hcont : ExS Gen.prog
      { s with
          mem := (s.mem.upd ip (blk.set (dhtBitsAddr idx i)
            (byteAt d (off + p + i)).toUInt8)),
          locals := (s.locals.upd 8
            (.int dhtU32 (count + byteAt d (off + p + i)))).upd 9
            (.int dhtI32 (i + 1)) } dhtLoop r s3) :
    ExS Gen.prog s dhtLoop r s3 := by
  let s1 : State :=
    { s with
        mem := (s.mem.upd ip (blk.set (dhtBitsAddr idx i)
          (byteAt d (off + p + i)).toUInt8)),
        locals := s.locals.upd 8
          (.int dhtU32 (count + byteAt d (off + p + i))) }
  let s2 : State :=
    { s with
        mem := (s.mem.upd ip (blk.set (dhtBitsAddr idx i)
          (byteAt d (off + p + i)).toUInt8)),
        locals := (s.locals.upd 8
          (.int dhtU32 (count + byteAt d (off + p + i)))).upd 9
          (.int dhtI32 (i + 1)) }
  have hBody : ExS Gen.prog s dhtBody .normal s1 := by
    simpa [s1] using
      (dht_count_loop_body s bd ip off p i idx count d blk hmd hlen_d hsrc hoffpi
        hcount hlen hl0 hl1 hl2 hl4 hl8 hl9 hl10 hro hinfo hidx hi)
  have hl9_s1 : s1.locals 9 = some (.int dhtI32 i) := by simpa [s1] using hl9
  have hNext : ExS Gen.prog s1 dhtStep .normal s2 := by
    simpa [s1, s2] using dht_count_loop_next s1 i hl9_s1 (by omega)
  change ExS Gen.prog s (.loop dhtBody dhtStep) r s3
  exact ExS.loop_next (p := Gen.prog) (s := s) (body := dhtBody) (step := dhtStep)
    (s1 := s1) (s2 := s2) (r := r) (o := .normal) hBody (Or.inl rfl) hNext
    (by simpa [dhtLoop, s2] using hcont)

/-! ### Fuel-indexed induction over `i = 0 .. 16` -/

def dhtOutside (idx j : Nat) : Prop :=
  j < dhtBitsAddr idx 0 ∨ dhtBitsAddr idx 16 ≤ j

theorem dht_count_loop_exs (m : Mem) (bd ip off p idx : Nat) (d blkOrig : List UInt8)
    (hmd : m bd = some d)
    (hlen_d : d.length < 18446744073709551616)
    (hsrc : off + p + 16 ≤ d.length)
    (hoffpi : off + p + 16 < 18446744073709551616)
    (hsum : dhtCount d (off + p) 16 < 4294967296)
    (hlenOrig : blkOrig.length = 3328)
    (hidx : idx < 8) (hbdne : bd ≠ ip)
    (s : State) (blk : List UInt8) (hro : s.ro = false)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.ptr ip 0))
    (hl2 : s.locals 2 = some (.int dhtU64 off))
    (hl4 : s.locals 4 = some (.int dhtU64 p))
    (hl10 : s.locals 10 = some (.int dhtU8 idx))
    (hinfo : s.mem ip = some blk) (hlen : blk.length = 3328)
    (hmem : ∀ j, j ≠ ip → s.mem j = m j)
    (k : Nat)
    (hwritten : ∀ j, j < k → byteAt blk (dhtBitsAddr idx j) = byteAt d (off + p + j))
    (hout : ∀ j, j < 3328 → dhtOutside idx j → byteAt blk j = byteAt blkOrig j)
    (f : Nat) (hkf : k + f = 16)
    (hl9 : s.locals 9 = some (.int dhtI32 k))
    (hl8 : s.locals 8 = some (.int dhtU32 (dhtCount d (off + p) k))) :
    ∃ s' blkF, ExS Gen.prog s Gen.ni_jpeg_header_dht_loop0 .normal s' ∧
      s'.locals 9 = some (.int dhtI32 16) ∧
      s'.locals 8 = some (.int dhtU32 (dhtCount d (off + p) 16)) ∧
      s'.mem ip = some blkF ∧ blkF.length = 3328 ∧
      (∀ j, j < 16 → byteAt blkF (dhtBitsAddr idx j) = byteAt d (off + p + j)) ∧
      (∀ j, j < 3328 → dhtOutside idx j → byteAt blkF j = byteAt blkOrig j) ∧
      (∀ j, j ≠ ip → s'.mem j = m j) := by
  induction f generalizing s blk k with
  | zero =>
      have hk16 : k = 16 := by omega
      subst k
      refine ⟨s, blk, ?_, hl9, hl8, hinfo, hlen, hwritten, hout, hmem⟩
      have hcF : EvE Gen.prog s dhtCond (boolVal false) := dht_cond_false hl9
      have hBodyF : ExS Gen.prog s dhtBody .brk s := by
        dsimp [dhtBody]
        exact ExS.ite (p := Gen.prog) (s := s) (c := dhtCond) (a := dhtThen) (b := .brk)
          (vc := boolVal false) (bc := false) (r := .brk) (s' := s)
          hcF (truthy_boolVal false) ExS.brk
      change ExS Gen.prog s dhtLoop .normal s
      exact ExS.loop_brk (p := Gen.prog) (s := s) (body := dhtBody) (step := dhtStep)
        (s1 := s) hBodyF
  | succ f ih =>
      have hklt : k < 16 := by omega
      have hsbd : s.mem bd = some d := by rw [hmem bd hbdne]; exact hmd
      have hcountStep : dhtCount d (off + p) k + byteAt d (off + p + k) < 4294967296 := by
        simpa [dhtCount] using
          (lt_of_le_of_lt (dhtCount_mono d (off + p) (k + 1) 16 (by omega)) hsum)
      let s1 : State :=
        { s with
            mem := (s.mem.upd ip (blk.set (dhtBitsAddr idx k)
              (byteAt d (off + p + k)).toUInt8)),
            locals := (s.locals.upd 8
              (.int dhtU32 (dhtCount d (off + p) k + byteAt d (off + p + k)))).upd 9
              (.int dhtI32 (k + 1)) }
      have hl01 : s1.locals 0 = some (.ptr bd 0) := by simpa [s1] using hl0
      have hl11 : s1.locals 1 = some (.ptr ip 0) := by simpa [s1] using hl1
      have hl21 : s1.locals 2 = some (.int dhtU64 off) := by simpa [s1] using hl2
      have hl41 : s1.locals 4 = some (.int dhtU64 p) := by simpa [s1] using hl4
      have hl101 : s1.locals 10 = some (.int dhtU8 idx) := by simpa [s1] using hl10
      have hl91 : s1.locals 9 = some (.int dhtI32 (k + 1)) := by simp [s1]
      have hl81 : s1.locals 8 = some (.int dhtU32 (dhtCount d (off + p) (k + 1))) := by
        simpa [s1, dhtCount]
      have hro1 : s1.ro = false := by simpa [s1] using hro
      let blk1 : List UInt8 := blk.set (dhtBitsAddr idx k)
        (byteAt d (off + p + k)).toUInt8
      have hinfo1 : s1.mem ip = some blk1 := by simp [s1, blk1, Mem.upd]
      have hlen1 : blk1.length = 3328 := by simpa [blk1] using hlen
      have hmem1 : ∀ j, j ≠ ip → s1.mem j = m j := by
        intro j hj
        simp [s1, Mem.upd, hj, hmem j hj]
      have hwritten1 : ∀ j, j < k + 1 → byteAt blk1 (dhtBitsAddr idx j) =
          byteAt d (off + p + j) := by
        intro j hj
        by_cases hjEq : j = k
        · subst j
          have hlt : dhtBitsAddr idx k < blk.length := by
            simp [dhtBitsAddr, hlen]
            omega
          rw [show byteAt blk1 (dhtBitsAddr idx k) =
              (byteAt d (off + p + k)).toUInt8.toNat by
            dsimp [blk1]
            rw [dht_set_byteAt_eq (blk := blk) (base := dhtBitsAddr idx k)
              (j := dhtBitsAddr idx k) (v := (byteAt d (off + p + k)).toUInt8) hlt rfl]]
          have hb : byteAt d (off + p + k) < 256 := byteAt_lt d (off + p + k)
          simpa [Nat.mod_eq_of_lt hb]
        · have hjlt : j < k := by omega
          have hne : dhtBitsAddr idx j ≠ dhtBitsAddr idx k := by
            simp [dhtBitsAddr]
            omega
          dsimp [blk1]
          rw [dht_set_byteAt_ne (blk := blk) (base := dhtBitsAddr idx k)
            (j := dhtBitsAddr idx j) (v := (byteAt d (off + p + k)).toUInt8)
            (by simp [dhtBitsAddr, hlen]; omega) hne]
          exact hwritten j hjlt
      have hout1 : ∀ j, j < 3328 → dhtOutside idx j → byteAt blk1 j = byteAt blkOrig j := by
        intro j hj hjout
        by_cases hjEq : j = dhtBitsAddr idx k
        · subst j
          simp [dhtOutside, dhtBitsAddr] at hjout
          omega
        · dsimp [blk1]
          rw [dht_set_byteAt_ne (blk := blk) (base := dhtBitsAddr idx k)
            (j := j) (v := (byteAt d (off + p + k)).toUInt8)
            (by simp [dhtBitsAddr, hlen]; omega) hjEq]
          exact hout j hj hjout
      obtain ⟨sf, blkF, hsf, hlf9, hlf8, hif, hlenF, hbytesF, houtF, hmemF⟩ :=
        ih (s := s1) (blk := blk1)
          hro1 hl01 hl11 hl21 hl41 hl101 hinfo1 hlen1 hmem1 (k + 1)
          hwritten1 hout1 (by omega) hl91 hl81
      have hiter := dht_count_loop_step s bd ip off p k idx (dhtCount d (off + p) k) d blk
        hsbd hlen_d (by omega) (by omega) hcountStep hlen
        hl0 hl1 hl2 hl4 hl8 hl9 hl10 hro hinfo hidx hklt sf .normal
        (by change ExS Gen.prog s1 dhtLoop .normal sf; exact hsf)
      refine ⟨sf, blkF, ?_, hlf9, hlf8, hif, hlenF, ?_, houtF, hmemF⟩
      · change ExS Gen.prog s dhtLoop .normal sf
        exact hiter
      · intro j hj
        exact hbytesF j hj

/-- Starting with `i = 0` and `count = 0`: after the loop, `count` is the sum
    of the 16 code-length bytes. -/
theorem dht_count_loop_exs_zero (m : Mem) (bd ip off p idx : Nat) (d blk0 : List UInt8)
    (hmd : m bd = some d)
    (hlen_d : d.length < 18446744073709551616)
    (hsrc : off + p + 16 ≤ d.length)
    (hoffpi : off + p + 16 < 18446744073709551616)
    (hsum : dhtCount d (off + p) 16 < 4294967296)
    (hlen : blk0.length = 3328) (hidx : idx < 8) (hbdne : bd ≠ ip)
    (s : State) (hro : s.ro = false)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.ptr ip 0))
    (hl2 : s.locals 2 = some (.int dhtU64 off))
    (hl4 : s.locals 4 = some (.int dhtU64 p))
    (hl10 : s.locals 10 = some (.int dhtU8 idx))
    (hinfo : s.mem ip = some blk0)
    (hmem : ∀ j, j ≠ ip → s.mem j = m j)
    (hl9 : s.locals 9 = some (.int dhtI32 0))
    (hl8 : s.locals 8 = some (.int dhtU32 0)) :
    ∃ s' blkF, ExS Gen.prog s Gen.ni_jpeg_header_dht_loop0 .normal s' ∧
      s'.locals 9 = some (.int dhtI32 16) ∧
      s'.locals 8 = some (.int dhtU32 (dhtCount d (off + p) 16)) ∧
      s'.mem ip = some blkF ∧ blkF.length = 3328 ∧
      (∀ j, j < 16 → byteAt blkF (dhtBitsAddr idx j) = byteAt d (off + p + j)) ∧
      (∀ j, j < 3328 → dhtOutside idx j → byteAt blkF j = byteAt blk0 j) ∧
      (∀ j, j ≠ ip → s'.mem j = m j) := by
  exact dht_count_loop_exs m bd ip off p idx d blk0 hmd hlen_d hsrc hoffpi hsum hlen hidx hbdne
    s blk0 hro hl0 hl1 hl2 hl4 hl10 hinfo hlen hmem (k := 0)
    (by intro j hj; omega) (by intro j hj ho; rfl)
    (f := 16) (by omega) hl9 (by simpa [dhtCount] using hl8)

end NANO.C.Proofs
