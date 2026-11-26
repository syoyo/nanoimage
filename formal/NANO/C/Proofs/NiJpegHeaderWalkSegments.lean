/-
  Concrete `WalkTrace` witnesses for the remaining `ni_jpeg_header_walk`
  `loop1` branches.  Each branch is proved by composing the generated
  right-nested statements one `ExS.seq` step at a time with explicit
  intermediate states, and the spec verdict is discharged by unfolding
  `jpegHeaderLoop` / `jpegSeg` at the corresponding `if`.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.C.Mono
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiJpegBrFill
import NANO.C.Proofs.NiGeometryTail
import NANO.C.Proofs.NiJpegHeaderSpec
import NANO.C.Proofs.NiJpegHeaderDqt
import NANO.C.Proofs.NiJpegHeaderSof
import NANO.C.Proofs.NiJpegHeaderSofLoop2
import NANO.C.Proofs.NiJpegHeaderSofTop2
import NANO.C.Proofs.NiJpegHeaderSofTop3
import NANO.C.Proofs.NiJpegHeaderDht
import NANO.C.Proofs.NiJpegHeaderDhtLoop
import NANO.C.Proofs.NiJpegHeaderDhtValues
import NANO.C.Proofs.NiJpegHeaderDhtMinMax
import NANO.C.Proofs.NiJpegHeaderDhtFull
import NANO.C.Proofs.NiJpegHeaderDhtTop3
import NANO.C.Proofs.NiJpegHeaderSos
import NANO.C.Proofs.NiJpegHeaderSosFull
import NANO.C.Proofs.NiJpegHeaderSosLoop
import NANO.C.Proofs.NiJpegHeaderSosTop2
import NANO.C.Proofs.NiJpegHeaderSosTop3
import NANO.C.Proofs.NiJpegHeaderWalk
import NANO.C.Proofs.NiJpegHeaderWalk2
import NANO.C.Proofs.NiJpegHeaderWalk3
import NANO.C.Proofs.NiJpegHeaderWalkFull

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.deprecated false
set_option maxRecDepth 10000000
set_option maxHeartbeats 3000000

namespace NANO.C.Proofs.Full
open NANO NANO.C

/-! ### Statement aliases for the tail after the common prologue -/

def wDri : Stmt :=
  .seq (.ite (.bin .ne (some u64) (.var 7) (.cast u64 (.const (.int u32 2))))
    (.ret (some (.const (.int i32 30)))) .skip)
    (.seq (.store (.int ⟨16, false⟩) (.field (.var 2) 16)
      (.call 3 [(.index (.var 0) (.var 3) 1)]))
      (.store (.int ⟨8, false⟩) (.field (.var 2) 3322)
        (.cast ⟨8, false⟩ (.const (.int i32 1)))))

def wDqtCall : Stmt :=
  .seq (.call (some 8) 49 [(.var 0), (.var 2), (.var 3), (.var 7)])
    (.ite (.bin .ne (some i32) (.var 8) (.const (.int i32 0)))
      (.ret (some (.var 8))) .skip)

def wSofCall : Stmt :=
  .seq (.call (some 8) 50 [(.var 0), (.var 2), (.var 3), (.var 7)])
    (.ite (.bin .ne (some i32) (.var 8) (.const (.int i32 0)))
      (.ret (some (.var 8))) .skip)

def wDhtCall : Stmt :=
  .seq (.call (some 8) 51 [(.var 0), (.var 2), (.var 3), (.var 7)])
    (.ite (.bin .ne (some i32) (.var 8) (.const (.int i32 0)))
      (.ret (some (.var 8))) .skip)

def wSosITE : Stmt :=
  .ite NANO.C.Proofs.wSosExpr NANO.C.Proofs.wSosCall .skip

def wEncITE : Stmt := NANO.C.Proofs.wEnc

def dispatchChain : Stmt :=
  .ite NANO.C.Proofs.wDqtExpr wDqtCall
    (.ite NANO.C.Proofs.wSofExpr wSofCall
      (.ite NANO.C.Proofs.wDhtExpr wDhtCall
        (.ite NANO.C.Proofs.wDriExpr wDri wEncITE)))

def tailAfterSegLen : Stmt :=
  .seq NANO.C.Proofs.wInc2 (.seq NANO.C.Proofs.wBadLen
    (.seq NANO.C.Proofs.wSetSdl (.seq dispatchChain NANO.C.Proofs.wAddSdl)))

theorem walkTailStmt_eq : walkTailStmt =
    .seq NANO.C.Proofs.wEoi (.seq wSosITE
      (.seq NANO.C.Proofs.wTrunc
        (.seq NANO.C.Proofs.wSetSegLen tailAfterSegLen))) := by
  rfl

/-! ### Expression-level helpers -/

theorem w_setseglen_ev (s : State) (bd off : Nat) (d : List UInt8)
    (hm : s.mem bd = some d) (ho : off + 2 ≤ d.length)
    (hl : d.length < U64MAX) (hoff3 : off + 3 < U64MAX)
    (hl0 : s.locals 0 = some (.ptr bd 0)) (hl3 : s.locals 3 = some (.int u64 off)) :
    EvE Gen.prog s (.call 3 [(.index (.var 0) (.var 3) 1)])
      (.int u16 (rd16be d off)) := by
  have hptr : EvE Gen.prog s (.index (.var 0) (.var 3) 1) (.ptr bd off) := by
    refine EvE.index (EvE.var hl0) (EvE.var hl3) ?_
    simpa [ptrAddN] using
      (ptrAddN_ok (m := s.mem) (b := bd) (o := 0) (k := off) hm (by omega))
  have hargs : EvArgs Gen.prog s [(.index (.var 0) (.var 3) 1)] [.ptr bd off] :=
    EvArgs.cons hptr EvArgs.nil
  refine EvE.call hargs (show Gen.prog 3 = some Gen.ni_read_u16be from rfl) rfl
    (s' := ⟨frameLocals [0] [.ptr bd off], s.mem, true⟩) ?_
  simpa [Gen.ni_read_u16be] using (ni_read_u16be_exs s.mem bd d hm off ho hl true)

theorem w_setsdl_ev (s : State) (segLen : Nat)
    (hl6 : s.locals 6 = some (.int u16 segLen)) (hseg2 : 2 ≤ segLen)
    (hseg16 : segLen < 65536) :
    EvE Gen.prog s
      (.bin .sub (some u64) (.cast u64 (.var 6)) (.cast u64 (.const (.int u32 2))))
      (.int u64 (segLen - 2)) := by
  have hc6 : EvE Gen.prog s (.cast u64 (.var 6)) (.int u64 segLen) :=
    EvE.cast (EvE.var hl6) (u16_u64_cast segLen hseg16)
  have hc2 : EvE Gen.prog s (.cast u64 (.const (.int u32 2))) (.int u64 2) :=
    EvE.cast (EvE.const _) (u32_u64_cast 2 (by omega))
  exact EvE.bin hc6 hc2 (by rw [bin_u64_sub]; omega)

theorem w_badlen_ev_u16 (s : State) (size segLen off : Nat)
    (hl3 : s.locals 3 = some (.int u64 (off + 2)))
    (hl1 : s.locals 1 = some (.int u64 size))
    (hl6 : s.locals 6 = some (.int u16 segLen))
    (hoffseg : off + 2 + segLen < U64MAX) (hseg16 : segLen < 65536)
    (b : Bool) (h : decide (segLen < 2 ∨ off + 2 + segLen - 2 > size) = b) :
    EvE Gen.prog s NANO.C.Proofs.wBadLenExpr (boolVal b) := by
  have hc2 : EvE Gen.prog s (.cast u64 (.const (.int u32 2))) (.int u64 2) :=
    EvE.cast (EvE.const _) (u32_u64_cast 2 (by omega))
  have hcsl : EvE Gen.prog s (.cast u64 (.var 6)) (.int u64 segLen) :=
    EvE.cast (EvE.var hl6) (u16_u64_cast segLen hseg16)
  have hadd : EvE Gen.prog s
      (.bin .add (some u64) (.var 3) (.cast u64 (.var 6)))
      (.int u64 (off + 2 + segLen)) := by
    have hb := EvE.bin (EvE.var hl3) hcsl
      (by rw [bin_u64_add]; dsimp [U64MAX] at hoffseg ⊢; omega)
    simpa [Nat.add_assoc] using hb
  have hsub : EvE Gen.prog s
      (.bin .sub (some u64)
        (.bin .add (some u64) (.var 3) (.cast u64 (.var 6)))
        (.cast u64 (.const (.int u32 2)))) (.int u64 (off + 2 + segLen - 2)) := by
    exact EvE.bin hadd hc2 (by rw [bin_u64_sub]; omega)
  have hgt : EvE Gen.prog s
      (.bin .gt (some u64)
        (.bin .sub (some u64)
          (.bin .add (some u64) (.var 3) (.cast u64 (.var 6)))
          (.cast u64 (.const (.int u32 2)))) (.var 1))
      (boolVal (decide (off + 2 + segLen - 2 > size))) :=
    EvE.bin hsub (EvE.var hl1) (by rw [bin_u64_gt])
  have hlt : EvE Gen.prog s
      (.bin .lt (some u32) (.cast u32 (.var 6)) (.const (.int u32 2)))
      (boolVal (decide (segLen < 2))) :=
    EvE.bin (EvE.cast (EvE.var hl6) (u16_u32_cast segLen hseg16)) (EvE.const _)
      (by rw [bin_u32_ltu])
  by_cases hs : segLen < 2
  · rw [← h]
    simp [hs]
    have hltE : EvE Gen.prog s
        (.bin .lt (some u32) (.cast u32 (.var 6)) (.const (.int u32 2)))
        (boolVal true) := by
      rw [decide_eq_true hs] at hlt
      exact hlt
    dsimp [NANO.C.Proofs.wBadLenExpr]
    exact EvE.lor_true (b := (.bin .gt (some u64)
      (.bin .sub (some u64) (.bin .add (some u64) (.var 3) (.cast u64 (.var 6)))
        (.cast u64 (.const (.int u32 2)))) (.var 1))) hltE (truthy_boolVal true)
  · rw [← h]
    simp [hs]
    have hltE : EvE Gen.prog s
        (.bin .lt (some u32) (.cast u32 (.var 6)) (.const (.int u32 2)))
        (boolVal false) := by
      rw [decide_eq_false hs] at hlt
      exact hlt
    have hres : EvE Gen.prog s NANO.C.Proofs.wBadLenExpr
        (boolVal (decide (off + 2 + segLen - 2 > size))) := by
      dsimp [NANO.C.Proofs.wBadLenExpr]
      exact EvE.lor_false hltE (truthy_boolVal false) hgt
        (truthy_boolVal (decide (off + 2 + segLen - 2 > size)))
    simpa using hres

theorem badlen_skip_u16 (s : State) (size segLen off : Nat)
    (hl3 : s.locals 3 = some (.int u64 (off + 2))) (hl1 : s.locals 1 = some (.int u64 size))
    (hl6 : s.locals 6 = some (.int u16 segLen))
    (hoff : off + 2 + segLen < U64MAX) (hseg16 : segLen < 65536)
    (hnot : ¬ (segLen < 2 ∨ off + 2 + segLen - 2 > size)) :
    ExS Gen.prog s NANO.C.Proofs.wBadLen .normal s := by
  have he : EvE Gen.prog s NANO.C.Proofs.wBadLenExpr (boolVal false) :=
    w_badlen_ev_u16 s size segLen off hl3 hl1 hl6 hoff hseg16 false
      (decide_eq_false hnot)
  exact ExS.ite he (truthy_boolVal false) ExS.skip

theorem badlen_ret_u16 (s : State) (size segLen off : Nat)
    (hl3 : s.locals 3 = some (.int u64 (off + 2))) (hl1 : s.locals 1 = some (.int u64 size))
    (hl6 : s.locals 6 = some (.int u16 segLen))
    (hoff : off + 2 + segLen < U64MAX) (hseg16 : segLen < 65536)
    (hyes : segLen < 2 ∨ off + 2 + segLen - 2 > size) :
    ExS Gen.prog s NANO.C.Proofs.wBadLen (.ret (some (.int i32 3))) s := by
  have he : EvE Gen.prog s NANO.C.Proofs.wBadLenExpr (boolVal true) :=
    w_badlen_ev_u16 s size segLen off hl3 hl1 hl6 hoff hseg16 true
      (decide_eq_true hyes)
  exact ExS.ite he (truthy_boolVal true) (ExS.ret (EvE.const _))


theorem bin_u32_ge (n k : Nat) :
    evalBin .ge (some u32) (.int u32 n) (.int u32 k) = .ok (boolVal (decide (n ≥ k))) := rfl

theorem w_marker_ge_ev (s : State) (mk k : Nat)
    (hl4 : s.locals 4 = some (.int u8 mk)) (hmk32 : mk < 4294967296) :
    EvE Gen.prog s (.bin .ge (some u32) (.cast u32 (.var 4)) (.const (.int u32 k)))
      (boolVal (decide (mk ≥ k))) := by
  have hc : EvE Gen.prog s (.cast u32 (.var 4)) (.int u32 mk) :=
    EvE.cast (EvE.var hl4) (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hmk32])
  exact EvE.bin hc (EvE.const _) (by rw [bin_u32_ge])

theorem w_marker_le_ev (s : State) (mk k : Nat)
    (hl4 : s.locals 4 = some (.int u8 mk)) (hmk32 : mk < 4294967296) :
    EvE Gen.prog s (.bin .le (some u32) (.cast u32 (.var 4)) (.const (.int u32 k)))
      (boolVal (decide (mk ≤ k))) := by
  have hc : EvE Gen.prog s (.cast u32 (.var 4)) (.int u32 mk) :=
    EvE.cast (EvE.var hl4) (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hmk32])
  exact EvE.bin hc (EvE.const _) (by rw [bin_u32_le])

def wEncExpr : Expr :=
  .lor (.land (.land (.land (.land
    (.bin .ge (some u32) (.cast u32 (.var 4)) (.const (.int u32 193)))
    (.bin .le (some u32) (.cast u32 (.var 4)) (.const (.int u32 207))))
    (.bin .ne (some u32) (.cast u32 (.var 4)) (.const (.int u32 196))))
    (.bin .ne (some u32) (.cast u32 (.var 4)) (.const (.int u32 200))))
    (.bin .ne (some u32) (.cast u32 (.var 4)) (.const (.int u32 204))))
    (.bin .eq (some u32) (.cast u32 (.var 4)) (.const (.int u32 194)))

theorem w_enc_true (s : State) (mk : Nat)
    (hl4 : s.locals 4 = some (.int u8 mk)) (hmk32 : mk < 4294967296)
    (henc : (193 ≤ mk ∧ mk ≤ 207 ∧ mk ≠ 196 ∧ mk ≠ 200 ∧ mk ≠ 204) ∨ mk = 194) :
    EvE Gen.prog s wEncExpr (boolVal true) := by
  have h193 : 193 ≤ mk := by rcases henc with h | h <;> omega
  have h207 : mk ≤ 207 := by rcases henc with h | h <;> omega
  have hne196 : mk ≠ 196 := by rcases henc with h | h <;> omega
  have hne200 : mk ≠ 200 := by rcases henc with h | h <;> omega
  have hne204 : mk ≠ 204 := by rcases henc with h | h <;> omega
  have hc : EvE Gen.prog s (.cast u32 (.var 4)) (.int u32 mk) :=
    EvE.cast (EvE.var hl4) (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hmk32])
  have hge : EvE Gen.prog s
      (.bin .ge (some u32) (.cast u32 (.var 4)) (.const (.int u32 193))) (boolVal true) :=
    EvE.bin hc (EvE.const _) (by rw [bin_u32_ge]; simp [h193])
  have hle : EvE Gen.prog s
      (.bin .le (some u32) (.cast u32 (.var 4)) (.const (.int u32 207))) (boolVal true) :=
    EvE.bin hc (EvE.const _) (by rw [bin_u32_le]; simp [h207])
  have hn196 : EvE Gen.prog s
      (.bin .ne (some u32) (.cast u32 (.var 4)) (.const (.int u32 196))) (boolVal true) :=
    EvE.bin hc (EvE.const _) (by rw [bin_u32_ne]; simp [hne196])
  have hn200 : EvE Gen.prog s
      (.bin .ne (some u32) (.cast u32 (.var 4)) (.const (.int u32 200))) (boolVal true) :=
    EvE.bin hc (EvE.const _) (by rw [bin_u32_ne]; simp [hne200])
  have hn204 : EvE Gen.prog s
      (.bin .ne (some u32) (.cast u32 (.var 4)) (.const (.int u32 204))) (boolVal true) :=
    EvE.bin hc (EvE.const _) (by rw [bin_u32_ne]; simp [hne204])
  have hA := EvE.land_true hge (truthy_boolVal true) hle (truthy_boolVal true)
  have hB := EvE.land_true hA (truthy_boolVal true) hn196 (truthy_boolVal true)
  have hC := EvE.land_true hB (truthy_boolVal true) hn200 (truthy_boolVal true)
  have hD := EvE.land_true hC (truthy_boolVal true) hn204 (truthy_boolVal true)
  dsimp [wEncExpr]
  exact EvE.lor_true hD (truthy_boolVal true)

theorem w_rc_ne_ev (s : State) (rc : Nat) (hl8 : s.locals 8 = some (.int i32 rc))
    (hrc31 : rc < 2147483648) (b : Bool) (h : decide (rc ≠ 0) = b) :
    EvE Gen.prog s (.bin .ne (some i32) (.var 8) (.const (.int i32 0))) (boolVal b) := by
  have hrc31' : ¬ 2147483648 ≤ rc := by omega
  have hne : EvE Gen.prog s (.bin .ne (some i32) (.var 8) (.const (.int i32 0)))
      (boolVal (decide (rc ≠ 0))) :=
    EvE.bin (EvE.var hl8) (EvE.const _) (by rw [bin_i32_ne]; simp [IntTy.toInt, hrc31'])
  simpa [h] using hne

/-! ### Spec-side branch selection -/

theorem jpegHeaderLoop_eq_jpegSeg (fuel : Nat) (d : List UInt8) (size off mk : Nat)
    (st : JpegSt) (hfuel : 0 < fuel) (hlt : off + 1 < size)
    (hmark : byteAt d off = mk) (hmk255 : mk ≠ 255) (hneoi : mk ≠ 217)
    (hnesos : mk ≠ 218) :
    ∃ n, fuel = n + 1 ∧
      jpegHeaderLoop fuel d size off st =
        match jpegSeg d size mk (off + 1) st with
        | .error e => .error e
        | .ok (st', noff) => jpegHeaderLoop n d size noff st' := by
  have hnotFF : ¬ (off < size ∧ byteAt d off = 255) := by
    intro h; exact hmk255 (by simpa [hmark] using h.2)
  cases fuel with
  | zero => omega
  | succ n =>
      refine ⟨n, rfl, ?_⟩
      have hofflt : off < size := by omega
      simp [jpegHeaderLoop, jpegSkipFF_of_not d size off (size + 1) hnotFF,
        hlt, hofflt, hmark, hneoi, hnesos]
      rfl

theorem jpegSeg_trunc (d : List UInt8) (size mk off2 : Nat) (st : JpegSt)
    (h : off2 + 2 > size) : jpegSeg d size mk off2 st = .error 2 := by
  rw [jpegSeg]
  rw [if_pos h]
  rfl

theorem jpegSeg_badlen (d : List UInt8) (size mk off2 segLen : Nat) (st : JpegSt)
    (h1 : ¬ off2 + 2 > size) (h2 : rd16be d off2 = segLen)
    (h3 : segLen < 2 ∨ off2 + 2 + segLen - 2 > size) :
    jpegSeg d size mk off2 st = .error 3 := by
  rw [jpegSeg]
  rw [if_neg h1, h2]
  rw [if_pos h3]
  rfl

/-! ### Unconditional (skipping) prefixes of the tail -/

theorem eoi_skip (s : State) (mk : Nat)
    (hl4 : s.locals 4 = some (.int u8 mk)) (hmk32 : mk < 4294967296) (hmk : mk ≠ 217) :
    ExS Gen.prog s NANO.C.Proofs.wEoi .normal s := by
  have he : EvE Gen.prog s NANO.C.Proofs.wEoiExpr (boolVal false) :=
    NANO.C.Proofs.w_marker_ev s mk hl4 217 hmk32 false (decide_eq_false hmk)
  exact ExS.ite he (truthy_boolVal false) ExS.skip

theorem sos_skip (s : State) (mk : Nat)
    (hl4 : s.locals 4 = some (.int u8 mk)) (hmk32 : mk < 4294967296) (hmk : mk ≠ 218) :
    ExS Gen.prog s wSosITE .normal s := by
  have he : EvE Gen.prog s NANO.C.Proofs.wSosExpr (boolVal false) :=
    NANO.C.Proofs.w_marker_ev s mk hl4 218 hmk32 false (decide_eq_false hmk)
  dsimp [wSosITE]
  exact ExS.ite he (truthy_boolVal false) ExS.skip

theorem trunc_skip (s : State) (size off2 : Nat)
    (hl3 : s.locals 3 = some (.int u64 off2)) (hl1 : s.locals 1 = some (.int u64 size))
    (hoff : off2 + 2 < U64MAX) (hnot : ¬ off2 + 2 > size) :
    ExS Gen.prog s NANO.C.Proofs.wTrunc .normal s := by
  have he : EvE Gen.prog s NANO.C.Proofs.wTruncExpr (boolVal false) :=
    NANO.C.Proofs.w_trunc_ev s size off2 hl3 hl1 hoff false
      (decide_eq_false hnot)
  exact ExS.ite he (truthy_boolVal false) ExS.skip

theorem trunc_ret (s : State) (size off2 : Nat)
    (hl3 : s.locals 3 = some (.int u64 off2)) (hl1 : s.locals 1 = some (.int u64 size))
    (hoff : off2 + 2 < U64MAX) (hyes : off2 + 2 > size) :
    ExS Gen.prog s NANO.C.Proofs.wTrunc (.ret (some (.int i32 2))) s := by
  have he : EvE Gen.prog s NANO.C.Proofs.wTruncExpr (boolVal true) :=
    NANO.C.Proofs.w_trunc_ev s size off2 hl3 hl1 hoff true
      (decide_eq_true hyes)
  exact ExS.ite he (truthy_boolVal true) (ExS.ret (EvE.const _))

/-! ### Concrete traces: truncation and bad segment length -/

def walkTrace_trunc (m : Mem) (bd ip size off mk : Nat) (d : List UInt8) (ro : Bool)
    (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < U64MAX) (hoff3 : off + 3 < U64MAX)
    (fuel : Nat) (hfuel : 0 < fuel) (st : JpegSt)
    (hlt : off + 1 < size) (hmark : byteAt d off = mk) (hmk255 : mk ≠ 255)
    (hmk217 : mk ≠ 217) (hmk218 : mk ≠ 218) (htrunc : off + 3 > size) :
    WalkTrace bd ip size d ro m fuel off st 2 := by
  let sP : State := stateAfterPrologue bd ip size off m ro mk
  have hmk32 : mk < 4294967296 := by
    rw [← hmark]
    have := byteAt_lt d off
    omega
  have hEoi : ExS Gen.prog sP NANO.C.Proofs.wEoi .normal sP :=
    eoi_skip sP mk (by rfl) hmk32 hmk217
  have hSos : ExS Gen.prog sP wSosITE .normal sP :=
    sos_skip sP mk (by rfl) hmk32 hmk218
  have hTr : ExS Gen.prog sP NANO.C.Proofs.wTrunc (.ret (some (.int i32 2))) sP :=
    trunc_ret sP size (off + 1) (by rfl) (by rfl)
      (by simpa [Nat.add_assoc] using hoff3) (by simpa [Nat.add_assoc] using htrunc)
  have htail : ExS Gen.prog sP walkTailStmt (.ret (some (.int i32 2))) sP := by
    rw [walkTailStmt_eq]
    exact ExS.seq hEoi (ExS.seq hSos (ExS.seq_ret hTr))
  refine WalkTrace.step 2 mk sP (.ret (some (.int i32 2))) hlt hmark hmk255 hfuel ?_ ?_ htail ?_ ?_ ?_ ?_
  · intro h; norm_num at h
  · intro h; norm_num at h
  · rfl
  · rfl
  · exact Or.inr rfl
  · obtain ⟨n, hfeq, hloop⟩ :=
      jpegHeaderLoop_eq_jpegSeg fuel d size off mk st hfuel hlt hmark hmk255 hmk217 hmk218
    rw [hfeq] at hloop ⊢
    rw [hloop]
    rw [jpegSeg_trunc d size mk (off + 1) st (by simpa [Nat.add_assoc] using htrunc)]

def walkTrace_badlen (m : Mem) (bd ip size off mk segLen : Nat) (d : List UInt8) (ro : Bool)
    (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < U64MAX) (hoff3 : off + 3 < U64MAX)
    (hoff4 : off + 4 < U64MAX) (hoffseg : off + 3 + segLen < U64MAX)
    (fuel : Nat) (hfuel : 0 < fuel) (st : JpegSt)
    (hlt : off + 1 < size) (hmark : byteAt d off = mk) (hmk255 : mk ≠ 255)
    (hmk217 : mk ≠ 217) (hmk218 : mk ≠ 218) (hnotTrunc : ¬ off + 3 > size)
    (hSegLen : rd16be d (off + 1) = segLen)
    (hbad : segLen < 2 ∨ off + 3 + segLen - 2 > size) :
    WalkTrace bd ip size d ro m fuel off st 3 := by
  let sP : State := stateAfterPrologue bd ip size off m ro mk
  let sSeg : State := ⟨sP.locals.upd 6 (.int u16 segLen), m, false⟩
  let sDst : State := ⟨sSeg.locals.upd 3 (.int u64 (off + 3)), m, false⟩
  dsimp [U64MAX] at hlen hoff3
  have hmk32 : mk < 4294967296 := by
    rw [← hmark]
    have := byteAt_lt d off
    omega
  have hseg16 : segLen < 65536 := by
    rw [← hSegLen]
    exact rd16be_lt d (off + 1)
  have hoffSize : off + 3 ≤ size := by omega
  have hoff3le : off + 3 ≤ d.length := by omega
  have hread : off + 1 + 2 ≤ d.length := by simpa [Nat.add_assoc] using hoff3le
  have hmemP : sP.mem bd = some d := by simpa [sP, stateAfterPrologue, is0] using hm
  have hl0P : sP.locals 0 = some (.ptr bd 0) := by rfl
  have hl1P : sP.locals 1 = some (.int u64 size) := by rfl
  have hl3P : sP.locals 3 = some (.int u64 (off + 1)) := by rfl
  have hEoi : ExS Gen.prog sP NANO.C.Proofs.wEoi .normal sP :=
    eoi_skip sP mk (by rfl) hmk32 hmk217
  have hSos : ExS Gen.prog sP wSosITE .normal sP :=
    sos_skip sP mk (by rfl) hmk32 hmk218
  have hTr : ExS Gen.prog sP NANO.C.Proofs.wTrunc .normal sP :=
    trunc_skip sP size (off + 1) (by rfl) (by rfl)
      (by simpa [Nat.add_assoc] using hoff3)
      (by simpa [Nat.add_assoc] using hnotTrunc)
  have hsetE : EvE Gen.prog sP (.call 3 [(.index (.var 0) (.var 3) 1)])
      (.int u16 segLen) := by
    have h := w_setseglen_ev sP bd (off + 1) d hmemP hread hlen hoff4 hl0P hl3P
    simpa [hSegLen] using h
  have hset6 : ExS Gen.prog sP NANO.C.Proofs.wSetSegLen .normal sSeg := by
    dsimp [NANO.C.Proofs.wSetSegLen, sSeg]
    exact ExS.set hsetE
  have hinc2E : EvE Gen.prog sSeg NANO.C.Proofs.wInc2Expr (.int u64 (off + 1 + 2)) :=
    NANO.C.Proofs.w_inc2_ev sSeg (off + 1) (by rfl) hoff4
  have hinc2 : ExS Gen.prog sSeg NANO.C.Proofs.wInc2 .normal sDst := by
    simpa [NANO.C.Proofs.wInc2, NANO.C.Proofs.wInc2Expr, sDst, sSeg, sP,
      stateAfterPrologue, is0, Nat.add_assoc] using (ExS.set hinc2E)
  have hbadRet : ExS Gen.prog sDst NANO.C.Proofs.wBadLen (.ret (some (.int i32 3))) sDst :=
    badlen_ret_u16 sDst size segLen (off + 1) (by rfl)
      (by simpa [sDst, sSeg] using hl1P) (by rfl)
      (by simpa [Nat.add_assoc] using hoffseg) hseg16
      (by simpa [Nat.add_assoc] using hbad)
  have htail : ExS Gen.prog sP walkTailStmt (.ret (some (.int i32 3))) sDst := by
    rw [walkTailStmt_eq]
    exact ExS.seq hEoi (ExS.seq hSos (ExS.seq hTr
      (ExS.seq hset6 (ExS.seq hinc2 (ExS.seq_ret hbadRet)))))
  refine WalkTrace.step 3 mk sDst (.ret (some (.int i32 3))) hlt hmark hmk255 hfuel ?_ ?_ htail ?_ ?_ ?_ ?_
  · intro h; norm_num at h
  · intro h; norm_num at h
  · simp [sDst, sSeg, sP]
  · rfl
  · exact Or.inr rfl
  · obtain ⟨n, hfeq, hloop⟩ :=
      jpegHeaderLoop_eq_jpegSeg fuel d size off mk st hfuel hlt hmark hmk255 hmk217 hmk218
    rw [hfeq] at hloop ⊢
    rw [hloop]
    rw [jpegSeg_badlen d size mk (off + 1) segLen st
      (by simpa [Nat.add_assoc] using hnotTrunc) hSegLen
      (by simpa [Nat.add_assoc] using hbad)]


theorem jpegSeg_enc (d : List UInt8) (size mk off2 segLen : Nat) (st : JpegSt)
    (h1 : ¬ off2 + 2 > size) (h2 : rd16be d off2 = segLen)
    (h3 : ¬ (segLen < 2 ∨ off2 + 2 + segLen - 2 > size))
    (hDB : mk ≠ 219) (hSOF : mk ≠ 192) (hDHT : mk ≠ 196) (hDRI : mk ≠ 221)
    (henc : (193 ≤ mk ∧ mk ≤ 207 ∧ mk ≠ 196 ∧ mk ≠ 200 ∧ mk ≠ 204) ∨ mk = 194) :
    jpegSeg d size mk off2 st = .error 31 := by
  rw [jpegSeg]
  rw [if_neg h1, h2, if_neg h3]
  rw [if_neg hDB, if_neg hSOF, if_neg hDHT, if_neg hDRI]
  rw [if_pos henc]
  rfl

def walkTrace_enc (m : Mem) (bd ip size off mk segLen : Nat) (d : List UInt8) (ro : Bool)
    (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < U64MAX) (hoff3 : off + 3 < U64MAX)
    (hoff4 : off + 4 < U64MAX) (hoffseg : off + 3 + segLen < U64MAX)
    (fuel : Nat) (hfuel : 0 < fuel) (st : JpegSt)
    (hlt : off + 1 < size) (hmark : byteAt d off = mk) (hmk255 : mk ≠ 255)
    (hmk217 : mk ≠ 217) (hmk218 : mk ≠ 218) (hnotTrunc : ¬ off + 3 > size)
    (hSegLen : rd16be d (off + 1) = segLen)
    (hnotBad : ¬ (segLen < 2 ∨ off + 3 + segLen - 2 > size))
    (hDB : mk ≠ 219) (hSOF : mk ≠ 192) (hDHT : mk ≠ 196) (hDRI : mk ≠ 221)
    (henc : (193 ≤ mk ∧ mk ≤ 207 ∧ mk ≠ 196 ∧ mk ≠ 200 ∧ mk ≠ 204) ∨ mk = 194) :
    WalkTrace bd ip size d ro m fuel off st 31 := by
  let sP : State := stateAfterPrologue bd ip size off m ro mk
  let sSeg : State := ⟨sP.locals.upd 6 (.int u16 segLen), m, false⟩
  let sDst : State := ⟨sSeg.locals.upd 3 (.int u64 (off + 3)), m, false⟩
  let sSdl : State := ⟨sDst.locals.upd 7 (.int u64 (segLen - 2)), m, false⟩
  dsimp [U64MAX] at hlen hoff3
  have hmk32 : mk < 4294967296 := by
    rw [← hmark]
    have := byteAt_lt d off
    omega
  have hseg16 : segLen < 65536 := by
    rw [← hSegLen]
    exact rd16be_lt d (off + 1)
  have hseg2 : 2 ≤ segLen := by omega
  have hoff3le : off + 3 ≤ d.length := by omega
  have hread : off + 1 + 2 ≤ d.length := by simpa [Nat.add_assoc] using hoff3le
  have hmemP : sP.mem bd = some d := by simpa [sP, stateAfterPrologue, is0] using hm
  have hl0P : sP.locals 0 = some (.ptr bd 0) := by rfl
  have hl1P : sP.locals 1 = some (.int u64 size) := by rfl
  have hl3P : sP.locals 3 = some (.int u64 (off + 1)) := by rfl
  have hEoi : ExS Gen.prog sP NANO.C.Proofs.wEoi .normal sP :=
    eoi_skip sP mk (by rfl) hmk32 hmk217
  have hSos : ExS Gen.prog sP wSosITE .normal sP :=
    sos_skip sP mk (by rfl) hmk32 hmk218
  have hTr : ExS Gen.prog sP NANO.C.Proofs.wTrunc .normal sP :=
    trunc_skip sP size (off + 1) (by rfl) (by rfl)
      (by simpa [Nat.add_assoc] using hoff3)
      (by simpa [Nat.add_assoc] using hnotTrunc)
  have hsetE : EvE Gen.prog sP (.call 3 [(.index (.var 0) (.var 3) 1)])
      (.int u16 segLen) := by
    have h := w_setseglen_ev sP bd (off + 1) d hmemP hread hlen hoff4 hl0P hl3P
    simpa [hSegLen] using h
  have hset6 : ExS Gen.prog sP NANO.C.Proofs.wSetSegLen .normal sSeg := by
    dsimp [NANO.C.Proofs.wSetSegLen, sSeg]
    exact ExS.set hsetE
  have hinc2E : EvE Gen.prog sSeg NANO.C.Proofs.wInc2Expr (.int u64 (off + 1 + 2)) :=
    NANO.C.Proofs.w_inc2_ev sSeg (off + 1) (by rfl) hoff4
  have hinc2 : ExS Gen.prog sSeg NANO.C.Proofs.wInc2 .normal sDst := by
    simpa [NANO.C.Proofs.wInc2, NANO.C.Proofs.wInc2Expr, sDst, sSeg, sP,
      stateAfterPrologue, is0, Nat.add_assoc] using (ExS.set hinc2E)
  have hbadSkip : ExS Gen.prog sDst NANO.C.Proofs.wBadLen .normal sDst :=
    badlen_skip_u16 sDst size segLen (off + 1) (by rfl)
      (by simpa [sDst, sSeg] using hl1P) (by rfl)
      (by simpa [Nat.add_assoc] using hoffseg) hseg16
      (by simpa [Nat.add_assoc] using hnotBad)
  have hsdlE : EvE Gen.prog sDst
      (.bin .sub (some u64) (.cast u64 (.var 6)) (.cast u64 (.const (.int u32 2))))
      (.int u64 (segLen - 2)) := w_setsdl_ev sDst segLen (by rfl) hseg2 hseg16
  have hsetsdl : ExS Gen.prog sDst NANO.C.Proofs.wSetSdl .normal sSdl := by
    dsimp [NANO.C.Proofs.wSetSdl, sSdl]
    exact ExS.set hsdlE
  have hEncStmt : ExS Gen.prog sSdl wEncITE (.ret (some (.int i32 31))) sSdl := by
    have he := w_enc_true sSdl mk (by rfl) hmk32 henc
    have hstmt : ExS Gen.prog sSdl NANO.C.Proofs.wEnc
        (.ret (some (.int i32 31))) sSdl :=
      ExS.ite he (truthy_boolVal true) (ExS.ret (EvE.const _))
    simpa [wEncITE] using hstmt
  have hdqtF : EvE Gen.prog sSdl NANO.C.Proofs.wDqtExpr (boolVal false) :=
    NANO.C.Proofs.w_marker_ev sSdl mk (by rfl) 219 hmk32 false (decide_eq_false hDB)
  have hsofF : EvE Gen.prog sSdl NANO.C.Proofs.wSofExpr (boolVal false) :=
    NANO.C.Proofs.w_marker_ev sSdl mk (by rfl) 192 hmk32 false (decide_eq_false hSOF)
  have hdhtF : EvE Gen.prog sSdl NANO.C.Proofs.wDhtExpr (boolVal false) :=
    NANO.C.Proofs.w_marker_ev sSdl mk (by rfl) 196 hmk32 false (decide_eq_false hDHT)
  have hdriF : EvE Gen.prog sSdl NANO.C.Proofs.wDriExpr (boolVal false) :=
    NANO.C.Proofs.w_marker_ev sSdl mk (by rfl) 221 hmk32 false (decide_eq_false hDRI)
  have hdispatch : ExS Gen.prog sSdl dispatchChain (.ret (some (.int i32 31))) sSdl := by
    dsimp [dispatchChain]
    exact ExS.ite hdqtF (truthy_boolVal false) (ExS.ite hsofF (truthy_boolVal false)
      (ExS.ite hdhtF (truthy_boolVal false) (ExS.ite hdriF (truthy_boolVal false) hEncStmt)))
  have htail : ExS Gen.prog sP walkTailStmt (.ret (some (.int i32 31))) sSdl := by
    rw [walkTailStmt_eq]
    exact ExS.seq hEoi (ExS.seq hSos (ExS.seq hTr
      (ExS.seq hset6 (ExS.seq hinc2 (ExS.seq hbadSkip
        (ExS.seq hsetsdl (ExS.seq_ret hdispatch)))))))
  refine WalkTrace.step 31 mk sSdl (.ret (some (.int i32 31))) hlt hmark hmk255 hfuel ?_ ?_ htail ?_ ?_ ?_ ?_
  · intro h; norm_num at h
  · intro h; norm_num at h
  · simp [sSdl, sDst, sSeg, sP]
  · rfl
  · exact Or.inr rfl
  · obtain ⟨n, hfeq, hloop⟩ :=
      jpegHeaderLoop_eq_jpegSeg fuel d size off mk st hfuel hlt hmark hmk255 hmk217 hmk218
    rw [hfeq] at hloop ⊢
    rw [hloop]
    rw [jpegSeg_enc d size mk (off + 1) segLen st
      (by simpa [Nat.add_assoc] using hnotTrunc) hSegLen
      (by simpa [Nat.add_assoc] using hnotBad) hDB hSOF hDHT hDRI henc]


theorem bin_u64_ne (n k : Nat) :
    evalBin .ne (some u64) (.int u64 n) (.int u64 k) = .ok (boolVal (decide (n ≠ k))) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr]

theorem w_sdl_ne_ev (s : State) (sdl : Nat)
    (hl7 : s.locals 7 = some (.int u64 sdl)) (b : Bool)
    (h : decide (sdl ≠ 2) = b) :
    EvE Gen.prog s (.bin .ne (some u64) (.var 7) (.cast u64 (.const (.int u32 2))))
      (boolVal b) := by
  have hc2 : EvE Gen.prog s (.cast u64 (.const (.int u32 2))) (.int u64 2) :=
    EvE.cast (EvE.const _) (u32_u64_cast 2 (by omega))
  have hne : EvE Gen.prog s
      (.bin .ne (some u64) (.var 7) (.cast u64 (.const (.int u32 2))))
      (boolVal (decide (sdl ≠ 2))) :=
    EvE.bin (EvE.var hl7) hc2 (by rw [bin_u64_ne])
  simpa [h] using hne

theorem jpegSeg_dri30 (d : List UInt8) (size mk off2 segLen : Nat) (st : JpegSt)
    (h1 : ¬ off2 + 2 > size) (h2 : rd16be d off2 = segLen)
    (h3 : ¬ (segLen < 2 ∨ off2 + 2 + segLen - 2 > size))
    (hDB : mk ≠ 219) (hSOF : mk ≠ 192) (hDHT : mk ≠ 196) (hDRI : mk = 221)
    (hsdlne : segLen - 2 ≠ 2) :
    jpegSeg d size mk off2 st = .error 30 := by
  rw [jpegSeg]
  rw [if_neg h1, h2, if_neg h3]
  rw [if_neg hDB, if_neg hSOF, if_neg hDHT, hDRI]
  rw [if_pos hsdlne]
  rfl

def walkTrace_dri30 (m : Mem) (bd ip size off mk segLen : Nat) (d : List UInt8) (ro : Bool)
    (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < U64MAX) (hoff3 : off + 3 < U64MAX)
    (hoff4 : off + 4 < U64MAX) (hoffseg : off + 3 + segLen < U64MAX)
    (fuel : Nat) (hfuel : 0 < fuel) (st : JpegSt)
    (hlt : off + 1 < size) (hmark : byteAt d off = mk) (hmk255 : mk ≠ 255)
    (hmk217 : mk ≠ 217) (hmk218 : mk ≠ 218) (hnotTrunc : ¬ off + 3 > size)
    (hSegLen : rd16be d (off + 1) = segLen)
    (hnotBad : ¬ (segLen < 2 ∨ off + 3 + segLen - 2 > size))
    (hDB : mk ≠ 219) (hSOF : mk ≠ 192) (hDHT : mk ≠ 196) (hmk221 : mk = 221)
    (hsdlne : segLen - 2 ≠ 2) :
    WalkTrace bd ip size d ro m fuel off st 30 := by
  let sP : State := stateAfterPrologue bd ip size off m ro mk
  let sSeg : State := ⟨sP.locals.upd 6 (.int u16 segLen), m, false⟩
  let sDst : State := ⟨sSeg.locals.upd 3 (.int u64 (off + 3)), m, false⟩
  let sSdl : State := ⟨sDst.locals.upd 7 (.int u64 (segLen - 2)), m, false⟩
  dsimp [U64MAX] at hlen hoff3
  have hmk32 : mk < 4294967296 := by
    rw [← hmark]
    have := byteAt_lt d off
    omega
  have hseg16 : segLen < 65536 := by
    rw [← hSegLen]
    exact rd16be_lt d (off + 1)
  have hseg2 : 2 ≤ segLen := by omega
  have hoff3le : off + 3 ≤ d.length := by omega
  have hread : off + 1 + 2 ≤ d.length := by simpa [Nat.add_assoc] using hoff3le
  have hmemP : sP.mem bd = some d := by simpa [sP, stateAfterPrologue, is0] using hm
  have hl0P : sP.locals 0 = some (.ptr bd 0) := by rfl
  have hl1P : sP.locals 1 = some (.int u64 size) := by rfl
  have hl3P : sP.locals 3 = some (.int u64 (off + 1)) := by rfl
  have hEoi : ExS Gen.prog sP NANO.C.Proofs.wEoi .normal sP :=
    eoi_skip sP mk (by rfl) hmk32 hmk217
  have hSos : ExS Gen.prog sP wSosITE .normal sP :=
    sos_skip sP mk (by rfl) hmk32 hmk218
  have hTr : ExS Gen.prog sP NANO.C.Proofs.wTrunc .normal sP :=
    trunc_skip sP size (off + 1) (by rfl) (by rfl)
      (by simpa [Nat.add_assoc] using hoff3)
      (by simpa [Nat.add_assoc] using hnotTrunc)
  have hsetE : EvE Gen.prog sP (.call 3 [(.index (.var 0) (.var 3) 1)])
      (.int u16 segLen) := by
    have h := w_setseglen_ev sP bd (off + 1) d hmemP hread hlen hoff4 hl0P hl3P
    simpa [hSegLen] using h
  have hset6 : ExS Gen.prog sP NANO.C.Proofs.wSetSegLen .normal sSeg := by
    dsimp [NANO.C.Proofs.wSetSegLen, sSeg]
    exact ExS.set hsetE
  have hinc2E : EvE Gen.prog sSeg NANO.C.Proofs.wInc2Expr (.int u64 (off + 1 + 2)) :=
    NANO.C.Proofs.w_inc2_ev sSeg (off + 1) (by rfl) hoff4
  have hinc2 : ExS Gen.prog sSeg NANO.C.Proofs.wInc2 .normal sDst := by
    simpa [NANO.C.Proofs.wInc2, NANO.C.Proofs.wInc2Expr, sDst, sSeg, sP,
      stateAfterPrologue, is0, Nat.add_assoc] using (ExS.set hinc2E)
  have hbadSkip : ExS Gen.prog sDst NANO.C.Proofs.wBadLen .normal sDst :=
    badlen_skip_u16 sDst size segLen (off + 1) (by rfl)
      (by simpa [sDst, sSeg] using hl1P) (by rfl)
      (by simpa [Nat.add_assoc] using hoffseg) hseg16
      (by simpa [Nat.add_assoc] using hnotBad)
  have hsdlE : EvE Gen.prog sDst
      (.bin .sub (some u64) (.cast u64 (.var 6)) (.cast u64 (.const (.int u32 2))))
      (.int u64 (segLen - 2)) := w_setsdl_ev sDst segLen (by rfl) hseg2 hseg16
  have hsetsdl : ExS Gen.prog sDst NANO.C.Proofs.wSetSdl .normal sSdl := by
    dsimp [NANO.C.Proofs.wSetSdl, sSdl]
    exact ExS.set hsdlE
  have hneE : EvE Gen.prog sSdl
      (.bin .ne (some u64) (.var 7) (.cast u64 (.const (.int u32 2))))
      (boolVal true) := w_sdl_ne_ev sSdl (segLen - 2) (by rfl) true (decide_eq_true hsdlne)
  have hDriStmt : ExS Gen.prog sSdl wDri (.ret (some (.int i32 30))) sSdl := by
    dsimp [wDri]
    exact ExS.seq_ret (ExS.ite hneE (truthy_boolVal true) (ExS.ret (EvE.const _)))
  have hdqtF : EvE Gen.prog sSdl NANO.C.Proofs.wDqtExpr (boolVal false) :=
    NANO.C.Proofs.w_marker_ev sSdl mk (by rfl) 219 hmk32 false (decide_eq_false hDB)
  have hsofF : EvE Gen.prog sSdl NANO.C.Proofs.wSofExpr (boolVal false) :=
    NANO.C.Proofs.w_marker_ev sSdl mk (by rfl) 192 hmk32 false (decide_eq_false hSOF)
  have hdhtF : EvE Gen.prog sSdl NANO.C.Proofs.wDhtExpr (boolVal false) :=
    NANO.C.Proofs.w_marker_ev sSdl mk (by rfl) 196 hmk32 false (decide_eq_false hDHT)
  have hdriT : EvE Gen.prog sSdl NANO.C.Proofs.wDriExpr (boolVal true) := by
    have h := NANO.C.Proofs.w_marker_ev sSdl mk (by rfl) 221 hmk32
      (decide (mk = 221)) rfl
    simpa [NANO.C.Proofs.wDriExpr, hmk221] using h
  have hdispatch : ExS Gen.prog sSdl dispatchChain (.ret (some (.int i32 30))) sSdl := by
    dsimp [dispatchChain]
    exact ExS.ite hdqtF (truthy_boolVal false) (ExS.ite hsofF (truthy_boolVal false)
      (ExS.ite hdhtF (truthy_boolVal false) (ExS.ite hdriT (truthy_boolVal true) hDriStmt)))
  have htail : ExS Gen.prog sP walkTailStmt (.ret (some (.int i32 30))) sSdl := by
    rw [walkTailStmt_eq]
    exact ExS.seq hEoi (ExS.seq hSos (ExS.seq hTr
      (ExS.seq hset6 (ExS.seq hinc2 (ExS.seq hbadSkip
        (ExS.seq hsetsdl (ExS.seq_ret hdispatch)))))))
  refine WalkTrace.step 30 mk sSdl (.ret (some (.int i32 30))) hlt hmark hmk255 hfuel ?_ ?_ htail ?_ ?_ ?_ ?_
  · intro h; norm_num at h
  · intro h; norm_num at h
  · simp [sSdl, sDst, sSeg, sP]
  · rfl
  · exact Or.inr rfl
  · obtain ⟨n, hfeq, hloop⟩ :=
      jpegHeaderLoop_eq_jpegSeg fuel d size off mk st hfuel hlt hmark hmk255 hmk217 hmk218
    rw [hfeq] at hloop ⊢
    rw [hloop]
    rw [jpegSeg_dri30 d size mk (off + 1) segLen st
      (by simpa [Nat.add_assoc] using hnotTrunc) hSegLen
      (by simpa [Nat.add_assoc] using hnotBad) hDB hSOF hDHT hmk221 hsdlne]


theorem dri_inline_stores_exs (s : State) (bd ip dstart restart : Nat) (d blk : List UInt8)
    (hm : s.mem bd = some d) (hip : s.mem ip = some blk) (hro : s.ro = false)
    (hl0 : s.locals 0 = some (.ptr bd 0)) (hl2 : s.locals 2 = some (.ptr ip 0))
    (hl3 : s.locals 3 = some (.int u64 dstart)) (hl7 : s.locals 7 = some (.int u64 2))
    (hread : dstart + 2 ≤ d.length) (hlen : d.length < U64MAX)
    (ho2 : dstart + 3 < U64MAX)
    (hblklen : blk.length = 3328) (hr16 : restart < 65536)
    (hval : rd16be d dstart = restart) :
    ∃ s', ExS Gen.prog s wDri .normal s' ∧
      s'.mem = s.mem.upd ip (jbrPatch (jbrPatch blk 16 (encodeLE 2 restart)) 3322 (encodeLE 1 1)) := by
  let blk1 := jbrPatch blk 16 (encodeLE 2 restart)
  let s1 : State := { s with mem := s.mem.upd ip blk1 }
  have hlen1 : blk1.length = 3328 := by
    simp [blk1, jbrPatch, hblklen, encodeLE_length]
  have hne : EvE Gen.prog s
      (.bin .ne (some u64) (.var 7) (.cast u64 (.const (.int u32 2)))) (boolVal false) :=
    w_sdl_ne_ev s 2 hl7 false (by norm_num)
  have hgate : ExS Gen.prog s
      (.ite (.bin .ne (some u64) (.var 7) (.cast u64 (.const (.int u32 2))))
        (.ret (some (.const (.int i32 30)))) .skip) .normal s :=
    ExS.ite hne (truthy_boolVal false) ExS.skip
  have hf16 : EvE Gen.prog s (.field (.var 2) 16) (.ptr ip 16) :=
    EvE.field (EvE.var hl2) (by simp [ptrAddN, hip, ite_eq_left_iff]; omega)
  have hcallE : EvE Gen.prog s (.call 3 [(.index (.var 0) (.var 3) 1)])
      (.int u16 restart) := by
    have h := w_setseglen_ev s bd dstart d hm hread hlen ho2 hl0 hl3
    simpa [hval] using h
  have hstore1 : ExS Gen.prog s
      (.store (.int ⟨16, false⟩) (.field (.var 2) 16)
        (.call 3 [(.index (.var 0) (.var 3) 1)])) .normal s1 := by
    dsimp [s1, blk1]
    exact ExS.store hf16 hcallE hro (by simpa using jhStoreU16 hip (by rw [hblklen]; omega) hr16)
  have hip1 : s1.mem ip = some blk1 := by simp [s1, hip]
  have hro1 : s1.ro = false := hro
  have hf3322 : EvE Gen.prog s1 (.field (.var 2) 3322) (.ptr ip 3322) :=
    EvE.field (EvE.var hl2) (by simp [ptrAddN, hip1, ite_eq_left_iff]; omega)
  have hconst1 : EvE Gen.prog s1 (.cast ⟨8, false⟩ (.const (.int i32 1))) (.int ⟨8, false⟩ 1) :=
    EvE.cast (EvE.const _) (by norm_num [evalCast, IntTy.modulus, IntTy.wrap, IntTy.toInt])
  have hstore2 : ExS Gen.prog s1
      (.store (.int ⟨8, false⟩) (.field (.var 2) 3322)
        (.cast ⟨8, false⟩ (.const (.int i32 1)))) .normal
      { s1 with mem := s1.mem.upd ip (jbrPatch blk1 3322 (encodeLE 1 1)) } := by
    exact ExS.store hf3322 hconst1 hro1
      (by simpa using jhStoreU8 hip1 (by rw [hlen1]; omega) (by omega : (1:Nat) < 256))
  refine ⟨{ s1 with mem := s1.mem.upd ip (jbrPatch blk1 3322 (encodeLE 1 1)) }, ?_, ?_⟩
  · dsimp [wDri]
    exact ExS.seq hgate (ExS.seq hstore1 hstore2)
  · simp [s1, blk1]


theorem jpegHeaderLoop_eq_sos (fuel : Nat) (d : List UInt8) (size off mk : Nat)
    (st : JpegSt) (hfuel : 0 < fuel) (hlt : off + 1 < size)
    (hmark : byteAt d off = mk) (hmk255 : mk ≠ 255) (hneoi : mk ≠ 217)
    (hso : mk = 218) :
    ∃ n, fuel = n + 1 ∧ jpegHeaderLoop fuel d size off st = jpegSOS d size (off + 1) st := by
  have hnotFF : ¬ (off < size ∧ byteAt d off = 255) := by
    intro h; exact hmk255 (by simpa [hmark] using h.2)
  cases fuel with
  | zero => omega
  | succ n =>
      refine ⟨n, rfl, ?_⟩
      have hofflt : off < size := by omega
      simp [jpegHeaderLoop, jpegSkipFF_of_not d size off (size + 1) hnotFF,
        hlt, hofflt, hmark, hneoi, hso]

noncomputable def walkTrace_sos (m : Mem) (bd ip size off mk code : Nat) (d : List UInt8) (ro : Bool)
    (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < U64MAX) (hoff3 : off + 3 < U64MAX)
    (fuel : Nat) (hfuel : 0 < fuel) (st : JpegSt)
    (hlt : off + 1 < size) (hmark : byteAt d off = mk) (hmk255 : mk ≠ 255)
    (hmk217 : mk ≠ 217) (hmk218 : mk = 218)
    (hcode32 : code ≠ 32)
    (hcallee : ∃ sF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .int u64 size, .ptr ip 0, .int u64 (off + 1)], m, false⟩
      Gen.ni_jpeg_header_sos.body (.ret (some (.int i32 code))) sF ∧
      sF.mem = m ∧ sF.ro = false)
    (hspec : jpegSOS d size (off + 1) st = .error code) :
    WalkTrace bd ip size d ro m fuel off st code := by
  let sP : State := stateAfterPrologue bd ip size off m ro mk
  have hmk32 : mk < 4294967296 := by
    rw [← hmark]
    have := byteAt_lt d off
    omega
  let sF : State := Classical.choose hcallee
  have hp := Classical.choose_spec hcallee
  rcases hp with ⟨hbody, hmemF, hroF⟩
  let sCall : State := ⟨sP.locals.upd 5 (.int i32 code), m, false⟩
  have hargs : EvArgs Gen.prog sP [(.var 0), (.var 1), (.var 2), (.var 3)]
      [.ptr bd 0, .int u64 size, .ptr ip 0, .int u64 (off + 1)] := by
    refine EvArgs.cons (EvE.var (by rfl : sP.locals 0 = some (.ptr bd 0)))
      (EvArgs.cons (EvE.var (by rfl : sP.locals 1 = some (.int u64 size)))
        (EvArgs.cons (EvE.var (by rfl : sP.locals 2 = some (.ptr ip 0)))
          (EvArgs.cons (EvE.var (by rfl : sP.locals 3 = some (.int u64 (off + 1)))) EvArgs.nil)))
  have hcall0 : ExS Gen.prog sP (.call (some 5) 52 [(.var 0), (.var 1), (.var 2), (.var 3)])
      .normal sCall := by
    have hb : ExS Gen.prog
        ⟨frameLocals Gen.ni_jpeg_header_sos.params
          [.ptr bd 0, .int u64 size, .ptr ip 0, .int u64 (off + 1)], sP.mem, sP.ro⟩
        Gen.ni_jpeg_header_sos.body (.ret (some (.int i32 code))) sF := by
      change ExS Gen.prog
        ⟨frameLocals [0, 1, 2, 3]
          [.ptr bd 0, .int u64 size, .ptr ip 0, .int u64 (off + 1)], m, false⟩
        Gen.ni_jpeg_header_sos.body (.ret (some (.int i32 code))) sF
      simpa [sP, stateAfterPrologue, is0] using hbody
    have hc := ExS.call_dst (d := 5) (s' := sF) (v := .int i32 code) hargs
      (show Gen.prog 52 = some Gen.ni_jpeg_header_sos from rfl)
      (show Gen.ni_jpeg_header_sos.params.length = 4 from rfl) hb
    rw [hmemF] at hc
    simpa [sCall, sP, stateAfterPrologue] using hc
  have hcallTail : ExS Gen.prog sP
      (.seq (.call (some 5) 52 [(.var 0), (.var 1), (.var 2), (.var 3)])
        (.ret (some (.var 5)))) (.ret (some (.int i32 code))) sCall :=
    ExS.seq hcall0 (ExS.ret (EvE.var (by rfl)))
  have hsoE : EvE Gen.prog sP NANO.C.Proofs.wSosExpr (boolVal true) := by
    have h := NANO.C.Proofs.w_marker_ev sP mk (by rfl) 218 hmk32
      (decide (mk = 218)) rfl
    simpa [NANO.C.Proofs.wSosExpr, hmk218] using h
  have hsoITE : ExS Gen.prog sP wSosITE (.ret (some (.int i32 code))) sCall := by
    dsimp [wSosITE]
    exact ExS.ite hsoE (truthy_boolVal true) hcallTail
  have hEoi : ExS Gen.prog sP NANO.C.Proofs.wEoi .normal sP :=
    eoi_skip sP mk (by rfl) hmk32 hmk217
  have htail : ExS Gen.prog sP walkTailStmt (.ret (some (.int i32 code))) sCall := by
    rw [walkTailStmt_eq]
    exact ExS.seq hEoi (ExS.seq_ret hsoITE)
  refine WalkTrace.step code mk sCall (.ret (some (.int i32 code)))
    hlt hmark hmk255 hfuel ?_ ?_ htail ?_ ?_ ?_ ?_
  · intro hkc
    exact (hcode32 hkc).elim
  · intro hkc
    exact (hcode32 hkc).elim
  · rfl
  · rfl
  · exact Or.inr rfl
  · obtain ⟨n, hfeq, hloop⟩ :=
      jpegHeaderLoop_eq_sos fuel d size off mk st hfuel hlt hmark hmk255 hmk217 hmk218
    rw [hfeq] at hloop ⊢
    rw [hloop]
    exact hspec


noncomputable def walkTrace_dqt (m : Mem) (bd ip size off mk segLen e : Nat) (d : List UInt8) (ro : Bool)
    (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < U64MAX) (hoff3 : off + 3 < U64MAX)
    (hoff4 : off + 4 < U64MAX) (hoffseg : off + 3 + segLen < U64MAX)
    (fuel : Nat) (hfuel : 0 < fuel) (st : JpegSt)
    (hlt : off + 1 < size) (hmark : byteAt d off = mk)
    (hnotTrunc : ¬ off + 3 > size) (hSegLen : rd16be d (off + 1) = segLen)
    (hnotBad : ¬ (segLen < 2 ∨ off + 3 + segLen - 2 > size))
    (hmkval : mk = 219)
    (he0 : e ≠ 0) (he31 : e < 2147483648) (he32 : e ≠ 32)
    (hcallee : ∃ sF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 (segLen - 2)], m, false⟩
      Gen.ni_jpeg_header_dqt.body (.ret (some (.int i32 e))) sF ∧ sF.mem = m ∧ sF.ro = false)
    (hspecSeg : jpegSeg d size mk (off + 1) st = .error e) :
    WalkTrace bd ip size d ro m fuel off st e := by
  let sP : State := stateAfterPrologue bd ip size off m ro mk
  let sSeg : State := ⟨sP.locals.upd 6 (.int u16 segLen), m, false⟩
  let sDst : State := ⟨sSeg.locals.upd 3 (.int u64 (off + 3)), m, false⟩
  let sSdl : State := ⟨sDst.locals.upd 7 (.int u64 (segLen - 2)), m, false⟩
  dsimp [U64MAX] at hlen hoff3
  have hmk32 : mk < 4294967296 := by
    rw [← hmark]
    have := byteAt_lt d off
    omega
  have hmk255 : mk ≠ 255 := by omega
  have hmk217 : mk ≠ 217 := by omega
  have hmk218 : mk ≠ 218 := by omega
  have hseg16 : segLen < 65536 := by
    rw [← hSegLen]
    exact rd16be_lt d (off + 1)
  have hseg2 : 2 ≤ segLen := by omega
  have hoff3le : off + 3 ≤ d.length := by omega
  have hread : off + 1 + 2 ≤ d.length := by simpa [Nat.add_assoc] using hoff3le
  have hmemP : sP.mem bd = some d := by simpa [sP, stateAfterPrologue, is0] using hm
  have hl0P : sP.locals 0 = some (.ptr bd 0) := by rfl
  have hl1P : sP.locals 1 = some (.int u64 size) := by rfl
  have hl3P : sP.locals 3 = some (.int u64 (off + 1)) := by rfl
  have hEoi : ExS Gen.prog sP NANO.C.Proofs.wEoi .normal sP :=
    eoi_skip sP mk (by rfl) hmk32 hmk217
  have hSos : ExS Gen.prog sP wSosITE .normal sP :=
    sos_skip sP mk (by rfl) hmk32 hmk218
  have hTr : ExS Gen.prog sP NANO.C.Proofs.wTrunc .normal sP :=
    trunc_skip sP size (off + 1) (by rfl) (by rfl)
      (by simpa [Nat.add_assoc] using hoff3)
      (by simpa [Nat.add_assoc] using hnotTrunc)
  have hsetE : EvE Gen.prog sP (.call 3 [(.index (.var 0) (.var 3) 1)])
      (.int u16 segLen) := by
    have h := w_setseglen_ev sP bd (off + 1) d hmemP hread hlen hoff4 hl0P hl3P
    simpa [hSegLen] using h
  have hset6 : ExS Gen.prog sP NANO.C.Proofs.wSetSegLen .normal sSeg := by
    dsimp [NANO.C.Proofs.wSetSegLen, sSeg]
    exact ExS.set hsetE
  have hinc2E : EvE Gen.prog sSeg NANO.C.Proofs.wInc2Expr (.int u64 (off + 1 + 2)) :=
    NANO.C.Proofs.w_inc2_ev sSeg (off + 1) (by rfl) hoff4
  have hinc2 : ExS Gen.prog sSeg NANO.C.Proofs.wInc2 .normal sDst := by
    simpa [NANO.C.Proofs.wInc2, NANO.C.Proofs.wInc2Expr, sDst, sSeg, sP,
      stateAfterPrologue, is0, Nat.add_assoc] using (ExS.set hinc2E)
  have hbadSkip : ExS Gen.prog sDst NANO.C.Proofs.wBadLen .normal sDst :=
    badlen_skip_u16 sDst size segLen (off + 1) (by rfl)
      (by simpa [sDst, sSeg] using hl1P) (by rfl)
      (by simpa [Nat.add_assoc] using hoffseg) hseg16
      (by simpa [Nat.add_assoc] using hnotBad)
  have hsdlE : EvE Gen.prog sDst
      (.bin .sub (some u64) (.cast u64 (.var 6)) (.cast u64 (.const (.int u32 2))))
      (.int u64 (segLen - 2)) := w_setsdl_ev sDst segLen (by rfl) hseg2 hseg16
  have hsetsdl : ExS Gen.prog sDst NANO.C.Proofs.wSetSdl .normal sSdl := by
    dsimp [NANO.C.Proofs.wSetSdl, sSdl]
    exact ExS.set hsdlE
  let sF : State := Classical.choose hcallee
  have hp := Classical.choose_spec hcallee
  rcases hp with ⟨hbody, hmemF, hroF⟩
  let sCall : State := ⟨sSdl.locals.upd 8 (.int i32 e), m, false⟩
  have hargs : EvArgs Gen.prog sSdl [(.var 0), (.var 2), (.var 3), (.var 7)]
      [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 (segLen - 2)] := by
    refine EvArgs.cons (EvE.var (by rfl : sSdl.locals 0 = some (.ptr bd 0)))
      (EvArgs.cons (EvE.var (by rfl : sSdl.locals 2 = some (.ptr ip 0)))
        (EvArgs.cons (EvE.var (by rfl : sSdl.locals 3 = some (.int u64 (off + 3))))
          (EvArgs.cons (EvE.var (by rfl : sSdl.locals 7 = some (.int u64 (segLen - 2)))) EvArgs.nil)))
  have hcall0 : ExS Gen.prog sSdl
      (.call (some 8) 49 [(.var 0), (.var 2), (.var 3), (.var 7)]) .normal sCall := by
    have hb : ExS Gen.prog
        ⟨frameLocals [0, 1, 2, 3]
          [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 (segLen - 2)], m, false⟩
        Gen.ni_jpeg_header_dqt.body (.ret (some (.int i32 e))) sF := by
      change ExS Gen.prog
        ⟨frameLocals [0, 1, 2, 3]
          [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 (segLen - 2)], m, false⟩
        Gen.ni_jpeg_header_dqt.body (.ret (some (.int i32 e))) sF
      simpa [sSdl, sDst, sSeg, sP, stateAfterPrologue, is0] using hbody
    have hc := ExS.call_dst (d := 8) (s' := sF) (v := .int i32 e) hargs
      (show Gen.prog 49 = some Gen.ni_jpeg_header_dqt from rfl)
      (show Gen.ni_jpeg_header_dqt.params.length = 4 from rfl) hb
    rw [hmemF] at hc
    simpa [sCall, sSdl, sDst, sSeg, sP, stateAfterPrologue] using hc
  have hrc : EvE Gen.prog sCall
      (.bin .ne (some i32) (.var 8) (.const (.int i32 0))) (boolVal true) :=
    w_rc_ne_ev sCall e (by rfl) he31 true (decide_eq_true he0)
  have hcallRet : ExS Gen.prog sSdl (.seq (.call (some 8) 49 [(.var 0), (.var 2), (.var 3), (.var 7)])
      (.ite (.bin .ne (some i32) (.var 8) (.const (.int i32 0)))
        (.ret (some (.var 8))) .skip))
      (.ret (some (.int i32 e))) sCall :=
    ExS.seq hcall0 (ExS.ite hrc (truthy_boolVal true) (ExS.ret (EvE.var (by rfl))))
  have hmarkerT : EvE Gen.prog sSdl NANO.C.Proofs.wDqtExpr (boolVal true) := by
    have h := NANO.C.Proofs.w_marker_ev sSdl mk (by rfl) 219 hmk32
      (decide (mk = 219)) rfl
    simpa [NANO.C.Proofs.wDqtExpr, hmkval] using h
  have hOther1 : EvE Gen.prog sSdl NANO.C.Proofs.wSofExpr (boolVal false) :=
    NANO.C.Proofs.w_marker_ev sSdl mk (by rfl) 192 hmk32 false (by rw [hmkval]; norm_num)
  have hOther2 : EvE Gen.prog sSdl NANO.C.Proofs.wDhtExpr (boolVal false) :=
    NANO.C.Proofs.w_marker_ev sSdl mk (by rfl) 196 hmk32 false (by rw [hmkval]; norm_num)
  have hOther3 : EvE Gen.prog sSdl NANO.C.Proofs.wDriExpr (boolVal false) :=
    NANO.C.Proofs.w_marker_ev sSdl mk (by rfl) 221 hmk32 false (by rw [hmkval]; norm_num)
  have hdispatch : ExS Gen.prog sSdl dispatchChain (.ret (some (.int i32 e))) sCall := by
    dsimp [dispatchChain]
    exact ExS.ite hmarkerT (truthy_boolVal true) hcallRet
  have htail : ExS Gen.prog sP walkTailStmt (.ret (some (.int i32 e))) sCall := by
    rw [walkTailStmt_eq]
    exact ExS.seq hEoi (ExS.seq hSos (ExS.seq hTr
      (ExS.seq hset6 (ExS.seq hinc2 (ExS.seq hbadSkip
        (ExS.seq hsetsdl (ExS.seq_ret hdispatch)))))))
  refine WalkTrace.step e mk sCall (.ret (some (.int i32 e)))
    hlt hmark hmk255 hfuel ?_ ?_ htail ?_ ?_ ?_ ?_
  · intro hke; exact (he32 hke).elim
  · intro hke; exact (he32 hke).elim
  · rfl
  · rfl
  · exact Or.inr rfl
  · obtain ⟨n, hfeq, hloop⟩ :=
      jpegHeaderLoop_eq_jpegSeg fuel d size off mk st hfuel hlt hmark hmk255 hmk217 hmk218
    rw [hfeq] at hloop ⊢
    rw [hloop]
    rw [hspecSeg]


noncomputable def walkTrace_sof (m : Mem) (bd ip size off mk segLen e : Nat) (d : List UInt8) (ro : Bool)
    (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < U64MAX) (hoff3 : off + 3 < U64MAX)
    (hoff4 : off + 4 < U64MAX) (hoffseg : off + 3 + segLen < U64MAX)
    (fuel : Nat) (hfuel : 0 < fuel) (st : JpegSt)
    (hlt : off + 1 < size) (hmark : byteAt d off = mk)
    (hnotTrunc : ¬ off + 3 > size) (hSegLen : rd16be d (off + 1) = segLen)
    (hnotBad : ¬ (segLen < 2 ∨ off + 3 + segLen - 2 > size))
    (hmkval : mk = 192)
    (he0 : e ≠ 0) (he31 : e < 2147483648) (he32 : e ≠ 32)
    (hcallee : ∃ sF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 (segLen - 2)], m, false⟩
      Gen.ni_jpeg_header_sof.body (.ret (some (.int i32 e))) sF ∧ sF.mem = m ∧ sF.ro = false)
    (hspecSeg : jpegSeg d size mk (off + 1) st = .error e) :
    WalkTrace bd ip size d ro m fuel off st e := by
  let sP : State := stateAfterPrologue bd ip size off m ro mk
  let sSeg : State := ⟨sP.locals.upd 6 (.int u16 segLen), m, false⟩
  let sDst : State := ⟨sSeg.locals.upd 3 (.int u64 (off + 3)), m, false⟩
  let sSdl : State := ⟨sDst.locals.upd 7 (.int u64 (segLen - 2)), m, false⟩
  dsimp [U64MAX] at hlen hoff3
  have hmk32 : mk < 4294967296 := by
    rw [← hmark]
    have := byteAt_lt d off
    omega
  have hmk255 : mk ≠ 255 := by omega
  have hmk217 : mk ≠ 217 := by omega
  have hmk218 : mk ≠ 218 := by omega
  have hseg16 : segLen < 65536 := by
    rw [← hSegLen]
    exact rd16be_lt d (off + 1)
  have hseg2 : 2 ≤ segLen := by omega
  have hoff3le : off + 3 ≤ d.length := by omega
  have hread : off + 1 + 2 ≤ d.length := by simpa [Nat.add_assoc] using hoff3le
  have hmemP : sP.mem bd = some d := by simpa [sP, stateAfterPrologue, is0] using hm
  have hl0P : sP.locals 0 = some (.ptr bd 0) := by rfl
  have hl1P : sP.locals 1 = some (.int u64 size) := by rfl
  have hl3P : sP.locals 3 = some (.int u64 (off + 1)) := by rfl
  have hEoi : ExS Gen.prog sP NANO.C.Proofs.wEoi .normal sP :=
    eoi_skip sP mk (by rfl) hmk32 hmk217
  have hSos : ExS Gen.prog sP wSosITE .normal sP :=
    sos_skip sP mk (by rfl) hmk32 hmk218
  have hTr : ExS Gen.prog sP NANO.C.Proofs.wTrunc .normal sP :=
    trunc_skip sP size (off + 1) (by rfl) (by rfl)
      (by simpa [Nat.add_assoc] using hoff3)
      (by simpa [Nat.add_assoc] using hnotTrunc)
  have hsetE : EvE Gen.prog sP (.call 3 [(.index (.var 0) (.var 3) 1)])
      (.int u16 segLen) := by
    have h := w_setseglen_ev sP bd (off + 1) d hmemP hread hlen hoff4 hl0P hl3P
    simpa [hSegLen] using h
  have hset6 : ExS Gen.prog sP NANO.C.Proofs.wSetSegLen .normal sSeg := by
    dsimp [NANO.C.Proofs.wSetSegLen, sSeg]
    exact ExS.set hsetE
  have hinc2E : EvE Gen.prog sSeg NANO.C.Proofs.wInc2Expr (.int u64 (off + 1 + 2)) :=
    NANO.C.Proofs.w_inc2_ev sSeg (off + 1) (by rfl) hoff4
  have hinc2 : ExS Gen.prog sSeg NANO.C.Proofs.wInc2 .normal sDst := by
    simpa [NANO.C.Proofs.wInc2, NANO.C.Proofs.wInc2Expr, sDst, sSeg, sP,
      stateAfterPrologue, is0, Nat.add_assoc] using (ExS.set hinc2E)
  have hbadSkip : ExS Gen.prog sDst NANO.C.Proofs.wBadLen .normal sDst :=
    badlen_skip_u16 sDst size segLen (off + 1) (by rfl)
      (by simpa [sDst, sSeg] using hl1P) (by rfl)
      (by simpa [Nat.add_assoc] using hoffseg) hseg16
      (by simpa [Nat.add_assoc] using hnotBad)
  have hsdlE : EvE Gen.prog sDst
      (.bin .sub (some u64) (.cast u64 (.var 6)) (.cast u64 (.const (.int u32 2))))
      (.int u64 (segLen - 2)) := w_setsdl_ev sDst segLen (by rfl) hseg2 hseg16
  have hsetsdl : ExS Gen.prog sDst NANO.C.Proofs.wSetSdl .normal sSdl := by
    dsimp [NANO.C.Proofs.wSetSdl, sSdl]
    exact ExS.set hsdlE
  let sF : State := Classical.choose hcallee
  have hp := Classical.choose_spec hcallee
  rcases hp with ⟨hbody, hmemF, hroF⟩
  let sCall : State := ⟨sSdl.locals.upd 8 (.int i32 e), m, false⟩
  have hargs : EvArgs Gen.prog sSdl [(.var 0), (.var 2), (.var 3), (.var 7)]
      [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 (segLen - 2)] := by
    refine EvArgs.cons (EvE.var (by rfl : sSdl.locals 0 = some (.ptr bd 0)))
      (EvArgs.cons (EvE.var (by rfl : sSdl.locals 2 = some (.ptr ip 0)))
        (EvArgs.cons (EvE.var (by rfl : sSdl.locals 3 = some (.int u64 (off + 3))))
          (EvArgs.cons (EvE.var (by rfl : sSdl.locals 7 = some (.int u64 (segLen - 2)))) EvArgs.nil)))
  have hcall0 : ExS Gen.prog sSdl
      (.call (some 8) 50 [(.var 0), (.var 2), (.var 3), (.var 7)]) .normal sCall := by
    have hb : ExS Gen.prog
        ⟨frameLocals [0, 1, 2, 3]
          [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 (segLen - 2)], m, false⟩
        Gen.ni_jpeg_header_sof.body (.ret (some (.int i32 e))) sF := by
      change ExS Gen.prog
        ⟨frameLocals [0, 1, 2, 3]
          [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 (segLen - 2)], m, false⟩
        Gen.ni_jpeg_header_sof.body (.ret (some (.int i32 e))) sF
      simpa [sSdl, sDst, sSeg, sP, stateAfterPrologue, is0] using hbody
    have hc := ExS.call_dst (d := 8) (s' := sF) (v := .int i32 e) hargs
      (show Gen.prog 50 = some Gen.ni_jpeg_header_sof from rfl)
      (show Gen.ni_jpeg_header_sof.params.length = 4 from rfl) hb
    rw [hmemF] at hc
    simpa [sCall, sSdl, sDst, sSeg, sP, stateAfterPrologue] using hc
  have hrc : EvE Gen.prog sCall
      (.bin .ne (some i32) (.var 8) (.const (.int i32 0))) (boolVal true) :=
    w_rc_ne_ev sCall e (by rfl) he31 true (decide_eq_true he0)
  have hcallRet : ExS Gen.prog sSdl (.seq (.call (some 8) 50 [(.var 0), (.var 2), (.var 3), (.var 7)])
      (.ite (.bin .ne (some i32) (.var 8) (.const (.int i32 0)))
        (.ret (some (.var 8))) .skip))
      (.ret (some (.int i32 e))) sCall :=
    ExS.seq hcall0 (ExS.ite hrc (truthy_boolVal true) (ExS.ret (EvE.var (by rfl))))
  have hmarkerT : EvE Gen.prog sSdl NANO.C.Proofs.wSofExpr (boolVal true) := by
    have h := NANO.C.Proofs.w_marker_ev sSdl mk (by rfl) 192 hmk32
      (decide (mk = 192)) rfl
    simpa [NANO.C.Proofs.wSofExpr, hmkval] using h
  have hOther1 : EvE Gen.prog sSdl NANO.C.Proofs.wDqtExpr (boolVal false) :=
    NANO.C.Proofs.w_marker_ev sSdl mk (by rfl) 219 hmk32 false (by rw [hmkval]; norm_num)
  have hOther2 : EvE Gen.prog sSdl NANO.C.Proofs.wDhtExpr (boolVal false) :=
    NANO.C.Proofs.w_marker_ev sSdl mk (by rfl) 196 hmk32 false (by rw [hmkval]; norm_num)
  have hOther3 : EvE Gen.prog sSdl NANO.C.Proofs.wDriExpr (boolVal false) :=
    NANO.C.Proofs.w_marker_ev sSdl mk (by rfl) 221 hmk32 false (by rw [hmkval]; norm_num)
  have hdispatch : ExS Gen.prog sSdl dispatchChain (.ret (some (.int i32 e))) sCall := by
    dsimp [dispatchChain]
    exact ExS.ite hOther1 (truthy_boolVal false)
      (ExS.ite hmarkerT (truthy_boolVal true) hcallRet)
  have htail : ExS Gen.prog sP walkTailStmt (.ret (some (.int i32 e))) sCall := by
    rw [walkTailStmt_eq]
    exact ExS.seq hEoi (ExS.seq hSos (ExS.seq hTr
      (ExS.seq hset6 (ExS.seq hinc2 (ExS.seq hbadSkip
        (ExS.seq hsetsdl (ExS.seq_ret hdispatch)))))))
  refine WalkTrace.step e mk sCall (.ret (some (.int i32 e)))
    hlt hmark hmk255 hfuel ?_ ?_ htail ?_ ?_ ?_ ?_
  · intro hke; exact (he32 hke).elim
  · intro hke; exact (he32 hke).elim
  · rfl
  · rfl
  · exact Or.inr rfl
  · obtain ⟨n, hfeq, hloop⟩ :=
      jpegHeaderLoop_eq_jpegSeg fuel d size off mk st hfuel hlt hmark hmk255 hmk217 hmk218
    rw [hfeq] at hloop ⊢
    rw [hloop]
    rw [hspecSeg]


noncomputable def walkTrace_dht (m : Mem) (bd ip size off mk segLen e : Nat) (d : List UInt8) (ro : Bool)
    (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < U64MAX) (hoff3 : off + 3 < U64MAX)
    (hoff4 : off + 4 < U64MAX) (hoffseg : off + 3 + segLen < U64MAX)
    (fuel : Nat) (hfuel : 0 < fuel) (st : JpegSt)
    (hlt : off + 1 < size) (hmark : byteAt d off = mk)
    (hnotTrunc : ¬ off + 3 > size) (hSegLen : rd16be d (off + 1) = segLen)
    (hnotBad : ¬ (segLen < 2 ∨ off + 3 + segLen - 2 > size))
    (hmkval : mk = 196)
    (he0 : e ≠ 0) (he31 : e < 2147483648) (he32 : e ≠ 32)
    (hcallee : ∃ sF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 (segLen - 2)], m, false⟩
      Gen.ni_jpeg_header_dht.body (.ret (some (.int i32 e))) sF ∧ sF.mem = m ∧ sF.ro = false)
    (hspecSeg : jpegSeg d size mk (off + 1) st = .error e) :
    WalkTrace bd ip size d ro m fuel off st e := by
  let sP : State := stateAfterPrologue bd ip size off m ro mk
  let sSeg : State := ⟨sP.locals.upd 6 (.int u16 segLen), m, false⟩
  let sDst : State := ⟨sSeg.locals.upd 3 (.int u64 (off + 3)), m, false⟩
  let sSdl : State := ⟨sDst.locals.upd 7 (.int u64 (segLen - 2)), m, false⟩
  dsimp [U64MAX] at hlen hoff3
  have hmk32 : mk < 4294967296 := by
    rw [← hmark]
    have := byteAt_lt d off
    omega
  have hmk255 : mk ≠ 255 := by omega
  have hmk217 : mk ≠ 217 := by omega
  have hmk218 : mk ≠ 218 := by omega
  have hseg16 : segLen < 65536 := by
    rw [← hSegLen]
    exact rd16be_lt d (off + 1)
  have hseg2 : 2 ≤ segLen := by omega
  have hoff3le : off + 3 ≤ d.length := by omega
  have hread : off + 1 + 2 ≤ d.length := by simpa [Nat.add_assoc] using hoff3le
  have hmemP : sP.mem bd = some d := by simpa [sP, stateAfterPrologue, is0] using hm
  have hl0P : sP.locals 0 = some (.ptr bd 0) := by rfl
  have hl1P : sP.locals 1 = some (.int u64 size) := by rfl
  have hl3P : sP.locals 3 = some (.int u64 (off + 1)) := by rfl
  have hEoi : ExS Gen.prog sP NANO.C.Proofs.wEoi .normal sP :=
    eoi_skip sP mk (by rfl) hmk32 hmk217
  have hSos : ExS Gen.prog sP wSosITE .normal sP :=
    sos_skip sP mk (by rfl) hmk32 hmk218
  have hTr : ExS Gen.prog sP NANO.C.Proofs.wTrunc .normal sP :=
    trunc_skip sP size (off + 1) (by rfl) (by rfl)
      (by simpa [Nat.add_assoc] using hoff3)
      (by simpa [Nat.add_assoc] using hnotTrunc)
  have hsetE : EvE Gen.prog sP (.call 3 [(.index (.var 0) (.var 3) 1)])
      (.int u16 segLen) := by
    have h := w_setseglen_ev sP bd (off + 1) d hmemP hread hlen hoff4 hl0P hl3P
    simpa [hSegLen] using h
  have hset6 : ExS Gen.prog sP NANO.C.Proofs.wSetSegLen .normal sSeg := by
    dsimp [NANO.C.Proofs.wSetSegLen, sSeg]
    exact ExS.set hsetE
  have hinc2E : EvE Gen.prog sSeg NANO.C.Proofs.wInc2Expr (.int u64 (off + 1 + 2)) :=
    NANO.C.Proofs.w_inc2_ev sSeg (off + 1) (by rfl) hoff4
  have hinc2 : ExS Gen.prog sSeg NANO.C.Proofs.wInc2 .normal sDst := by
    simpa [NANO.C.Proofs.wInc2, NANO.C.Proofs.wInc2Expr, sDst, sSeg, sP,
      stateAfterPrologue, is0, Nat.add_assoc] using (ExS.set hinc2E)
  have hbadSkip : ExS Gen.prog sDst NANO.C.Proofs.wBadLen .normal sDst :=
    badlen_skip_u16 sDst size segLen (off + 1) (by rfl)
      (by simpa [sDst, sSeg] using hl1P) (by rfl)
      (by simpa [Nat.add_assoc] using hoffseg) hseg16
      (by simpa [Nat.add_assoc] using hnotBad)
  have hsdlE : EvE Gen.prog sDst
      (.bin .sub (some u64) (.cast u64 (.var 6)) (.cast u64 (.const (.int u32 2))))
      (.int u64 (segLen - 2)) := w_setsdl_ev sDst segLen (by rfl) hseg2 hseg16
  have hsetsdl : ExS Gen.prog sDst NANO.C.Proofs.wSetSdl .normal sSdl := by
    dsimp [NANO.C.Proofs.wSetSdl, sSdl]
    exact ExS.set hsdlE
  let sF : State := Classical.choose hcallee
  have hp := Classical.choose_spec hcallee
  rcases hp with ⟨hbody, hmemF, hroF⟩
  let sCall : State := ⟨sSdl.locals.upd 8 (.int i32 e), m, false⟩
  have hargs : EvArgs Gen.prog sSdl [(.var 0), (.var 2), (.var 3), (.var 7)]
      [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 (segLen - 2)] := by
    refine EvArgs.cons (EvE.var (by rfl : sSdl.locals 0 = some (.ptr bd 0)))
      (EvArgs.cons (EvE.var (by rfl : sSdl.locals 2 = some (.ptr ip 0)))
        (EvArgs.cons (EvE.var (by rfl : sSdl.locals 3 = some (.int u64 (off + 3))))
          (EvArgs.cons (EvE.var (by rfl : sSdl.locals 7 = some (.int u64 (segLen - 2)))) EvArgs.nil)))
  have hcall0 : ExS Gen.prog sSdl
      (.call (some 8) 51 [(.var 0), (.var 2), (.var 3), (.var 7)]) .normal sCall := by
    have hb : ExS Gen.prog
        ⟨frameLocals [0, 1, 2, 3]
          [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 (segLen - 2)], m, false⟩
        Gen.ni_jpeg_header_dht.body (.ret (some (.int i32 e))) sF := by
      change ExS Gen.prog
        ⟨frameLocals [0, 1, 2, 3]
          [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 (segLen - 2)], m, false⟩
        Gen.ni_jpeg_header_dht.body (.ret (some (.int i32 e))) sF
      simpa [sSdl, sDst, sSeg, sP, stateAfterPrologue, is0] using hbody
    have hc := ExS.call_dst (d := 8) (s' := sF) (v := .int i32 e) hargs
      (show Gen.prog 51 = some Gen.ni_jpeg_header_dht from rfl)
      (show Gen.ni_jpeg_header_dht.params.length = 4 from rfl) hb
    rw [hmemF] at hc
    simpa [sCall, sSdl, sDst, sSeg, sP, stateAfterPrologue] using hc
  have hrc : EvE Gen.prog sCall
      (.bin .ne (some i32) (.var 8) (.const (.int i32 0))) (boolVal true) :=
    w_rc_ne_ev sCall e (by rfl) he31 true (decide_eq_true he0)
  have hcallRet : ExS Gen.prog sSdl (.seq (.call (some 8) 51 [(.var 0), (.var 2), (.var 3), (.var 7)])
      (.ite (.bin .ne (some i32) (.var 8) (.const (.int i32 0)))
        (.ret (some (.var 8))) .skip))
      (.ret (some (.int i32 e))) sCall :=
    ExS.seq hcall0 (ExS.ite hrc (truthy_boolVal true) (ExS.ret (EvE.var (by rfl))))
  have hmarkerT : EvE Gen.prog sSdl NANO.C.Proofs.wDhtExpr (boolVal true) := by
    have h := NANO.C.Proofs.w_marker_ev sSdl mk (by rfl) 196 hmk32
      (decide (mk = 196)) rfl
    simpa [NANO.C.Proofs.wDhtExpr, hmkval] using h
  have hOther1 : EvE Gen.prog sSdl NANO.C.Proofs.wDqtExpr (boolVal false) :=
    NANO.C.Proofs.w_marker_ev sSdl mk (by rfl) 219 hmk32 false (by rw [hmkval]; norm_num)
  have hOther2 : EvE Gen.prog sSdl NANO.C.Proofs.wSofExpr (boolVal false) :=
    NANO.C.Proofs.w_marker_ev sSdl mk (by rfl) 192 hmk32 false (by rw [hmkval]; norm_num)
  have hOther3 : EvE Gen.prog sSdl NANO.C.Proofs.wDriExpr (boolVal false) :=
    NANO.C.Proofs.w_marker_ev sSdl mk (by rfl) 221 hmk32 false (by rw [hmkval]; norm_num)
  have hdispatch : ExS Gen.prog sSdl dispatchChain (.ret (some (.int i32 e))) sCall := by
    dsimp [dispatchChain]
    exact ExS.ite hOther1 (truthy_boolVal false)
      (ExS.ite hOther2 (truthy_boolVal false)
        (ExS.ite hmarkerT (truthy_boolVal true) hcallRet))
  have htail : ExS Gen.prog sP walkTailStmt (.ret (some (.int i32 e))) sCall := by
    rw [walkTailStmt_eq]
    exact ExS.seq hEoi (ExS.seq hSos (ExS.seq hTr
      (ExS.seq hset6 (ExS.seq hinc2 (ExS.seq hbadSkip
        (ExS.seq hsetsdl (ExS.seq_ret hdispatch)))))))
  refine WalkTrace.step e mk sCall (.ret (some (.int i32 e)))
    hlt hmark hmk255 hfuel ?_ ?_ htail ?_ ?_ ?_ ?_
  · intro hke; exact (he32 hke).elim
  · intro hke; exact (he32 hke).elim
  · rfl
  · rfl
  · exact Or.inr rfl
  · obtain ⟨n, hfeq, hloop⟩ :=
      jpegHeaderLoop_eq_jpegSeg fuel d size off mk st hfuel hlt hmark hmk255 hmk217 hmk218
    rw [hfeq] at hloop ⊢
    rw [hloop]
    rw [hspecSeg]


theorem ni_jpeg_header_exs_of_trace (m : Mem) (bd ip size : Nat) (d : List UInt8)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < U64MAX) (code : Nat)
    (H : WalkTrace bd ip size d ro m (size + 1) 2 ({} : JpegSt) code)
    (hspecLoop : jpegHeaderLoop (size + 1) d size 2 {} = .error code)
    (hspec : jpegHeader size d = .error code)
    (hsize : 4 ≤ size) (hd0 : byteAt d 0 = 255) (hd1 : byteAt d 1 = 216) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, ro⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 code))) s' ∧
      s'.mem = m ∧ jpegHeader size d = .error code := by
  have hoff3 : 2 + 3 < U64MAX := by norm_num [U64MAX]
  obtain ⟨sL, o, hloop, hmF, hroF, ho, hspecL⟩ :=
    walk_loop_exs m bd ip size 2 d ro hro hm hsl hlen hoff3 ({} : JpegSt) (size + 1) code H
  have hwalk : ∃ sw, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, false⟩
      Gen.ni_jpeg_header_walk.body (.ret (some (.int i32 code))) sw ∧
      sw.mem = m ∧ sw.ro = false := by
    have hbody : ExS Gen.prog
        ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, false⟩
        Gen.ni_jpeg_header_walk.body (.ret (some (.int i32 code))) sL := by
      dsimp [Gen.ni_jpeg_header_walk]
      rcases ho with ho | ho
      · rcases ho with ⟨hoN, hc32⟩
        subst o
        rw [hc32]
        exact ExS.seq (ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 2 (by omega))))
          (ExS.seq (by simpa [is0, hro] using hloop) (ExS.ret (EvE.const _)))
      · subst o
        exact ExS.seq (ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 2 (by omega))))
          (ExS.seq_ret (by simpa [is0, hro] using hloop))
    exact ⟨sL, hbody, hmF, hroF⟩
  exact ni_jpeg_header_of_walk_exs m bd ip size d hm hsl hlen hsize hd0 hd1 code ro hro
    hwalk hspec

theorem ni_jpeg_header_exs_trunc (m : Mem) (bd ip size mk : Nat) (d : List UInt8)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < U64MAX) (hsize : 4 ≤ size) (hd0 : byteAt d 0 = 255) (hd1 : byteAt d 1 = 216)
    (hlt : 2 + 1 < size) (hmark : byteAt d 2 = mk)
    (hmk255 : mk ≠ 255) (hmk217 : mk ≠ 217) (hmk218 : mk ≠ 218) (htrunc : 2 + 3 > size)
    (hspecLoop : jpegHeaderLoop (size + 1) d size 2 {} = .error 2)
    (hspec : jpegHeader size d = .error 2) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, ro⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 2))) s' ∧
      s'.mem = m ∧ jpegHeader size d = .error 2 := by
  have H : WalkTrace bd ip size d ro m (size + 1) 2 ({} : JpegSt) 2 :=
    walkTrace_trunc m bd ip size 2 mk d ro hro hm hsl hlen (by norm_num [U64MAX])
      (size + 1) (by omega) ({} : JpegSt) hlt hmark hmk255 hmk217 hmk218 htrunc
  exact ni_jpeg_header_exs_of_trace m bd ip size d ro hro hm hsl hlen 2 H hspecLoop hspec hsize hd0 hd1


theorem ni_jpeg_header_exs_badlen (m : Mem) (bd ip size mk segLen : Nat) (d : List UInt8)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < U64MAX) (hsize : 4 ≤ size) (hd0 : byteAt d 0 = 255) (hd1 : byteAt d 1 = 216)
    (hlt : 2 + 1 < size) (hmark : byteAt d 2 = mk) (hmk255 : mk ≠ 255)
    (hmk217 : mk ≠ 217) (hmk218 : mk ≠ 218) (hnotTrunc : ¬ 2 + 3 > size)
    (hSegLen : rd16be d 3 = segLen)
    (hbad : segLen < 2 ∨ 2 + 3 + segLen - 2 > size)
    (hspecLoop : jpegHeaderLoop (size + 1) d size 2 {} = .error 3)
    (hspec : jpegHeader size d = .error 3) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, ro⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 3))) s' ∧
      s'.mem = m ∧ jpegHeader size d = .error 3 := by
  have hs16 : segLen < 65536 := by rw [← hSegLen]; exact rd16be_lt d 3
  have hoff4 : 2 + 4 < U64MAX := by norm_num [U64MAX]
  have hoffseg : 2 + 3 + segLen < U64MAX := by
    have hs' : segLen < U64MAX := by dsimp [U64MAX] at hs16 ⊢; omega
    dsimp [U64MAX] at hs' ⊢
    omega
  have H : WalkTrace bd ip size d ro m (size + 1) 2 ({} : JpegSt) 3 :=
    walkTrace_badlen m bd ip size 2 mk segLen d ro hro hm hsl hlen (by norm_num [U64MAX])
      hoff4 hoffseg (size + 1) (by omega) ({} : JpegSt) hlt hmark hmk255
      hmk217 hmk218 hnotTrunc hSegLen hbad
  exact ni_jpeg_header_exs_of_trace m bd ip size d ro hro hm hsl hlen 3 H hspecLoop hspec hsize hd0 hd1

/-! ### Callee witnesses obtained from the generated callee refinements -/

theorem dqt_callee_err (m : Mem) (bd ip off sdl e : Nat) (d blk : List UInt8)
    (hm : m bd = some d) (hdl : d.length < U64MAX)
    (hsdl64 : sdl + 65 < U64MAX) (hinst : off + sdl ≤ d.length)
    (hinfo : m ip = some blk) (hlenBlk : blk.length = 295) (hbdne : bd ≠ ip)
    (ro : Bool) (hro : ro = false) (he0 : e ≠ 0)
    (hspec : jpegDQT d sdl off ({} : JpegSt) = .error e) :
    ∃ sF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int u64 off, .int u64 sdl], m, ro⟩
      Gen.ni_jpeg_header_dqt.body (.ret (some (.int i32 e))) sF ∧ sF.ro = false := by
  let s0 : State := ⟨frameLocals [0, 1, 2, 3]
    [.ptr bd 0, .ptr ip 0, .int u64 off, .int u64 sdl], m, ro⟩
  obtain ⟨sF, o, blkF, hbody, hmemIp, hroF, hmemOther, hres⟩ :=
    ni_jpeg_header_dqt_exs m bd ip off sdl d blk hm hdl hsdl64 hinst hinfo hlenBlk
      hbdne ro hro
  have ho : o = .ret (some (.int i32 e)) := by
    rcases hres with ho0 | hoE
    · rcases ho0 with ⟨ho0, hok⟩
      exfalso
      rw [hspec] at hok
      rcases hok with ⟨_, hst⟩
      cases hst
    · rcases hoE with ⟨e', hoE, herr⟩
      rw [hspec] at herr
      cases herr
      exact hoE
  refine ⟨sF, ?_, hroF⟩
  rw [ho] at hbody
  exact hbody


theorem ni_jpeg_header_exs_enc (m : Mem) (bd ip size mk segLen : Nat) (d : List UInt8)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < U64MAX) (hsize : 4 ≤ size) (hd0 : byteAt d 0 = 255) (hd1 : byteAt d 1 = 216)
    (hlt : 2 + 1 < size) (hmark : byteAt d 2 = mk) (hmk255 : mk ≠ 255)
    (hmk217 : mk ≠ 217) (hmk218 : mk ≠ 218) (hnotTrunc : ¬ 2 + 3 > size)
    (hSegLen : rd16be d 3 = segLen)
    (hnotBad : ¬ (segLen < 2 ∨ 2 + 3 + segLen - 2 > size))
    (hDB : mk ≠ 219) (hSOF : mk ≠ 192) (hDHT : mk ≠ 196) (hDRI : mk ≠ 221)
    (henc : (193 ≤ mk ∧ mk ≤ 207 ∧ mk ≠ 196 ∧ mk ≠ 200 ∧ mk ≠ 204) ∨ mk = 194)
    (hspecLoop : jpegHeaderLoop (size + 1) d size 2 {} = .error 31)
    (hspec : jpegHeader size d = .error 31) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, ro⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 31))) s' ∧
      s'.mem = m ∧ jpegHeader size d = .error 31 := by
  have hs16 : segLen < 65536 := by rw [← hSegLen]; exact rd16be_lt d 3
  have hoff4 : 2 + 4 < U64MAX := by norm_num [U64MAX]
  have hoffseg : 2 + 3 + segLen < U64MAX := by
    have hs' : segLen < U64MAX := by dsimp [U64MAX] at hs16 ⊢; omega
    dsimp [U64MAX] at hs' ⊢
    omega
  have H : WalkTrace bd ip size d ro m (size + 1) 2 ({} : JpegSt) 31 :=
    walkTrace_enc m bd ip size 2 mk segLen d ro hro hm hsl hlen (by norm_num [U64MAX])
      hoff4 hoffseg (size + 1) (by omega) ({} : JpegSt) hlt hmark hmk255
      hmk217 hmk218 hnotTrunc hSegLen hnotBad hDB hSOF hDHT hDRI henc
  exact ni_jpeg_header_exs_of_trace m bd ip size d ro hro hm hsl hlen 31 H hspecLoop hspec hsize hd0 hd1

theorem ni_jpeg_header_exs_dri30 (m : Mem) (bd ip size mk segLen : Nat) (d : List UInt8)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < U64MAX) (hsize : 4 ≤ size) (hd0 : byteAt d 0 = 255) (hd1 : byteAt d 1 = 216)
    (hlt : 2 + 1 < size) (hmark : byteAt d 2 = mk) (hmk255 : mk ≠ 255)
    (hmk217 : mk ≠ 217) (hmk218 : mk ≠ 218) (hnotTrunc : ¬ 2 + 3 > size)
    (hSegLen : rd16be d 3 = segLen)
    (hnotBad : ¬ (segLen < 2 ∨ 2 + 3 + segLen - 2 > size))
    (hDB : mk ≠ 219) (hSOF : mk ≠ 192) (hDHT : mk ≠ 196) (hmk221 : mk = 221)
    (hsdlne : segLen - 2 ≠ 2)
    (hspecLoop : jpegHeaderLoop (size + 1) d size 2 {} = .error 30)
    (hspec : jpegHeader size d = .error 30) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, ro⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 30))) s' ∧
      s'.mem = m ∧ jpegHeader size d = .error 30 := by
  have hs16 : segLen < 65536 := by rw [← hSegLen]; exact rd16be_lt d 3
  have hoff4 : 2 + 4 < U64MAX := by norm_num [U64MAX]
  have hoffseg : 2 + 3 + segLen < U64MAX := by
    have hs' : segLen < U64MAX := by dsimp [U64MAX] at hs16 ⊢; omega
    dsimp [U64MAX] at hs' ⊢
    omega
  have H : WalkTrace bd ip size d ro m (size + 1) 2 ({} : JpegSt) 30 :=
    walkTrace_dri30 m bd ip size 2 mk segLen d ro hro hm hsl hlen (by norm_num [U64MAX])
      hoff4 hoffseg (size + 1) (by omega) ({} : JpegSt) hlt hmark hmk255
      hmk217 hmk218 hnotTrunc hSegLen hnotBad hDB hSOF hDHT hmk221 hsdlne
  exact ni_jpeg_header_exs_of_trace m bd ip size d ro hro hm hsl hlen 30 H hspecLoop hspec hsize hd0 hd1

end NANO.C.Proofs.Full
