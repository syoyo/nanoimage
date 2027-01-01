import NANO.C.Proofs.NiTgaLoadFields
import NANO.C.Proofs.NiTgaVerdict
import NANO.TgaGeometry
import NANO.C.Proofs.NiTgaHeaderExs
import NANO.C.Proofs.NiBmpLoop

/-!
  M4: the composed `ni_load_tga` refinement.

  The shell calls `ni_tga_header` (fid 21) to parse and describe the image
  into the info block, bails out on a non-zero header code, then calls
  `ni_tga_decode_into` (fid 23) to write the pixels. On success the settled
  pixel buffer equals `tgaPixels d h`, the TGA spec.
-/

open NANO NANO.C NANO.C.Proofs

namespace NANO.C.Proofs

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem tga_parsed (size : Nat) (d : List UInt8) (h : TgaInfo) (hdr : tgaHeader size d = .ok h) :
    0 < h.width ∧ h.width < 65536 ∧ 0 < h.height ∧ h.height < 65536 ∧
    h.dataOffset ≤ size ∧ h.dataOffset ≤ 273 ∧ h.rle < 256 ∧ h.rightOrigin < 256 ∧ h.topOrigin < 256 ∧
    h.outputSize = h.width*h.height*h.channels ∧
    (h.channels = 1 ∨ h.channels = 3 ∨ h.channels = 4) := by
  have w := rd16le_lt d 12
  have y := rd16le_lt d 14
  have idLen := byteAt_lt d 0
  unfold tgaHeader at hdr
  by_cases a : size < 18
  · rw [ite_eq_left a] at hdr; contradiction
  by_cases b : rd16le d 12 = 0 ∨ rd16le d 14 = 0
  · rw [ite_eq_right a] at hdr; simp only [ite_eq_left b, Except.bind, Bind.bind, pure, Except.pure] at hdr; contradiction
  by_cases c : byteAt d 1 ≠ 0
  · simp only [ite_eq_right a, ite_eq_right b, ite_eq_left c, Except.bind, Bind.bind, pure, Except.pure] at hdr; contradiction
  by_cases e : byteAt d 2 ≠ 2 ∧ byteAt d 2 ≠ 3 ∧ byteAt d 2 ≠ 10 ∧ byteAt d 2 ≠ 11
  · simp only [ite_eq_right a, ite_eq_right b, ite_eq_right c, ite_eq_left e, Except.bind, Bind.bind, pure, Except.pure] at hdr; contradiction
  simp only [ite_eq_right a, ite_eq_right b, ite_eq_right c, ite_eq_right e, Except.bind, Bind.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at hdr
  repeat' (split at hdr <;> try contradiction)
  all_goals cases hdr; simp <;> omega

theorem ni_tga_load_exs (m : Mem) (d : List UInt8) (bd : Nat) (hm : m bd = some d)
    (size : Nat) (hs : size = d.length) (hlen : d.length < 2 ^ 64)
    (obl : List UInt8) (hob : m 3 = some obl) (h32 : obl.length = 32)
    (out : List UInt8) (bo : Nat) (hoo : m bo = some out) (hcap64 : out.length < 2 ^ 64)
    (hbdo : bd ≠ bo) (h3o : 3 ≠ bo) (hb3 : 3 ≠ bd)
    (ro : Bool) (hro : ro = false)
    (h : TgaInfo) (hHdr : tgaHeader size d = .ok h)
    (hOut : out = tgaMaterialize h.outputSize []) :
    ∃ s',
      ExS Gen.prog
        ⟨frameLocals Gen.ni_tga_load_core.params
          [.ptr bd 0, .int ⟨64, false⟩ size, .ptr 3 0, .ptr bo 0, .int ⟨64, false⟩ out.length], m, ro⟩
        Gen.ni_tga_load_core.body
        (.ret (some (.int ⟨32, true⟩ (tgaStatus (tgaPixels d h))))) s' ∧
      ∀ p, tgaPixels d h = .ok p → s'.mem bo = some p := by
  obtain ⟨hwpos,w,hhpos,y,hd,start,hrle8,hro8,hto8,os,hc⟩ := tga_parsed size d h hHdr
  have hoff : h.dataOffset ≤ d.length := by omega
  have hdo64 : h.dataOffset < 2^64 := by omega
  have hw32 : h.width < 2^32 := by omega
  have hh32 : h.height < 2^32 := by omega
  have hch : h.channels < 256 := by omega
  have hcp : 0 < h.channels := by omega
  have hwh64 : h.width*h.height < 2^64 := by
    have := Nat.mul_le_mul (Nat.le_of_lt w) (Nat.le_of_lt y)
    omega
  have len : (tgaMaterialize h.outputSize []).length = h.width*h.height*h.channels := by
    simp [tgaMaterialize,os]
  have hwbf : ∀ q, q < h.width*h.height →
      tgaDstIndex h q + h.channels ≤ (tgaMaterialize h.outputSize []).length := by
    rw [len]
    exact fun q hq => tgaDstIndex_lt h q hwpos hhpos hq
  have hbnd : ∀ q, q < h.width*h.height → TgaPixelBounds h q := by
    intro q hq
    have row : q / h.width < h.height := (Nat.div_lt_iff_lt_mul hwpos).mpr (by rwa [Nat.mul_comm])
    have x := tgaDstX_lt h q hwpos
    have v := Nat.mul_le_mul_right h.width (tgaDstY_lt h q hhpos hq)
    rw [Nat.succ_mul, Nat.mul_comm h.height] at v
    have dst := hwbf q hq
    rw [tgaDstIndex_eq, ← hOut] at dst
    unfold TgaPixelBounds
    omega
  have hCode0 : tgaHeaderCode size d = 0 := by unfold tgaHeaderCode; rw [hHdr]
  let s : State :=
    ⟨frameLocals Gen.ni_tga_load_core.params
      ([.ptr bd 0, .int ⟨64, false⟩ size, .ptr 3 0, .ptr bo 0, .int ⟨64, false⟩ out.length] : List Val), m, ro⟩
  have truthy_false : truthy (boolVal false) = .ok false := truthy_boolVal false
  have h0 : s.locals 0 = some (.ptr bd 0) := rfl
  have h1 : s.locals 1 = some (.int ⟨64, false⟩ size) := rfl
  have h2 : s.locals 2 = some (.ptr 3 0) := rfl
  have h3 : s.locals 3 = some (.ptr bo 0) := rfl
  have h4 : s.locals 4 = some (.int ⟨64, false⟩ out.length) := rfl
  obtain ⟨sH, hHdrBody, hOther, hBlock⟩ :=
    ni_tga_header_exs m bd d hm size (Nat.le_of_eq hs) hlen obl hob h32 ro hro
  have hHdrArgs : EvArgs Gen.prog s [(.var 0), (.var 1), (.var 2)]
      [.ptr bd 0, .int ⟨64, false⟩ size, .ptr 3 0] :=
    EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.var h1) (EvArgs.cons (EvE.var h2) EvArgs.nil))
  have hHdrCall : ExS Gen.prog s (.call (some 5) 21 [(.var 0), (.var 1), (.var 2)]) .normal
      { s with mem := sH.mem, locals := s.locals.upd 5 (.int ⟨32, true⟩ (tgaHeaderCode size d)) } :=
    ExS.call_dst hHdrArgs (show Gen.prog 21 = some Gen.ni_tga_header from rfl)
      (show Gen.ni_tga_header.params.length = 3 from rfl) hHdrBody
  let s1 : State :=
    { s with mem := sH.mem, locals := s.locals.upd 5 (.int ⟨32, true⟩ (tgaHeaderCode size d)) }
  have h5_1 : s1.locals 5 = some (.int ⟨32, true⟩ 0) := by
    rw [show s1.locals = s.locals.upd 5 (.int ⟨32, true⟩ (tgaHeaderCode size d)) from rfl,
      Locals.upd_same, hCode0]
  have h0_1 : s1.locals 0 = some (.ptr bd 0) :=
    locals_upd_extract 5 (.int ⟨32, true⟩ (tgaHeaderCode size d)) 0 (by decide : ¬ (0 : Nat) = 5) h0
  have h1_1 : s1.locals 1 = some (.int ⟨64, false⟩ size) :=
    locals_upd_extract 5 (.int ⟨32, true⟩ (tgaHeaderCode size d)) 1 (by decide : ¬ (1 : Nat) = 5) h1
  have h2_1 : s1.locals 2 = some (.ptr 3 0) :=
    locals_upd_extract 5 (.int ⟨32, true⟩ (tgaHeaderCode size d)) 2 (by decide : ¬ (2 : Nat) = 5) h2
  have h3_1 : s1.locals 3 = some (.ptr bo 0) :=
    locals_upd_extract 5 (.int ⟨32, true⟩ (tgaHeaderCode size d)) 3 (by decide : ¬ (3 : Nat) = 5) h3
  have h4_1 : s1.locals 4 = some (.int ⟨64, false⟩ out.length) :=
    locals_upd_extract 5 (.int ⟨32, true⟩ (tgaHeaderCode size d)) 4 (by decide : ¬ (4 : Nat) = 5) h4
  have hCond : EvE Gen.prog s1
      (.bin .ne (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
    have e : EvE Gen.prog s1
        (.bin .ne (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0)))
        (boolVal (decide (IntTy.toInt ⟨32, true⟩ 0 ≠ IntTy.toInt ⟨32, true⟩ 0))) :=
      EvE.bin (EvE.var h5_1) (EvE.const _) (bin_i32_ne _ _)
    rw [show (decide (IntTy.toInt ⟨32, true⟩ 0 ≠ IntTy.toInt ⟨32, true⟩ 0)) = false from by decide] at e
    exact e
  have hIte : ExS Gen.prog s1
      (.ite (.bin .ne (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0)))
        (.ret (some (.var 5))) .skip) .normal s1 :=
    ExS.ite hCond truthy_false ExS.skip
  have hInfo3 : sH.mem 3 = some (tgaHeaderBlock obl h) := by
    have := hBlock
    rw [hHdr] at this
    simpa using this
  have hmD : s1.mem bd = some d := by
    rw [show s1.mem = sH.mem from rfl, hOther bd (Ne.symm hb3)]; exact hm
  have hobD : s1.mem bo = some out := by
    rw [show s1.mem = sH.mem from rfl, hOther bo (Ne.symm h3o)]; exact hoo
  have hmobD : s1.mem bo = some (tgaMaterialize h.outputSize []) := hOut ▸ hobD
  have h32b : (tgaHeaderBlock obl h).length = 32 := tgaHeaderBlock_length obl h h32
  have hl8 : load s1.mem (.int u8) (.ptr 3 24) = .ok (.int u8 h.channels) :=
    tgaHeaderBlock_load24 s1.mem obl h hInfo3 h32 hch
  have hl9 : load s1.mem (.int u8) (.ptr 3 25) = .ok (.int u8 h.rle) :=
    tgaHeaderBlock_load25 s1.mem obl h hInfo3 h32 hrle8
  have hl16 : load s1.mem (.int u32) (.ptr 3 16) = .ok (.int u32 h.width) :=
    tgaHeaderBlock_load16 s1.mem obl h hInfo3 h32 hw32
  have hl20 : load s1.mem (.int u32) (.ptr 3 20) = .ok (.int u32 h.height) :=
    tgaHeaderBlock_load20 s1.mem obl h hInfo3 h32 hh32
  have hl7 : load s1.mem (.int u64) (.ptr 3 8) = .ok (.int u64 h.dataOffset) :=
    tgaHeaderBlock_load8 s1.mem obl h hInfo3 h32 hdo64
  have hl26 : load s1.mem (.int u8) (.ptr 3 26) = .ok (.int u8 h.topOrigin) :=
    tgaHeaderBlock_load26 s1.mem obl h hInfo3 h32 hto8
  have hl27 : load s1.mem (.int u8) (.ptr 3 27) = .ok (.int u8 h.rightOrigin) :=
    tgaHeaderBlock_load27 s1.mem obl h hInfo3 h32 hro8
  have hDArgs : EvArgs Gen.prog s1 [(.var 0), (.var 1), (.var 2), (.var 3), (.var 4)]
      [.ptr bd 0, .int ⟨64, false⟩ size, .ptr 3 0, .ptr bo 0, .int ⟨64, false⟩ out.length] :=
    EvArgs.cons (EvE.var h0_1) (EvArgs.cons (EvE.var h1_1) (EvArgs.cons (EvE.var h2_1)
      (EvArgs.cons (EvE.var h3_1) (EvArgs.cons (EvE.var h4_1) EvArgs.nil))))
  obtain ⟨sD, hDecBody, hDecMem⟩ :=
    ni_tga_decode_into_result_exs s1.mem bd size bo out.length (tgaHeaderBlock obl h) d ro h
      hs hInfo3 h32b hmD hmobD hbdo (Ne.symm h3o) (Ne.symm hb3) hro
      hl8 hl9 hl16 hl20 hl7 hl26 hl27
      hch hcp hrle8 hlen hwh64 hw32 hh32 hwpos hhpos hro8 hto8
      (hOut ▸ hcap64) hbnd hwbf hoff (Nat.mul_le_mul (Nat.le_of_lt w) (Nat.le_of_lt y)) start hc
  have hDecCall : ExS Gen.prog s1
      (.call (some 5) 23 [(.var 0), (.var 1), (.var 2), (.var 3), (.var 4)]) .normal
      { s1 with mem := sD.mem, locals := s1.locals.upd 5 (.int i32 (tgaStatus (tgaPixels d h))) } :=
    ExS.call_dst hDArgs (show Gen.prog 23 = some Gen.ni_tga_decode_into from rfl)
      (show Gen.ni_tga_decode_into.params.length = 5 from rfl) hDecBody
  let s2 : State := { s1 with mem := sD.mem, locals := s1.locals.upd 5 (.int i32 (tgaStatus (tgaPixels d h))) }
  have hRet : ExS Gen.prog s2 (.ret (some (.var 5)))
      (.ret (some (.int i32 (tgaStatus (tgaPixels d h))))) s2 :=
    ExS.ret (EvE.var rfl)
  refine ⟨s2, ?_, hDecMem⟩
  have cap : out.length = h.outputSize := by simp [hOut,tgaMaterialize]
  have get : load s1.mem (.int u64) (.ptr 3 0) = .ok (.int u64 h.outputSize) := by
    rw [load_int_some _ _ _ _ _ hInfo3 (by rw [h32b]; decide)]
    change Res.ok (Val.int u64 (decodeLE (encodeLE 8 h.outputSize))) = _
    rw [decodeLE_enc8 _ (by omega)]
  have compare := EvE.bin (p := Gen.prog) (s := s1) (EvE.var h4_1)
    (EvE.load (EvE.field (EvE.var h2_1) (off := 0) (ptrAddN_ok hInfo3 (by omega))) get)
    (bin_u64_lt out.length h.outputSize)
  rw [decide_eq_false (by omega : ¬ out.length < h.outputSize)] at compare
  exact ExS.seq hHdrCall (ExS.seq hIte (ExS.seq
    (ExS.ite compare (truthy_boolVal false) ExS.skip) (ExS.seq hDecCall hRet)))


/-- Core status as a 32-bit word, including NI_ERR_OUT_TOO_SMALL (-3). -/
def tgaLoadResult (d : List UInt8) (cap : Nat) : Except Nat (List UInt8) :=
  match tgaHeader d.length d with
  | .error e => .error e
  | .ok h => if cap < h.outputSize then .error 4294967293 else tgaPixels d h

theorem ni_tga_load_total (m : Mem) (d : List UInt8) (bd : Nat) (hm : m bd = some d)
    (hlen : d.length < 2 ^ 64)
    (obl : List UInt8) (hob : m 3 = some obl) (h32 : obl.length = 32)
    (out : List UInt8) (bo : Nat) (hoo : m bo = some out) (hcap64 : out.length < 2 ^ 64)
    (hbdo : bd ≠ bo) (h3o : 3 ≠ bo) (hb3 : 3 ≠ bd)
    (storage : ∀ h, tgaHeader d.length d = .ok h → h.outputSize ≤ out.length →
      out = tgaMaterialize h.outputSize []) :
    ∃ s', ExS Gen.prog
        ⟨frameLocals Gen.ni_tga_load_core.params
          [.ptr bd 0, .int u64 d.length, .ptr 3 0, .ptr bo 0, .int u64 out.length], m, false⟩
        Gen.ni_tga_load_core.body
        (.ret (some (.int i32 (tgaStatus (tgaLoadResult d out.length))))) s' ∧
      ∀ p, tgaLoadResult d out.length = .ok p → s'.mem bo = some p := by
  let size := d.length
  have hs : size = d.length := rfl
  let ro := false
  have hro : ro = false := rfl
  let s : State :=
    ⟨frameLocals Gen.ni_tga_load_core.params
      ([.ptr bd 0, .int ⟨64, false⟩ size, .ptr 3 0, .ptr bo 0, .int ⟨64, false⟩ out.length] : List Val), m, ro⟩
  have truthy_false : truthy (boolVal false) = .ok false := truthy_boolVal false
  have h0 : s.locals 0 = some (.ptr bd 0) := rfl
  have h1 : s.locals 1 = some (.int ⟨64, false⟩ size) := rfl
  have h2 : s.locals 2 = some (.ptr 3 0) := rfl
  have h3 : s.locals 3 = some (.ptr bo 0) := rfl
  have h4 : s.locals 4 = some (.int ⟨64, false⟩ out.length) := rfl
  obtain ⟨sH, hHdrBody, hOther, hBlock⟩ :=
    ni_tga_header_exs m bd d hm size (Nat.le_of_eq hs) hlen obl hob h32 ro hro
  have hHdrArgs : EvArgs Gen.prog s [(.var 0), (.var 1), (.var 2)]
      [.ptr bd 0, .int ⟨64, false⟩ size, .ptr 3 0] :=
    EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.var h1) (EvArgs.cons (EvE.var h2) EvArgs.nil))
  have hHdrCall : ExS Gen.prog s (.call (some 5) 21 [(.var 0), (.var 1), (.var 2)]) .normal
      { s with mem := sH.mem, locals := s.locals.upd 5 (.int ⟨32, true⟩ (tgaHeaderCode size d)) } :=
    ExS.call_dst hHdrArgs (show Gen.prog 21 = some Gen.ni_tga_header from rfl)
      (show Gen.ni_tga_header.params.length = 3 from rfl) hHdrBody
  let s1 : State :=
    { s with mem := sH.mem, locals := s.locals.upd 5 (.int ⟨32, true⟩ (tgaHeaderCode size d)) }

  unfold tgaLoadResult
  cases hHdr : tgaHeader d.length d with
  | error e =>
    have bounds : 0 < e ∧ e ≤ 7 := by
      change tgaHeader size d = .error e at hHdr
      unfold tgaHeader at hHdr
      by_cases a : size < 18
      · rw [ite_eq_left a] at hHdr; cases hHdr; decide
      by_cases b : rd16le d 12 = 0 ∨ rd16le d 14 = 0
      · rw [ite_eq_right a] at hHdr; simp only [ite_eq_left b, Except.bind, Bind.bind, pure, Except.pure] at hHdr; cases hHdr; decide
      by_cases c : byteAt d 1 ≠ 0
      · simp only [ite_eq_right a, ite_eq_right b, ite_eq_left c, Except.bind, Bind.bind, pure, Except.pure] at hHdr; cases hHdr; decide
      by_cases e : byteAt d 2 ≠ 2 ∧ byteAt d 2 ≠ 3 ∧ byteAt d 2 ≠ 10 ∧ byteAt d 2 ≠ 11
      · simp only [ite_eq_right a, ite_eq_right b, ite_eq_right c, ite_eq_left e, Except.bind, Bind.bind, pure, Except.pure] at hHdr; cases hHdr; decide
      simp only [ite_eq_right a, ite_eq_right b, ite_eq_right c, ite_eq_right e, Except.bind, Bind.bind, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw] at hHdr
      repeat' (split at hHdr <;> try contradiction)
      all_goals cases hHdr <;> decide
    have hc : tgaHeaderCode size d = e := by unfold tgaHeaderCode size; rw [hHdr]
    have loc : s1.locals 5 = some (.int i32 e) := by rw [← hc]; rfl
    have cond := EvE.bin (p := Gen.prog) (s := s1) (EvE.var loc) (EvE.const _) (bin_i32_ne e 0)
    have nz : IntTy.toInt i32 e ≠ IntTy.toInt i32 0 := by
      rw [toInt_i32_small (show e < 2147483648 by omega), toInt_i32_small (by decide : 0 < 2147483648)]
      omega
    rw [decide_eq_true nz] at cond
    refine ⟨s1, ?_, by intro p eq; contradiction⟩
    exact ExS.seq hHdrCall (ExS.seq_ret (ExS.ite cond (truthy_boolVal true)
      (ExS.ret (EvE.var loc))))
  | ok h =>
    simp only
    split
    case isFalse notShort =>
      exact ni_tga_load_exs m d bd hm d.length rfl hlen obl hob h32 out bo hoo hcap64
        hbdo h3o hb3 false rfl h hHdr (storage h hHdr (by omega))
    rename_i short
    have hCode0 : tgaHeaderCode size d = 0 := by unfold tgaHeaderCode size; rw [hHdr]
    change tgaHeader size d = .ok h at hHdr
    have h5_1 : s1.locals 5 = some (.int ⟨32, true⟩ 0) := by
      rw [show s1.locals = s.locals.upd 5 (.int ⟨32, true⟩ (tgaHeaderCode size d)) from rfl,
        Locals.upd_same, hCode0]
    have h0_1 : s1.locals 0 = some (.ptr bd 0) :=
      locals_upd_extract 5 (.int ⟨32, true⟩ (tgaHeaderCode size d)) 0 (by decide : ¬ (0 : Nat) = 5) h0
    have h1_1 : s1.locals 1 = some (.int ⟨64, false⟩ size) :=
      locals_upd_extract 5 (.int ⟨32, true⟩ (tgaHeaderCode size d)) 1 (by decide : ¬ (1 : Nat) = 5) h1
    have h2_1 : s1.locals 2 = some (.ptr 3 0) :=
      locals_upd_extract 5 (.int ⟨32, true⟩ (tgaHeaderCode size d)) 2 (by decide : ¬ (2 : Nat) = 5) h2
    have h3_1 : s1.locals 3 = some (.ptr bo 0) :=
      locals_upd_extract 5 (.int ⟨32, true⟩ (tgaHeaderCode size d)) 3 (by decide : ¬ (3 : Nat) = 5) h3
    have h4_1 : s1.locals 4 = some (.int ⟨64, false⟩ out.length) :=
      locals_upd_extract 5 (.int ⟨32, true⟩ (tgaHeaderCode size d)) 4 (by decide : ¬ (4 : Nat) = 5) h4
    have hCond : EvE Gen.prog s1
        (.bin .ne (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
      have e : EvE Gen.prog s1
          (.bin .ne (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0)))
          (boolVal (decide (IntTy.toInt ⟨32, true⟩ 0 ≠ IntTy.toInt ⟨32, true⟩ 0))) :=
        EvE.bin (EvE.var h5_1) (EvE.const _) (bin_i32_ne _ _)
      rw [show (decide (IntTy.toInt ⟨32, true⟩ 0 ≠ IntTy.toInt ⟨32, true⟩ 0)) = false from by decide] at e
      exact e
    have hIte : ExS Gen.prog s1
        (.ite (.bin .ne (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0)))
          (.ret (some (.var 5))) .skip) .normal s1 :=
      ExS.ite hCond truthy_false ExS.skip
    have hInfo3 : sH.mem 3 = some (tgaHeaderBlock obl h) := by
      have := hBlock
      rw [hHdr] at this
      simpa using this

    have h32b := tgaHeaderBlock_length obl h h32
    have bound : h.outputSize < 2^64 := by
      obtain ⟨_,w,_,y,_,_,_,_,_,os,ch⟩ := tga_parsed size d h hHdr
      have := Nat.mul_le_mul (Nat.le_of_lt w) (Nat.le_of_lt y)
      rcases ch with eq|eq|eq <;> rw [os,eq] <;> omega
    have get : load s1.mem (.int u64) (.ptr 3 0) = .ok (.int u64 h.outputSize) := by
      rw [load_int_some _ _ _ _ _ hInfo3 (by rw [h32b]; decide)]
      change Res.ok (Val.int u64 (decodeLE (encodeLE 8 h.outputSize))) = _
      rw [decodeLE_enc8 _ (by omega)]
    have compare := EvE.bin (p := Gen.prog) (s := s1) (EvE.var h4_1)
      (EvE.load (EvE.field (EvE.var h2_1) (off := 0) (ptrAddN_ok hInfo3 (by omega))) get)
      (bin_u64_lt out.length h.outputSize)

    rw [decide_eq_true short] at compare
    refine ⟨s1, ?_, by intro p eq; contradiction⟩
    exact ExS.seq hHdrCall (ExS.seq hIte (ExS.seq_ret
      (ExS.ite compare (truthy_boolVal true)
        (ExS.ret (EvE.un (EvE.const _) (by rfl))))))

end NANO.C.Proofs
