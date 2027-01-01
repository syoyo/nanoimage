import NANO.C.Proofs.NiBmpLoad

namespace NANO.C.Proofs
open NANO NANO.C

set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def BmpStages (size : Nat) (d : List UInt8) : Prop :=
  sigOk size d = true ∧ layoutOk size d = true ∧ bmpGeometryCode d = 0 ∧
  bmpOutputArithCode (rd32le d 18) ((NANO.toInt32 (rd32le d 22)).natAbs) (rd16le d 28)
    (if rd16le d 28 = 32 then 4 else 3) (rd32le d 10) size = 0 ∧
  bmpOutputPaletteCode (rd16le d 28) (rd32le d 46) (rd32le d 14) (rd32le d 10) = 0

theorem bmp_header_cases (size : Nat) (d : List UInt8) :
    BmpStages size d ∨ (bmpHeaderCode size d ≠ 0 ∧ bmpHeaderCode size d ≤ 10) := by
  by_cases hSig : sigOk size d = true
  case neg =>
    have eq := bmpHeaderCode_one_of_not_sigOk size d (by cases h : sigOk size d <;> simp_all)
    exact Or.inr (by omega)
  by_cases hLayout : layoutOk size d = true
  case neg =>
    have eq := bmpHeaderCode_two_of_not_layoutOk size d hSig (by cases h : layoutOk size d <;> simp_all)
    exact Or.inr (by omega)
  by_cases hG0 : bmpGeometryCode d = 0
  case neg =>
    have hG' := hG0
    have hbvG : bmpHeaderCode size d = bmpGeometryCode d := by
      unfold bmpHeaderCode
      have hSigOk : bmpSigGate size d = .ok () := bmpSigGate_ok_of_sigOk size d hSig
      have hLayOk : bmpLayoutGate size d = .ok () := bmpLayoutGate_ok_of_layoutOk size d hLayout
      have hGeo : bmpGeometryStage size d = .error (bmpGeometryCode d) :=
        bmpGeometryStage_eq_of_ne_zero size d hG'
      unfold bmpHeader
      rw [hSigOk]
      simp only [bind_ok_of_ok]
      rw [hLayOk]
      simp only [bind_ok_of_ok]
      rw [hGeo]
      simp only [bind_error_of_error_l]
    have := bmpGeometryCode_bound d
    exact Or.inr (by omega)
  have hHb : (NANO.toInt32 (rd32le d 22)).natAbs ≤ 2147483648 := height_bound_of_geomOk d hG0
  have hWle : rd32le d 18 ≤ 2147483647 := by
    by_cases hge : rd32le d 18 ≥ 2147483648
    · have he : NANO.toInt32 (rd32le d 18) ≤ -1 := by
        simp [NANO.toInt32, hge]
        have hmax : rd32le d 18 ≤ 4294967295 := by have := rd32_lt d 18; omega
        omega
      have h3 : bmpGeometryCode d = 3 := by
        unfold bmpGeometryCode
        rw [ite_eq_left (Or.inl (by omega))]
      rw [h3] at hG0
      exact absurd hG0 (by decide)
    · omega
  have hBl : rd16le d 28 ≤ 32 := by
    have hbs := rd16le28_in_set_of_geomOk d hG0
    cases hbs with
    | inl h8 => omega
    | inr h => cases h with
      | inl h24 => omega
      | inr h32 => omega
  have hCh : (if rd16le d 28 = 32 then 4 else 3) ≤ 4 := channels_le_4 (rd16le d 28)
  have hU := @arithCode_unfold (rd32le d 18) ((NANO.toInt32 (rd32le d 22)).natAbs) (rd16le d 28) (if rd16le d 28 = 32 then 4 else 3) (rd32le d 10) size hWle hBl hCh hHb
  by_cases trunc : rd32le d 10 > sizeMax - bmpRowStride (rd32le d 18) (rd16le d 28) * (NANO.toInt32 (rd32le d 22)).natAbs ∨
      rd32le d 10 + bmpRowStride (rd32le d 18) (rd16le d 28) * (NANO.toInt32 (rd32le d 22)).natAbs > size
  · have eq := bmpHeaderCode_nine_of_trunc size d hSig hLayout hG0 trunc
    exact Or.inr (by omega)
  rw [ite_eq_right trunc] at hU
  have hp := paletteCode_unfold (rd16le d 28) (rd32le d 46) (rd32le d 14) (rd32le d 10)
  split at hp
  · rename_i indexed
    let count := if rd32le d 46 = 0 then 256 else rd32le d 46
    by_cases bad : count = 0 ∨ count > 256 ∨ 14 + rd32le d 14 + count * 4 > rd32le d 10
    ·
      have eq := bmpHeaderCode_ten_of_palette size d hSig hLayout hG0 trunc indexed bad
      exact Or.inr (by omega)
    · rw [ite_eq_right bad] at hp
      exact Or.inl ⟨hSig,hLayout,hG0,hU,hp⟩
  · exact Or.inl ⟨hSig,hLayout,hG0,hU,hp⟩

def bmpLoadStatus (d : List UInt8) (cap : Nat) : Nat :=
  if bmpHeaderCode d.length d = 0 then bmpDecodeStatus d (bmpHeaderInfoOf d) cap
  else bmpHeaderCode d.length d

/-- No lower bound on input length and no assumed parse or pixel verdict. -/
theorem ni_bmp_load_total (m : Mem) (d : List UInt8) (bd : Nat) (hm : m bd = some d)
    (hlen : d.length < 2 ^ 64)
    (obl : List UInt8) (hob : m 3 = some obl) (h48 : obl.length = 48)
    (out : List UInt8) (bo : Nat) (hoo : m bo = some out) (hcap64 : out.length < 2 ^ 64)
    (hbdo : bd ≠ bo) (h3o : 3 ≠ bo) (hb3 : 3 ≠ bd)
    (ro : Bool) (hro : ro = false) :
    ∃ s', ExS Gen.prog
        ⟨frameLocals Gen.ni_bmp_load_core.params
          [.ptr bd 0, .int ⟨64, false⟩ d.length, .ptr 3 0, .ptr bo 0, .int ⟨64, false⟩ out.length], m, ro⟩
        Gen.ni_bmp_load_core.body
        (.ret (some (.int i32 (bmpLoadStatus d out.length)))) s' ∧
      (bmpLoadStatus d out.length = 0 →
        s'.mem bo = some (bmpRowsBytes d (bmpHeaderInfoOf d) (bmpHeaderInfoOf d).height ++
          out.drop ((bmpHeaderInfoOf d).height * bmpRowSize (bmpHeaderInfoOf d)))) := by
  rcases bmp_header_cases d.length d with ⟨sig,lay,geo,arith,pal⟩ | ⟨ne,le⟩
  · have hd : 54 ≤ d.length := by
      simp only [sigOk, Bool.and_eq_true, decide_eq_true_eq] at sig
      exact sig.1.1
    obtain ⟨t,run,mem,header⟩ := ni_bmp_load_exs m d bd hm hd hlen obl hob h48 out bo hoo
      hcap64 hbdo h3o hb3 ro hro sig lay geo arith pal
    have eq : bmpHeaderCode d.length d = 0 := by unfold bmpHeaderCode; rw [header]
    unfold bmpLoadStatus
    rw [ite_eq_left eq]
    exact ⟨t,run,mem⟩
  unfold bmpLoadStatus
  rw [ite_eq_right ne]
  let s : State :=
    ⟨frameLocals Gen.ni_bmp_load_core.params
      ([.ptr bd 0, .int ⟨64, false⟩ d.length, .ptr 3 0, .ptr bo 0, .int ⟨64, false⟩ out.length] : List Val), m, ro⟩
  have truthy_false : truthy (boolVal false) = .ok false := truthy_boolVal false
  have h0 : s.locals 0 = some (.ptr bd 0) := rfl
  have h1 : s.locals 1 = some (.int ⟨64, false⟩ d.length) := rfl
  have h2 : s.locals 2 = some (.ptr 3 0) := rfl
  have h3 : s.locals 3 = some (.ptr bo 0) := rfl
  have h4 : s.locals 4 = some (.int ⟨64, false⟩ out.length) := rfl
  -- the header call
  obtain ⟨sH, hHdrBody, hHdrExp⟩ :=
    ni_bmp_header_exs m bd d hm d.length (Nat.le_refl _) hlen obl hob h48 ro hro
  have hHdrArgs : EvArgs Gen.prog s [(.var 0), (.var 1), (.var 2)]
      [.ptr bd 0, .int ⟨64, false⟩ d.length, .ptr 3 0] :=
    EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.var h1) (EvArgs.cons (EvE.var h2) EvArgs.nil))
  have hHdrCall : ExS Gen.prog s (.call (some 5) 15 [(.var 0), (.var 1), (.var 2)]) .normal
      { s with mem := sH.mem, locals := s.locals.upd 5 (.int ⟨32, true⟩ (bmpHeaderCode d.length d)) } :=
    ExS.call_dst hHdrArgs (show Gen.prog 15 = some Gen.ni_bmp_header from rfl)
      (show Gen.ni_bmp_header.params.length = 3 from rfl) hHdrBody
  let s1 : State :=
    { s with mem := sH.mem, locals := s.locals.upd 5 (.int ⟨32, true⟩ (bmpHeaderCode d.length d)) }
  let e := bmpHeaderCode d.length d
  have loc : s1.locals 5 = some (.int i32 e) := rfl
  have cond := EvE.bin (p := Gen.prog) (s := s1) (EvE.var loc) (EvE.const _) (bin_i32_ne e 0)
  have nz : IntTy.toInt i32 e ≠ IntTy.toInt i32 0 := by
    rw [toInt_i32_small (show e < 2147483648 by unfold e; omega)]
    simp [IntTy.toInt,e,ne]
  rw [decide_eq_true nz] at cond
  refine ⟨s1, ?_, fun z => absurd z ne⟩
  exact ExS.seq hHdrCall (ExS.seq_ret (ExS.ite cond (truthy_boolVal true)
    (ExS.ret (EvE.var loc))))

end NANO.C.Proofs
