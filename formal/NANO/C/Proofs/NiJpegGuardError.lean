import NANO.C.Proofs.NiJpegDecodeConcrete

namespace NANO.C.Proofs
open NANO.C

/-- The pre-entropy failure paths, in C order. For a representable capacity,
    a product above SIZE_MAX also fails the spec's natural-number comparison. -/
def jpegGuardError (st : JpegSt) (cap e : Nat) : Prop :=
  if st.width * st.channels = 0 then e = 11
  else if cap < st.width * st.channels * st.height then e = 11
  else st.haveRestart = true ∧ st.restart ≠ 0 ∧ e = 10

theorem jpegGuardError.spec {st : JpegSt} {cap e : Nat} (h : jpegGuardError st cap e)
    (size : Nat) (d : List UInt8) : jpegDecodeInto st size d cap = .error e := by
  rw [jpegDecodeInto_eq_go]
  unfold jpegGuardError at h
  split at h
  · rename_i hz; rw [ite_eq_left hz,h]
  · rename_i hz; rw [ite_eq_right hz]
    split at h
    · rename_i hs; rw [ite_eq_left hs,h]
    · rename_i hs; rw [ite_eq_right hs,ite_eq_left ⟨h.1,h.2.1⟩,h.2.2]

private theorem ptrOk {s : State} {i b : Nat} (h : s.locals i = some (.ptr b 0)) :
    EvE Gen.prog s (.bin .eq none (.var i) (.const .null)) (boolVal false) :=
  EvE.bin (EvE.var h) (EvE.const _) rfl

private theorem failed {s : State} {c : Expr} {e : Nat} (h : EvE Gen.prog s c (boolVal true)) :
    ExS Gen.prog s (.ite c (.ret (some (.const (.int i32 e)))) .skip)
      (.ret (some (.int i32 e))) s :=
  ExS.ite h (truthy_boolVal true) (ExS.ret (EvE.const _))

private theorem passed {s : State} {c : Expr} {e : Nat} (h : EvE Gen.prog s c (boolVal false)) :
    ExS Gen.prog s (.ite c (.ret (some (.const (.int i32 e)))) .skip) .normal s :=
  ExS.ite h (truthy_boolVal false) ExS.skip

/-- No entropy or scratch reads and no writes occur on either guard error. -/
theorem ni_jpeg_decode_guard_err_exs (m : Mem) (ro : Bool)
    (bd size ip op bp dp tp brp cap e : Nat) (st : JpegSt) (info : List UInt8)
    (hm : m ip = some info) (matchInfo : StateInv.InfoMatches info st)
    (hw : (info.drop 8).take 4 = encodeLE 4 st.width)
    (hh : (info.drop 12).take 4 = encodeLE 4 st.height)
    (hc : cap < 2^64) (err : jpegGuardError st cap e) :
    ∃ t, ExS Gen.prog (jpegEntryState bd size ip op bp dp tp brp cap m ro)
      Gen.ni_jpeg_decode_into.body (.ret (some (.int i32 e))) t ∧ t.mem = m := by
  let s := jpegEntryState bd size ip op bp dp tp brp cap m ro
  let a := {s with locals := ((s.locals.upd 22 (.int i32 0)).upd 23 (.int i32 0)).upd 24 (.int i32 0)}
  have p0 := ptrOk (s := a) (i := 0) (b := bd) rfl
  have p2 := ptrOk (s := a) (i := 2) (b := ip) rfl
  have p3 := ptrOk (s := a) (i := 3) (b := op) rfl
  have p5 := ptrOk (s := a) (i := 5) (b := bp) rfl
  have p6 := ptrOk (s := a) (i := 6) (b := dp) rfl
  have p7 := ptrOk (s := a) (i := 7) (b := tp) rfl
  have f := truthy_boolVal false
  have nulls := EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false
    (EvE.lor_false p0 f p2 f) f p3 f) f p5 f) f p6 f) f p7 f
  have len := matchInfo.hlen
  let w := {a with locals := a.locals.upd 9 (.int u32 st.width)}
  let h := {w with locals := w.locals.upd 10 (.int u32 st.height)}
  let c := {h with locals := h.locals.upd 11 (.int u8 st.channels)}
  let n := st.width * st.channels
  let t := {c with locals := c.locals.upd 12 (.int u64 n)}
  have field (s' : State) (l : s'.locals 2 = some (.ptr ip 0)) (ms : s'.mem = m)
      (k : Nat) (hk : k ≤ info.length) :
      EvE Gen.prog s' (.field (.var 2) k) (.ptr ip k) := by
    refine EvE.field (EvE.var l) ?_
    simp [ms,ptrAddN,hm,hk]
  have width := EvE.load (field a rfl rfl 8 (by omega))
    (load_u32_at _ _ _ _ _ hm (by omega) hw matchInfo.width32)
  have height := EvE.load (field w rfl rfl 12 (by omega))
    (load_u32_at _ _ _ _ _ hm (by omega) hh matchInfo.height32)
  have channels := EvE.load (field h rfl rfl 18 (by omega))
    (jpeg_load_u8_at _ _ _ _ _ hm (by omega) (info_channelsSlice_enc matchInfo) matchInfo.channels8)
  have cn := matchInfo.channels8
  have cast : evalCast u64 (.int u8 st.channels) = .ok (.int u64 st.channels) := by
    simp [evalCast,IntTy.modulus,u64]; omega
  have mul := EvE.bin (p := Gen.prog) (s := c)
    (EvE.cast (EvE.var (i := 9) rfl) (u32_u64_cast _ matchInfo.width32))
    (EvE.cast (EvE.var (i := 11) rfl) cast)
    (bin_u64_mul st.width st.channels (by nlinarith [matchInfo.width32]))
  refine ⟨t,?_,rfl⟩
  refine ExS.seq (ExS.set (EvE.const _)) (ExS.seq (ExS.set (EvE.const _))
    (ExS.seq (ExS.set (EvE.const _)) (ExS.seq (passed nulls) (ExS.seq (ExS.set width)
      (ExS.seq (ExS.set height) (ExS.seq (ExS.set channels) (ExS.seq (ExS.set mul) ?_)))))))
  have stride := EvE.bin (p := Gen.prog) (s := t) (EvE.var (i := 12) rfl)
    (EvE.cast (EvE.const _) (u32_u64_cast 0 (by decide))) (bin_u64_eq n 0)
  unfold jpegGuardError at err
  by_cases hz : n = 0
  · rw [ite_eq_left hz] at err
    rw [err]
    rw [decide_eq_true hz] at stride
    exact ExS.seq_ret (failed stride)
  rw [ite_eq_right hz] at err
  rw [decide_eq_false hz] at stride
  refine ExS.seq (passed stride) ?_
  have h64 := EvE.cast (p := Gen.prog) (s := t) (EvE.var (i := 10) rfl)
    (u32_u64_cast _ matchInfo.height32)
  have div := EvE.bin (p := Gen.prog) (s := t) (EvE.const _) (EvE.var (i := 12) rfl)
    (bin_u64_div 18446744073709551615 n hz)
  have tooBig := EvE.bin h64 div (bin_u64_gt _ _)
  by_cases overflow : st.height > 18446744073709551615 / n
  · have large : 18446744073709551615 < n * st.height :=
      (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hz)).mp overflow |>.trans_eq (Nat.mul_comm _ _)
    rw [ite_eq_left (show cap < n * st.height by omega)] at err
    rw [decide_eq_true overflow] at tooBig
    rw [err]
    exact ExS.seq_ret (failed tooBig)
  rw [decide_eq_false overflow] at tooBig
  refine ExS.seq (passed tooBig) ?_
  have fits : n * st.height < 2^64 := by
    rw [Nat.mul_comm]
    have := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hz)).mp (Nat.le_of_not_gt overflow)
    omega
  have need := EvE.bin (EvE.var (i := 12) rfl) h64 (bin_u64_mul n st.height fits)
  have short := EvE.bin (EvE.var (i := 4) rfl) need (bin_u64_lt cap _)
  by_cases low : cap < n * st.height
  · rw [ite_eq_left low] at err
    rw [decide_eq_true low] at short
    rw [err]
    exact ExS.seq_ret (failed short)
  rw [ite_eq_right low] at err
  rw [decide_eq_false low] at short
  refine ExS.seq (passed short) ?_
  obtain ⟨flag,nonzero,rfl⟩ := err
  have hr := info_haveRestartSlice_enc matchInfo
  rw [ite_eq_left flag] at hr
  have restart := EvE.load (field t rfl rfl 3322 (by omega))
    (jpeg_load_u8_at _ _ _ _ _ hm (by omega) hr (by decide))
  have interval := EvE.load (field t rfl rfl 16 (by omega))
    (jpeg_load_u16_at _ _ _ _ _ hm (by omega) matchInfo.restartSlice matchInfo.restart16)
  have ci : evalCast u32 (.int ⟨16,false⟩ st.restart) = .ok (.int u32 st.restart) := by
    have := matchInfo.restart16
    simp [evalCast,IntTy.modulus,u32]; omega
  have yes := EvE.bin (EvE.cast restart
    (show evalCast u32 (.int u8 1) = .ok (.int u32 1) from rfl)) (EvE.const _) (bin_u32_ne 1 0)
  have nz := EvE.bin (EvE.cast interval ci) (EvE.const _) (bin_u32_ne st.restart 0)
  rw [decide_eq_true nonzero] at nz
  exact ExS.seq_ret (failed (EvE.land_true yes (truthy_boolVal true) nz (truthy_boolVal true)))

private def EntropyResult {α : Type} : Except Nat α → Prop
  | .ok _ => True
  | .error e => 12 ≤ e ∧ e ≤ 17

private theorem bindResult {α β : Type} {x : Except Nat α} {f : α → Except Nat β}
    (hx : EntropyResult x) (hf : ∀ a, EntropyResult (f a)) :
    EntropyResult (x >>= f) := by
  cases x with
  | error => exact hx
  | ok a => exact hf a

variable (st : JpegSt) (ent : List UInt8) (sz : Nat)

private theorem acResult (q base ac n k : Nat) (dj : DJ) :
    EntropyResult (jpegAcLoop st ent sz q base ac n k dj) := by
  induction n generalizing k dj with
  | zero => exact ⟨by decide, by decide⟩
  | succ n ih =>
    rw [jpegAcLoop]
    repeat' first | exact True.intro | exact ⟨by decide, by decide⟩ | apply ih | split | dsimp only

private theorem blockResult (dj : DJ) (c base q dc ac : Nat) :
    EntropyResult (jpegDecodeBlock st ent sz dj c base q dc ac) := by
  unfold jpegDecodeBlock
  dsimp only
  repeat' first | exact True.intro | exact ⟨by decide, by decide⟩ | apply acResult
                | apply bindResult | intro _ | split

private theorem bsResult (c q b dc ac n i : Nat) (dj : DJ) :
    EntropyResult (jpegMCU.cs.bs st ent sz c q b dc ac n i dj) := by
  induction n generalizing i dj with
  | zero => exact True.intro
  | succ n ih =>
    rw [jpegMCU.cs.bs]
    split
    · exact True.intro
    · exact bindResult (blockResult ..) (fun _ => ih ..)

private theorem csResult (n c : Nat) (dj : DJ) :
    EntropyResult (jpegMCU.cs st ent sz n c dj) := by
  induction n generalizing c dj with
  | zero => exact True.intro
  | succ n ih =>
    rw [jpegMCU.cs]
    split
    · exact True.intro
    · exact bindResult (bsResult ..) (fun _ => ih ..)

private theorem goResult (xs : List (Nat × Nat)) (dj : DJ) (out : List UInt8) :
    EntropyResult (jpegDecodeGo st ent sz (xs.length + 1) xs dj out) := by
  induction xs generalizing dj out with
  | nil => exact True.intro
  | cons p xs ih =>
    obtain ⟨r,c⟩ := p
    have hm : EntropyResult (jpegMCU st ent sz dj out r c) := by
      unfold jpegMCU
      apply bindResult (csResult ..)
      intro
      exact True.intro
    rw [List.length_cons, jpegDecodeGo]
    cases he : jpegMCU st ent sz dj out r c with
    | ok => exact ih ..
    | error => rw [he] at hm; exact hm

theorem jpegDecodeInto_error_cases (cap e : Nat)
    (h : jpegDecodeInto st sz ent cap = .error e) :
    jpegGuardError st cap e ∨ (12 ≤ e ∧ e ≤ 17) := by
  rw [jpegDecodeInto_eq_go] at h
  unfold jpegGuardError
  split_ifs at h ⊢ <;> try simp_all
  have hg := goResult st (ent.drop st.scanOffset) (sz - st.scanOffset)
    (jpegMcuList st) (jpegDecodeInitDJ st) (jpegInitOut st)
  rw [h] at hg
  exact Or.inr hg

/-- Every spec failure with code 10 or 11 returns before touching the data. -/
theorem ni_jpeg_decode_into_err_10_11_exs (m : Mem) (ro : Bool)
    (bd size ip op bp dp tp brp cap e : Nat) (st : JpegSt) (info : List UInt8)
    (hm : m ip = some info) (matchInfo : StateInv.InfoMatches info st)
    (hw : (info.drop 8).take 4 = encodeLE 4 st.width)
    (hh : (info.drop 12).take 4 = encodeLE 4 st.height)
    (hc : cap < 2^64) (code : e = 10 ∨ e = 11)
    (data : List UInt8) (err : jpegDecodeInto st size data cap = .error e) :
    ∃ t, ExS Gen.prog (jpegEntryState bd size ip op bp dp tp brp cap m ro)
      Gen.ni_jpeg_decode_into.body (.ret (some (.int i32 e))) t ∧ t.mem = m := by
  apply ni_jpeg_decode_guard_err_exs m ro bd size ip op bp dp tp brp cap e st info hm matchInfo hw hh hc
  rcases jpegDecodeInto_error_cases st data size cap e err with guard | entropy
  · exact guard
  · omega

end NANO.C.Proofs
