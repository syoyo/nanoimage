import NANO.C.Proofs.NiTgaDecode

namespace NANO.C.Proofs
open NANO NANO.C
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option linter.unusedVariables false

/-- The raw packet guard executes before any out-of-range read or write. -/
private theorem rawStop (s : State) (h : TgaInfo) (dat : List UInt8)
    (l1 : s.locals 1 = some (.int u64 dat.length)) (l8 : s.locals 8 = some (.int u8 h.channels))
    (off : Nat) (l7 : s.locals 7 = some (.int u64 off))
    (b0 b1 b2 b3 : Nat) (l12 : s.locals 12 = some (.int u8 b0)) (l13 : s.locals 13 = some (.int u8 b1))
    (l14 : s.locals 14 = some (.int u8 b2)) (l15 : s.locals 15 = some (.int u8 b3))
    (rle hdr : Nat) (l9 : s.locals 9 = some (.int u8 rle)) (l11 : s.locals 11 = some (.int u8 hdr))
    (hrawT : rle ≠ 0 ∧ (hdr &&& 128) = 0) (hrle8 : rle < 256) (hhdr8 : hdr < 256)
    (hch : h.channels < 256) (hbad : dat.length < off + h.channels)
    (h64 : off + h.channels < 2 ^ 64) :
    ∃ t, ExS Gen.prog s tgaPixelBody (.ret (some (.int i32 11))) t := by
  let s1 : State := { s with locals := s.locals.upd 17 (.int u8 b0) }
  let s2 : State := { s1 with locals := s1.locals.upd 18 (.int u8 b1) }
  let s3 : State := { s2 with locals := s2.locals.upd 19 (.int u8 b2) }
  let s4 : State := { s3 with locals := s3.locals.upd 20 (.int u8 b3) }
  have e17 : ExS Gen.prog s (.set 17 (.var 12)) .normal s1 := ExS.set (EvE.var l12)
  have l13_1 : s1.locals 13 = some (.int u8 b1) := by simp [s1, Locals.upd_ne, l13]
  have e18 : ExS Gen.prog s1 (.set 18 (.var 13)) .normal s2 := ExS.set (EvE.var l13_1)
  have l14_2 : s2.locals 14 = some (.int u8 b2) := by simp [s2, s1, Locals.upd_ne, l14]
  have e19 : ExS Gen.prog s2 (.set 19 (.var 14)) .normal s3 := ExS.set (EvE.var l14_2)
  have l15_3 : s3.locals 15 = some (.int u8 b3) := by simp [s3, s2, s1, Locals.upd_ne, l15]
  have e20 : ExS Gen.prog s3 (.set 20 (.var 15)) .normal s4 := ExS.set (EvE.var l15_3)
  have l9_4 : s4.locals 9 = some (.int u8 rle) := by simp [s4, s3, s2, s1, Locals.upd_ne, l9]
  have l11_4 : s4.locals 11 = some (.int u8 hdr) := by simp [s4, s3, s2, s1, Locals.upd_ne, l11]
  have evA : EvE Gen.prog s4 (.bin .ne (some u32) (.cast u32 (.var 9)) (.const (.int u32 0))) (boolVal (decide (rle ≠ 0))) :=
    EvE.bin (EvE.cast (EvE.var l9_4) (u8_u32_cast rle hrle8)) (EvE.const (v := .int u32 0)) (bin_u32_ne rle 0)
  have evB : EvE Gen.prog s4 (.bin .eq (some u32) (.bin .band (some u32) (.cast u32 (.var 11)) (.const (.int u32 128))) (.const (.int u32 0))) (boolVal (decide ((hdr &&& 128) = 0))) :=
    EvE.bin (EvE.bin (EvE.cast (EvE.var l11_4) (u8_u32_cast hdr hhdr8)) (EvE.const (v := .int u32 128)) (bin_u32_band hdr 128))
      (EvE.const (v := .int u32 0)) (bin_u32_eq (hdr &&& 128) 0)
  have hcond4 : EvE Gen.prog s4 tgaRawCond (boolVal true) := by
    have ht : truthy (boolVal (decide (rle ≠ 0))) = .ok true := by rw [truthy_boolVal, decide_eq_true hrawT.1]
    have hb : truthy (boolVal (decide ((hdr &&& 128) = 0))) = .ok true := by rw [truthy_boolVal, decide_eq_true hrawT.2]
    exact EvE.land_true evA ht evB (by simpa using hb)
  have l1_4 : s4.locals 1 = some (.int u64 dat.length) := by simp [s4, s3, s2, s1, Locals.upd_ne, l1]
  have l7_4 : s4.locals 7 = some (.int u64 off) := by simp [s4, s3, s2, s1, Locals.upd_ne, l7]
  have l8_4 : s4.locals 8 = some (.int u8 h.channels) := by simp [s4, s3, s2, s1, Locals.upd_ne, l8]
  have sum := EvE.bin (p := Gen.prog) (EvE.var l7_4) (EvE.cast (EvE.var l8_4)
    (u8_u64_cast h.channels hch)) (bin_u64_add off h.channels h64)
  have cond := EvE.bin sum (EvE.var l1_4) (bin_u64_gt _ _)
  rw [decide_eq_true hbad] at cond
  have read : ExS Gen.prog s4 tgaRawRead (.ret (some (.int i32 11))) s4 :=
    ExS.seq_ret (ExS.ite cond (truthy_boolVal true) (ExS.ret (EvE.const _)))
  exact ⟨s4, ExS.seq e17 (ExS.seq e18 (ExS.seq e19 (ExS.seq e20
    (ExS.seq_ret (ExS.ite hcond4 (truthy_boolVal true) read)))))⟩

theorem ni_tga_loop0_raw_error (st0 : State) (h : TgaInfo) (p0 count npx ob bd : Nat) (obl info dat : List UInt8)
    (b0 b1 b2 b3 rle hdr off0 i0 : Nat)
    (hinv0 : TgaLoopInvRaw st0 h p0 count npx ob bd obl info dat b0 b1 b2 b3 rle hdr off0 i0)
    (h32 : info.length = 32) (hcount64 : count < 2 ^ 64)
    (hrawR : rle ≠ 0) (hrawB : (hdr &&& 128) = 0) (hrle8 : rle < 256) (hhdr8 : hdr < 256)
    (hbd3 : bd ≠ 3) (hbdo : bd ≠ ob) (hdat64 : dat.length < 2 ^ 64)
    (hl16_0 : load st0.mem (.int u32) (.ptr 3 16) = .ok (.int u32 h.width))
    (hl20_0 : load st0.mem (.int u32) (.ptr 3 20) = .ok (.int u32 h.height))
    (hl26_0 : load st0.mem (.int u8) (.ptr 3 26) = .ok (.int u8 h.topOrigin))
    (hl27_0 : load st0.mem (.int u8) (.ptr 3 27) = .ok (.int u8 h.rightOrigin))
    (hw32 : h.width < 2 ^ 32) (hh32 : h.height < 2 ^ 32) (hwpos : 0 < h.width) (hhpos : 0 < h.height)
    (hch : h.channels < 256) (hchp : 0 < h.channels) (hro8 : h.rightOrigin < 256) (hto8 : h.topOrigin < 256)
    (hwh64 : h.width * h.height < 2 ^ 64)
    (hbnd : ∀ p, p < p0 + count → TgaPixelBounds h p)
    (hbad : dat.length < off0 + count * h.channels)
    (hstart : off0 + i0 * h.channels ≤ dat.length)
    (hdob : ∀ i, i < count → (off0 + i * h.channels) + h.channels < 2 ^ 64)
    (hwbf : ∀ i, i < count → tgaDstIndex h (p0 + i) + (tgaPixelOut h.channels (UInt8.ofNat (byteAt dat (off0 + i * h.channels))) (UInt8.ofNat (byteAt dat (off0 + i * h.channels + 1))) (UInt8.ofNat (byteAt dat (off0 + i * h.channels + 2))) (UInt8.ofNat (byteAt dat (off0 + i * h.channels + 3)))).length ≤ obl.length)
    (hc : h.channels = 1 ∨ h.channels = 3 ∨ h.channels = 4)
    (hb0 : b0 < 256) (hb1 : b1 < 256) (hb2 : b2 < 256) (hb3 : b3 < 256)
    (hlob : obl.length < 2 ^ 64) (hob3 : ob ≠ 3) (hbdo : bd ≠ ob) :
    ∃ t, ExS Gen.prog st0 tgaLoop0 (.ret (some (.int i32 11))) t := by
  have hinv0' := hinv0
  obtain ⟨_, _, _, _, _, hinfo0, hmemdat0, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hinv0'
  have aux : ∀ (k : Nat) (st : State) (i : Nat), count - i = k → TgaLoopInvRaw st h p0 count npx ob bd obl info dat b0 b1 b2 b3 rle hdr off0 i →
      off0 + i * h.channels ≤ dat.length →
      ∃ t, ExS Gen.prog st tgaLoop0 (.ret (some (.int i32 11))) t := by
    intro k
    induction k with
    | zero =>
      intro st i hk hinv start
      obtain ⟨h16, h6, h5, h7, hobM, hinfo, hmemdat, l0', l1', l2, l3, h8, h9, h10, h11, h12, h13, h14, h15, hro, hle⟩ := hinv
      have hieq : i = count := by omega
      subst i
      omega
    | succ k ih =>
      intro st i hk hinv start
      have hi : i < count := by omega
      by_cases fits : off0 + i * h.channels + h.channels ≤ dat.length
      case neg =>
        obtain ⟨h16, h6, h5, h7, hobM, hinfo, hmemdat, l0', l1', l2, l3, h8, h9, h10, h11, h12, h13, h14, h15, hro, hle⟩ := hinv
        have hcond : EvE Gen.prog st (.bin .lt (some u64) (.var 16) (.var 10)) (boolVal true) :=
          EvE.bin (EvE.var h16) (EvE.var h10) (by rw [bin_u64_lt, decide_eq_true hi])
        obtain ⟨t, ret⟩ := rawStop st h dat l1' h8 _ h7 b0 b1 b2 b3 h12 h13 h14 h15
          rle hdr h9 h11 ⟨hrawR,hrawB⟩ hrle8 hhdr8 hch (by omega) (hdob i hi)
        exact ⟨t, ExS.loop_ret (ExS.ite hcond (truthy_boolVal true) ret)⟩
      obtain ⟨h16, h6, h5, h7, hobM, hinfo, hmemdat, l0', l1', l2, l3, h8, h9, h10, h11, h12, h13, h14, h15, hro, hle⟩ := hinv
      have hi : i < count := by omega
      have hmem3 : st.mem 3 = st0.mem 3 := by rw [hinfo, hinfo0]
      have hl16s : load st.mem (.int u32) (.ptr 3 16) = .ok (.int u32 h.width) := by
        rw [← load_ptr_congr st0.mem st.mem 3 16 (.int u32) hmem3.symm]; exact hl16_0
      have hl20s : load st.mem (.int u32) (.ptr 3 20) = .ok (.int u32 h.height) := by
        rw [← load_ptr_congr st0.mem st.mem 3 20 (.int u32) hmem3.symm]; exact hl20_0
      have hl26s : load st.mem (.int u8) (.ptr 3 26) = .ok (.int u8 h.topOrigin) := by
        rw [← load_ptr_congr st0.mem st.mem 3 26 (.int u8) hmem3.symm]; exact hl26_0
      have hl27s : load st.mem (.int u8) (.ptr 3 27) = .ok (.int u8 h.rightOrigin) := by
        rw [← load_ptr_congr st0.mem st.mem 3 27 (.int u8) hmem3.symm]; exact hl27_0
      have hp_lt : p0 + i < p0 + count := by omega
      have hinv_re : TgaLoopInvRaw st h p0 count npx ob bd obl info dat b0 b1 b2 b3 rle hdr off0 i := ⟨h16, h6, h5, h7, hobM, hinfo, hmemdat, l0', l1', l2, l3, h8, h9, h10, h11, h12, h13, h14, h15, hro, hle⟩
      obtain ⟨st1, st2, hbE, hs, hinv2⟩ :=
        ni_tga_loop0_step_raw st h p0 count npx ob bd obl info dat b0 b1 b2 b3 rle hdr off0 i hinv_re hi hcount64 h32 hrawR hrawB hrle8 hhdr8 hbd3 hbdo hdat64
          hl16s hl20s hl26s hl27s hw32 hh32 hwpos hhpos hch hchp hro8 hto8 hwh64 (hbnd (p0 + i) hp_lt) fits (hdob i hi) (hwbf i hi) hc hb0 hb1 hb2 hb3 hlob hob3
      have hk' : count - (i + 1) = k := by omega
      have ok : off0 + (i + 1) * h.channels ≤ dat.length := by
        rw [Nat.succ_mul]; omega
      obtain ⟨t, rest⟩ := ih st2 (i + 1) hk' hinv2 ok
      exact ⟨t, ExS.loop_next hbE (Or.inl rfl) hs rest⟩
  exact aux (count - i0) st0 i0 rfl hinv0 hstart

theorem ni_tga_l1step_raw_error (s : State) (h : TgaInfo) (npx ob bd : Nat) (obl info dat : List UInt8) (pidx off : Nat)
    (hinv : TgaL1Inv s h npx ob bd obl info dat pidx off) (hpn : pidx < npx) (hrne : h.rle ≠ 0)
    (hch : h.channels < 256) (hcp : 0 < h.channels) (hdat64 : dat.length < 2 ^ 64) (hob3 : ob ≠ 3) (hbd3 : bd ≠ 3) (hbdo : bd ≠ ob)
    (hlt : off < dat.length)
    (hcnt : (byteAt dat off &&& 127) + 1 ≤ npx - pidx) (hraw0 : byteAt dat off &&& 128 = 0)
    (hlob : obl.length < 2 ^ 64)
    (h32 : info.length = 32) (hcount64 : npx < 2 ^ 64) (hrle8 : h.rle < 256) (hhdr8 : byteAt dat off < 256)
    (hl16 : load s.mem (.int u32) (.ptr 3 16) = .ok (.int u32 h.width))
    (hl20 : load s.mem (.int u32) (.ptr 3 20) = .ok (.int u32 h.height))
    (hl26 : load s.mem (.int u8) (.ptr 3 26) = .ok (.int u8 h.topOrigin))
    (hl27 : load s.mem (.int u8) (.ptr 3 27) = .ok (.int u8 h.rightOrigin))
    (hw32 : h.width < 2 ^ 32) (hh32 : h.height < 2 ^ 32) (hwpos : 0 < h.width) (hhpos : 0 < h.height)
    (hro8 : h.rightOrigin < 256) (hto8 : h.topOrigin < 256) (hwh64 : h.width * h.height < 2 ^ 64)
    (hbnd : ∀ p, p < pidx + ((byteAt dat off &&& 127) + 1) → TgaPixelBounds h p)
    (hbad : dat.length < off + 1 + ((byteAt dat off &&& 127) + 1) * h.channels)
    (hdob : ∀ i, i < (byteAt dat off &&& 127) + 1 → (off + 1 + i * h.channels) + h.channels < 2 ^ 64)
    (hwbf : ∀ i, i < (byteAt dat off &&& 127) + 1 → tgaDstIndex h (pidx + i) + h.channels ≤ obl.length)
    (hc : h.channels = 1 ∨ h.channels = 3 ∨ h.channels = 4) :
    ∃ s', ExS Gen.prog s (.ite (.bin .lt (some u64) (.var 6) (.var 5)) tgaL1Big .brk) (.ret (some (.int i32 11))) s' := by
  obtain ⟨l5, l6, l7, l8, l9, l0, l1, l2, l3, hmob, hinfo, hmemdat, hro, hle⟩ := hinv
  let count := (byteAt dat off &&& 127) + 1
  let offb := off + 1
  let pb : State := tgaL1PostHdr s dat off
  let pb16 : State := { pb with locals := pb.locals.upd 16 (.int u64 0) }
  have e16 : ExS Gen.prog pb (.set 16 (.cast u64 (.const (.int u32 0)))) .normal pb16 :=
    ExS.set (EvE.cast (EvE.const (v := .int u32 0)) (u64_u64_cast 0 (by omega)))
  have hmb : pb.mem = s.mem := by simp [pb, tgaL1PostHdr]
  have hroB : pb16.ro = false := by simp [pb16, pb]; exact hro
  have hL16 : load pb16.mem (.int u32) (.ptr 3 16) = .ok (.int u32 h.width) := by
    rw [load_ptr_congr pb16.mem s.mem 3 16 (.int u32) (by simp [pb16, pb, tgaL1PostHdr])]; exact hl16
  have hL20 : load pb16.mem (.int u32) (.ptr 3 20) = .ok (.int u32 h.height) := by
    rw [load_ptr_congr pb16.mem s.mem 3 20 (.int u32) (by simp [pb16, pb, tgaL1PostHdr])]; exact hl20
  have hL26 : load pb16.mem (.int u8) (.ptr 3 26) = .ok (.int u8 h.topOrigin) := by
    rw [load_ptr_congr pb16.mem s.mem 3 26 (.int u8) (by simp [pb16, pb, tgaL1PostHdr])]; exact hl26
  have hL27 : load pb16.mem (.int u8) (.ptr 3 27) = .ok (.int u8 h.rightOrigin) := by
    rw [load_ptr_congr pb16.mem s.mem 3 27 (.int u8) (by simp [pb16, pb, tgaL1PostHdr])]; exact hl27
  have inv16 : TgaLoopInvRaw pb16 h pidx count npx ob bd obl info dat 0 0 0 255 h.rle (byteAt dat off) offb 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [pb16, Locals.upd_same]
    · simp [pb16, pb, tgaL1PostHdr, Locals.upd_ne, l6]
    · simp [pb16, pb, tgaL1PostHdr, Locals.upd_ne, l5]
    · simp [pb16, pb, tgaL1PostHdr, offb, Locals.upd_ne, Locals.upd_same]
    · simp only [pb16, pb, tgaL1PostHdr, tgaFoldRaw]; exact hmob
    · simp only [pb16, pb, tgaL1PostHdr]; exact hinfo
    · simp only [pb16, pb, tgaL1PostHdr]; exact hmemdat
    · simp [pb16, pb, tgaL1PostHdr, Locals.upd_ne, l0]
    · simp [pb16, pb, tgaL1PostHdr, Locals.upd_ne, l1]
    · simp [pb16, pb, tgaL1PostHdr, Locals.upd_ne, l2]
    · simp [pb16, pb, tgaL1PostHdr, Locals.upd_ne, l3]
    · simp [pb16, pb, tgaL1PostHdr, Locals.upd_ne, l8]
    · simp [pb16, pb, tgaL1PostHdr, Locals.upd_ne, l9]
    · simp [pb16, pb, tgaL1PostHdr, count, Locals.upd_ne, Locals.upd_same]
    · simp [pb16, pb, tgaL1PostHdr, Locals.upd_ne, Locals.upd_same]
    · simp [pb16, pb, tgaL1PostHdr, Locals.upd_ne, Locals.upd_same]
    · simp [pb16, pb, tgaL1PostHdr, Locals.upd_ne, Locals.upd_same]
    · simp [pb16, pb, tgaL1PostHdr, Locals.upd_ne, Locals.upd_same]
    · simp [pb16, pb, tgaL1PostHdr, Locals.upd_ne, Locals.upd_same]
    · simp only [pb16, pb]; exact hro
    · simp
  obtain ⟨s'', hloop⟩ :=
    ni_tga_loop0_raw_error pb16 h pidx count npx ob bd obl info dat 0 0 0 255 h.rle (byteAt dat off) offb 0 inv16
      h32 (by simp [count]; omega) hrne hraw0 hrle8 hhdr8 hbd3 hbdo hdat64
      hL16 hL20 hL26 hL27 hw32 hh32 hwpos hhpos hch hcp hro8 hto8 hwh64
      (by intro p hp; exact hbnd p hp)
      hbad (by simp only [offb, Nat.zero_mul, Nat.add_zero]; omega)
      (by intro i hi; simp only [offb, count] at hi ⊢; exact hdob i hi)
      (by intro i hi; rw [tgaPixelOut_length h.channels _ _ _ _ hc]; exact hwbf i hi)
      hc (by omega) (by omega) (by omega) (by omega)
      hlob hob3 hbdo
  have hbig : ExS Gen.prog pb (.seq (.set 16 (.cast u64 (.const (.int u32 0)))) tgaLoop0) (.ret (some (.int i32 11))) s'' :=
    ExS.seq e16 hloop
  have ebig : ExS Gen.prog s (.ite (.bin .lt (some u64) (.var 6) (.var 5)) tgaL1Big .brk) (.ret (some (.int i32 11))) s'' := by
    have hcond : EvE Gen.prog s (.bin .lt (some u64) (.var 6) (.var 5)) (boolVal true) :=
      EvE.bin (EvE.var l6) (EvE.var l5) (by rw [bin_u64_lt, decide_eq_true hpn])
    have hfr := ni_tga_l1pre_rle_raw s h bd dat hmemdat l0 l1 l5 l6 l7 l8 h.rle l9 hrne hrle8 hlt
      (by simpa [count] using hcnt) hle hraw0 hdat64 hro (.seq (.set 16 (.cast u64 (.const (.int u32 0)))) tgaLoop0) s'' hbig
    exact ExS.ite (bc := true) hcond (by simp [truthy_boolVal]) (by simpa [tgaL1Big] using hfr)
  exact ⟨s'', ebig⟩


/-- Guard priority before entering the per-pixel loop. -/
def TgaPacketFailure (dat : List UInt8) (h : TgaInfo) (left off e : Nat) : Prop :=
  if h.rle = 0 then dat.length < off + h.channels ∧ e = 10
  else if dat.length ≤ off then e = 8
  else if left < (byteAt dat off &&& 127) + 1 then e = 9
  else (byteAt dat off &&& 128) ≠ 0 ∧ dat.length < off + 1 + h.channels ∧ e = 10

theorem tga_packet_stop (s : State) (h : TgaInfo) (npx ob bd : Nat)
    (obl info dat : List UInt8) (pidx off e : Nat)
    (hinv : TgaL1Inv s h npx ob bd obl info dat pidx off)
    (hp : pidx < npx) (hch : h.channels < 256) (hrle8 : h.rle < 256)
    (hdat64 : dat.length < 2 ^ 64) (h64 : off + 1 + h.channels < 2 ^ 64)
    (fail : TgaPacketFailure dat h (npx-pidx) off e) :
    ∃ t, ExS Gen.prog s tgaLoop1 (.ret (some (.int i32 e))) t := by
  obtain ⟨l5,l6,l7,l8,l9,l0,l1,l2,l3,_,_,hm,hro,hpnp⟩ := hinv
  have cond : EvE Gen.prog s (.bin .lt (some u64) (.var 6) (.var 5)) (boolVal true) :=
    EvE.bin (EvE.var l6) (EvE.var l5) (by rw [bin_u64_lt, decide_eq_true hp])
  suffices stop : ∃ t, ExS Gen.prog s tgaL1Big (.ret (some (.int i32 e))) t by
    obtain ⟨t, ret⟩ := stop
    exact ⟨t, ExS.loop_ret (ExS.ite cond (truthy_boolVal true) ret)⟩
  unfold TgaPacketFailure at fail
  let s1 : State := { s with locals := s.locals.upd 10 (.int u64 1) }
  have e10 : ExS Gen.prog s (.set 10 (.cast u64 (.const (.int u32 1)))) .normal s1 :=
    ExS.set (EvE.cast (EvE.const (v := .int u32 1)) (u32_u64_cast 1 (by omega)))
  let s2 : State := { s1 with locals := s1.locals.upd 11 (.int u8 0) }
  have e11 : ExS Gen.prog s1 (.set 11 (.cast u8 (.const (.int u32 0)))) .normal s2 :=
    ExS.set (EvE.cast (EvE.const (v := .int u32 0)) (u32_u8_cast 0 (by omega)))
  let s3 : State := { s2 with locals := s2.locals.upd 12 (.int u8 0) }
  have e12 : ExS Gen.prog s2 (.set 12 (.cast u8 (.const (.int u32 0)))) .normal s3 :=
    ExS.set (EvE.cast (EvE.const (v := .int u32 0)) (u32_u8_cast 0 (by omega)))
  let s4 : State := { s3 with locals := s3.locals.upd 13 (.int u8 0) }
  have e13 : ExS Gen.prog s3 (.set 13 (.cast u8 (.const (.int u32 0)))) .normal s4 :=
    ExS.set (EvE.cast (EvE.const (v := .int u32 0)) (u32_u8_cast 0 (by omega)))
  let s5 : State := { s4 with locals := s4.locals.upd 14 (.int u8 0) }
  have e14 : ExS Gen.prog s4 (.set 14 (.cast u8 (.const (.int u32 0)))) .normal s5 :=
    ExS.set (EvE.cast (EvE.const (v := .int u32 0)) (u32_u8_cast 0 (by omega)))
  let s6 : State := { s5 with locals := s5.locals.upd 15 (.int u8 255) }
  have e15 : ExS Gen.prog s5 (.set 15 (.cast u8 (.const (.int u32 255)))) .normal s6 :=
    ExS.set (EvE.cast (EvE.const (v := .int u32 255)) (u32_u8_cast 255 (by omega)))
  have hm6 : s6.mem = s.mem := by simp [s6, s5, s4, s3, s2, s1]
  have hro6 : s6.ro = false := by simp [s6, s5, s4, s3, s2, s1]; exact hro
  have l0_6 : s6.locals 0 = some (.ptr bd 0) := by simp [s6, s5, s4, s3, s2, s1, Locals.upd_ne, l0]
  have l1_6 : s6.locals 1 = some (.int u64 dat.length) := by simp [s6, s5, s4, s3, s2, s1, Locals.upd_ne, l1]
  have l7_6 : s6.locals 7 = some (.int u64 off) := by simp [s6, s5, s4, s3, s2, s1, Locals.upd_ne, l7]
  have l8_6 : s6.locals 8 = some (.int u8 h.channels) := by
    simp [s6,s5,s4,s3,s2,s1,Locals.upd_ne,l8]
  have l9_6 : s6.locals 9 = some (.int u8 h.rle) := by
    simp [s6,s5,s4,s3,s2,s1,Locals.upd_ne,l9]
  by_cases zero : h.rle = 0
  · rw [ite_eq_left zero] at fail
    obtain ⟨short,rfl⟩ := fail
    rw [zero] at l9_6
    have hne : EvE Gen.prog s6 (.bin .ne (some u32) (.cast u32 (.var 9)) (.const (.int u32 0))) (boolVal false) :=
      EvE.bin (EvE.cast (EvE.var l9_6) (u8_u32_cast 0 (by omega))) (EvE.const (v := .int u32 0)) (bin_u32_ne 0 0)
    have hiterle : ExS Gen.prog s6 (.ite (.bin .ne (some u32) (.cast u32 (.var 9)) (.const (.int u32 0))) tgaL1Hdr .skip) .normal s6 :=
      ExS.ite (bc := false) hne (by simp [truthy_boolVal]) ExS.skip
    have l10_6 : s6.locals 10 = some (.int u64 1) := by simp [s6, s5, s4, s3, s2, s1, Locals.upd_ne, Locals.upd_same]
    have l5_6 : s6.locals 5 = some (.int u64 npx) := by simp [s6, s5, s4, s3, s2, s1, Locals.upd_ne, l5]
    have l6_6 : s6.locals 6 = some (.int u64 pidx) := by simp [s6, s5, s4, s3, s2, s1, Locals.upd_ne, l6]
    have hchk : ExS Gen.prog s6 tgaL1Chk .normal s6 :=
      ni_tga_l1chk_ok s6 1 npx pidx l10_6 l5_6 l6_6 hpnp (by omega) (by simp [s6, s5, s4, s3, s2, s1]; exact hro)
    have hbytes := ni_tga_l1bytes_err s6 dat l1_6 off h.channels l7_6 l8_6 hch short (by omega) hro6
    have heq0 : EvE Gen.prog s6 (.bin .eq (some u32) (.cast u32 (.var 9)) (.const (.int u32 0))) (boolVal true) :=
      EvE.bin (EvE.cast (EvE.var l9_6) (u8_u32_cast 0 (by omega))) (EvE.const (v := .int u32 0)) (bin_u32_eq 0 0)
    have hlor : EvE Gen.prog s6 (.lor (.bin .eq (some u32) (.cast u32 (.var 9)) (.const (.int u32 0))) (.bin .ne (some u32) (.bin .band (some u32) (.cast u32 (.var 11)) (.const (.int u32 128))) (.const (.int u32 0)))) (boolVal true) :=
      EvE.lor_true heq0 (by simp [truthy_boolVal])
    refine ⟨s6, ?_⟩
    rw [tgaL1Big_eq]
    exact ExS.seq e10 (ExS.seq e11 (ExS.seq e12 (ExS.seq e13 (ExS.seq e14 (ExS.seq e15
      (ExS.seq hiterle (ExS.seq hchk (ExS.seq_ret (ExS.ite hlor (truthy_boolVal true) hbytes)))))))))
  rw [ite_eq_right zero] at fail
  have hne : EvE Gen.prog s6 (.bin .ne (some u32) (.cast u32 (.var 9)) (.const (.int u32 0))) (boolVal true) :=
    EvE.bin (EvE.cast (EvE.var l9_6) (u8_u32_cast h.rle hrle8)) (EvE.const (v := .int u32 0)) (by rw [bin_u32_ne, decide_eq_true zero])
  by_cases missing : dat.length ≤ off
  · rw [ite_eq_left missing] at fail
    subst e
    have ret := ni_tga_l1hdr_err s6 dat l1_6 off l7_6 missing hro6
    refine ⟨s6, ?_⟩
    rw [tgaL1Big_eq]
    exact ExS.seq e10 (ExS.seq e11 (ExS.seq e12 (ExS.seq e13 (ExS.seq e14 (ExS.seq e15
      (ExS.seq_ret (ExS.ite hne (truthy_boolVal true) ret)))))))
  rw [ite_eq_right missing] at fail
  have hlt : off < dat.length := by omega
  have hHdr := ni_tga_l1hdr_ok s6 bd dat (by rw [hm6]; exact hm) l0_6 l1_6 off l7_6 hlt hdat64 hro6
  have hiterle : ExS Gen.prog s6 (.ite (.bin .ne (some u32) (.cast u32 (.var 9)) (.const (.int u32 0))) tgaL1Hdr .skip) .normal (tgaL1PostHdr s dat off) :=
    ExS.ite (b := .skip) (bc := true) hne (by simp [truthy_boolVal]) hHdr
  -- chk on post-header
  have l10p : (tgaL1PostHdr s dat off).locals 10 = some (.int u64 ((byteAt dat off &&& 127) + 1)) := by
    simp [tgaL1PostHdr, Locals.upd_same]
  have l5p : (tgaL1PostHdr s dat off).locals 5 = some (.int u64 npx) := by
    simp [tgaL1PostHdr, Locals.upd_ne, l5]
  have l6p : (tgaL1PostHdr s dat off).locals 6 = some (.int u64 pidx) := by
    simp [tgaL1PostHdr, Locals.upd_ne, l6]
  have hrop : (tgaL1PostHdr s dat off).ro = false := by simp [tgaL1PostHdr]; exact hro
  by_cases tooMany : npx - pidx < (byteAt dat off &&& 127) + 1
  · rw [ite_eq_left tooMany] at fail
    subst e
    have ret := ni_tga_l1chk_err _ _ _ _ l10p l5p l6p hpnp tooMany hrop
    refine ⟨tgaL1PostHdr s dat off, ?_⟩
    rw [tgaL1Big_eq]
    exact ExS.seq e10 (ExS.seq e11 (ExS.seq e12 (ExS.seq e13 (ExS.seq e14 (ExS.seq e15
      (ExS.seq hiterle (ExS.seq_ret ret)))))))
  rw [ite_eq_right tooMany] at fail
  obtain ⟨hraw,short,rfl⟩ := fail
  have hcnt := Nat.le_of_not_gt tooMany
  have hchk := ni_tga_l1chk_ok (tgaL1PostHdr s dat off) ((byteAt dat off &&& 127) + 1) npx pidx l10p l5p l6p hpnp hcnt hrop
  have l1p : (tgaL1PostHdr s dat off).locals 1 = some (.int u64 dat.length) := by simp [tgaL1PostHdr, Locals.upd_ne, l1]
  have l7p : (tgaL1PostHdr s dat off).locals 7 = some (.int u64 (off + 1)) := by simp [tgaL1PostHdr, Locals.upd_same]
  have l8p : (tgaL1PostHdr s dat off).locals 8 = some (.int u8 h.channels) := by simp [tgaL1PostHdr, Locals.upd_ne, l8]
  -- rawbyte condition (rle≠0, hdr&128≠0)
  have l11p : (tgaL1PostHdr s dat off).locals 11 = some (.int u8 (byteAt dat off)) := by simp [tgaL1PostHdr, Locals.upd_same]
  have heq9 : EvE Gen.prog (tgaL1PostHdr s dat off) (.bin .eq (some u32) (.cast u32 (.var 9)) (.const (.int u32 0))) (boolVal false) := by
    have l9p : (tgaL1PostHdr s dat off).locals 9 = some (.int u8 h.rle) := by simp [tgaL1PostHdr, Locals.upd_ne, l9]
    exact EvE.bin (EvE.cast (EvE.var l9p) (u8_u32_cast h.rle hrle8)) (EvE.const (v := .int u32 0)) (by rw [bin_u32_eq, decide_eq_false zero])
  have hband : EvE Gen.prog (tgaL1PostHdr s dat off) (.bin .ne (some u32) (.bin .band (some u32) (.cast u32 (.var 11)) (.const (.int u32 128))) (.const (.int u32 0))) (boolVal true) := by
    exact EvE.bin (EvE.bin (EvE.cast (EvE.var l11p) (u8_u32_cast (byteAt dat off) (by have := byteAt_lt dat off; omega))) (EvE.const (v := .int u32 128)) (by rw [bin_u32_band])) (EvE.const (v := .int u32 0)) (by rw [bin_u32_ne, decide_eq_true hraw])
  have hor : EvE Gen.prog (tgaL1PostHdr s dat off) (.lor (.bin .eq (some u32) (.cast u32 (.var 9)) (.const (.int u32 0))) (.bin .ne (some u32) (.bin .band (some u32) (.cast u32 (.var 11)) (.const (.int u32 128))) (.const (.int u32 0)))) (boolVal true) :=
    EvE.lor_false heq9 (by simp [truthy_boolVal]) hband (by simp [truthy_boolVal])
  have ret := ni_tga_l1bytes_err _ dat l1p _ _ l7p l8p hch short h64 hrop
  refine ⟨tgaL1PostHdr s dat off, ?_⟩
  rw [tgaL1Big_eq]
  exact ExS.seq e10 (ExS.seq e11 (ExS.seq e12 (ExS.seq e13 (ExS.seq e14 (ExS.seq e15
    (ExS.seq hiterle (ExS.seq hchk (ExS.seq_ret (ExS.ite hor (truthy_boolVal true) ret)))))))))

end NANO.C.Proofs
