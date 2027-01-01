import NANO.C.Proofs.NiTgaError

namespace NANO.C.Proofs
open NANO NANO.C
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

private theorem raw_short (n o ch : Nat) (dat : List UInt8) (w : Nat → Nat → TgaWrite) (acc : List TgaWrite)
    (start : o ≤ dat.length) (short : dat.length < o + n * ch) :
    (List.range n).foldlM (fun (st : Nat × List TgaWrite) i =>
        (if st.1 + ch > dat.length then throw 11 else pure (st.1 + ch, st.2 ++ [w st.1 i]) : Except Nat (Nat × List TgaWrite)))
      (o, acc) = Except.error 11 := by
  induction n with
  | zero => simp at short; omega
  | succ n ih =>
    rw [List.range_succ, List.foldlM_append]
    by_cases fit : o + n * ch ≤ dat.length
    · rw [foldlM_raw_safe _ _ _ _ _ _ (fun i hi => by
        have := Nat.mul_le_mul_right ch hi
        rw [Nat.succ_mul] at this; omega)]
      rw [Nat.succ_mul] at short
      have bad : o + n * ch + ch > dat.length := by omega
      simp [List.foldlM_cons, Except.bind, bad, Bind.bind]
      <;> rfl
    · rw [ih (by omega)]
      rfl

private theorem raw_error_spec (dat : List UInt8) (h : TgaInfo) (fuel left off : Nat)
    (acc : List TgaWrite) (hrne : h.rle ≠ 0) (hleft : left ≠ 0) (hoff : off < dat.length)
    (hcnt : (byteAt dat off &&& 127) + 1 ≤ left)
    (hbit : (byteAt dat off &&& 128) = 0)
    (short : dat.length < off + 1 + ((byteAt dat off &&& 127) + 1) * h.channels) :
    tgaWritesAux dat h (fuel + 1) left off acc = .error 11 := by
  conv => lhs; rw [tgaWritesAux]
  simp only [ite_eq_right hleft, ite_eq_left hrne, ite_eq_right (by omega : ¬ off ≥ dat.length),
    ite_eq_right (by omega : ¬ left < (byteAt dat off &&& 0x7f) + 1), pure_bind,
    ite_eq_right (by simp [hrne, hbit] : ¬ (h.rle = 0 ∨ byteAt dat off &&& 0x80 ≠ 0))]
  have htrue : (h.rle ≠ 0 ∧ byteAt dat off &&& 0x80 = 0) = True := by simp [hrne, hbit]
  simp only [htrue, ite_true]
  have fail := raw_short ((byteAt dat off &&& 0x7f) + 1) (off + 1) h.channels dat
      (fun o i => (tgaDstIndex h (h.width * h.height - left + i),
        tgaPixelOut h.channels (dat.getD o 0) (dat.getD (o + 1) 0)
          (dat.getD (o + 2) 0) (dat.getD (o + 3) 0))) acc hoff short
  erw [fail]
  rfl

private theorem packet_error_spec (dat : List UInt8) (h : TgaInfo) (fuel left off e : Nat)
    (acc : List TgaWrite) (live : left ≠ 0) (bad : TgaPacketFailure dat h left off e) :
    tgaWritesAux dat h (fuel + 1) left off acc = .error e := by
  rw [tgaWritesAux, ite_eq_right live]
  unfold TgaPacketFailure at bad
  by_cases zero : h.rle = 0
  · rw [ite_eq_left zero] at bad
    obtain ⟨short,rfl⟩ := bad
    simp [zero, show ¬ 1 > left by omega, short]
    <;> rfl
  rw [ite_eq_right zero] at bad
  by_cases miss : dat.length ≤ off
  · rw [ite_eq_left miss] at bad
    subst e
    simp [zero, miss]
    <;> rfl
  rw [ite_eq_right miss] at bad
  by_cases big : left < (byteAt dat off &&& 127) + 1
  · rw [ite_eq_left big] at bad
    subst e
    simp [zero, show ¬off ≥ dat.length from miss, big]
    <;> rfl
  rw [ite_eq_right big] at bad
  obtain ⟨bit,short,rfl⟩ := bad
  simp [zero, show ¬off ≥ dat.length from miss, big, bit, short]
  <;> rfl

/-- Every rejected packet stream has a first failing check. Successful
    packets preserve the memory invariant and strictly decrease pixels left. -/
theorem ni_tga_loop_error (st0 : State) (h : TgaInfo) (npx ob bd : Nat) (info dat : List UInt8)
    (hch : h.channels < 256) (hcp : 0 < h.channels) (hdat64 : dat.length < 2 ^ 64)
    (hob3 : ob ≠ 3) (hbd3 : bd ≠ 3) (hbdo : bd ≠ ob)
    (hnpx : npx = h.width * h.height)
    (h32 : info.length = 32) (hcount64 : h.width * h.height < 2 ^ 64)
    (margin : npx ≤ 65536*65536) (hrle8 : h.rle < 256) (hhdr8 : ∀ o, byteAt dat o < 256)
    (hinfomem : st0.mem 3 = some info)
    (hw32 : h.width < 2 ^ 32) (hh32 : h.height < 2 ^ 32) (hwpos : 0 < h.width) (hhpos : 0 < h.height)
    (hro8 : h.rightOrigin < 256) (hto8 : h.topOrigin < 256) (hwh64 : h.width * h.height < 2 ^ 64)
    (hl16 : load st0.mem (.int u32) (.ptr 3 16) = .ok (.int u32 h.width))
    (hl20 : load st0.mem (.int u32) (.ptr 3 20) = .ok (.int u32 h.height))
    (hl26 : load st0.mem (.int u8) (.ptr 3 26) = .ok (.int u8 h.topOrigin))
    (hl27 : load st0.mem (.int u8) (.ptr 3 27) = .ok (.int u8 h.rightOrigin))
    (hbnd : ∀ q, q < npx → TgaPixelBounds h q)
    (hc : h.channels = 1 ∨ h.channels = 3 ∨ h.channels = 4) :
    ∀ k s pidx off obl, npx - pidx ≤ k → off ≤ dat.length → off ≤ 273 + pidx*5 →
      TgaL1Inv s h npx ob bd obl info dat pidx off →
      obl.length < 2^64 → (∀ q, q < npx → tgaDstIndex h q + h.channels ≤ obl.length) →
      ¬ TgaOkW dat h k (npx - pidx) off →
      ∃ e t, ExS Gen.prog s tgaLoop1 (.ret (some (.int i32 e))) t ∧
        ∀ ws, tgaWritesAux dat h k (npx - pidx) off ws = .error e := by
  intro k
  induction k with
  | zero => intro s pidx off obl hk ho progressBound inv hl hw fail; exact False.elim (fail trivial)
  | succ k ih =>
    intro s pidx off obl hk ho progressBound hinv hlob hwbf fail
    have live : npx - pidx ≠ 0 := fun eq => fail (Or.inl eq)
    have hlt : pidx < npx := by omega
    have h64 : off + 1 + h.channels < 2^64 := by omega
    by_cases early : ∃ e, TgaPacketFailure dat h (npx - pidx) off e
    · obtain ⟨e,err⟩ := early
      obtain ⟨t,ret⟩ := tga_packet_stop s h npx ob bd obl info dat pidx off e hinv
        hlt hch hrle8 hdat64 h64 err
      exact ⟨e,t,ret,fun ws => packet_error_spec dat h k _ _ e ws live err⟩
    have advance : ∀ (s1 : State) (n next : Nat) (buf : List UInt8),
        0 < n → n ≤ npx - pidx → next ≤ dat.length → next ≤ 273 + (pidx+n)*5 → buf.length = obl.length →
        ExS Gen.prog s (.ite (.bin .lt (some u64) (.var 6) (.var 5)) tgaL1Big .brk) .normal s1 →
        TgaL1Inv s1 h npx ob bd buf info dat (pidx+n) next →
        (TgaOkW dat h k (npx - pidx - n) next → TgaOkW dat h (k+1) (npx-pidx) off) →
        (∀ ws, ∃ ws', tgaWritesAux dat h (k+1) (npx-pidx) off ws =
          tgaWritesAux dat h k (npx-pidx-n) next ws') →
        ∃ e t, ExS Gen.prog s tgaLoop1 (.ret (some (.int i32 e))) t ∧
          ∀ ws, tgaWritesAux dat h (k+1) (npx-pidx) off ws = .error e := by
      intro s1 n next buf pos le bound cost len body inv ok spec
      have rest : ¬ TgaOkW dat h k (npx - (pidx+n)) next := by
        rw [← Nat.sub_sub]; exact fun valid => fail (ok valid)
      obtain ⟨e,t,ret,he⟩ := ih s1 _ next buf (by omega) bound cost inv
        (by rw [len]; exact hlob) (by rw [len]; exact hwbf) rest
      refine ⟨e,t,ExS.loop_next body (Or.inl rfl) ExS.skip ret,?_⟩
      intro ws
      obtain ⟨ws',eq⟩ := spec ws
      rw [eq, Nat.sub_sub]
      exact he ws'
    have copy := hinv
    obtain ⟨l5,l6,l7,l8,l9,l0,l1,l2,l3,hmob,hinfo,hmemdat,hro,hle⟩ := copy
    have hmem3 : s.mem 3 = st0.mem 3 := by rw [hinfo, hinfomem]
    have hL16 : load s.mem (.int u32) (.ptr 3 16) = .ok (.int u32 h.width) := by
      rw [load_ptr_congr s.mem st0.mem 3 16 (.int u32) hmem3]; exact hl16
    have hL20 : load s.mem (.int u32) (.ptr 3 20) = .ok (.int u32 h.height) := by
      rw [load_ptr_congr s.mem st0.mem 3 20 (.int u32) hmem3]; exact hl20
    have hL26 : load s.mem (.int u8) (.ptr 3 26) = .ok (.int u8 h.topOrigin) := by
      rw [load_ptr_congr s.mem st0.mem 3 26 (.int u8) hmem3]; exact hl26
    have hL27 : load s.mem (.int u8) (.ptr 3 27) = .ok (.int u8 h.rightOrigin) := by
      rw [load_ptr_congr s.mem st0.mem 3 27 (.int u8) hmem3]; exact hl27
    by_cases hrne : h.rle ≠ 0
    case neg =>
      have zero := Classical.not_not.mp hrne
      have fit : off + h.channels ≤ dat.length := by
        apply Nat.le_of_not_gt
        exact fun short => early ⟨10,by simp [TgaPacketFailure,zero,short]⟩
      obtain ⟨s1,body,inv⟩ := ni_tga_l1step_rle0 s h npx ob bd obl info dat pidx off
        hinv hlt zero hch hcp hdat64 hob3 hbd3 hbdo fit (by omega) hlob h32 (by omega)
        hL16 hL20 hL26 hL27 hw32 hh32 hwpos hhpos hro8 hto8 hwh64
        (fun q hq => hbnd q (by omega))
        (by intro q hq; rw [tgaPixelOut_length h.channels _ _ _ _ hc]; exact hwbf q (by omega)) hc
      refine advance s1 1 _ _ (by omega) (by omega) fit (by omega) (tgaFoldI_length ..) body inv ?_ ?_
      · intro ok
        rw [TgaOkW]
        exact Or.inr (by simp [zero, fit, ok, show 1 ≤ npx-pidx by omega])
      · intro ws
        exact ⟨_, tgaWritesAux_rle0_pkt dat h k _ _ ws zero live fit⟩
    have hoff : off < dat.length := by
      apply Nat.lt_of_not_ge
      intro miss
      exact early ⟨8,by simp [TgaPacketFailure,hrne,miss]⟩
    have hcnt' : (byteAt dat off &&& 127) + 1 ≤ npx - pidx := by
      apply Nat.le_of_not_gt
      exact fun big => early ⟨9,by simp [TgaPacketFailure,hrne,Nat.not_le_of_gt hoff,big]⟩
    by_cases hbit : (byteAt dat off &&& 128) ≠ 0
    · have hb : off + 1 + h.channels ≤ dat.length := by
        apply Nat.le_of_not_gt
        exact fun short => early ⟨10,by simp [TgaPacketFailure,hrne,Nat.not_le_of_gt hoff,
          Nat.not_lt_of_ge hcnt',hbit,short]⟩
      obtain ⟨s1, hbE, hinv1⟩ :=
        ni_tga_l1step_rle_pkt s h npx ob bd obl info dat pidx off
          ⟨l5,l6,l7,l8,l9,l0,l1,l2,l3,hmob,hinfo,hmemdat,hro,hle⟩ hlt hrne hch hcp hdat64 hob3 hbd3 hbdo
          hoff hb h64 hlob hcnt' hbit h32 (by omega) hrle8 (hhdr8 off)
          hL16 hL20 hL26 hL27 hw32 hh32 hwpos hhpos hro8 hto8 hwh64
          (by intro p hp; exact hbnd p (by omega))
          (by intro p hp; exact hwbf p (by omega))
          hc
      refine advance s1 _ _ _ (Nat.succ_pos _) hcnt' hb (by omega) (tgaFoldI_length ..) hbE hinv1 ?_ ?_
      · intro ok
        rw [TgaOkW]
        exact Or.inr (by simp [hrne,hoff,hcnt',hbit,hb,ok])
      · intro ws
        exact ⟨_,tgaWritesAux_rle_pkt dat h k _ _ ws hrne live hoff hcnt' hbit hb⟩
    · have hbit0 := Classical.not_not.mp hbit
      have bound : ∀ i, i < (byteAt dat off &&& 127) + 1 →
          off+1+i*h.channels+h.channels < 2^64 := by
        intro i hi
        have max := (Nat.and_le_right : byteAt dat off &&& 127 ≤ 127)
        have small := Nat.mul_le_mul_right h.channels (show i ≤ 127 by omega)
        omega
      by_cases fits : off+1+((byteAt dat off &&& 127)+1)*h.channels ≤ dat.length
      case neg =>
        have short := Nat.lt_of_not_ge fits
        obtain ⟨t,ret⟩ := ni_tga_l1step_raw_error s h npx ob bd obl info dat pidx off
          hinv hlt hrne hch hcp hdat64 hob3 hbd3 hbdo hoff hcnt' hbit0 hlob h32 (by omega)
          hrle8 (hhdr8 off) hL16 hL20 hL26 hL27 hw32 hh32 hwpos hhpos hro8 hto8 hwh64
          (fun q hq => hbnd q (by omega)) short bound
          (fun i hi => hwbf (pidx+i) (by omega)) hc
        exact ⟨11,t,ExS.loop_ret ret,fun ws => raw_error_spec dat h k _ _ ws hrne live hoff hcnt' hbit0 short⟩
      have hrawb : ∀ i, i < (byteAt dat off &&& 127)+1 →
          off+1+i*h.channels+h.channels ≤ dat.length := by
        intro i hi
        have := Nat.mul_le_mul_right h.channels hi
        rw [Nat.succ_mul] at this
        omega
      obtain ⟨s1, hbE, hinv1⟩ :=
        ni_tga_l1step_raw_pkt s h npx ob bd obl info dat pidx off
          ⟨l5,l6,l7,l8,l9,l0,l1,l2,l3,hmob,hinfo,hmemdat,hro,hle⟩ hlt hrne hch hcp hdat64 hob3 hbd3 hbdo
          hoff hcnt' hbit0 hlob h32 (by omega) hrle8 (hhdr8 off)
          hL16 hL20 hL26 hL27 hw32 hh32 hwpos hhpos hro8 hto8 hwh64
          (by intro p hp; exact hbnd p (by omega))
          (by intro i hi; exact hrawb i hi)
          (by intro i hi; have := hrawb i hi; omega)
          (by intro i hi; exact hwbf (pidx + i) (by omega))
          hc
      refine advance s1 _ _ _ (Nat.succ_pos _) hcnt' fits (by rcases hc with h1|h1|h1 <;> rw [h1] <;> omega) (tgaFoldRaw_length ..) hbE hinv1 ?_ ?_
      · intro ok
        rw [TgaOkW]
        exact Or.inr (by simp [hrne,hoff,hcnt',hbit0,ok]; exact hrawb)
      · intro ws
        exact ⟨_,tgaWritesAux_raw_pkt dat h k _ _ ws hrne live hoff hcnt' hbit0 hrawb⟩


def tgaStatus : Except Nat (List UInt8) → Nat
  | .ok _ => 0
  | .error e => e

theorem ni_tga_decode_into_result_exs (m : Mem) (bd size ob outCap : Nat) (info dat : List UInt8) (ro : Bool) (h : TgaInfo)
    (hsize : size = dat.length) (hm3 : m 3 = some info) (h32 : info.length = 32)
    (hmbd : m bd = some dat) (hmob : m ob = some (tgaMaterialize h.outputSize []))
    (hbdo : bd ≠ ob) (hob3 : ob ≠ 3) (hbd3 : bd ≠ 3) (hro : ro = false)
    (hl8 : load m (.int u8) (.ptr 3 24) = .ok (.int u8 h.channels))
    (hl9 : load m (.int u8) (.ptr 3 25) = .ok (.int u8 h.rle))
    (hl16 : load m (.int u32) (.ptr 3 16) = .ok (.int u32 h.width))
    (hl20 : load m (.int u32) (.ptr 3 20) = .ok (.int u32 h.height))
    (hl7 : load m (.int u64) (.ptr 3 8) = .ok (.int u64 h.dataOffset))
    (hl26 : load m (.int u8) (.ptr 3 26) = .ok (.int u8 h.topOrigin))
    (hl27 : load m (.int u8) (.ptr 3 27) = .ok (.int u8 h.rightOrigin))
    (hch : h.channels < 256) (hcp : 0 < h.channels) (hrle8 : h.rle < 256)
    (hdat64 : dat.length < 2 ^ 64) (hwh64 : h.width * h.height < 2 ^ 64)
    (hw32 : h.width < 2 ^ 32) (hh32 : h.height < 2 ^ 32) (hwpos : 0 < h.width) (hhpos : 0 < h.height)
    (hro8 : h.rightOrigin < 256) (hto8 : h.topOrigin < 256)
    (hoblob : (tgaMaterialize h.outputSize []).length < 2 ^ 64)
    (hbnd : ∀ q, q < h.width * h.height → TgaPixelBounds h q)
    (hwbf : ∀ q, q < h.width * h.height → tgaDstIndex h q + h.channels ≤ (tgaMaterialize h.outputSize []).length)
    (hoff : h.dataOffset ≤ dat.length) (margin : h.width*h.height ≤ 65536*65536) (start : h.dataOffset ≤ 273)
    (hc : h.channels = 1 ∨ h.channels = 3 ∨ h.channels = 4) :
    ∃ s',
      ExS Gen.prog ⟨frameLocals [0,1,2,3,4] [.ptr bd 0, .int u64 size, .ptr 3 0, .ptr ob 0, .int u64 outCap], m, ro⟩
        Gen.ni_tga_decode_into.body (.ret (some (.int i32 (tgaStatus (tgaPixels dat h))))) s' ∧
      ∀ p, tgaPixels dat h = .ok p → s'.mem ob = some p := by
  by_cases hOk : TgaOkW dat h (h.width*h.height) (h.width*h.height) h.dataOffset
  · obtain ⟨s,p,eq,run,mem⟩ := ni_tga_decode_into_ok_exs m bd size ob outCap info dat ro h
      hsize hm3 h32 hmbd hmob hbdo hob3 hbd3 hro hl8 hl9 hl16 hl20 hl7 hl26 hl27
      hch hcp hrle8 hdat64 hwh64 hw32 hh32 hwpos hhpos hro8 hto8 hoblob hbnd hwbf hOk hc
    rw [eq]
    exact ⟨s,run,by simp [mem]⟩
  let base : Locals := frameLocals [0,1,2,3,4] [.ptr bd 0, .int u64 size, .ptr 3 0, .ptr ob 0, .int u64 outCap]
  let st0 : State := ⟨base, m, ro⟩
  let mid : State := ⟨base.upd 8 (.int u8 h.channels) |>.upd 9 (.int u8 h.rle) |>.upd 5 (.int u64 (h.width * h.height)) |>.upd 7 (.int u64 h.dataOffset) |>.upd 6 (.int u64 0), m, ro⟩
  have hinv : TgaL1Inv mid h (h.width * h.height) ob bd (tgaMaterialize h.outputSize []) info dat 0 h.dataOffset := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [mid, base]; simp [Locals.upd, frameLocals]
    · dsimp only [mid, base]; simp [Locals.upd, frameLocals]
    · dsimp only [mid, base]; simp [Locals.upd, frameLocals]
    · dsimp only [mid, base]; simp [Locals.upd, frameLocals]
    · dsimp only [mid, base]; simp [Locals.upd, frameLocals]
    · dsimp only [mid, base]; simp [Locals.upd, frameLocals]
      rw [show List.idxOf? 0 [0,1,2,3,4] = some 0 from by decide]; rfl
    · dsimp only [mid, base]; simp [Locals.upd, frameLocals]
      rw [show List.idxOf? 1 [0,1,2,3,4] = some 1 from by decide]; simp [hsize]
    · dsimp only [mid, base]; simp [Locals.upd, frameLocals]
      rw [show List.idxOf? 2 [0,1,2,3,4] = some 2 from by decide]; rfl
    · dsimp only [mid, base]; simp [Locals.upd, frameLocals]
      rw [show List.idxOf? 3 [0,1,2,3,4] = some 3 from by decide]; rfl
    · dsimp only [mid]; exact hmob
    · dsimp only [mid]; exact hm3
    · dsimp only [mid]; exact hmbd
    · dsimp only [mid]; exact hro
    · simp
  -- exploit that mid.mem = m, so the loads on st0.mem transport to mid.mem
  have hmidmem : mid.mem = m := rfl
  have hinvoke := ni_tga_loop_error mid h (h.width * h.height) ob bd info dat
    hch hcp hdat64 hob3 hbd3 hbdo rfl h32 hwh64 margin hrle8 (fun o => byteAt_lt dat o)
    (by dsimp only [mid]; exact hm3)
    hw32 hh32 hwpos hhpos hro8 hto8 hwh64
    (by dsimp only [mid]; exact hl16) (by dsimp only [mid]; exact hl20)
    (by dsimp only [mid]; exact hl26) (by dsimp only [mid]; exact hl27)
    hbnd hc
  obtain ⟨e,t,ret,spec⟩ := hinvoke (h.width*h.height) mid 0 h.dataOffset _ (by omega) hoff start hinv hoblob hwbf hOk
  have err : tgaPixels dat h = .error e := by
    simp only [tgaPixels,tgaWrites,Nat.sub_zero] at *
    rw [spec []]
    rfl
  rw [err]
  refine ⟨t,?_,by simp⟩
  exact ni_tga_decode_preamble_frame m bd size ob outCap info hm3 h32 ro hro h.channels h.rle h.width h.height h.dataOffset hw32 hh32 hl8 hl9 hl16 hl20 hl7 hwh64
    (.seq tgaLoop1 (.ret (some (.const (.int i32 0))))) (.ret (some (.int i32 e))) t (ExS.seq_ret ret)

end NANO.C.Proofs
