/-
  GIF header success-path refinement: `ni_gif_header_loop1_exs` (induction on
  `gifFindImage`) and `ni_gif_header_ok_exs` (full `ni_gif_header` success path
  against `NANO.gifHeader`).
-/
import NANO.C.Proofs.NiGifHeaderDesc

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

namespace NANO.C.Proofs
open NANO NANO.C

private theorem bin_u64_shl_one (k : Nat) (hk : k < 64) :
    evalBin .shl (some ⟨64, false⟩) (.int ⟨64, false⟩ 1) (.int ⟨32, false⟩ k)
      = .ok (.int ⟨64, false⟩ (2 ^ k)) := by
  have hpow : 2 ^ k < 18446744073709551616 := by
    have h2 : 2 ^ 64 = 18446744073709551616 := by decide
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hk
    simpa [h2] using this
  have hlt : (k : Int) < 64 := by exact_mod_cast hk
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus, IntTy.toInt,
    hk, hlt, Nat.mod_eq_of_lt hpow, guard, C.guard]

private theorem gifLoopBody_to_gen (s : State) (r : Outcome) (s' : State)
    (h : ExS Gen.prog s gifLoopBodyStmt r s') :
    ExS Gen.prog s
      (seqPush gifLoopHead (seqPush gifLoopBranch (.ret (some (.const (.int ⟨32, true⟩ 19))))))
      r s' := by
  dsimp [gifLoopBodyStmt] at h
  have h1 := ExS.seq_congr_right
    (fun s1 _ s2 hs => ExS_seqPush_of_seq gifLoopBranch (.ret (some (.const (.int ⟨32, true⟩ 19)))) hs)
    h
  exact ExS_seqPush_of_seq gifLoopHead
    (seqPush gifLoopBranch (.ret (some (.const (.int ⟨32, true⟩ 19))))) h1

/-- Multi-iteration induction for `Gen.ni_gif_header_loop1` matching `gifFindImage`. -/
theorem ni_gif_header_loop1_exs :
    ∀ (n : Nat) (bd info size gctOff gctEntries tIdx hasT off : Nat)
      (d infoBlk : List UInt8) (s : State) (g : GifInfo),
      s.mem bd = some d → s.mem info = some infoBlk →
      infoBlk.length = 40 → bd ≠ info →
      d.length < 18446744073709551616 → size ≤ d.length →
      s.locals 0 = some (.ptr bd 0) →
      s.locals 1 = some (.int ⟨64, false⟩ size) →
      s.locals 2 = some (.ptr info 0) →
      s.locals 3 = some (.int ⟨64, false⟩ off) →
      s.locals 4 = some (.int ⟨64, false⟩ gctOff) →
      s.locals 5 = some (.int ⟨64, false⟩ gctEntries) →
      s.locals 6 = some (.int ⟨8, false⟩ tIdx) →
      s.locals 7 = some (.int ⟨32, true⟩ hasT) →
      (hasT = 0 ∨ hasT = 1) → tIdx < 256 →
      s.ro = false → gctOff < 18446744073709551616 →
      gctEntries < 18446744073709551616 →
      gifFindImage n d size gctOff gctEntries tIdx hasT off = .ok g →
      ∃ s' blk, ExS Gen.prog s Gen.ni_gif_header_loop1
          (.ret (some (.int ⟨32, true⟩ 0))) s' ∧
        s'.mem info = some blk ∧ blk.length = 40 ∧ s'.mem bd = some d ∧ s'.ro = false ∧
      s'.mem = s.mem.upd info blk ∧ blk = gifInfoBlock g
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hspec => by
      simp [gifFindImage] at hspec
  | n + 1, bd, info, size, gctOff, gctEntries, tIdx, hasT, off,
      d, infoBlk, s, g,
      hmemBd, hmemInfo, hinfoLen, hne, hd, hsize,
      hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7,
      hhasT, htIdx, hro, hgOff, hgEnt, hspec => by
      by_cases hlt : off < size
      · have hcond : EvE Gen.prog s (.bin .lt (some ⟨64, false⟩) (.var 3) (.var 1)) (boolVal true) :=
          EvE.bin (EvE.var hl3) (EvE.var hl1) (by
            rw [bin_u64_lt, decide_eq_true hlt])
        by_cases h3b : byteAt d off = 0x3b
        · simp [gifFindImage, hlt, h3b] at hspec
        · by_cases h21 : byteAt d off = 0x21
          · by_cases hlt2 : off + 1 < size
            · by_cases hf9 : byteAt d (off + 1) = 0xf9
              · by_cases hgce : (off + 8 ≤ size ∧ byteAt d (off + 2) = 4) ∧ byteAt d (off + 7) = 0
                · simp [gifFindImage, hlt, h21, hlt2, hf9, hgce.1.1, hgce.1.2, hgce.2] at hspec
                  obtain ⟨s1, hbody, h3_1, h6_1, h7_1, hmem1, hro1, hf0, hf1, hf2, hf4, hf5⟩ :=
                    ni_gif_loop_gce_step_exs bd info size off gctOff gctEntries d s
                      hmemBd hd hl0 hl1 hl2 hl3 hl4 hl5 hlt hlt2 hsize h21 hf9
                      hgce.1.2 (by omega) hgce.2 hro
                  have hbodyGen := gifLoopBody_to_gen s .cont s1 hbody
                  have hite : ExS Gen.prog s
                      (.ite (.bin .lt (some ⟨64, false⟩) (.var 3) (.var 1))
                        (seqPush gifLoopHead (seqPush gifLoopBranch (.ret (some (.const (.int ⟨32, true⟩ 19))))))
                        .brk) .cont s1 :=
                    ExS.ite hcond (truthy_boolVal true) hbodyGen
                  have hhasT1 : (if byteAt d (off + 3) &&& 1 ≠ 0 then 1 else 0) = 0 ∨
                      (if byteAt d (off + 3) &&& 1 ≠ 0 then 1 else 0) = 1 := by
                    split <;> simp
                  obtain ⟨s', blk, hrec, hblk, hlen, hbd, hro', frameEq,blockEq⟩ :=
                    ni_gif_header_loop1_exs n bd info size gctOff gctEntries
                      (byteAt d (off + 6)) (if byteAt d (off + 3) &&& 1 ≠ 0 then 1 else 0)
                      (off + 8) d infoBlk s1 g
                      (by rw [hmem1]; exact hmemBd) (by rw [hmem1]; exact hmemInfo)
                      hinfoLen hne hd hsize (by rw [hf0]; exact hl0) (by rw [hf1]; exact hl1)
                      (by rw [hf2]; exact hl2) h3_1 (by rw [hf4]; exact hl4) (by rw [hf5]; exact hl5)
                      h6_1 h7_1 hhasT1 (byteAt_lt d (off + 6)) hro1 hgOff hgEnt (by simpa using hspec)
                  exact ⟨s', blk, ExS.loop_next hite (Or.inr rfl) ExS.skip hrec, hblk, hlen, hbd, hro', by rw [frameEq,hmem1],blockEq⟩
                · simp [gifFindImage, hlt, h21, hlt2, hf9] at hspec
                  by_cases h8 : off + 8 ≤ size
                  · by_cases h4 : byteAt d (off + 2) = 4
                    · have h7n : byteAt d (off + 7) ≠ 0 := fun h => hgce ⟨⟨h8, h4⟩, h⟩
                      simp [h8, h4, h7n] at hspec
                    · simp [h8, h4] at hspec
                  · simp [h8] at hspec
              · cases hskip : gifSkipSubblocks size d size (off + 2) with
                | none =>
                    simp [gifFindImage, hlt, h21, hlt2, hf9, hskip] at hspec
                | some o =>
                    simp [gifFindImage, hlt, h21, hlt2, hf9, hskip] at hspec
                    obtain ⟨s1, hbody, h3_1, _, hmem1, hro1, hf0, hf1, hf2, hf4, hf5, hf6, hf7⟩ :=
                      ni_gif_loop_sub_step_exs bd info size off o gctOff gctEntries tIdx hasT d s
                        hmemBd hd hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hlt hlt2 hsize h21 hf9 hskip hro
                    have hbodyGen := gifLoopBody_to_gen s .cont s1 hbody
                    have hite : ExS Gen.prog s
                        (.ite (.bin .lt (some ⟨64, false⟩) (.var 3) (.var 1))
                          (seqPush gifLoopHead (seqPush gifLoopBranch (.ret (some (.const (.int ⟨32, true⟩ 19))))))
                          .brk) .cont s1 :=
                      ExS.ite hcond (truthy_boolVal true) hbodyGen
                    obtain ⟨s', blk, hrec, hblk, hlen, hbd, hro', frameEq,blockEq⟩ :=
                      ni_gif_header_loop1_exs n bd info size gctOff gctEntries tIdx hasT o
                        d infoBlk s1 g
                        (by rw [hmem1]; exact hmemBd) (by rw [hmem1]; exact hmemInfo)
                        hinfoLen hne hd hsize (by rw [hf0]; exact hl0) (by rw [hf1]; exact hl1)
                        (by rw [hf2]; exact hl2) h3_1 (by rw [hf4]; exact hl4) (by rw [hf5]; exact hl5)
                        (by rw [hf6]; exact hl6) (by rw [hf7]; exact hl7) hhasT htIdx hro1 hgOff hgEnt hspec
                    exact ⟨s', blk, ExS.loop_next hite (Or.inr rfl) ExS.skip hrec, hblk, hlen, hbd, hro', by rw [frameEq,hmem1],blockEq⟩
            · simp [gifFindImage, hlt, h21, hlt2] at hspec
          · by_cases h2c : byteAt d off = 0x2c
            · obtain ⟨s', blk, hbody, hblk, hlen, hbd, hro', frameEq,blockEq⟩ :=
                ni_gif_loop_desc_spec_exs n bd info size gctOff gctEntries tIdx hasT off d infoBlk s g
                  hmemBd hmemInfo hinfoLen hne hd hsize hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7
                  hhasT htIdx hro hgOff hgEnt hlt h2c hspec
              have hbodyGen := gifLoopBody_to_gen s (.ret (some (.int ⟨32, true⟩ 0))) s' hbody
              have hite : ExS Gen.prog s
                  (.ite (.bin .lt (some ⟨64, false⟩) (.var 3) (.var 1))
                    (seqPush gifLoopHead (seqPush gifLoopBranch (.ret (some (.const (.int ⟨32, true⟩ 19))))))
                    .brk) (.ret (some (.int ⟨32, true⟩ 0))) s' :=
                ExS.ite hcond (truthy_boolVal true) hbodyGen
              exact ⟨s', blk, ExS.loop_ret hite, hblk, hlen, hbd, hro', by rw [frameEq],blockEq⟩
            · simp [gifFindImage, hlt, h3b, h21, h2c] at hspec
      · simp [gifFindImage, hlt] at hspec

theorem ni_gif_header_prefix (m : Mem) (bd ob size : Nat) (d : List UInt8)
    (hm : m bd = some d) (hsize : size ≤ d.length) (hlen : d.length < 2 ^ 64)
    (hsize13 : 13 ≤ size)
    (hb0 : byteAt d 0 = 71)
    (hb1 : byteAt d 1 = 73)
    (hb2 : byteAt d 2 = 70)
    (hb3 : byteAt d 3 = 56)
    (hb4 : byteAt d 4 = 55 ∨ byteAt d 4 = 57)
    (hb5 : byteAt d 5 = 97)
    (hw0 : rd16le d 6 ≠ 0)
    (hh0 : rd16le d 8 ≠ 0)
    (hgctBound : gifTableEntries (byteAt d 10) ≠ 0 →
      13 + gifTableEntries (byteAt d 10) * 3 ≤ size) :
  let gctEntries := gifTableEntries (byteAt d 10)
  let gctSize := gctEntries * 3
  ∃ s9 : State,
      s9.mem = m ∧ s9.ro = false ∧
      s9.locals 0 = some (.ptr bd 0) ∧
      s9.locals 1 = some (.int ⟨64, false⟩ size) ∧
      s9.locals 2 = some (.ptr ob 0) ∧
      s9.locals 3 = some (.int ⟨64, false⟩ (if gctEntries = 0 then 13 else 13 + gctSize)) ∧
      s9.locals 4 = some (.int ⟨64, false⟩ (if gctEntries = 0 then 0 else 13)) ∧
      s9.locals 5 = some (.int ⟨64, false⟩ gctEntries) ∧
      s9.locals 6 = some (.int ⟨8, false⟩ 0) ∧
      s9.locals 7 = some (.int ⟨32, true⟩ 0) ∧
      (if gctEntries = 0 then 0 else 13) < 18446744073709551616 ∧
      gctEntries < 18446744073709551616 ∧
      ∀ r t, ExS Gen.prog s9 (.seq Gen.ni_gif_header_loop1 (.ret (some (.const (.int ⟨32,true⟩ 20))))) r t →
      ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int ⟨64, false⟩ size, .ptr ob 0], m, false⟩
      Gen.ni_gif_header.body r t := by
  let gctEntries := gifTableEntries (byteAt d 10)
  let gctSize := gctEntries * 3
  let s0 : State :=
    ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int ⟨64, false⟩ size, .ptr ob 0], m, false⟩
  have hc0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have hc1 : s0.locals 1 = some (.int ⟨64, false⟩ size) := rfl
  have hc2 : s0.locals 2 = some (.ptr ob 0) := rfl
  have hSet3 : ExS Gen.prog s0
      (.set 3 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13)))) .normal
      { s0 with locals := s0.locals.upd 3 (.int ⟨64, false⟩ 13) } :=
    ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 13 (by decide)))
  let s1 : State := { s0 with locals := s0.locals.upd 3 (.int ⟨64, false⟩ 13) }
  have hSet4 : ExS Gen.prog s1
      (.set 4 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal
      { s1 with locals := s1.locals.upd 4 (.int ⟨64, false⟩ 0) } :=
    ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 0 (by decide)))
  let s2 : State := { s1 with locals := s1.locals.upd 4 (.int ⟨64, false⟩ 0) }
  have hSet5 : ExS Gen.prog s2
      (.set 5 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal
      { s2 with locals := s2.locals.upd 5 (.int ⟨64, false⟩ 0) } :=
    ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 0 (by decide)))
  let s3 : State := { s2 with locals := s2.locals.upd 5 (.int ⟨64, false⟩ 0) }
  have hSet6 : ExS Gen.prog s3
      (.set 6 (.cast ⟨8, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal
      { s3 with locals := s3.locals.upd 6 (.int ⟨8, false⟩ 0) } :=
    ExS.set (EvE.cast (EvE.const _) (by simp [evalCast, IntTy.modulus]))
  let s4 : State := { s3 with locals := s3.locals.upd 6 (.int ⟨8, false⟩ 0) }
  have hSet7 : ExS Gen.prog s4
      (.set 7 (.const (.int ⟨32, true⟩ 0))) .normal
      { s4 with locals := s4.locals.upd 7 (.int ⟨32, true⟩ 0) } :=
    ExS.set (EvE.const _)
  let s5 : State := { s4 with locals := s4.locals.upd 7 (.int ⟨32, true⟩ 0) }
  have h0_5 : s5.locals 0 = some (.ptr bd 0) :=
    locals_upd_extract 7 (.int ⟨32, true⟩ 0) 0 (by decide)
      (locals_upd_extract 6 (.int ⟨8, false⟩ 0) 0 (by decide)
        (locals_upd_extract 5 (.int ⟨64, false⟩ 0) 0 (by decide)
          (locals_upd_extract 4 (.int ⟨64, false⟩ 0) 0 (by decide)
            (locals_upd_extract 3 (.int ⟨64, false⟩ 13) 0 (by decide) hc0))))
  have h1_5 : s5.locals 1 = some (.int ⟨64, false⟩ size) :=
    locals_upd_extract 7 (.int ⟨32, true⟩ 0) 1 (by decide)
      (locals_upd_extract 6 (.int ⟨8, false⟩ 0) 1 (by decide)
        (locals_upd_extract 5 (.int ⟨64, false⟩ 0) 1 (by decide)
          (locals_upd_extract 4 (.int ⟨64, false⟩ 0) 1 (by decide)
            (locals_upd_extract 3 (.int ⟨64, false⟩ 13) 1 (by decide) hc1))))
  have h2_5 : s5.locals 2 = some (.ptr ob 0) :=
    locals_upd_extract 7 (.int ⟨32, true⟩ 0) 2 (by decide)
      (locals_upd_extract 6 (.int ⟨8, false⟩ 0) 2 (by decide)
        (locals_upd_extract 5 (.int ⟨64, false⟩ 0) 2 (by decide)
          (locals_upd_extract 4 (.int ⟨64, false⟩ 0) 2 (by decide)
            (locals_upd_extract 3 (.int ⟨64, false⟩ 13) 2 (by decide) hc2))))
  have hm5 : s5.mem bd = some d := by simpa [s5, s4, s3, s2, s1] using hm
  have castOk (i : Nat) : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ (byteAt d i))
      = .ok (.int ⟨32, false⟩ (byteAt d i)) := by
    have hv : byteAt d i < 2 ^ 32 := by have := byteAt_lt d i; omega
    simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hv]
  have lb (i : Nat) (hi : i < d.length) (hi31 : i < 2147483648) :
      EvE Gen.prog s5 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ i)) 1))
        (.int ⟨8, false⟩ (byteAt d i)) :=
    EvE.load (EvE.index (EvE.var h0_5) (EvE.const _)
        (ptrAdd_index_i32_zero s5.mem bd i d hm5 hi31 (by omega)))
      (load_byte_dyn s5.mem bd d hm5 i hi)
  have neFalse (i c : Nat) (hi : i < d.length) (hi31 : i < 2147483648) (hb : byteAt d i = c) :
      EvE Gen.prog s5
        (.bin .ne (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ i)) 1)))
          (.const (.int ⟨32, false⟩ c))) (boolVal false) := by
    have hdec : decide (byteAt d i ≠ c) = false := by rw [hb]; simp
    exact EvE.bin (EvE.cast (lb i hi hi31) (castOk i)) (EvE.const _) (by rw [bin_u32_ne, hdec])
  have neTrue (i c : Nat) (hi : i < d.length) (hi31 : i < 2147483648) (hb : byteAt d i ≠ c) :
      EvE Gen.prog s5
        (.bin .ne (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ i)) 1)))
          (.const (.int ⟨32, false⟩ c))) (boolVal true) := by
    have hdec : decide (byteAt d i ≠ c) = true := decide_eq_true hb
    exact EvE.bin (EvE.cast (lb i hi hi31) (castOk i)) (EvE.const _) (by rw [bin_u32_ne, hdec])
  have hSkipParam : ExS Gen.prog s5
      (.ite (.lor (.bin .eq none (.var 0) (.const .null)) (.bin .eq none (.var 2) (.const .null)))
        (.ret (some (.const (.int ⟨32, true⟩ 18)))) .skip) .normal s5 :=
    ExS.ite
      (EvE.lor_false
        (EvE.bin (EvE.var h0_5) (EvE.const _) (by rfl)) (truthy_boolVal false)
        (EvE.bin (EvE.var h2_5) (EvE.const _) (by rfl)) (truthy_boolVal false))
      (truthy_boolVal false) ExS.skip
  have hSkipSize : ExS Gen.prog s5
      (.ite (.bin .lt (some ⟨64, false⟩) (.var 1)
                (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13))))
          (.ret (some (.const (.int ⟨32, true⟩ 1)))) .skip) .normal s5 :=
    ExS.ite
      (EvE.bin (EvE.var h1_5) (EvE.cast (EvE.const _) (u32_u64_cast 13 (by decide)))
        (by have hdec : decide (size < 13) = false := decide_eq_false (by omega); rw [bin_u64_lt, hdec]))
      (truthy_boolVal false) ExS.skip
  have n0 := neFalse 0 71 (by omega) (by omega) hb0
  have n1 := neFalse 1 73 (by omega) (by omega) hb1
  have n2 := neFalse 2 70 (by omega) (by omega) hb2
  have n3 := neFalse 3 56 (by omega) (by omega) hb3
  have hSkipSig1 : ExS Gen.prog s5
      (.ite (.lor (.lor (.lor
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 1))) (.const (.int ⟨32, false⟩ 71)))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 1))) (.const (.int ⟨32, false⟩ 73))))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 2)) 1))) (.const (.int ⟨32, false⟩ 70))))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 3)) 1))) (.const (.int ⟨32, false⟩ 56))))
        (.ret (some (.const (.int ⟨32, true⟩ 1)))) .skip) .normal s5 :=
    ExS.ite
      (EvE.lor_false
        (EvE.lor_false
          (EvE.lor_false n0 (truthy_boolVal false) n1 (truthy_boolVal false))
          (truthy_boolVal false) n2 (truthy_boolVal false))
        (truthy_boolVal false) n3 (truthy_boolVal false))
      (truthy_boolVal false) ExS.skip
  have hSkipSig2 : ExS Gen.prog s5
      (.ite (.land
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 4)) 1))) (.const (.int ⟨32, false⟩ 55)))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 4)) 1))) (.const (.int ⟨32, false⟩ 57))))
        (.ret (some (.const (.int ⟨32, true⟩ 1)))) .skip) .normal s5 := by
    rcases hb4 with hb4 | hb4
    · exact ExS.ite
        (EvE.land_false (neFalse 4 55 (by omega) (by omega) hb4) (truthy_boolVal false))
        (truthy_boolVal false) ExS.skip
    · exact ExS.ite
        (EvE.land_true (neTrue 4 55 (by omega) (by omega) (by rw [hb4]; decide))
          (truthy_boolVal true) (neFalse 4 57 (by omega) (by omega) hb4) (truthy_boolVal false))
        (truthy_boolVal false) ExS.skip
  have hSkipSig3 : ExS Gen.prog s5
      (.ite (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 5)) 1))) (.const (.int ⟨32, false⟩ 97)))
        (.ret (some (.const (.int ⟨32, true⟩ 1)))) .skip) .normal s5 :=
    ExS.ite (neFalse 5 97 (by omega) (by omega) hb5) (truthy_boolVal false) ExS.skip
  let s6 : State := { s5 with mem := m, locals := s5.locals.upd 8 (.int ⟨16, false⟩ (rd16le d 6)) }
  have hw6 : ExS Gen.prog s5
      (.call (some 8) 0 [(.index (.var 0) (.const (.int ⟨32, true⟩ 6)) 1)]) .normal s6 :=
    ExS.call_dst (EvArgs.cons (ev_ptr_const hm5 h0_5 (by omega) (by omega)) EvArgs.nil)
      (show Gen.prog 0 = some Gen.ni_read_u16le from rfl)
      (show Gen.ni_read_u16le.params.length = 1 from rfl)
      (ni_read_u16le_exs m bd d hm 6 (by omega) hlen false)
  have h0_6 : s6.locals 0 = some (.ptr bd 0) :=
    locals_upd_extract 8 (.int ⟨16, false⟩ (rd16le d 6)) 0 (by decide) h0_5
  have hm6 : s6.mem bd = some d := by rw [show s6.mem = m from rfl]; exact hm
  let s7 : State := { s6 with mem := m, locals := s6.locals.upd 9 (.int ⟨16, false⟩ (rd16le d 8)) }
  have hw8 : ExS Gen.prog s6
      (.call (some 9) 0 [(.index (.var 0) (.const (.int ⟨32, true⟩ 8)) 1)]) .normal s7 :=
    ExS.call_dst (EvArgs.cons (ev_ptr_const hm6 h0_6 (by omega) (by omega)) EvArgs.nil)
      (show Gen.prog 0 = some Gen.ni_read_u16le from rfl)
      (show Gen.ni_read_u16le.params.length = 1 from rfl)
      (ni_read_u16le_exs m bd d hm 8 (by omega) hlen false)
  have h0_7 : s7.locals 0 = some (.ptr bd 0) :=
    locals_upd_extract 9 (.int ⟨16, false⟩ (rd16le d 8)) 0 (by decide) h0_6
  have hm7 : s7.mem bd = some d := by rw [show s7.mem = m from rfl]; exact hm
  let s8 : State := { s7 with locals := s7.locals.upd 10 (.int ⟨8, false⟩ (byteAt d 10)) }
  have hSet10 : ExS Gen.prog s7
      (.set 10 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 10)) 1))) .normal s8 :=
    ExS.set (EvE.load (ev_ptr_const hm7 h0_7 (by omega) (by omega))
      (load_byte_dyn m bd d hm 10 (by omega)))
  have h0_8 : s8.locals 0 = some (.ptr bd 0) :=
    locals_upd_extract 10 (.int ⟨8, false⟩ (byteAt d 10)) 0 (by decide) h0_7
  have h1_8 : s8.locals 1 = some (.int ⟨64, false⟩ size) :=
    locals_upd_extract 10 (.int ⟨8, false⟩ (byteAt d 10)) 1 (by decide)
      (locals_upd_extract 9 (.int ⟨16, false⟩ (rd16le d 8)) 1 (by decide)
        (locals_upd_extract 8 (.int ⟨16, false⟩ (rd16le d 6)) 1 (by decide) h1_5))
  have h2_8 : s8.locals 2 = some (.ptr ob 0) :=
    locals_upd_extract 10 (.int ⟨8, false⟩ (byteAt d 10)) 2 (by decide)
      (locals_upd_extract 9 (.int ⟨16, false⟩ (rd16le d 8)) 2 (by decide)
        (locals_upd_extract 8 (.int ⟨16, false⟩ (rd16le d 6)) 2 (by decide) h2_5))
  have h3_8 : s8.locals 3 = some (.int ⟨64, false⟩ 13) := by
    simp [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
  have h4_8 : s8.locals 4 = some (.int ⟨64, false⟩ 0) := by
    simp [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
  have h5_8 : s8.locals 5 = some (.int ⟨64, false⟩ 0) := by
    simp [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
  have h6_8 : s8.locals 6 = some (.int ⟨8, false⟩ 0) := by
    simp [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
  have h7_8 : s8.locals 7 = some (.int ⟨32, true⟩ 0) := by
    simp [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
  have h8_8 : s8.locals 8 = some (.int ⟨16, false⟩ (rd16le d 6)) := by
    simp [s8, s7, s6, Locals.upd]
  have h9_8 : s8.locals 9 = some (.int ⟨16, false⟩ (rd16le d 8)) := by
    simp [s8, s7, Locals.upd]
  have h10_8 : s8.locals 10 = some (.int ⟨8, false⟩ (byteAt d 10)) := by
    simp [s8, Locals.upd]
  have hCast8 : evalCast ⟨32, false⟩ (.int ⟨16, false⟩ (rd16le d 6)) = .ok (.int ⟨32, false⟩ (rd16le d 6)) :=
    u16_u32_cast (rd16le d 6) (rd16le_lt d 6)
  have hCast9 : evalCast ⟨32, false⟩ (.int ⟨16, false⟩ (rd16le d 8)) = .ok (.int ⟨32, false⟩ (rd16le d 8)) :=
    u16_u32_cast (rd16le d 8) (rd16le_lt d 8)
  have hE8f : EvE Gen.prog s8
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 8)) (.const (.int ⟨32, false⟩ 0)))
      (boolVal false) :=
    EvE.bin (EvE.cast (EvE.var h8_8) hCast8) (EvE.const _)
      (by have hdec : decide (rd16le d 6 = 0) = false := decide_eq_false hw0; rw [bin_u32_eq, hdec])
  have hE9f : EvE Gen.prog s8
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 9)) (.const (.int ⟨32, false⟩ 0)))
      (boolVal false) :=
    EvE.bin (EvE.cast (EvE.var h9_8) hCast9) (EvE.const _)
      (by have hdec : decide (rd16le d 8 = 0) = false := decide_eq_false hh0; rw [bin_u32_eq, hdec])
  have hSkipDims : ExS Gen.prog s8
      (.ite (.lor
        (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 8)) (.const (.int ⟨32, false⟩ 0)))
        (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 9)) (.const (.int ⟨32, false⟩ 0))))
        (.ret (some (.const (.int ⟨32, true⟩ 2)))) .skip) .normal s8 :=
    ExS.ite (EvE.lor_false hE8f (truthy_boolVal false) hE9f (truthy_boolVal false))
      (truthy_boolVal false) ExS.skip
  have hCast10 : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ (byteAt d 10)) = .ok (.int ⟨32, false⟩ (byteAt d 10)) := by
    have hv : byteAt d 10 < 2 ^ 32 := by have := byteAt_lt d 10; omega
    simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hv]
  have hBand128 : EvE Gen.prog s8
      (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 10)) (.const (.int ⟨32, false⟩ 128)))
      (.int ⟨32, false⟩ (byteAt d 10 &&& 128)) :=
    EvE.bin (EvE.cast (EvE.var h10_8) hCast10) (EvE.const _) (bin_u32_band _ _)
  -- GCT branch and loop entry
  have hGctStep : ∃ s9,
      ExS Gen.prog s8
        (.ite (.bin .ne (some ⟨32, false⟩)
          (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 10)) (.const (.int ⟨32, false⟩ 128)))
          (.const (.int ⟨32, false⟩ 0)))
          (.seq (.set 11 (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))
            (.bin .add (some ⟨32, false⟩) (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 10)) (.const (.int ⟨32, false⟩ 7)))
              (.const (.int ⟨32, false⟩ 1)))))
          (.seq (.set 12 (.bin .mul (some ⟨64, false⟩) (.var 11) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))))
          (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13))) (.var 12)) (.var 1))
            (.ret (some (.const (.int ⟨32, true⟩ 3)))) .skip)
          (.seq (.set 4 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13))))
          (.seq (.set 5 (.var 11))
            (.set 3 (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13))) (.var 12)))))))) .skip)
        .normal s9 ∧
      s9.mem = m ∧ s9.ro = false ∧
      s9.locals 0 = some (.ptr bd 0) ∧
      s9.locals 1 = some (.int ⟨64, false⟩ size) ∧
      s9.locals 2 = some (.ptr ob 0) ∧
      s9.locals 3 = some (.int ⟨64, false⟩ (if gctEntries = 0 then 13 else 13 + gctSize)) ∧
      s9.locals 4 = some (.int ⟨64, false⟩ (if gctEntries = 0 then 0 else 13)) ∧
      s9.locals 5 = some (.int ⟨64, false⟩ gctEntries) ∧
      s9.locals 6 = some (.int ⟨8, false⟩ 0) ∧
      s9.locals 7 = some (.int ⟨32, true⟩ 0) := by
    by_cases h128 : byteAt d 10 &&& 128 = 0
    · have hg0 : gctEntries = 0 := by simp [gctEntries, gifTableEntries, h128]
      have hGctFalse : EvE Gen.prog s8
          (.bin .ne (some ⟨32, false⟩)
            (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 10)) (.const (.int ⟨32, false⟩ 128)))
            (.const (.int ⟨32, false⟩ 0))) (boolVal false) :=
        EvE.bin hBand128 (EvE.const _)
          (by rw [bin_u32_ne]; simp [h128])
      refine ⟨s8, ExS.ite hGctFalse (truthy_boolVal false) ExS.skip,
        rfl, rfl, h0_8, h1_8, h2_8, ?_, ?_, ?_, h6_8, h7_8⟩
      · simp [hg0, h3_8]
      · simp [hg0, h4_8]
      · simp [hg0, h5_8]
    · have hgnz : gctEntries ≠ 0 := by simp [gctEntries, gifTableEntries, h128]
      have hgb := hgctBound hgnz
      have hGctTrue : EvE Gen.prog s8
          (.bin .ne (some ⟨32, false⟩)
            (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 10)) (.const (.int ⟨32, false⟩ 128)))
            (.const (.int ⟨32, false⟩ 0))) (boolVal true) :=
        EvE.bin hBand128 (EvE.const _)
          (by rw [bin_u32_ne, decide_eq_true h128])
      have hBand7 : EvE Gen.prog s8
          (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 10)) (.const (.int ⟨32, false⟩ 7)))
          (.int ⟨32, false⟩ (byteAt d 10 &&& 7)) :=
        EvE.bin (EvE.cast (EvE.var h10_8) hCast10) (EvE.const _) (bin_u32_band _ _)
      have hshlAmt : (byteAt d 10 &&& 7) + 1 < 32 := by
        have := Nat.and_le_right (n := byteAt d 10) (m := 7); omega
      have hAdd1 : EvE Gen.prog s8
          (.bin .add (some ⟨32, false⟩)
            (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 10)) (.const (.int ⟨32, false⟩ 7)))
            (.const (.int ⟨32, false⟩ 1)))
          (.int ⟨32, false⟩ ((byteAt d 10 &&& 7) + 1)) :=
        EvE.bin hBand7 (EvE.const _) (bin_u32_add _ _ (by omega))
      have hgEq : gctEntries = 2 ^ ((byteAt d 10 &&& 7) + 1) := by
        simp [gctEntries, gifTableEntries, h128]
      have hgle256 : gctEntries ≤ 256 := by
        rw [hgEq]
        have hband7 : (byteAt d 10 &&& 7) ≤ 7 := Nat.and_le_right (n := byteAt d 10) (m := 7)
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : (byteAt d 10 &&& 7) + 1 ≤ 8)
        simpa using this
      have hshlEv : EvE Gen.prog s8
          (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))
            (.bin .add (some ⟨32, false⟩)
              (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 10)) (.const (.int ⟨32, false⟩ 7)))
              (.const (.int ⟨32, false⟩ 1))))
          (.int ⟨64, false⟩ gctEntries) :=
        EvE.bin (EvE.cast (EvE.const _) (u32_u64_cast 1 (by decide))) hAdd1
          (by rw [hgEq]; exact bin_u64_shl_one ((byteAt d 10 &&& 7) + 1) (by omega))
      let s9a : State := { s8 with locals := s8.locals.upd 11 (.int ⟨64, false⟩ gctEntries) }
      have hSet11 : ExS Gen.prog s8
          (.set 11 (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))
            (.bin .add (some ⟨32, false⟩) (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 10)) (.const (.int ⟨32, false⟩ 7)))
              (.const (.int ⟨32, false⟩ 1))))) .normal s9a := ExS.set hshlEv
      have h11_9a : s9a.locals 11 = some (.int ⟨64, false⟩ gctEntries) := by simp [s9a]
      have h1_9a : s9a.locals 1 = some (.int ⟨64, false⟩ size) :=
        locals_upd_extract 11 (.int ⟨64, false⟩ gctEntries) 1 (by decide) h1_8
      let s9b : State := { s9a with locals := s9a.locals.upd 12 (.int ⟨64, false⟩ gctSize) }
      have hSet12 : ExS Gen.prog s9a
          (.set 12 (.bin .mul (some ⟨64, false⟩) (.var 11) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))))
          .normal s9b :=
        ExS.set (EvE.bin (EvE.var h11_9a) (EvE.cast (EvE.const _) (u32_u64_cast 3 (by decide)))
          (bin_u64_mul gctEntries 3 (by dsimp [gctSize]; omega)))
      have h12_9b : s9b.locals 12 = some (.int ⟨64, false⟩ gctSize) := by simp [s9b]
      have h1_9b : s9b.locals 1 = some (.int ⟨64, false⟩ size) :=
        locals_upd_extract 12 (.int ⟨64, false⟩ gctSize) 1 (by decide) h1_9a
      have h11_9b : s9b.locals 11 = some (.int ⟨64, false⟩ gctEntries) :=
        locals_upd_extract 12 (.int ⟨64, false⟩ gctSize) 11 (by decide) h11_9a
      have h13add : 13 + gctSize < 2 ^ 64 := by dsimp [gctSize]; omega
      have hAdd13 : EvE Gen.prog s9b
          (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13))) (.var 12))
          (.int ⟨64, false⟩ (13 + gctSize)) :=
        EvE.bin (EvE.cast (EvE.const _) (u32_u64_cast 13 (by decide))) (EvE.var h12_9b)
          (bin_u64_add 13 gctSize h13add)
      have hSkipGctGate : ExS Gen.prog s9b
          (.ite (.bin .gt (some ⟨64, false⟩)
            (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13))) (.var 12))
            (.var 1)) (.ret (some (.const (.int ⟨32, true⟩ 3)))) .skip) .normal s9b :=
        ExS.ite (EvE.bin hAdd13 (EvE.var h1_9b)
          (by rw [bin_u64_gt, decide_eq_false (by omega)])) (truthy_boolVal false) ExS.skip
      let s9c : State := { s9b with locals := s9b.locals.upd 4 (.int ⟨64, false⟩ 13) }
      have hSet4' : ExS Gen.prog s9b
          (.set 4 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13)))) .normal s9c :=
        ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 13 (by decide)))
      let s9d : State := { s9c with locals := s9c.locals.upd 5 (.int ⟨64, false⟩ gctEntries) }
      have h11_9c : s9c.locals 11 = some (.int ⟨64, false⟩ gctEntries) :=
        locals_upd_extract 4 (.int ⟨64, false⟩ 13) 11 (by decide) h11_9b
      have hSet5' : ExS Gen.prog s9c (.set 5 (.var 11)) .normal s9d :=
        ExS.set (EvE.var h11_9c)
      have h12_9d : s9d.locals 12 = some (.int ⟨64, false⟩ gctSize) :=
        locals_upd_extract 5 (.int ⟨64, false⟩ gctEntries) 12 (by decide)
          (locals_upd_extract 4 (.int ⟨64, false⟩ 13) 12 (by decide) h12_9b)
      let s9e : State := { s9d with locals := s9d.locals.upd 3 (.int ⟨64, false⟩ (13 + gctSize)) }
      have hSet3' : ExS Gen.prog s9d
          (.set 3 (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13))) (.var 12)))
          .normal s9e :=
        ExS.set (EvE.bin (EvE.cast (EvE.const _) (u32_u64_cast 13 (by decide))) (EvE.var h12_9d)
          (bin_u64_add 13 gctSize h13add))
      have hGctBody : ExS Gen.prog s8
          (.seq (.set 11 (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))
            (.bin .add (some ⟨32, false⟩) (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 10)) (.const (.int ⟨32, false⟩ 7)))
              (.const (.int ⟨32, false⟩ 1)))))
          (.seq (.set 12 (.bin .mul (some ⟨64, false⟩) (.var 11) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))))
          (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13))) (.var 12)) (.var 1))
            (.ret (some (.const (.int ⟨32, true⟩ 3)))) .skip)
          (.seq (.set 4 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13))))
          (.seq (.set 5 (.var 11))
            (.set 3 (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13))) (.var 12))))))))
          .normal s9e :=
        ExS.seq hSet11 (ExS.seq hSet12 (ExS.seq hSkipGctGate (ExS.seq hSet4' (ExS.seq hSet5' hSet3'))))
      refine ⟨s9e, ExS.ite hGctTrue (truthy_boolVal true) hGctBody, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact locals_upd_extract 3 (.int ⟨64, false⟩ (13 + gctSize)) 0 (by decide)
          (locals_upd_extract 5 (.int ⟨64, false⟩ gctEntries) 0 (by decide)
            (locals_upd_extract 4 (.int ⟨64, false⟩ 13) 0 (by decide)
              (locals_upd_extract 12 (.int ⟨64, false⟩ gctSize) 0 (by decide)
                (locals_upd_extract 11 (.int ⟨64, false⟩ gctEntries) 0 (by decide) h0_8))))
      · exact locals_upd_extract 3 (.int ⟨64, false⟩ (13 + gctSize)) 1 (by decide)
          (locals_upd_extract 5 (.int ⟨64, false⟩ gctEntries) 1 (by decide)
            (locals_upd_extract 4 (.int ⟨64, false⟩ 13) 1 (by decide)
              (locals_upd_extract 12 (.int ⟨64, false⟩ gctSize) 1 (by decide)
                (locals_upd_extract 11 (.int ⟨64, false⟩ gctEntries) 1 (by decide) h1_8))))
      · exact locals_upd_extract 3 (.int ⟨64, false⟩ (13 + gctSize)) 2 (by decide)
          (locals_upd_extract 5 (.int ⟨64, false⟩ gctEntries) 2 (by decide)
            (locals_upd_extract 4 (.int ⟨64, false⟩ 13) 2 (by decide)
              (locals_upd_extract 12 (.int ⟨64, false⟩ gctSize) 2 (by decide)
                (locals_upd_extract 11 (.int ⟨64, false⟩ gctEntries) 2 (by decide) h2_8))))
      · simp [s9e, hgnz]
      · simp [s9e, s9d, s9c, hgnz, Locals.upd]
      · simp [s9e, s9d, Locals.upd]
      · exact locals_upd_extract 3 (.int ⟨64, false⟩ (13 + gctSize)) 6 (by decide)
          (locals_upd_extract 5 (.int ⟨64, false⟩ gctEntries) 6 (by decide)
            (locals_upd_extract 4 (.int ⟨64, false⟩ 13) 6 (by decide)
              (locals_upd_extract 12 (.int ⟨64, false⟩ gctSize) 6 (by decide)
                (locals_upd_extract 11 (.int ⟨64, false⟩ gctEntries) 6 (by decide) h6_8))))
      · exact locals_upd_extract 3 (.int ⟨64, false⟩ (13 + gctSize)) 7 (by decide)
          (locals_upd_extract 5 (.int ⟨64, false⟩ gctEntries) 7 (by decide)
            (locals_upd_extract 4 (.int ⟨64, false⟩ 13) 7 (by decide)
              (locals_upd_extract 12 (.int ⟨64, false⟩ gctSize) 7 (by decide)
                (locals_upd_extract 11 (.int ⟨64, false⟩ gctEntries) 7 (by decide) h7_8))))
  obtain ⟨s9, hGct, hmem9, hro9, hl0_9, hl1_9, hl2_9, hl3_9, hl4_9, hl5_9, hl6_9, hl7_9⟩ := hGctStep
  have hgOff64 : (if gctEntries = 0 then 0 else 13) < 18446744073709551616 := by
    split <;> omega
  have hgEnt64 : gctEntries < 18446744073709551616 := by
    dsimp [gctEntries, gifTableEntries]
    by_cases hm128 : byteAt d 10 &&& 128 ≠ 0
    · simp [hm128]
      have hk : (byteAt d 10 &&& 7) + 1 ≤ 8 := by
        have := Nat.and_le_right (n := byteAt d 10) (m := 7); omega
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
      omega
    · simp [hm128]
  refine ⟨s9,hmem9,hro9,hl0_9,hl1_9,hl2_9,hl3_9,hl4_9,hl5_9,hl6_9,hl7_9,hgOff64,hgEnt64,?_⟩
  intro r t rest
  exact ExS.seq hSet3 <|
    ExS.seq hSet4 <|
    ExS.seq hSet5 <|
    ExS.seq hSet6 <|
    ExS.seq hSet7 <|
    ExS.seq hSkipParam <|
    ExS.seq hSkipSize <|
    ExS.seq hSkipSig1 <|
    ExS.seq hSkipSig2 <|
    ExS.seq hSkipSig3 <|
    ExS.seq hw6 <|
    ExS.seq hw8 <|
    ExS.seq hSet10 <|
    ExS.seq hSkipDims <|
    ExS.seq hGct <|
    rest

/-- Full `ni_gif_header` success-path refinement against `NANO.gifHeader`. -/
theorem ni_gif_header_ok_exs (m : Mem) (bd ob size : Nat) (d infoBlk : List UInt8)
    (g : GifInfo)
    (hm : m bd = some d) (hinfo : m ob = some infoBlk) (hinfoLen : infoBlk.length = 40)
    (hne : bd ≠ ob) (hsize : size ≤ d.length) (hlen : d.length < 2 ^ 64)
    (hspec : gifHeader size d = .ok g) :
    ∃ s' blk, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int ⟨64, false⟩ size, .ptr ob 0], m, false⟩
      Gen.ni_gif_header.body (.ret (some (.int ⟨32, true⟩ 0))) s' ∧
      s'.mem ob = some blk ∧ blk.length = 40 ∧ s'.mem bd = some d ∧ s'.ro = false ∧
      s'.mem = m.upd ob blk ∧ blk = gifInfoBlock g := by
  have hpre : ¬ (size < 13 ∨ gifSigOK d = false) := by
    intro hbad
    rcases hbad with hlt13 | hsig
    · simp [gifHeader, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, hlt13] at hspec
    · simp [gifHeader, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, hsig] at hspec
  have hsize13 : 13 ≤ size := by omega
  have hsig : gifSigOK d = true := by
    cases h : gifSigOK d
    · exact False.elim (hpre (Or.inr h))
    · rfl
  simp only [gifSigOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hsig
  have hb0 : byteAt d 0 = 71 := hsig.1
  have hb1 : byteAt d 1 = 73 := hsig.2.1
  have hb2 : byteAt d 2 = 70 := hsig.2.2.1
  have hb3 : byteAt d 3 = 56 := hsig.2.2.2.1
  have hb4 : byteAt d 4 = 55 ∨ byteAt d 4 = 57 := hsig.2.2.2.2.1
  have hb5 : byteAt d 5 = 97 := hsig.2.2.2.2.2
  have hw0 : rd16le d 6 ≠ 0 := by
    intro h
    simp [gifHeader, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
      show ¬ size < 13 from by omega,
      show gifSigOK d = true from by simp [gifSigOK, hb0, hb1, hb2, hb3, hb4, hb5], h] at hspec
  have hh0 : rd16le d 8 ≠ 0 := by
    intro h
    simp [gifHeader, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
      show ¬ size < 13 from by omega,
      show gifSigOK d = true from by simp [gifSigOK, hb0, hb1, hb2, hb3, hb4, hb5], h] at hspec
  let gctEntries := gifTableEntries (byteAt d 10)
  let gctSize := gctEntries * 3
  have hgctBound : gctEntries ≠ 0 → 13 + gctSize ≤ size := by
    intro hnz
    by_cases hgt : 13 + gctSize ≤ size
    · exact hgt
    · have hgt' : 13 + gctSize > size := by omega
      simp [gifHeader, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
        show ¬ size < 13 from by omega,
        show gifSigOK d = true from by simp [gifSigOK, hb0, hb1, hb2, hb3, hb4, hb5],
        hw0, hh0, hnz, gctEntries, gctSize, hgt'] at hspec
  have hfind : gifFindImage size d size
      (if gctEntries = 0 then 0 else 13) gctEntries 0 0
      (if gctEntries = 0 then 13 else 13 + gctSize) = .ok g := by
    have hmul : gctEntries ≠ 0 → sizeMulOK gctEntries 3 = true := by
      intro hnz
      have hle256 : gctEntries ≤ 256 := by
        dsimp [gctEntries, gifTableEntries]
        by_cases hm128 : byteAt d 10 &&& 128 ≠ 0
        · simp [hm128]
          have hk : (byteAt d 10 &&& 7) + 1 ≤ 8 := by
            have := Nat.and_le_right (n := byteAt d 10) (m := 7); omega
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
          simpa using this
        · simp [hm128]
      simp only [sizeMulOK, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq]
      right
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by
        have : sizeMax = 18446744073709551615 := rfl
        omega)
    by_cases hnz : gctEntries = 0
    · simp [gifHeader, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
        show ¬ size < 13 from by omega,
        show gifSigOK d = true from by simp [gifSigOK, hb0, hb1, hb2, hb3, hb4, hb5],
        hw0, hh0, hnz, gctEntries, gctSize] at hspec
      simpa [hnz] using hspec
    · have hmok := hmul hnz
      have hgb := hgctBound hnz
      simp [gifHeader, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
        show ¬ size < 13 from by omega,
        show gifSigOK d = true from by simp [gifSigOK, hb0, hb1, hb2, hb3, hb4, hb5],
        hw0, hh0, hnz, hmok, show ¬ 13 + gctEntries * 3 > size from by omega,
        gctEntries, gctSize] at hspec
      simpa [hnz, gctSize] using hspec
  obtain ⟨s9,hmem9,hro9,hl0_9,hl1_9,hl2_9,hl3_9,hl4_9,hl5_9,hl6_9,hl7_9,hgOff64,hgEnt64,cont⟩ := ni_gif_header_prefix m bd ob size d hm hsize hlen
    hsize13 hb0 hb1 hb2 hb3 hb4 hb5 hw0 hh0 hgctBound
  have hmemBd9 : s9.mem bd = some d := by rw [hmem9]; exact hm
  have hmemOb9 : s9.mem ob = some infoBlk := by rw [hmem9]; exact hinfo
  obtain ⟨s', blk, hLoop, hblk, hlen, hbd, hro', frameEq,blockEq⟩ :=
    ni_gif_header_loop1_exs size bd ob size
      (if gctEntries = 0 then 0 else 13) gctEntries 0 0
      (if gctEntries = 0 then 13 else 13 + gctSize)
      d infoBlk s9 g
      hmemBd9 hmemOb9 hinfoLen hne hlen hsize
      hl0_9 hl1_9 hl2_9 hl3_9 hl4_9 hl5_9 hl6_9 hl7_9
      (Or.inl rfl) (by decide) hro9 hgOff64 hgEnt64 hfind
  refine ⟨s', blk, ?_, hblk, hlen, hbd, hro', by rw [frameEq,hmem9],blockEq⟩
  exact cont _ _ (ExS.seq_ret hLoop)

end NANO.C.Proofs
