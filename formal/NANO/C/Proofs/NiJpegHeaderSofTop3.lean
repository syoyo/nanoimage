/-
  Top-level successful-path refinement of the generated SOF0 helper
  `ni_jpeg_header_sof` (fid 50).  All gate branches are false, the component
  loop runs to completion, and the final stores produce `ret 0`.

  This file is additive.  It reuses the statement aliases and ExS helpers of
  `NiJpegHeaderSofTop2`, the fuel-indexed component loop of
  `NiJpegHeaderSofLoop2`, and the gate evaluation lemmas of
  `NiJpegHeaderSof`.  The generated body is *not* definitionally equal to the
  convenient right-nested composition below; the bridge is made with
  `ExS.seq_assoc_iff`.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.C.Mono
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiJpegHeaderSpec
import NANO.C.Proofs.NiJpegHeaderSof
import NANO.C.Proofs.NiJpegHeaderSofFull
import NANO.C.Proofs.NiJpegHeaderSofLoop2
import NANO.C.Proofs.NiJpegHeaderSofTop2

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ### Store-statement shape lemmas

The prologue helper does not expose locals 5/6 of its final state.  Since the
prologue consists only of stores, we recover that information directly from
`ExS`. -/

private theorem sof3_exs_store_shape {p : Prog} {s s' : State} {ty a e o}
    (h : ExS p s (.store ty a e) o s') : o = .normal ∧ s'.locals = s.locals := by
  obtain ⟨K, hK⟩ := h
  have hh := hK (K + 2) (by omega)
  change Res.bind (evalExpr p (K + 1) s a)
    (fun pa => Res.bind (evalExpr p (K + 1) s e)
      (fun v => Res.bind (guard (!s.ro))
        (fun _ => Res.bind (store s.mem ty pa v)
          (fun m => .ok (.normal, { s with mem := m }))))) = .ok (o, s') at hh
  cases ha : evalExpr p (K + 1) s a with
  | ub => simp [ha] at hh
  | timeout => simp [ha] at hh
  | ok pa =>
      cases he : evalExpr p (K + 1) s e with
      | ub => simp [ha, he] at hh
      | timeout => simp [ha, he] at hh
      | ok v =>
          by_cases hro : s.ro = true
          · have hnot : guard (!s.ro) = .ub := by simp [guard, hro]
            rw [hnot] at hh
            simp [ha, he] at hh
          · have hnot : guard (!s.ro) = .ok () := by simp [guard, hro]
            rw [hnot] at hh
            cases hst : store s.mem ty pa v with
            | ub => simp [ha, he, hst] at hh
            | timeout => simp [ha, he, hst] at hh
            | ok m =>
                simp [ha, he, hst] at hh
                exact ⟨hh.1.symm, by rw [← hh.2]⟩

private theorem sof3_exs_seq_split_store {p : Prog} {s s' : State}
    {ty a e b r} (h : ExS p s (.seq (.store ty a e) b) r s') :
    ∃ s1, ExS p s (.store ty a e) .normal s1 ∧ ExS p s1 b r s' := by
  obtain ⟨K, hK⟩ := h
  have hh := hK (K + 2) (by omega)
  change Res.bind (execStmt p (K + 1) s (.store ty a e))
      (fun x => match x.1 with
        | .normal => execStmt p (K + 1) x.2 b
        | o => .ok (o, x.2)) = .ok (r, s') at hh
  cases hsub : execStmt p (K + 1) s (.store ty a e) with
  | ub => simp [hsub] at hh
  | timeout => simp [hsub] at hh
  | ok res =>
      rcases res with ⟨o1, s1⟩
      have hstE : ExS p s (.store ty a e) o1 s1 :=
        ⟨K + 1, fun m hm => execStmt_mono p (K + 1) s (.store ty a e) o1 s1 hsub m hm⟩
      have ho1 : o1 = .normal := (sof3_exs_store_shape hstE).1
      subst o1
      rw [hsub] at hh
      simp only [Res.bind_ok] at hh
      exact ⟨s1, hstE,
        ⟨K + 1, fun m hm => execStmt_mono p (K + 1) s1 b r s' hh m hm⟩⟩

private theorem sof3_exs_prologue_locals (s s' : State)
    (h : ExS Gen.prog s sof2Prologue .normal s') : s'.locals = s.locals := by
  dsimp [sof2Prologue] at h
  obtain ⟨s1, h1, h23⟩ := sof3_exs_seq_split_store h
  obtain ⟨s2, h2, h34⟩ := sof3_exs_seq_split_store h23
  obtain ⟨s3, h3, h4⟩ := sof3_exs_seq_split_store h34
  rw [(sof3_exs_store_shape h4).2, (sof3_exs_store_shape h3).2,
    (sof3_exs_store_shape h2).2, (sof3_exs_store_shape h1).2]

/-! ### Statement aliases matching the generated body -/

def sof3Set5 : Stmt := .set 5 (.cast sfU8 (.const (.int sfU32 1)))
def sof3Set6 : Stmt := .set 6 (.cast sfU8 (.const (.int sfU32 1)))

def sof3Gate21 : Stmt :=
  .ite (.bin .lt (some sfU64) (.var 3) (.cast sfU64 (.const (.int sfU32 6))))
    (.ret (some (.const (.int sfI32 21)))) .skip

def sof3Gate22 : Stmt :=
  .ite (.lor (.lor (.bin .ne (some sfU32)
          (.cast sfU32 (.load (.int sfU8) (.field (.var 1) 19)))
          (.const (.int sfU32 8)))
        (.bin .eq (some sfU32) (.load (.int sfU32) (.field (.var 1) 8))
          (.const (.int sfU32 0))))
      (.bin .eq (some sfU32) (.load (.int sfU32) (.field (.var 1) 12))
        (.const (.int sfU32 0))))
    (.ret (some (.const (.int sfI32 22)))) .skip

def sof3Gate6 : Stmt :=
  .ite (.land (.bin .ne (some sfU32)
          (.cast sfU32 (.load (.int sfU8) (.field (.var 1) 22)))
          (.const (.int sfU32 1)))
        (.bin .ne (some sfU32)
          (.cast sfU32 (.load (.int sfU8) (.field (.var 1) 22)))
          (.const (.int sfU32 3))))
    (.ret (some (.const (.int sfI32 6)))) .skip

def sof3Gate23 : Stmt :=
  .ite (.bin .lt (some sfU64) (.var 3)
    (.cast sfU64 (.bin .add (some sfU32) (.const (.int sfU32 6))
      (.bin .mul (some sfU32) (.const (.int sfU32 3))
        (.cast sfU32 (.load (.int sfU8) (.field (.var 1) 22)))))))
    (.ret (some (.const (.int sfI32 23)))) .skip

def sof3Set4 : Stmt := .set 4 (.cast sfU8 (.const (.int sfU32 0)))

/-- Everything after the prologue, with the exact association used by the
    generated body (including the left-nested `set4 ; loop` pair). -/
def sof3Rest : Stmt :=
  .seq sof3Gate22 (.seq sof3Gate6 (.seq sof3Gate23
    (.seq (.seq sof3Set4 Gen.ni_jpeg_header_sof_loop0) sof2FinalStores)))

/-! ### Top-level theorem -/

theorem ni_jpeg_header_sof_full_exs
    (m : Mem) (bd ip off sdl : Nat) (d blk : List UInt8) (ro : Bool)
    (prec wid hgt ncomp chan : Nat) (id raw q : Nat → Nat)
    (hro : ro = false)
    (hm : m bd = some d) (hinfo : m ip = some blk) (hbdne : bd ≠ ip)
    (hdlen : d.length < 18446744073709551616)
    (hblklen : blk.length = 3328)
    (hsdl6 : 6 ≤ sdl)
    (hID : (d.drop off).take 1 = [prec.toUInt8]) (hprec8 : prec < 256)
    (hhgt : rd16be d (off + 1) = hgt) (hhgt16 : hgt < 65536)
    (hwid : rd16be d (off + 3) = wid) (hwid16 : wid < 65536)
    (hnc : (d.drop (off + 5)).take 1 = [ncomp.toUInt8]) (hncomp8 : ncomp < 256)
    (hoff6 : off + 6 ≤ d.length)
    (hprecEq : prec = 8) (hwidNe : wid ≠ 0) (hhgtNe : hgt ≠ 0)
    (hncompVal : ncomp = 1 ∨ ncomp = 3)
    (hsdl23 : 6 + 3 * ncomp ≤ sdl)
    (hcompLen : off + 6 + 3 * ncomp ≤ d.length)
    (hid8 : ∀ j, j < ncomp → id j < 256)
    (hraw8 : ∀ j, j < ncomp → raw j < 256)
    (hq8 : ∀ j, j < ncomp → q j < 256)
    (hId : ∀ j, j < ncomp → (d.drop (off + 6 + j * 3)).take 1 = [(id j).toUInt8])
    (hRaw : ∀ j, j < ncomp → (d.drop (off + 7 + j * 3)).take 1 = [(raw j).toUInt8])
    (hQ : ∀ j, j < ncomp → (d.drop (off + 8 + j * 3)).take 1 = [(q j).toUInt8])
    (hgood : ∀ j, j < ncomp → sfGood raw q j)
    (hchan : (blk.drop 18).take 1 = [chan.toUInt8]) (hchan8 : chan < 256) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int sfU64 off, .int sfU64 sdl], m, ro⟩
      Gen.ni_jpeg_header_sof.body (.ret (some (.int sfI32 0))) s' ∧
      s'.mem = m.upd ip (sof2FinalBlock
        (sfCompsFrom (sof2PrologueBlock blk prec hgt wid ncomp) ncomp id
          (fun j => raw j / 16) (fun j => raw j % 16) q)
        (sfMaxAcc 1 (fun j => raw j / 16) ncomp)
        (sfMaxAcc 1 (fun j => raw j % 16) ncomp) ncomp chan) ∧
      s'.ro = false ∧
      s'.locals 0 = some (.ptr bd 0) ∧ s'.locals 1 = some (.ptr ip 0) ∧
      s'.locals 2 = some (.int sfU64 off) ∧ s'.locals 3 = some (.int sfU64 sdl) := by
  let s0 : State := ⟨frameLocals [0, 1, 2, 3]
    [.ptr bd 0, .ptr ip 0, .int sfU64 off, .int sfU64 sdl], m, ro⟩
  have hl0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have hl1 : s0.locals 1 = some (.ptr ip 0) := rfl
  have hl2 : s0.locals 2 = some (.int sfU64 off) := rfl
  have hl3 : s0.locals 3 = some (.int sfU64 sdl) := rfl
  have hmD0 : s0.mem bd = some d := hm
  have hmI0 : s0.mem ip = some blk := hinfo
  have hro0 : s0.ro = false := hro
  -- Initializers of locals 5 and 6.
  let s1 : State := { s0 with locals := s0.locals.upd 5 (.int sfU8 1) }
  have hs5 : ExS Gen.prog s0 sof3Set5 .normal s1 := by
    dsimp [sof3Set5, s1]
    exact ExS.set (EvE.cast (EvE.const _) sf_cast_one_u8)
  have hl5_1 : s1.locals 5 = some (.int sfU8 1) := by simp [s1]
  have hl0_1 : s1.locals 0 = some (.ptr bd 0) := hl0
  have hl1_1 : s1.locals 1 = some (.ptr ip 0) := hl1
  have hl2_1 : s1.locals 2 = some (.int sfU64 off) := hl2
  have hl3_1 : s1.locals 3 = some (.int sfU64 sdl) := hl3
  have hmD1 : s1.mem bd = some d := hm
  have hmI1 : s1.mem ip = some blk := hinfo
  have hro1 : s1.ro = false := hro
  let s2 : State := { s1 with locals := s1.locals.upd 6 (.int sfU8 1) }
  have hs6 : ExS Gen.prog s1 sof3Set6 .normal s2 := by
    dsimp [sof3Set6, s2]
    exact ExS.set (EvE.cast (EvE.const _) sf_cast_one_u8)
  have hl5_2 : s2.locals 5 = some (.int sfU8 1) := hl5_1
  have hl6_2 : s2.locals 6 = some (.int sfU8 1) := by simp [s2]
  have hl0_2 : s2.locals 0 = some (.ptr bd 0) := hl0_1
  have hl1_2 : s2.locals 1 = some (.ptr ip 0) := hl1_1
  have hl2_2 : s2.locals 2 = some (.int sfU64 off) := hl2_1
  have hl3_2 : s2.locals 3 = some (.int sfU64 sdl) := hl3_1
  have hmD2 : s2.mem bd = some d := hm
  have hmI2 : s2.mem ip = some blk := hinfo
  have hro2 : s2.ro = false := hro
  -- Gate 21: segment not truncated.
  have hs21 : ExS Gen.prog s2 sof3Gate21 .normal s2 := by
    have hc6 : EvE Gen.prog s2 (.cast sfU64 (.const (.int sfU32 6))) (.int sfU64 6) :=
      EvE.cast (EvE.const _) (u32_u64_cast 6 (by omega))
    have hgate : EvE Gen.prog s2
        (.bin .lt (some sfU64) (.var 3) (.cast sfU64 (.const (.int sfU32 6))))
        (boolVal false) :=
      EvE.bin (EvE.var hl3_2) hc6
        (by rw [bin_u64_lt]; simp [show ¬ sdl < 6 from by omega])
    dsimp [sof3Gate21]
    exact ExS.ite hgate (truthy_boolVal false) ExS.skip
  -- Prologue stores.
  obtain ⟨s6, hpro, hmemP, hroP, hl0P, hl1P, hl2P, hl3P⟩ :=
    sof2_prologue_exs s2 bd ip off prec hgt wid ncomp d blk
      hl0_2 hl1_2 hl2_2 hmD2 hmI2 hro2 hbdne hblklen hdlen hoff6
      hID hprec8 hhgt hhgt16 hwid hwid16 hnc hncomp8
  let blkP := sof2PrologueBlock blk prec hgt wid ncomp
  have hmIP : s6.mem ip = some blkP := by
    rw [hmemP]
    dsimp [blkP]
    simp [Mem.upd, hinfo]
  have hmDP : s6.mem bd = some d := by
    rw [hmemP]
    simp [Mem.upd, hbdne]
    change m bd = some d
    exact hm
  have hroP' : s6.ro = false := by rw [hroP]; exact hro2
  have hlocP : s6.locals = s2.locals := sof3_exs_prologue_locals s2 s6 hpro
  have hl5_P : s6.locals 5 = some (.int sfU8 1) := by rw [hlocP]; exact hl5_2
  have hl6_P : s6.locals 6 = some (.int sfU8 1) := by rw [hlocP]; exact hl6_2
  obtain ⟨hlen1, hlen2, hlen3, hlenP⟩ := sof2_prologue_lengths blk prec hgt wid ncomp hblklen
  have hlenP' : blkP.length = 3328 := by dsimp [blkP]; exact hlenP
  have hslP19 : (blkP.drop 19).take 1 = [prec.toUInt8] := by
    dsimp [blkP]
    exact sof2_prologue_slice19 blk prec hgt wid ncomp hblklen hprec8
  have hslP8 : (blkP.drop 8).take 4 = encodeLE 4 wid := by
    dsimp [blkP]
    exact sof2_prologue_slice8 blk prec hgt wid ncomp hblklen (by omega)
  have hslP12 : (blkP.drop 12).take 4 = encodeLE 4 hgt := by
    dsimp [blkP]
    exact sof2_prologue_slice12 blk prec hgt wid ncomp hblklen (by omega) (by omega)
  have hslP22 : (blkP.drop 22).take 1 = [ncomp.toUInt8] := by
    dsimp [blkP]
    exact sof2_prologue_slice22 blk prec hgt wid ncomp hblklen hncomp8
  have hslP18 : (blkP.drop 18).take 1 = [chan.toUInt8] := by
    dsimp [blkP]
    exact sof2_prologue_slice18 blk prec hgt wid ncomp chan hblklen hchan
  -- Gate 22: valid precision/geometry.
  have hs22 : ExS Gen.prog s6 sof3Gate22 .normal s6 := by
    have hpE : EvE Gen.prog s6 (.load (.int sfU8) (.field (.var 1) 19))
        (.int sfU8 prec) :=
      EvE.load (sf_field s6 ip 19 blkP hl1P hmIP (by rw [hlenP']; omega))
        (jhLoadU8 hmIP hslP19 (by rw [hlenP']; omega) hprec8)
    have hwE : EvE Gen.prog s6 (.load (.int sfU32) (.field (.var 1) 8))
        (.int sfU32 wid) :=
      EvE.load (sf_field s6 ip 8 blkP hl1P hmIP (by rw [hlenP']; omega))
        (jhLoadU32 hmIP hslP8 (by rw [hlenP']; omega) (by omega : wid < 4294967296))
    have hhE : EvE Gen.prog s6 (.load (.int sfU32) (.field (.var 1) 12))
        (.int sfU32 hgt) :=
      EvE.load (sf_field s6 ip 12 blkP hl1P hmIP (by rw [hlenP']; omega))
        (jhLoadU32 hmIP hslP12 (by rw [hlenP']; omega) (by omega : hgt < 4294967296))
    have hcP : EvE Gen.prog s6
        (.cast sfU32 (.load (.int sfU8) (.field (.var 1) 19))) (.int sfU32 prec) :=
      EvE.cast hpE (sf_cast_u8_u32 hprec8)
    have hneP : EvE Gen.prog s6
        (.bin .ne (some sfU32) (.cast sfU32 (.load (.int sfU8) (.field (.var 1) 19)))
          (.const (.int sfU32 8))) (boolVal false) :=
      EvE.bin hcP (EvE.const _) (by rw [bin_u32_ne]; simp [hprecEq])
    have hzW : EvE Gen.prog s6
        (.bin .eq (some sfU32) (.load (.int sfU32) (.field (.var 1) 8))
          (.const (.int sfU32 0))) (boolVal false) :=
      EvE.bin hwE (EvE.const _) (by rw [bin_u32_eq]; simp [hwidNe])
    have hzH : EvE Gen.prog s6
        (.bin .eq (some sfU32) (.load (.int sfU32) (.field (.var 1) 12))
          (.const (.int sfU32 0))) (boolVal false) :=
      EvE.bin hhE (EvE.const _) (by rw [bin_u32_eq]; simp [hhgtNe])
    have hgate : EvE Gen.prog s6
        (.lor (.lor (.bin .ne (some sfU32)
            (.cast sfU32 (.load (.int sfU8) (.field (.var 1) 19)))
            (.const (.int sfU32 8)))
          (.bin .eq (some sfU32) (.load (.int sfU32) (.field (.var 1) 8))
            (.const (.int sfU32 0))))
        (.bin .eq (some sfU32) (.load (.int sfU32) (.field (.var 1) 12))
          (.const (.int sfU32 0)))) (boolVal false) :=
      EvE.lor_false
        (EvE.lor_false hneP (truthy_boolVal false) hzW (truthy_boolVal false))
        (truthy_boolVal false) hzH (truthy_boolVal false)
    dsimp [sof3Gate22]
    exact ExS.ite hgate (truthy_boolVal false) ExS.skip
  -- Gate 6: supported component count.
  have hs6gate : ExS Gen.prog s6 sof3Gate6 .normal s6 := by
    have hnE : EvE Gen.prog s6 (.load (.int sfU8) (.field (.var 1) 22))
        (.int sfU8 ncomp) :=
      EvE.load (sf_field s6 ip 22 blkP hl1P hmIP (by rw [hlenP']; omega))
        (jhLoadU8 hmIP hslP22 (by rw [hlenP']; omega) hncomp8)
    have hc : EvE Gen.prog s6
        (.cast sfU32 (.load (.int sfU8) (.field (.var 1) 22))) (.int sfU32 ncomp) :=
      EvE.cast hnE (sf_cast_u8_u32 hncomp8)
    have hgate : EvE Gen.prog s6
        (.land (.bin .ne (some sfU32)
            (.cast sfU32 (.load (.int sfU8) (.field (.var 1) 22)))
            (.const (.int sfU32 1)))
          (.bin .ne (some sfU32)
            (.cast sfU32 (.load (.int sfU8) (.field (.var 1) 22)))
            (.const (.int sfU32 3)))) (boolVal false) := by
      by_cases h1 : ncomp = 1
      · have hne1F : EvE Gen.prog s6
            (.bin .ne (some sfU32)
              (.cast sfU32 (.load (.int sfU8) (.field (.var 1) 22)))
              (.const (.int sfU32 1))) (boolVal false) :=
          EvE.bin hc (EvE.const _) (by rw [bin_u32_ne]; simp [h1])
        exact EvE.land_false hne1F (truthy_boolVal false)
      · have h3 : ncomp = 3 := by rcases hncompVal with h | h <;> omega
        have hne1T : EvE Gen.prog s6
            (.bin .ne (some sfU32)
              (.cast sfU32 (.load (.int sfU8) (.field (.var 1) 22)))
              (.const (.int sfU32 1))) (boolVal true) :=
          EvE.bin hc (EvE.const _) (by rw [bin_u32_ne]; simp [h1])
        have hne3F : EvE Gen.prog s6
            (.bin .ne (some sfU32)
              (.cast sfU32 (.load (.int sfU8) (.field (.var 1) 22)))
              (.const (.int sfU32 3))) (boolVal false) :=
          EvE.bin hc (EvE.const _) (by rw [bin_u32_ne]; simp [h3])
        exact EvE.land_true hne1T (truthy_boolVal true) hne3F (truthy_boolVal false)
    dsimp [sof3Gate6]
    exact ExS.ite hgate (truthy_boolVal false) ExS.skip
  -- Gate 23: complete component descriptors.
  have hs23 : ExS Gen.prog s6 sof3Gate23 .normal s6 := by
    have hnE : EvE Gen.prog s6 (.load (.int sfU8) (.field (.var 1) 22))
        (.int sfU8 ncomp) :=
      EvE.load (sf_field s6 ip 22 blkP hl1P hmIP (by rw [hlenP']; omega))
        (jhLoadU8 hmIP hslP22 (by rw [hlenP']; omega) hncomp8)
    have hc : EvE Gen.prog s6
        (.cast sfU32 (.load (.int sfU8) (.field (.var 1) 22))) (.int sfU32 ncomp) :=
      EvE.cast hnE (sf_cast_u8_u32 hncomp8)
    have hmul : EvE Gen.prog s6
        (.bin .mul (some sfU32) (.const (.int sfU32 3))
          (.cast sfU32 (.load (.int sfU8) (.field (.var 1) 22))))
        (.int sfU32 (3 * ncomp)) :=
      EvE.bin (EvE.const _) hc (sf_bin_u32_mul 3 ncomp (by omega))
    have hadd : EvE Gen.prog s6
        (.bin .add (some sfU32) (.const (.int sfU32 6))
          (.bin .mul (some sfU32) (.const (.int sfU32 3))
            (.cast sfU32 (.load (.int sfU8) (.field (.var 1) 22)))))
        (.int sfU32 (6 + 3 * ncomp)) :=
      EvE.bin (EvE.const _) hmul (sf_bin_u32_add 6 (3 * ncomp) (by omega))
    have hcast : EvE Gen.prog s6
        (.cast sfU64 (.bin .add (some sfU32) (.const (.int sfU32 6))
          (.bin .mul (some sfU32) (.const (.int sfU32 3))
            (.cast sfU32 (.load (.int sfU8) (.field (.var 1) 22))))))
        (.int sfU64 (6 + 3 * ncomp)) :=
      EvE.cast hadd (u32_u64_cast (6 + 3 * ncomp) (by omega))
    have hgate : EvE Gen.prog s6
        (.bin .lt (some sfU64) (.var 3)
          (.cast sfU64 (.bin .add (some sfU32) (.const (.int sfU32 6))
            (.bin .mul (some sfU32) (.const (.int sfU32 3))
              (.cast sfU32 (.load (.int sfU8) (.field (.var 1) 22)))))))
        (boolVal false) :=
      EvE.bin (EvE.var hl3P) hcast
        (by rw [bin_u64_lt]; simp [show ¬ sdl < 6 + 3 * ncomp from by omega])
    dsimp [sof3Gate23]
    exact ExS.ite hgate (truthy_boolVal false) ExS.skip
  -- Component counter initialization.
  have hl4_P : s6.locals 4 = s2.locals 4 := by rw [hlocP]
  let s7 : State := { s6 with locals := s6.locals.upd 4 (.int sfU8 0) }
  have hl4_7 : s7.locals 4 = some (.int sfU8 0) := by
    change (s6.locals.upd 4 (.int sfU8 0)) 4 = some (.int sfU8 0)
    simp [hl4_P, s2, s1]
  have hs4 : ExS Gen.prog s6 sof3Set4 .normal s7 := by
    dsimp [sof3Set4, s7]
    exact ExS.set (EvE.cast (EvE.const _) (sf_cast_u32_u8 (by omega : 0 < 256)))
  have hl0_7 : s7.locals 0 = some (.ptr bd 0) := by change s6.locals 0 = _; exact hl0P
  have hl1_7 : s7.locals 1 = some (.ptr ip 0) := by change s6.locals 1 = _; exact hl1P
  have hl2_7 : s7.locals 2 = some (.int sfU64 off) := by change s6.locals 2 = _; exact hl2P
  have hl3_7 : s7.locals 3 = some (.int sfU64 sdl) := by change s6.locals 3 = _; exact hl3P
  have hl5_7 : s7.locals 5 = some (.int sfU8 (sfMaxAcc 1 (fun j => raw j / 16) 0)) := by
    change s6.locals 5 = some (.int sfU8 (sfMaxAcc 1 (fun j => raw j / 16) 0))
    rw [hl5_P]
    simp [sfMaxAcc]
  have hl6_7 : s7.locals 6 = some (.int sfU8 (sfMaxAcc 1 (fun j => raw j % 16) 0)) := by
    change s6.locals 6 = some (.int sfU8 (sfMaxAcc 1 (fun j => raw j % 16) 0))
    rw [hl6_P]
    simp [sfMaxAcc]
  have hmD7 : s7.mem bd = some d := hmDP
  have hmI7 : s7.mem ip = some blkP := hmIP
  have hro7 : s7.ro = false := hroP'
  have hncomp3 : ncomp ≤ 3 := by rcases hncompVal with h | h <;> omega
  -- Component loop.
  obtain ⟨sL, hloop, hl4L, hl5L, hl6L, hmemL, hroL,
    hl0L, hl1L, hl2L, hl3L⟩ :=
    sof_components_from_exs_fuel s7 bd ip off sdl ncomp 0 ncomp d blkP
      id raw q (fun j => raw j / 16) (fun j => raw j % 16) 1 1
      hl0_7 hl1_7 hl2_7 hl3_7 hl4_7 hl5_7 hl6_7 hmD7 hmI7 hro7 hbdne
      hncomp8 hncomp3 (by omega) (by omega) hlenP' hslP22
      hid8 hraw8 hq8 (by omega) (by omega)
      (fun j => rfl) (fun j => rfl)
      (fun j hj => by simpa [sfGood] using hgood j hj)
      hdlen (fun j hj => by omega) hId hRaw hQ
  let mhF := sfMaxAcc 1 (fun j => raw j / 16) ncomp
  let mvF := sfMaxAcc 1 (fun j => raw j % 16) ncomp
  let blkF := sfCompsFrom blkP ncomp id (fun j => raw j / 16) (fun j => raw j % 16) q
  have hmIF : sL.mem ip = some blkF := by
    rw [hmemL]
    dsimp [blkF]
    simp [Mem.upd, hmI7]
  have hmDF : sL.mem bd = some d := by
    rw [hmemL]
    simp [Mem.upd, hbdne, hmD7]
  have hlenF : blkF.length = 3328 := by
    dsimp [blkF]
    exact sfCompsFrom_length blkP ncomp id (fun j => raw j / 16) (fun j => raw j % 16) q
      hlenP' hncomp3
  have hslF22 : (blkF.drop 22).take 1 = [ncomp.toUInt8] := by
    dsimp [blkF]
    rw [sfCompsFrom_before blkP ncomp id (fun j => raw j / 16) (fun j => raw j % 16) q
      hlenP' hncomp3 22 1 (by omega)]
    exact hslP22
  have hslF18 : (blkF.drop 18).take 1 = [chan.toUInt8] := by
    dsimp [blkF]
    rw [sfCompsFrom_before blkP ncomp id (fun j => raw j / 16) (fun j => raw j % 16) q
      hlenP' hncomp3 18 1 (by omega)]
    exact hslP18
  have hmh8 : mhF < 256 := by
    dsimp [mhF]
    apply sfMaxAcc_lt_256
    · omega
    · intro j hj
      have hdiv : raw j / 16 ≤ raw j := Nat.div_le_self _ _
      have hr := hraw8 j hj
      omega
  have hmv8 : mvF < 256 := by
    dsimp [mvF]
    apply sfMaxAcc_lt_256
    · omega
    · intro j hj
      have hmod : raw j % 16 < 16 := Nat.mod_lt _ (by omega)
      omega
  -- Final stores and return.
  obtain ⟨s8, hfin, hmem8, hro8, hl08, hl18, hl28, hl38⟩ :=
    sof2_final_stores_exs sL ip blkF mhF mvF ncomp chan
      (by rw [hl1L]; exact hl1_7) hl5L hl6L hmIF
      (by rw [hroL]; exact hro7) hlenF hmh8 hmv8 hncomp8 hslF18 hchan8 hslF22
  -- Put everything after the prologue into the generated association.
  have hrest : ExS Gen.prog s6 sof3Rest (.ret (some (.int sfI32 0))) s8 := by
    dsimp [sof3Rest]
    exact ExS.seq hs22 (ExS.seq hs6gate (ExS.seq hs23
      (ExS.seq (ExS.seq hs4 hloop) hfin)))
  have hproRest : ExS Gen.prog s2 (.seq sof2Prologue sof3Rest)
      (.ret (some (.int sfI32 0))) s8 := ExS.seq hpro hrest
  have hproRest' : ExS Gen.prog s2
      (.seq (.store (.int sfU8) (.field (.var 1) 19)
          (.load (.int sfU8) (.index (.var 0) (.var 2) 1)))
        (.seq (.store (.int sfU32) (.field (.var 1) 12)
          (.cast sfU32 (.call 3 [(.index (.var 0)
            (.bin .add (some sfU64) (.var 2) (.cast sfU64 (.const (.int sfU32 1)))) 1)])))
          (.seq (.store (.int sfU32) (.field (.var 1) 8)
            (.cast sfU32 (.call 3 [(.index (.var 0)
              (.bin .add (some sfU64) (.var 2) (.cast sfU64 (.const (.int sfU32 3)))) 1)])))
            (.seq (.store (.int sfU8) (.field (.var 1) 22)
              (.load (.int sfU8) (.index (.var 0)
                (.bin .add (some sfU64) (.var 2) (.cast sfU64 (.const (.int sfU32 5)))) 1)))
              sof3Rest))))
      (.ret (some (.int sfI32 0))) s8 := by
    have hstep1 := (ExS.seq_assoc_iff).1 (by simpa [sof2Prologue] using hproRest)
    obtain ⟨sA, hA1, hA2⟩ := sof3_exs_seq_split_store hstep1
    have hstep2 := (ExS.seq_assoc_iff).1 hA2
    obtain ⟨sB, hB1, hB2⟩ := sof3_exs_seq_split_store hstep2
    have hstep3 := (ExS.seq_assoc_iff).1 hB2
    exact ExS.seq hA1 (ExS.seq hB1 hstep3)
  have hgenerated : ExS Gen.prog s0
      (.seq sof3Set5 (.seq sof3Set6 (.seq sof3Gate21
        (.seq (.store (.int sfU8) (.field (.var 1) 19)
            (.load (.int sfU8) (.index (.var 0) (.var 2) 1)))
          (.seq (.store (.int sfU32) (.field (.var 1) 12)
            (.cast sfU32 (.call 3 [(.index (.var 0)
              (.bin .add (some sfU64) (.var 2) (.cast sfU64 (.const (.int sfU32 1)))) 1)])))
          (.seq (.store (.int sfU32) (.field (.var 1) 8)
            (.cast sfU32 (.call 3 [(.index (.var 0)
              (.bin .add (some sfU64) (.var 2) (.cast sfU64 (.const (.int sfU32 3)))) 1)])))
          (.seq (.store (.int sfU8) (.field (.var 1) 22)
            (.load (.int sfU8) (.index (.var 0)
              (.bin .add (some sfU64) (.var 2) (.cast sfU64 (.const (.int sfU32 5)))) 1)))
            sof3Rest)))))))
      (.ret (some (.int sfI32 0))) s8 :=
    ExS.seq hs5 (ExS.seq hs6 (ExS.seq hs21 hproRest'))
  have hbody : ExS Gen.prog s0 Gen.ni_jpeg_header_sof.body
      (.ret (some (.int sfI32 0))) s8 := by
    simpa [Gen.ni_jpeg_header_sof, sof3Set5, sof3Set6, sof3Gate21, sof3Gate22,
      sof3Gate6, sof3Gate23, sof3Set4, sof3Rest, sof2FinalStores] using hgenerated
  -- Final state properties.
  have hmem7P : s7.mem = m.upd ip (sof2PrologueBlock blk prec hgt wid ncomp) := by
    change s6.mem = m.upd ip (sof2PrologueBlock blk prec hgt wid ncomp)
    exact hmemP
  have hmemFinal : s8.mem = m.upd ip (sof2FinalBlock
      (sfCompsFrom (sof2PrologueBlock blk prec hgt wid ncomp) ncomp id
        (fun j => raw j / 16) (fun j => raw j % 16) q)
      mhF mvF ncomp chan) := by
    rw [hmem8, hmemL, hmem7P]
    dsimp [blkF, mhF, mvF]
    rw [sf_mem_upd_upd, sf_mem_upd_upd]
  refine ⟨s8, hbody, hmemFinal, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hro8, hroL, hro7]
  · rw [hl08, hl0L, hl0_7]
  · rw [hl18, hl1L, hl1_7]
  · rw [hl28, hl2L, hl2_7]
  · rw [hl38, hl3L, hl3_7]

end NANO.C.Proofs
