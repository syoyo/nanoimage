/-
  Exact-state, fixed-normal-outcome variants of the `ni_jpeg_decode_into`
  loop refinements.

  The existing `loop4_exs`/`loop5_exs`/`loop6_exs`/`loop7_exs`/`loop8_exs`/
  `ni_jpeg_decode_mcu_exs` theorems only expose an existential outcome `o`
  with trivial `brk`/`ret` implications.  That shape is enough for the
  abstract stack but not for a concrete top theorem: the caller needs an
  execution of the *whole loop* with outcome exactly `.normal` and an exact
  description of the resulting state (locals, memory and `ro`).

  This file adds a fuel induction whose step hypothesis is required to end
  `.normal`, together with an invariant `Inv : Nat → State → Prop` indexed by
  the counter value.  `Inv bound sFinal` is the exact post-state: taking
  `Inv kk := DecodeLoopPost (localsAt kk) (memAt kk) ro` pins every local,
  every memory block and `ro`; in particular the output block equality and
  `sFinal.ro = false` are immediate.

  `DecodeLoopStepHyp` below bundles the exact per-iteration ExS hypotheses
  for the entropy callees (`ni_jpeg_decode_huffman`, `ni_jpeg_br_get_bits`,
  `ni_jpeg_extend`).  `DecodeLoopStepHyp.proved` instantiates the Huffman
  and get-bits fields from the already proved refinements; the remaining
  caller-side facts stay as explicit hypotheses.  `loop5_step_exact` uses
  `NiJpegDecodeLoop5Body`'s concrete body and `ExS.seq_assoc_iff` to assemble
  one exact loop-5 iteration.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.C.Mono
import NANO.Spec
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiGeometryTail
import NANO.C.Proofs.NiJpegColor
import NANO.C.Proofs.NiJpegDecodeEntry
import NANO.C.Proofs.NiJpegBrGetBits
import NANO.C.Proofs.NiJpegHuffmanTop
import NANO.C.Proofs.NiJpegDecodeHuffmanInst
import NANO.C.Proofs.NiJpegDecodeDc
import NANO.C.Proofs.NiJpegDecodeOutputLoops
import NANO.C.Proofs.NiJpegDecodeLoop4
import NANO.C.Proofs.NiJpegDecodeLoop5
import NANO.C.Proofs.NiJpegDecodeLoop5Body
import NANO.C.Proofs.NiJpegDecodeLoop6
import NANO.C.Proofs.NiJpegDecodeLoop7
import NANO.C.Proofs.NiJpegDecodeLoop8
import NANO.C.Proofs.NiJpegDecodeMcu

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ### Exact post states -/

/-- An exact state predicate: each component of `s` equals the prescribed
    component.  `Inv kk := DecodeLoopPost (localsAt kk) (memAt kk) ro`
    therefore describes the state of iteration `kk` completely. -/
structure DecodeLoopPost (localsFinal : Locals) (memFinal : Mem) (ro : Bool)
    (s : State) : Prop where
  localsEq : s.locals = localsFinal
  memEq : s.mem = memFinal
  roEq : s.ro = ro

theorem DecodeLoopPost.state_eq {localsFinal : Locals} {memFinal : Mem}
    {ro : Bool} {s : State} (h : DecodeLoopPost localsFinal memFinal ro s) :
    s = { locals := localsFinal, mem := memFinal, ro := ro } := by
  cases s with
  | mk l m r =>
      cases h with
      | mk hl hm hr =>
          cases hl
          cases hm
          cases hr
          rfl

theorem DecodeLoopPost.mem_at {localsFinal : Locals} {memFinal : Mem}
    {ro : Bool} {s : State} (h : DecodeLoopPost localsFinal memFinal ro s)
    (j : Nat) : s.mem j = memFinal j := by
  rw [h.memEq]

theorem DecodeLoopPost.locals_at {localsFinal : Locals} {memFinal : Mem}
    {ro : Bool} {s : State} (h : DecodeLoopPost localsFinal memFinal ro s)
    (j : Nat) : s.locals j = localsFinal j := by
  rw [h.localsEq]

/-! ### Generic exact, normal-outcome loop induction (u64 counter) -/

/-- Fuel version.  `Inv` is required only at the counter values visited by
    the induction; the step hypothesis produces the exact normal body run
    and the exact normal increment. -/
theorem exs_loop_u64_exact_fuel (loopStmt : Stmt) (body step : Stmt)
    (hloop : loopStmt = .loop body step)
    (hbody : body = .ite (loopCondOf body)
      (match body with | .ite _ a _ => a | _ => .skip) .brk)
    (Inv : Nat → State → Prop)
    (id : Nat)
    (hLoc : ∀ (kk : Nat) (s' : State), Inv kk s' →
      s'.locals id = some (.int ⟨64, false⟩ kk))
    (s : State) (k d bound : Nat)
    (hinv : Inv k s) (hk : k + d = bound)
    (hcond : ∀ (s' : State) (kk : Nat), kk ≤ bound → Inv kk s' →
      s'.locals id = some (.int ⟨64, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf body) (boolVal (decide (kk < bound))))
    (hstep : ∀ (s' : State) (kk : Nat), kk < bound → Inv kk s' →
      ∃ s1 : State, ∃ s2 : State,
        ExS Gen.prog s' body .normal s1 ∧
        ExS Gen.prog s1 step .normal s2 ∧ Inv (kk + 1) s2) :
    ∃ sFinal : State, ExS Gen.prog s loopStmt .normal sFinal ∧ Inv bound sFinal := by
  induction d using Nat.strong_induction_on generalizing s k with
  | h d ih =>
      by_cases hd0 : d = 0
      · subst d
        have hkbound : k = bound := by omega
        subst k
        have hc := hcond s bound (by omega) hinv (hLoc bound s hinv)
        have hc' : EvE Gen.prog s (loopCondOf body) (boolVal false) := by
          simpa using hc
        have hbrk : ExS Gen.prog s body .brk s := by
          rw [hbody]
          exact ExS.ite hc' (truthy_boolVal false) ExS.brk
        refine ⟨s, ?_, hinv⟩
        rw [hloop]
        exact ExS.loop_brk hbrk
      · by_cases hkge : k ≥ bound
        · exfalso
          omega
        · have hklt : k < bound := by omega
          obtain ⟨s1, s2, hBody, hStepEx, hinv'⟩ := hstep s k hklt hinv
          have hfuel : bound - (k + 1) < d := by omega
          have hkle : (k + 1) + (bound - (k + 1)) = bound := by omega
          obtain ⟨sFinal, hrec, hfinv⟩ :=
            ih (bound - (k + 1)) hfuel s2 (k + 1) hinv' hkle
          refine ⟨sFinal, ?_, hfinv⟩
          rw [hloop]
          exact ExS.loop_next hBody (Or.inl rfl) hStepEx
            (by simpa [hloop] using hrec)

/-- Non-fuel version with fuel `bound - k`. -/
theorem exs_loop_u64_exact (loopStmt : Stmt) (body step : Stmt)
    (hloop : loopStmt = .loop body step)
    (hbody : body = .ite (loopCondOf body)
      (match body with | .ite _ a _ => a | _ => .skip) .brk)
    (Inv : Nat → State → Prop)
    (id : Nat)
    (hLoc : ∀ (kk : Nat) (s' : State), Inv kk s' →
      s'.locals id = some (.int ⟨64, false⟩ kk))
    (s : State) (k bound : Nat)
    (hinv : Inv k s) (hle : k ≤ bound)
    (hcond : ∀ (s' : State) (kk : Nat), kk ≤ bound → Inv kk s' →
      s'.locals id = some (.int ⟨64, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf body) (boolVal (decide (kk < bound))))
    (hstep : ∀ (s' : State) (kk : Nat), kk < bound → Inv kk s' →
      ∃ s1 : State, ∃ s2 : State,
        ExS Gen.prog s' body .normal s1 ∧
        ExS Gen.prog s1 step .normal s2 ∧ Inv (kk + 1) s2) :
    ∃ sFinal : State, ExS Gen.prog s loopStmt .normal sFinal ∧ Inv bound sFinal :=
  exs_loop_u64_exact_fuel loopStmt body step hloop hbody Inv id hLoc
    s k (bound - k) bound hinv (by omega) hcond hstep

/-! ### Generic exact, normal-outcome loop induction (u8 counter) -/

theorem exs_loop_u8_exact_fuel (loopStmt : Stmt) (body step : Stmt)
    (hloop : loopStmt = .loop body step)
    (hbody : body = .ite (loopCondOf body)
      (match body with | .ite _ a _ => a | _ => .skip) .brk)
    (Inv : Nat → State → Prop)
    (id : Nat)
    (hLoc : ∀ (kk : Nat) (s' : State), Inv kk s' →
      s'.locals id = some (.int ⟨8, false⟩ kk))
    (s : State) (k d bound : Nat)
    (hinv : Inv k s) (hk : k + d = bound)
    (hcond : ∀ (s' : State) (kk : Nat), kk ≤ bound → Inv kk s' →
      s'.locals id = some (.int ⟨8, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf body) (boolVal (decide (kk < bound))))
    (hstep : ∀ (s' : State) (kk : Nat), kk < bound → Inv kk s' →
      ∃ s1 : State, ∃ s2 : State,
        ExS Gen.prog s' body .normal s1 ∧
        ExS Gen.prog s1 step .normal s2 ∧ Inv (kk + 1) s2) :
    ∃ sFinal : State, ExS Gen.prog s loopStmt .normal sFinal ∧ Inv bound sFinal := by
  induction d using Nat.strong_induction_on generalizing s k with
  | h d ih =>
      by_cases hd0 : d = 0
      · subst d
        have hkbound : k = bound := by omega
        subst k
        have hc := hcond s bound (by omega) hinv (hLoc bound s hinv)
        have hc' : EvE Gen.prog s (loopCondOf body) (boolVal false) := by
          simpa using hc
        have hbrk : ExS Gen.prog s body .brk s := by
          rw [hbody]
          exact ExS.ite hc' (truthy_boolVal false) ExS.brk
        refine ⟨s, ?_, hinv⟩
        rw [hloop]
        exact ExS.loop_brk hbrk
      · by_cases hkge : k ≥ bound
        · exfalso
          omega
        · have hklt : k < bound := by omega
          obtain ⟨s1, s2, hBody, hStepEx, hinv'⟩ := hstep s k hklt hinv
          have hfuel : bound - (k + 1) < d := by omega
          have hkle : (k + 1) + (bound - (k + 1)) = bound := by omega
          obtain ⟨sFinal, hrec, hfinv⟩ :=
            ih (bound - (k + 1)) hfuel s2 (k + 1) hinv' hkle
          refine ⟨sFinal, ?_, hfinv⟩
          rw [hloop]
          exact ExS.loop_next hBody (Or.inl rfl) hStepEx
            (by simpa [hloop] using hrec)

theorem exs_loop_u8_exact (loopStmt : Stmt) (body step : Stmt)
    (hloop : loopStmt = .loop body step)
    (hbody : body = .ite (loopCondOf body)
      (match body with | .ite _ a _ => a | _ => .skip) .brk)
    (Inv : Nat → State → Prop)
    (id : Nat)
    (hLoc : ∀ (kk : Nat) (s' : State), Inv kk s' →
      s'.locals id = some (.int ⟨8, false⟩ kk))
    (s : State) (k bound : Nat)
    (hinv : Inv k s) (hle : k ≤ bound)
    (hcond : ∀ (s' : State) (kk : Nat), kk ≤ bound → Inv kk s' →
      s'.locals id = some (.int ⟨8, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf body) (boolVal (decide (kk < bound))))
    (hstep : ∀ (s' : State) (kk : Nat), kk < bound → Inv kk s' →
      ∃ s1 : State, ∃ s2 : State,
        ExS Gen.prog s' body .normal s1 ∧
        ExS Gen.prog s1 step .normal s2 ∧ Inv (kk + 1) s2) :
    ∃ sFinal : State, ExS Gen.prog s loopStmt .normal sFinal ∧ Inv bound sFinal :=
  exs_loop_u8_exact_fuel loopStmt body step hloop hbody Inv id hLoc
    s k (bound - k) bound hinv (by omega) hcond hstep

/-! ### Reassociation helper -/

/-- Right-nest a prefix/body/increment chain.  This is the form consumed by
    the generated `.seq` trees; the left-nested form is what one obtains by
    composing an `ExS` of the prefix with an `ExS` of a whole loop body. -/
theorem exs_seq3_right_of_left {p : Prog} {s : State} {a b c : Stmt}
    {r : Outcome} {s' : State}
    (h : ExS p s (.seq (.seq a b) c) r s') :
    ExS p s (.seq a (.seq b c)) r s' :=
  (ExS.seq_assoc_iff).1 h

theorem jpeg_loop_prefix_body_step_exs {p : Prog} {s0 s s1 s2 : State}
    {a body step : Stmt}
    (hpre : ExS p s0 a .normal s)
    (hbody : ExS p s body .normal s1)
    (hinc : ExS p s1 step .normal s2) :
    ExS p s0 (.seq a (.seq body step)) .normal s2 :=
  exs_seq3_right_of_left (ExS.seq (ExS.seq hpre hbody) hinc)

/-! ### Exact per-iteration entropy hypotheses -/

/-- The entropy calls of one `ni_jpeg_decode_into` iteration, stated as exact
    `ExS` hypotheses.  Keeping them in one structure lets every exact loop
    variant share the same caller-side assumptions.  `proved` below fills all
    three fields from the already proved function refinements; callers that
    have their own success hypotheses can build the structure by hand. -/
structure DecodeLoopStepHyp : Prop where
  huffman :
    ∀ (m : Mem) (brPtr infoPtr tbl : Nat) (st : JpegSt)
      (hH : HuffInfoHyp m infoPtr st tbl) (htbl : tbl ≤ 7)
      (ent : List UInt8) (esize bd bp bb bc saw val sym : Nat) (tail : List UInt8)
      (hmbr : m brPtr = some (jbrBlockV bd esize bp bb bc saw val sym tail))
      (hbd : bd < 4294967296) (hbdne : bd ≠ brPtr) (hmdata : m bd = some ent)
      (hesize : esize ≤ ent.length) (hesize64 : esize < 18446744073709551616)
      (hsaw : saw < 4294967296) (hbp : bp ≤ esize) (hbc32 : bc ≤ 31)
      (hnw : (bb + 1) * 2 ^ (8 * brSteps 1 bc) ≤ 4294967296)
      (hval : val < 4294967296) (hsym : sym < 256) (hinfo_ne : infoPtr ≠ brPtr)
      (ro : Bool) (hro : ro = false) (r : Nat × JBr)
      (hSome : jpegHuffDecode ent esize st tbl ⟨bp, bb, bc⟩ = some r),
      ∃ sH : State, ∃ val' sym' : Nat, ∃ r' : Nat × JBr,
        ExS Gen.prog
          ⟨frameLocals [0, 1, 2]
            [.ptr brPtr 0, .ptr infoPtr 0, .int ⟨32, true⟩ tbl], m, ro⟩
          Gen.ni_jpeg_decode_huffman.body (.ret (some (.int ⟨32, true⟩ 1))) sH ∧
        jpegHuffDecode ent esize st tbl ⟨bp, bb, bc⟩ = some r' ∧
        sH.mem brPtr = some (jbrBlockV bd esize r'.2.bytePos r'.2.bitbuf
          r'.2.bitcount saw val' sym' tail) ∧
        (∀ j, j ≠ brPtr → sH.mem j = m j)
  getBits :
    ∀ (m : Mem) (brPtr bd : Nat) (ent : List UInt8) (esize : Nat)
      (hesize : esize ≤ ent.length) (hesize64 : esize < 18446744073709551616)
      (bytePos bitbuf bitcount bits val sym saw : Nat) (tail : List UInt8)
      (hbp : bytePos ≤ esize) (hbb : bitbuf < 4294967296)
      (hbc : bitcount < 4294967296) (hsaw : saw < 4294967296)
      (hval : val < 4294967296) (hsym : sym < 256)
      (hent : m brPtr = some (jbrBlockV bd esize bytePos bitbuf bitcount saw val sym tail))
      (hbd : bd < 4294967296) (hbdne : bd ≠ brPtr) (hmdata : m bd = some ent)
      (hbits32 : bits < 4294967296)
      (hnw : (bitbuf + 1) * 2 ^ (8 * brSteps bits bitcount) ≤ 4294967296)
      (hneedtop : bits + 8 ≤ 4294967296) (hbc32 : bitcount ≤ 31)
      (ro : Bool) (hro : ro = false) (r : Nat × JBr)
      (hSome : jpegGetBits ent esize bits ⟨bytePos, bitbuf, bitcount⟩ = some r),
      ∃ sB : State,
        ExS Gen.prog
          ⟨frameLocals [0, 1] [.ptr brPtr 0, .int ⟨32, false⟩ bits], m, ro⟩
          Gen.ni_jpeg_br_get_bits.body (.ret (some (.int ⟨32, true⟩ 1))) sB ∧
        ∃ r' : Nat × JBr,
          jpegGetBits ent esize bits ⟨bytePos, bitbuf, bitcount⟩ = some r' ∧
          sB.mem brPtr = some (jbrBlockV bd esize r'.2.bytePos r'.2.bitbuf
            r'.2.bitcount saw r'.1 sym tail) ∧
          (∀ j, j ≠ brPtr → sB.mem j = m j)
  extend :
    ∀ (m : Mem) (ro : Bool) (v bits : Nat) (hv : v < 4294967296),
      ∃ sE : State, ExS Gen.prog
        ⟨frameLocals [0, 1] [.int ⟨32, false⟩ v, .int ⟨32, false⟩ bits], m, ro⟩
        Gen.ni_jpeg_extend.body
        (.ret (some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ (jpegExtend v bits))))) sE

/-- Instantiation from the proved entropy refinements.  Every field used by
    the concrete decode path is discharged; caller-side shape facts are
    arguments of the fields, not extra axioms. -/
theorem DecodeLoopStepHyp.proved : DecodeLoopStepHyp where
  huffman := by
    intro m brPtr infoPtr tbl st hH htbl ent esize bd bp bb bc saw val sym tail
      hmbr hbd hbdne hmdata hesize hesize64 hsaw hbp hbc32 hnw hval hsym hinfo_ne
      ro hro r hSome
    exact ni_jpeg_huffman_success_frame_exs m brPtr infoPtr tbl st hH htbl
      ent esize bd bp bb bc saw val sym tail hmbr hbd hbdne hmdata hesize hesize64
      hsaw hbp hbc32 hnw hval hsym hinfo_ne ro hro r hSome
  getBits := by
    intro m brPtr bd ent esize hesize hesize64 bytePos bitbuf bitcount bits val sym
      saw tail hbp hbb hbc hsaw hval hsym hent hbd hbdne hmdata hbits32 hnw hneedtop
      hbc32 ro hro r hSome
    obtain ⟨sB, o, hEx, hres⟩ :=
      ni_jpeg_br_get_bits_exs (saw := saw) m brPtr bd ent esize hesize hesize64
        bytePos bitbuf bitcount bits val sym tail hbp hbb hbc hsaw hval hsym
        hent hbd hbdne hmdata hbits32 hnw hneedtop hbc32 ro hro
    rcases hres with h0 | hnone | hsuccess
    · have hbad : none = some r := by
        rw [← hSome]
        simp [jpegGetBits, h0.2.1]
      cases hbad
    · have hbad : none = some r := hnone.2.1.symm.trans hSome
      cases hbad
    · refine ⟨sB, ?_, hsuccess.2⟩
      rw [hsuccess.1] at hEx
      exact hEx
  extend := by
    intro m ro v bits hv
    exact ni_jpeg_extend_exs m ro v bits hv

/-! ### Building a normal body run from a true condition -/

theorem loop_body_exact_normal {body thenStmt : Stmt} {s s' : State}
    (hc : EvE Gen.prog s (loopCondOf body) (boolVal true))
    (hThen : ExS Gen.prog s thenStmt .normal s')
    (hbody : body = .ite (loopCondOf body) thenStmt .brk) :
    ExS Gen.prog s body .normal s' := by
  rw [hbody]
  exact ExS.ite hc (truthy_boolVal true) hThen

/-! ### Loop 8 exact (MCU-row loop) -/

theorem loop8_exact
    (Inv : Nat → State → Prop)
    (hLoc : ∀ (kk : Nat) (s' : State), Inv kk s' →
      s'.locals 20 = some (.int ⟨64, false⟩ kk))
    (s : State) (byRow bound : Nat)
    (hinv : Inv byRow s) (hle : byRow ≤ bound)
    (hcond : ∀ (s' : State) (kk : Nat), kk ≤ bound → Inv kk s' →
      s'.locals 20 = some (.int ⟨64, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf loop8Body) (boolVal (decide (kk < bound))))
    (hstep : ∀ (s' : State) (kk : Nat), kk < bound → Inv kk s' →
      ∃ s1 : State, ∃ s2 : State,
        ExS Gen.prog s' loop8Then .normal s1 ∧
        ExS Gen.prog s1 loop8Step .normal s2 ∧ Inv (kk + 1) s2) :
    ∃ sFinal : State, ExS Gen.prog s Gen.ni_jpeg_decode_into_loop8 .normal sFinal ∧
      Inv bound sFinal := by
  refine exs_loop_u64_exact Gen.ni_jpeg_decode_into_loop8 loop8Body loop8Step
    loop8_body_eq loop8Body_shape Inv 20 hLoc s byRow bound hinv hle hcond ?_
  intro s' kk hklt hInvkk
  obtain ⟨s1, s2, hThen, hInc, hInv'⟩ := hstep s' kk hklt hInvkk
  have hc := hcond s' kk (by omega) hInvkk (hLoc kk s' hInvkk)
  have hBody : ExS Gen.prog s' loop8Body .normal s1 :=
    loop_body_exact_normal (by simpa [decide_eq_true hklt] using hc) hThen
      loop8Body_shape
  exact ⟨s1, s2, hBody, hInc, hInv'⟩

/-! ### Loop 7 exact (MCU-column loop) -/

theorem loop7_exact
    (Inv : Nat → State → Prop)
    (hLoc : ∀ (kk : Nat) (s' : State), Inv kk s' →
      s'.locals 19 = some (.int ⟨64, false⟩ kk))
    (s : State) (bxCol bound : Nat)
    (hinv : Inv bxCol s) (hle : bxCol ≤ bound)
    (hcond : ∀ (s' : State) (kk : Nat), kk ≤ bound → Inv kk s' →
      s'.locals 19 = some (.int ⟨64, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf loop7Body) (boolVal (decide (kk < bound))))
    (hstep : ∀ (s' : State) (kk : Nat), kk < bound → Inv kk s' →
      ∃ s1 : State, ∃ s2 : State,
        ExS Gen.prog s' loop7Then .normal s1 ∧
        ExS Gen.prog s1 loop7Step .normal s2 ∧ Inv (kk + 1) s2) :
    ∃ sFinal : State, ExS Gen.prog s Gen.ni_jpeg_decode_into_loop7 .normal sFinal ∧
      Inv bound sFinal := by
  refine exs_loop_u64_exact Gen.ni_jpeg_decode_into_loop7 loop7Body loop7Step
    loop7_body_eq loop7Body_shape Inv 19 hLoc s bxCol bound hinv hle hcond ?_
  intro s' kk hklt hInvkk
  obtain ⟨s1, s2, hThen, hInc, hInv'⟩ := hstep s' kk hklt hInvkk
  have hc := hcond s' kk (by omega) hInvkk (hLoc kk s' hInvkk)
  have hBody : ExS Gen.prog s' loop7Body .normal s1 :=
    loop_body_exact_normal (by simpa [decide_eq_true hklt] using hc) hThen
      loop7Body_shape
  exact ⟨s1, s2, hBody, hInc, hInv'⟩

/-! ### Loop 6 exact (row pixel loop) -/

theorem loop6_exact
    (Inv : Nat → State → Prop)
    (hLoc : ∀ (kk : Nat) (s' : State), Inv kk s' →
      s'.locals 40 = some (.int ⟨64, false⟩ kk))
    (s : State) (yy bound : Nat)
    (hinv : Inv yy s) (hle : yy ≤ bound)
    (hcond : ∀ (s' : State) (kk : Nat), kk ≤ bound → Inv kk s' →
      s'.locals 40 = some (.int ⟨64, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf loop6Body) (boolVal (decide (kk < bound))))
    (hstep : ∀ (s' : State) (kk : Nat), kk < bound → Inv kk s' →
      ∃ s1 : State, ∃ s2 : State,
        ExS Gen.prog s' loop6Body .normal s1 ∧
        ExS Gen.prog s1 loop6Step .normal s2 ∧ Inv (kk + 1) s2) :
    ∃ sFinal : State, ExS Gen.prog s Gen.ni_jpeg_decode_into_loop6 .normal sFinal ∧
      Inv bound sFinal := by
  refine exs_loop_u64_exact Gen.ni_jpeg_decode_into_loop6 loop6Body loop6Step
    loop6_body_eq loop6Body_shape Inv 40 hLoc s yy bound hinv hle hcond ?_
  intro s' kk hklt hInvkk
  obtain ⟨s1, s2, hThen, hInc, hInv'⟩ := hstep s' kk hklt hInvkk
  exact ⟨s1, s2, hThen, hInc, hInv'⟩

/-! ### Loop 5 exact (column pixel loop) -/

/-- One colour pixel of loop 5, using the concrete `NiJpegDecodeLoop5Body`
    proof.  The loop-4 run is an exact `.normal` hypothesis; everything after
    it is computed by the concrete colour/collect proof. -/
theorem loop5_step_exact_color
    (s s4 : State) (xx mcuW bx px width py stride channels outPtr : Nat)
    (s0 s1 s2 : Nat) (outBlk : List UInt8)
    (hl41 : s.locals 41 = some (.int ⟨64, false⟩ xx))
    (hl15 : s.locals 15 = some (.int ⟨64, false⟩ mcuW))
    (hl19 : s.locals 19 = some (.int ⟨64, false⟩ bx))
    (hl9 : s.locals 9 = some (.int ⟨32, false⟩ width))
    (hpx : px = bx * mcuW + xx)
    (hxxlt : xx < mcuW) (hpxwidth : px < width)
    (hmulbx : bx * mcuW < 2 ^ 64) (hwidth32 : width < 4294967296)
    (hch8 : channels < 256) (hchNe : channels ≠ 1)
    (hmulpy : py * stride < 2 ^ 64) (hmulpx : px * 3 < 2 ^ 64)
    (haddbase : py * stride + px * 3 < 2 ^ 64)
    (hadd2 : py * stride + px * 3 + 2 < 2 ^ 64)
    (houtlen : py * stride + px * 3 + 2 < outBlk.length)
    (hl44 : s4.locals 44 = some (.int ⟨8, false⟩ s0))
    (hl45 : s4.locals 45 = some (.int ⟨8, false⟩ s1))
    (hl46 : s4.locals 46 = some (.int ⟨8, false⟩ s2))
    (hs08 : s0 < 256) (hs18 : s1 < 256) (hs28 : s2 < 256)
    (hl43_4 : s4.locals 43 = some (.int ⟨64, false⟩ px))
    (hl42_4 : s4.locals 42 = some (.int ⟨64, false⟩ py))
    (hl12_4 : s4.locals 12 = some (.int ⟨64, false⟩ stride))
    (hl3_4 : s4.locals 3 = some (.ptr outPtr 0))
    (hl11_4 : s4.locals 11 = some (.int ⟨8, false⟩ channels))
    (hm4 : s4.mem outPtr = some outBlk) (h4ro : s4.ro = false)
    (hl41_4 : s4.locals 41 = some (.int ⟨64, false⟩ xx))
    (hloop4 : ExS Gen.prog (loop5PreLoop4 s px)
      Gen.ni_jpeg_decode_into_loop4 .normal s4) :
    let yv : Int := (s0 : Int)
    let cb : Int := (s1 : Int) - 128
    let cr : Int := (s2 : Int) - 128
    let rr : Int := yv + jpegAshr (91881 * cr) 16
    let gg : Int := yv - jpegAshr (22554 * cb + 46802 * cr) 16
    let bb : Int := yv + jpegAshr (116130 * cb) 16
    ∃ sNext : State,
      ExS Gen.prog s loop5Body .normal
        (loop5ColorFinal s4 outPtr (py * stride + px * 3) outBlk yv cb cr rr gg bb) ∧
      ExS Gen.prog
        (loop5ColorFinal s4 outPtr (py * stride + px * 3) outBlk yv cb cr rr gg bb)
        loop5Step .normal sNext ∧
      sNext.locals 41 = some (.int ⟨64, false⟩ (xx + 1)) := by
  dsimp only
  let sFinal := loop5ColorFinal s4 outPtr (py * stride + px * 3) outBlk
    (s0 : Int) ((s1 : Int) - 128) ((s2 : Int) - 128)
    ((s0 : Int) + jpegAshr (91881 * ((s2 : Int) - 128)) 16)
    ((s0 : Int) - jpegAshr (22554 * ((s1 : Int) - 128) +
      46802 * ((s2 : Int) - 128)) 16)
    ((s0 : Int) + jpegAshr (116130 * ((s1 : Int) - 128)) 16)
  have hBody : ExS Gen.prog s loop5Body .normal sFinal := by
    dsimp [sFinal]
    exact ni_jpeg_decode_loop5_body_concrete_exs s s4 xx mcuW bx px width py
      stride channels outPtr s0 s1 s2 outBlk hl41 hl15 hl19 hl9 hpx hxxlt
      hpxwidth hmulbx hwidth32 hch8 hchNe hmulpy hmulpx haddbase hadd2 houtlen
      hl44 hl45 hl46 hs08 hs18 hs28 hl43_4 hl42_4 hl12_4 hl3_4 hl11_4 hm4 h4ro hloop4
  have hl41Final : sFinal.locals 41 = some (.int ⟨64, false⟩ xx) := by
    dsimp [sFinal, loop5ColorFinal]
    simpa using hl41_4
  have hsmall : xx + 1 < 18446744073709551616 := by omega
  have hInc := loop5_inc_exs sFinal xx hl41Final hsmall
  let sNext := { sFinal with locals := sFinal.locals.upd 41 (.int ⟨64, false⟩ (xx + 1)) }
  refine ⟨sNext, hBody, ?_, ?_⟩
  · simpa [sNext] using hInc
  · simp [sNext]

theorem loop5_exact
    (Inv : Nat → State → Prop)
    (hLoc : ∀ (kk : Nat) (s' : State), Inv kk s' →
      s'.locals 41 = some (.int ⟨64, false⟩ kk))
    (s : State) (xx bound : Nat)
    (hinv : Inv xx s) (hle : xx ≤ bound)
    (hcond : ∀ (s' : State) (kk : Nat), kk ≤ bound → Inv kk s' →
      s'.locals 41 = some (.int ⟨64, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf loop5Body) (boolVal (decide (kk < bound))))
    (hstep : ∀ (s' : State) (kk : Nat), kk < bound → Inv kk s' →
      ∃ s1 : State, ∃ s2 : State,
        ExS Gen.prog s' loop5Body .normal s1 ∧
        ExS Gen.prog s1 loop5Step .normal s2 ∧ Inv (kk + 1) s2) :
    ∃ sFinal : State, ExS Gen.prog s Gen.ni_jpeg_decode_into_loop5 .normal sFinal ∧
      Inv bound sFinal := by
  refine exs_loop_u64_exact Gen.ni_jpeg_decode_into_loop5 loop5Body loop5Step
    loop5_body_eq loop5Body_shape Inv 41 hLoc s xx bound hinv hle hcond ?_
  intro s' kk hklt hInvkk
  obtain ⟨s1, s2, hThen, hInc, hInv'⟩ := hstep s' kk hklt hInvkk
  exact ⟨s1, s2, hThen, hInc, hInv'⟩

/-! ### Loop 4 exact (component sampling loop) -/

theorem loop4_exact
    (Inv : Nat → State → Prop)
    (hLoc : ∀ (kk : Nat) (s' : State), Inv kk s' →
      s'.locals 21 = some (.int ⟨8, false⟩ kk))
    (s : State) (c bound : Nat)
    (hinv : Inv c s) (hle : c ≤ bound)
    (hcond : ∀ (s' : State) (kk : Nat), kk ≤ bound → Inv kk s' →
      s'.locals 21 = some (.int ⟨8, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf loop4Body) (boolVal (decide (kk < bound))))
    (hstep : ∀ (s' : State) (kk : Nat), kk < bound → Inv kk s' →
      ∃ s1 : State, ∃ s2 : State,
        ExS Gen.prog s' loop4Body .normal s1 ∧
        ExS Gen.prog s1 loop4Step .normal s2 ∧ Inv (kk + 1) s2) :
    ∃ sFinal : State, ExS Gen.prog s Gen.ni_jpeg_decode_into_loop4 .normal sFinal ∧
      Inv bound sFinal := by
  refine exs_loop_u8_exact Gen.ni_jpeg_decode_into_loop4 loop4Body loop4Step
    loop4_body_eq loop4Body_shape Inv 21 hLoc s c bound hinv hle hcond ?_
  intro s' kk hklt hInvkk
  obtain ⟨s1, s2, hThen, hInc, hInv'⟩ := hstep s' kk hklt hInvkk
  exact ⟨s1, s2, hThen, hInc, hInv'⟩

/-! ### Component (MCU) loop exact -/

theorem mcuCompBody_cond_eq :
    loopCondOf mcuCompBody =
      (.bin .lt (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 21))
        (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 3312)))) := by
  dsimp [mcuCompBody, loopCondOf, Gen.ni_jpeg_decode_into_loop3]

theorem mcuCompBody_shape : mcuCompBody = .ite (loopCondOf mcuCompBody)
    (match mcuCompBody with | .ite _ a _ => a | _ => .skip) .brk := by
  dsimp [mcuCompBody, loopCondOf, Gen.ni_jpeg_decode_into_loop3]

theorem ni_jpeg_decode_mcu_exact
    (Inv : Nat → State → Prop)
    (hLoc : ∀ (kk : Nat) (s' : State), Inv kk s' →
      s'.locals 21 = some (.int ⟨8, false⟩ kk))
    (s : State) (c bound : Nat)
    (hinv : Inv c s) (hle : c ≤ bound)
    (hcond : ∀ (s' : State) (kk : Nat), kk ≤ bound → Inv kk s' →
      s'.locals 21 = some (.int ⟨8, false⟩ kk) →
      EvE Gen.prog s'
        (.bin .lt (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 21))
          (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 3312))))
        (boolVal (decide (kk < bound))))
    (hstep : ∀ (s' : State) (kk : Nat), kk < bound → Inv kk s' →
      ∃ s1 : State, ∃ s2 : State,
        ExS Gen.prog s' mcuCompBody .normal s1 ∧
        ExS Gen.prog s1
          (.set 21 (.cast ⟨8, false⟩ (.bin .add (some ⟨32, true⟩)
            (.cast ⟨32, true⟩ (.var 21)) (.const (.int ⟨32, true⟩ 1))))) .normal s2 ∧
        Inv (kk + 1) s2) :
    ∃ sFinal : State, ExS Gen.prog s Gen.ni_jpeg_decode_into_loop3 .normal sFinal ∧
      Inv bound sFinal := by
  let stepStmt : Stmt := .set 21 (.cast ⟨8, false⟩ (.bin .add (some ⟨32, true⟩)
    (.cast ⟨32, true⟩ (.var 21)) (.const (.int ⟨32, true⟩ 1))))
  have hcondOf : ∀ (s' : State) (kk : Nat), kk ≤ bound → Inv kk s' →
      s'.locals 21 = some (.int ⟨8, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf mcuCompBody) (boolVal (decide (kk < bound))) := by
    intro s' kk hkkle hInvkk hlkk
    rw [mcuCompBody_cond_eq]
    exact hcond s' kk hkkle hInvkk hlkk
  refine exs_loop_u8_exact Gen.ni_jpeg_decode_into_loop3 mcuCompBody stepStmt
    mcuCompBody_eq_gen mcuCompBody_shape Inv 21 hLoc s c bound hinv hle
    hcondOf ?_
  intro s' kk hklt hInvkk
  obtain ⟨s1, s2, hThen, hInc, hInv'⟩ := hstep s' kk hklt hInvkk
  exact ⟨s1, s2, hThen, (by simpa [stepStmt] using hInc), hInv'⟩

/-! ### Convenience: exact post state from `localsAt`/`memAt` -/

/-- Specialization of the exact u64 induction to `DecodeLoopPost`: the caller
    supplies the exact locals and memory at every counter value and obtains
    them back at `bound`. -/
theorem exs_loop_u64_exact_post (loopStmt : Stmt) (body step : Stmt)
    (hloop : loopStmt = .loop body step)
    (hbody : body = .ite (loopCondOf body)
      (match body with | .ite _ a _ => a | _ => .skip) .brk)
    (s : State) (id k bound : Nat)
    (localsAt : Nat → Locals) (memAt : Nat → Mem) (ro : Bool)
    (hLocAt : ∀ kk, localsAt kk id = some (.int ⟨64, false⟩ kk))
    (hinv : DecodeLoopPost (localsAt k) (memAt k) ro s) (hle : k ≤ bound)
    (hcond : ∀ (s' : State) (kk : Nat), kk ≤ bound →
      DecodeLoopPost (localsAt kk) (memAt kk) ro s' →
      s'.locals id = some (.int ⟨64, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf body) (boolVal (decide (kk < bound))))
    (hstep : ∀ (s' : State) (kk : Nat), kk < bound →
      DecodeLoopPost (localsAt kk) (memAt kk) ro s' →
      ∃ s1 : State, ∃ s2 : State,
        ExS Gen.prog s' body .normal s1 ∧
        ExS Gen.prog s1 step .normal s2 ∧
        DecodeLoopPost (localsAt (kk + 1)) (memAt (kk + 1)) ro s2) :
    ∃ sFinal : State, ExS Gen.prog s loopStmt .normal sFinal ∧
      DecodeLoopPost (localsAt bound) (memAt bound) ro sFinal := by
  refine exs_loop_u64_exact loopStmt body step hloop hbody
    (fun kk => DecodeLoopPost (localsAt kk) (memAt kk) ro) id
    (by
      intro kk s' hs'
      rw [hs'.localsEq]
      exact hLocAt kk)
    s k bound hinv hle hcond ?_
  intro s' kk hklt hs'
  exact hstep s' kk hklt hs'

/-- The u8-counter counterpart of `exs_loop_u64_exact_post`. -/
theorem exs_loop_u8_exact_post (loopStmt : Stmt) (body step : Stmt)
    (hloop : loopStmt = .loop body step)
    (hbody : body = .ite (loopCondOf body)
      (match body with | .ite _ a _ => a | _ => .skip) .brk)
    (s : State) (id k bound : Nat)
    (localsAt : Nat → Locals) (memAt : Nat → Mem) (ro : Bool)
    (hLocAt : ∀ kk, localsAt kk id = some (.int ⟨8, false⟩ kk))
    (hinv : DecodeLoopPost (localsAt k) (memAt k) ro s) (hle : k ≤ bound)
    (hcond : ∀ (s' : State) (kk : Nat), kk ≤ bound →
      DecodeLoopPost (localsAt kk) (memAt kk) ro s' →
      s'.locals id = some (.int ⟨8, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf body) (boolVal (decide (kk < bound))))
    (hstep : ∀ (s' : State) (kk : Nat), kk < bound →
      DecodeLoopPost (localsAt kk) (memAt kk) ro s' →
      ∃ s1 : State, ∃ s2 : State,
        ExS Gen.prog s' body .normal s1 ∧
        ExS Gen.prog s1 step .normal s2 ∧
        DecodeLoopPost (localsAt (kk + 1)) (memAt (kk + 1)) ro s2) :
    ∃ sFinal : State, ExS Gen.prog s loopStmt .normal sFinal ∧
      DecodeLoopPost (localsAt bound) (memAt bound) ro sFinal := by
  refine exs_loop_u8_exact loopStmt body step hloop hbody
    (fun kk => DecodeLoopPost (localsAt kk) (memAt kk) ro) id
    (by
      intro kk s' hs'
      rw [hs'.localsEq]
      exact hLocAt kk)
    s k bound hinv hle hcond ?_
  intro s' kk hklt hs'
  exact hstep s' kk hklt hs'

end NANO.C.Proofs
