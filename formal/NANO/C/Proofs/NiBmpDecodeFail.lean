/-
  Phase 2.5 (BMP gap closure): failure-path refinements for
  `ni_bmp_decode_into`.

  `ni_bmp_decode_into_ok_exs` proves the all-pixels-OK case. This file starts
  the failure-path coverage: the up-front rejections that occur before any
  pixel is written. The first is the output-capacity check, which is the very
  first statement of the generated body:

    if (out_cap < info->output_size) return NI_BMP_ERR_OUT_CAPACITY;   // 12

  Because it is a straight-line early return, the result is simply `.ret 12`
  with memory untouched.
-/
import NANO.C.Proofs.NiBmpDecodeInto

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace NANO.C.Proofs
open NANO NANO.C

theorem ni_bmp_decode_into_out_cap_exs (m : Mem) (d obl info : List UInt8)
    (bd ob : Nat) (hm : m bd = some d) (hob : m ob = some obl)
    (hinfo : m 3 = some info) (h48 : info.length = 48)
    (h : BmpInfo)
    (howsz : (info.drop 8).take 8 = encodeLE 8 h.outSize) (houtsz64 : h.outSize < 2 ^ 64)
    (hcap : obl.length < h.outSize)
    (ro : Bool) (hro : ro = false) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3, 4]
        ([.ptr bd 0, .int ⟨64, false⟩ d.length, .ptr 3 0, .ptr ob 0,
          .int ⟨64, false⟩ obl.length] : List Val), m, ro⟩
      Gen.ni_bmp_decode_into.body
      (.ret (some (.int ⟨32, true⟩ 12))) s' := by
  let s : State :=
    ⟨frameLocals [0, 1, 2, 3, 4]
      ([.ptr bd 0, .int ⟨64, false⟩ d.length, .ptr 3 0, .ptr ob 0,
        .int ⟨64, false⟩ obl.length] : List Val), m, ro⟩
  have hl2 : s.locals 2 = some (.ptr 3 0) := rfl
  have hl4 : s.locals 4 = some (.int ⟨64, false⟩ obl.length) := rfl
  have hField8 : EvE Gen.prog s (.field (.var 2) 8) (.ptr 3 8) :=
    EvE.field (EvE.var hl2) (ptrAddN_ok hinfo (by omega))
  have hLoad8 : EvE Gen.prog s
      (.load (.int ⟨64, false⟩) (.field (.var 2) 8)) (.int ⟨64, false⟩ h.outSize) :=
    EvE.load hField8 (load_u64_field s.mem 3 info hinfo h48 8 (by omega) h.outSize howsz houtsz64)
  have hCmp : EvE Gen.prog s
      (.bin .lt (some ⟨64, false⟩) (.var 4) (.load (.int ⟨64, false⟩) (.field (.var 2) 8)))
      (boolVal true) := by
    have hdec : decide (obl.length < h.outSize) = true := decide_eq_true hcap
    exact EvE.bin (EvE.var hl4) hLoad8 (by rw [bin_u64_lt, hdec])
  have hIte : ExS Gen.prog s
      (.ite (.bin .lt (some ⟨64, false⟩) (.var 4)
                (.load (.int ⟨64, false⟩) (.field (.var 2) 8)))
        (.ret (some (.const (.int ⟨32, true⟩ 12)))) .skip)
      (.ret (some (.int ⟨32, true⟩ 12))) s :=
    ExS.ite hCmp (truthy_boolVal true) (ExS.ret (EvE.const _))
  exact ⟨s, ExS.seq_ret hIte⟩

end NANO.C.Proofs
