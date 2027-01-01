import NANO.C.Proofs.NiPngHeaderArith
import NANO.C.Proofs.NiPngHeaderChunk
import NANO.C.Proofs.Bmp

namespace NANO.C.Proofs
open NANO NANO.C

private theorem png_mul_overflow {s : State} {x y : Expr} {a b : Nat}
    (hx : EvE Gen.prog s x (.int ⟨64,false⟩ a))
    (hy : EvE Gen.prog s y (.int ⟨64,false⟩ b))
    (ha : a < 2^64) (hb : b < 2^64) :
    EvE Gen.prog s (.un .lnot ⟨32,true⟩ (.call 11 [x,y]))
      (boolVal (decide (a * b ≥ 2^64))) := by
  obtain ⟨_, ex⟩ := ni_bmp_mul_fits_exs s.mem a b ha hb true
  have hc := EvE.call (EvArgs.cons hx (EvArgs.cons hy EvArgs.nil))
    (show Gen.prog 11 = some Gen.ni_bmp_mul_fits from rfl)
    (show Gen.ni_bmp_mul_fits.params.length = 2 from rfl) ex
  have iffFit : (a = 0 ∨ b ≤ 18446744073709551615 / a) ↔ a * b < 2^64 := by
    by_cases h : a = 0
    · simp [h]
    rw [or_iff_right h, Nat.le_div_iff_mul_le (by omega : 0 < a), Nat.mul_comm b]
    omega
  simp only [iffFit] at hc
  split at hc
  · rw [decide_eq_false (by omega : ¬ a * b ≥ 2^64)]
    exact EvE.un hc (by rfl)
  · rw [decide_eq_true (by omega : a * b ≥ 2^64)]
    exact EvE.un hc (by rfl)

theorem png_bounds_exs {s : State} {w h : Nat}
    (lw : s.locals 10 = some (.int ⟨32,false⟩ w))
    (lh : s.locals 11 = some (.int ⟨32,false⟩ h))
    (hw : w < 4294967296) (hh : h < 4294967296) :
    ExS Gen.prog s Gen.ni_png_header_phase_bounds
      (if 7 * (8 * w + 8) * h ≥ 2^64 then .ret (some (.int ⟨32,true⟩ 27)) else .normal) s := by
  have ew := png_ev_cast_u32_u64 (EvE.var lw) hw
  have eh := png_ev_cast_u32_u64 (EvE.var lh) hh
  have lit (n : Nat) (hn : n < 4294967296) :=
    png_ev_cast_u32_u64 (EvE.const (s := s) (.int ⟨32,false⟩ n)) hn
  have e8 := lit 8 (by decide)
  have row := png_ev_u64_mul_exact (lit 7 (by decide))
    (png_ev_u64_add_exact (png_ev_u64_mul_exact e8 ew (by omega)) e8 (by omega)) (by omega)
  have e := png_lor_evE (png_mul_overflow ew (lit 64 (by decide)) (by omega) (by decide))
    (png_mul_overflow row eh (by omega) (by omega))
  rw [decide_eq_false (by omega : ¬ w * 64 ≥ 2^64), Bool.false_or] at e
  split
  · rename_i bad
    rw [decide_eq_true bad] at e
    exact ExS.ite e (truthy_boolVal true) (ExS.ret (EvE.const _))
  · rename_i good
    rw [decide_eq_false good] at e
    exact ExS.ite e (truthy_boolVal false) ExS.skip

end NANO.C.Proofs
