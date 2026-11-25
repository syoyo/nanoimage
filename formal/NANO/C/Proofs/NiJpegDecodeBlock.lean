/-
  Block-level helper of `ni_jpeg_decode_into` (fid 43).

  The 64-word zero initialization of `int16_t block[base + k]`
  (`ni_jpeg_decode_into_loop0`) runs before every DC/AC entropy decode.
  Proved by induction on the remaining fuel `d = 64 - k`.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Spec
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiGeometryTail
import NANO.C.Proofs.NiBmpLoop
import NANO.C.Proofs.NiJpegBrFill

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

theorem jpeg_store_i16_at (m : Mem) (b off n : Nat) (blk : List UInt8)
    (hm : m b = some blk) (ho : off + 2 ≤ blk.length) (hv : n < 65536) :
    store m (.int ⟨16, true⟩) (.ptr b off) (.int ⟨16, true⟩ n) =
      .ok (m.upd b (jbrPatch blk off (encodeLE 2 n))) := by
  have hbytes : IntTy.bytes ⟨16, true⟩ = 2 := rfl
  have hlen : (encodeLE 2 n).length = 2 := encodeLE_length 2 n
  simp only [store, writeBytes, jbrPatch, hm, hbytes, hlen]
  rw [if_pos ho]
  simp

/-- The bytes of a block after `d` successive zero stores, starting at `k`. -/
def zblkBytes (blk : List UInt8) (base k d : Nat) : List UInt8 :=
  match d with
  | 0 => blk
  | d + 1 => zblkBytes (jbrPatch blk ((base + k) * 2) (encodeLE 2 0)) base (k + 1) d

def zblkFinal (s : State) (bp base k : Nat) (blk : List UInt8) : State :=
  { locals := s.locals.upd 26 (.int ⟨32, false⟩ 64),
    mem := s.mem.upd bp (zblkBytes blk base k (64 - k)), ro := s.ro }

/-- The zero-initialization loop, by induction on remaining fuel `d`. -/
theorem ni_jpeg_zero_block_exs_fuel (s : State) (bp base k d : Nat) (blk : List UInt8)
    (hl5 : s.locals 5 = some (.ptr bp 0))
    (hl26 : s.locals 26 = some (.int ⟨32, false⟩ k))
    (hl37 : s.locals 37 = some (.int ⟨64, false⟩ base))
    (hro : s.ro = false)
    (hm : s.mem bp = some blk) (hlen : (base + 64) * 2 ≤ blk.length)
    (hk : k + d = 64) (hbp64 : base + 64 < 18446744073709551616) :
    ExS Gen.prog s Gen.ni_jpeg_decode_into_loop0 .normal
      { locals := s.locals.upd 26 (.int ⟨32, false⟩ 64),
        mem := s.mem.upd bp (zblkBytes blk base k d), ro := s.ro } := by
  induction d generalizing s k blk with
  | zero =>
      have hk64 : k = 64 := by omega
      subst k
      have hcond : EvE Gen.prog s
          (.bin .lt (some ⟨32, false⟩) (.var 26) (.const (.int ⟨32, false⟩ 64)))
          (boolVal false) := by
        refine EvE.bin (EvE.var hl26) (EvE.const _) ?_
        rw [bin_u32_lt, decide_eq_false (by omega : ¬ (64 < 64))]
      have hbrk : ExS Gen.prog s
          (.ite (.bin .lt (some ⟨32, false⟩) (.var 26) (.const (.int ⟨32, false⟩ 64)))
            (.store (.int ⟨16, true⟩)
              (.index (.var 5) (.bin .add (some ⟨64, false⟩) (.var 37)
                (.cast ⟨64, false⟩ (.var 26))) 2)
              (.cast ⟨16, true⟩ (.const (.int ⟨32, true⟩ 0)))) .brk) .brk s :=
        ExS.ite hcond (truthy_boolVal false) ExS.brk
      have hres : ExS Gen.prog s Gen.ni_jpeg_decode_into_loop0 .normal s := by
        dsimp [Gen.ni_jpeg_decode_into_loop0]
        exact ExS.loop_brk hbrk
      have hst : zblkFinal s bp base 64 blk = s := by
        simp [zblkFinal, zblkBytes]
        cases s with
        | mk l mm rr =>
          simp at hl26 hm ⊢
          have hl' : l.upd 26 (.int ⟨32, false⟩ 64) = l := by
            funext i
            by_cases hi : i = 26 <;> simp [hi, hl26]
          have hm' : Mem.upd mm bp blk = mm := by
            funext j
            by_cases hj : j = bp <;> simp [hj, hm]
          simp [hl', hm']
      change ExS Gen.prog s Gen.ni_jpeg_decode_into_loop0 .normal (zblkFinal s bp base 64 blk)
      rw [hst]
      exact hres
  | succ d ih =>
      have hklt : k < 64 := by omega
      have hcond : EvE Gen.prog s
          (.bin .lt (some ⟨32, false⟩) (.var 26) (.const (.int ⟨32, false⟩ 64)))
          (boolVal true) := by
        refine EvE.bin (EvE.var hl26) (EvE.const _) ?_
        rw [bin_u32_lt, decide_eq_true hklt]
      let addr : Expr :=
        (.index (.var 5) (.bin .add (some ⟨64, false⟩) (.var 37)
          (.cast ⟨64, false⟩ (.var 26))) 2)
      have hboff : (base + k) * 2 ≤ blk.length := by omega
      have hadd : EvE Gen.prog s addr (.ptr bp ((base + k) * 2)) := by
        have hc : evalCast ⟨64, false⟩ (.int ⟨32, false⟩ k) =
            .ok (.int ⟨64, false⟩ k) := u32_u64_cast k (by omega)
        have hsum : EvE Gen.prog s
            (.bin .add (some ⟨64, false⟩) (.var 37) (.cast ⟨64, false⟩ (.var 26)))
            (.int ⟨64, false⟩ (base + k)) := by
          refine EvE.bin (EvE.var hl37) (EvE.cast (EvE.var hl26) hc) ?_
          rw [bin_u64_add_wrap, Nat.mod_eq_of_lt (by omega)]
        exact EvE.index (EvE.var hl5) hsum (by simp [ptrAddN, hm, hboff])
      have hstore : ExS Gen.prog s
          (.store (.int ⟨16, true⟩) addr (.cast ⟨16, true⟩ (.const (.int ⟨32, true⟩ 0))))
          .normal { s with mem := s.mem.upd bp (jbrPatch blk ((base + k) * 2) (encodeLE 2 0)) } := by
        have hcv : evalCast ⟨16, true⟩ (.int ⟨32, true⟩ 0) = .ok (.int ⟨16, true⟩ 0) := by
          norm_num [evalCast, IntTy.modulus, IntTy.wrap, IntTy.toInt]
        have hoff : (base + k) * 2 + 2 ≤ blk.length := by omega
        apply ExS.store hadd (EvE.cast (EvE.const _) hcv) hro
        rw [jpeg_store_i16_at s.mem bp ((base + k) * 2) 0 blk hm hoff (by norm_num)]
      let s1 := { s with mem := s.mem.upd bp (jbrPatch blk ((base + k) * 2) (encodeLE 2 0)) }
      have hl26_1 : s1.locals 26 = some (.int ⟨32, false⟩ k) := hl26
      have hcast : evalCast ⟨32, false⟩ (.int ⟨32, false⟩ k) = .ok (.int ⟨32, false⟩ k) :=
        u32_u32_cast k (by omega)
      have haddstep : evalBin .add (some ⟨32, false⟩)
          (.int ⟨32, false⟩ k) (.int ⟨32, false⟩ 1) = .ok (.int ⟨32, false⟩ (k+1)) := by
        simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus]
        omega
      have hstep : ExS Gen.prog s1
          (.set 26 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
            (.cast ⟨32, false⟩ (.var 26)) (.const (.int ⟨32, false⟩ 1)))))
          .normal { s1 with locals := s1.locals.upd 26 (.int ⟨32, false⟩ (k+1)) } :=
        have hcast2 : evalCast ⟨32, false⟩ (.int ⟨32, false⟩ (k+1)) =
            .ok (.int ⟨32, false⟩ (k+1)) := u32_u32_cast (k+1) (by omega)
        ExS.set (EvE.cast (EvE.bin (EvE.cast (EvE.var hl26_1) hcast)
          (EvE.const _) haddstep) hcast2)
      let s2 := { s1 with locals := s1.locals.upd 26 (.int ⟨32, false⟩ (k+1)) }
      have hm2 : s2.mem bp = some (jbrPatch blk ((base + k) * 2) (encodeLE 2 0)) := by
        simp [s2, s1, Mem.upd]
      have hlenPatch : (jbrPatch blk ((base + k) * 2) (encodeLE 2 0)).length = blk.length := by
        simp [jbrPatch, encodeLE_length]
        omega
      have hlen2 : (base + 64) * 2 ≤ (jbrPatch blk ((base + k) * 2) (encodeLE 2 0)).length := by
        rw [hlenPatch]
        exact hlen
      have hrec := ih s2 (k+1) (jbrPatch blk ((base + k) * 2) (encodeLE 2 0)) hl5 (by rfl : s2.locals 26 = some (.int ⟨32, false⟩ (k+1)))
        hl37 hro hm2 hlen2 (by omega : k + 1 + d = 64)
      have hloop : ExS Gen.prog s Gen.ni_jpeg_decode_into_loop0 .normal
          { locals := s.locals.upd 26 (.int ⟨32, false⟩ 64),
            mem := s.mem.upd bp (zblkBytes (jbrPatch blk ((base + k) * 2) (encodeLE 2 0)) base (k+1) d),
            ro := s.ro } := by
        dsimp [Gen.ni_jpeg_decode_into_loop0]
        exact ExS.loop_next (ExS.ite hcond (truthy_boolVal true) hstore)
          (Or.inl rfl) (by simpa [s2] using hstep) (by simpa [s2, s1, Gen.ni_jpeg_decode_into_loop0] using hrec)
      simpa [zblkBytes, s2, s1] using hloop

/-- The zero-initialization loop with fuel `64 - k`. -/
theorem ni_jpeg_zero_block_exs (s : State) (bp base k : Nat) (blk : List UInt8)
    (hl5 : s.locals 5 = some (.ptr bp 0))
    (hl26 : s.locals 26 = some (.int ⟨32, false⟩ k))
    (hl37 : s.locals 37 = some (.int ⟨64, false⟩ base))
    (hro : s.ro = false)
    (hm : s.mem bp = some blk) (hlen : (base + 64) * 2 ≤ blk.length)
    (hk : k ≤ 64) (hbp64 : base + 64 < 18446744073709551616) :
    ExS Gen.prog s Gen.ni_jpeg_decode_into_loop0 .normal (zblkFinal s bp base k blk) := by
  simpa [zblkFinal] using
    (ni_jpeg_zero_block_exs_fuel s bp base k (64 - k) blk hl5 hl26 hl37 hro hm hlen
      (by omega) hbp64)

end NANO.C.Proofs
