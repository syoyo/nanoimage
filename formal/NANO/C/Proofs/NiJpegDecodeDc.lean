/-
  Entropy call wrappers for the DC part of `jpegDecodeBlock`.

  These small lemmas lift the separately-proved helper functions
  (`ni_jpeg_decode_huffman`, `ni_jpeg_br_get_bits`, `ni_jpeg_extend`) into the
  caller frame of `ni_jpeg_decode_into`.  They are stated with explicit ExS
  hypotheses for the callee bodies, so they compose with the entropy proofs
  without depending on their exact final-state formulations.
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
import NANO.C.Proofs.NiJpegPure
import NANO.C.Proofs.NiJpegBrGetBits
import NANO.C.Proofs.NiJpegDecodeBlock

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

def huffCallFinal (s hbodyS : State) : State :=
  { s with mem := hbodyS.mem, locals := s.locals.upd 31 (.int ⟨32, true⟩ 1) }

def getBitsFinal (s hbodyS : State) : State :=
  { s with mem := hbodyS.mem, locals := s.locals.upd 31 (.int ⟨32, true⟩ 1) }

/-- Identity cast for an in-range signed i32 (the generated code casts i32 to
    i32 before arithmetic). -/
theorem ev_cast_i32_id (n : Nat) (hn : n < 2147483648) :
    evalCast ⟨32, true⟩ (.int ⟨32, true⟩ n) = .ok (.int ⟨32, true⟩ n) := by
  simp [evalCast, toInt_i32_small hn, wrap_i32_ofNat hn, IntTy.modulus, Nat.mod_eq_of_lt (by omega : n < 4294967296)]

/-- The Huffman DC call of `ni_jpeg_decode_into`: from a hypothesis that the
    callee returns 1, the caller's local 31 receives 1 and only local 31 and
    the callee's memory writes are applied. -/
theorem ni_jpeg_huffman_call_exs (s : State) (brPtr infoPtr : Nat)
    (dcTbl tbl : Nat)
    (hl2 : s.locals 2 = some (.ptr infoPtr 0))
    (hl8 : s.locals 8 = some (.ptr brPtr 0))
    (hload : EvE Gen.prog s
      (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3316) (.var 21) 1))
      (.int ⟨8, false⟩ dcTbl))
    (hcast : evalCast ⟨32, true⟩ (.int ⟨8, false⟩ dcTbl) =
      .ok (.int ⟨32, true⟩ tbl))
    (hbodyS : State)
    (hbody : ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr brPtr 0, .ptr infoPtr 0, .int ⟨32, true⟩ tbl], s.mem, s.ro⟩
      Gen.ni_jpeg_decode_huffman.body (.ret (some (.int ⟨32, true⟩ 1))) hbodyS) :
    ExS Gen.prog s
      (.call (some 31) 41 [.var 8, .var 2,
        .cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3316) (.var 21) 1))])
      .normal (huffCallFinal s hbodyS) ∧
      (∀ j, j ≠ 31 → (huffCallFinal s hbodyS).locals j = s.locals j) := by
  refine ⟨?_, ?_⟩
  · exact ExS.call_dst
      (EvArgs.cons (EvE.var hl8) (EvArgs.cons (EvE.var hl2)
        (EvArgs.cons (EvE.cast hload hcast) EvArgs.nil)))
      (show Gen.prog 41 = some Gen.ni_jpeg_decode_huffman from rfl)
      (show Gen.ni_jpeg_decode_huffman.params.length = 3 from rfl) hbody
  · intro j hj
    by_cases h : j = 31
    · subst j
      exact False.elim (hj rfl)
    · simp [huffCallFinal, h]

/-- Generalized Huffman call: `sel` is the selector expression and `selVal`
    its value (DC uses table 0..3, AC uses `4 + table`). -/
theorem ni_jpeg_huffman_call_exs_gen (s : State) (brPtr infoPtr : Nat)
    (sel : Expr) (selVal : Val) (tbl : Nat)
    (hl2 : s.locals 2 = some (.ptr infoPtr 0))
    (hl8 : s.locals 8 = some (.ptr brPtr 0))
    (hsel : EvE Gen.prog s sel selVal)
    (hcast : evalCast ⟨32, true⟩ selVal = .ok (.int ⟨32, true⟩ tbl))
    (hbodyS : State)
    (hbody : ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr brPtr 0, .ptr infoPtr 0, .int ⟨32, true⟩ tbl], s.mem, s.ro⟩
      Gen.ni_jpeg_decode_huffman.body (.ret (some (.int ⟨32, true⟩ 1))) hbodyS) :
    ExS Gen.prog s (.call (some 31) 41 [.var 8, .var 2, .cast ⟨32, true⟩ sel])
      .normal (huffCallFinal s hbodyS) ∧
      (∀ j, j ≠ 31 → (huffCallFinal s hbodyS).locals j = s.locals j) := by
  refine ⟨?_, ?_⟩
  · exact ExS.call_dst
      (EvArgs.cons (EvE.var hl8) (EvArgs.cons (EvE.var hl2)
        (EvArgs.cons (EvE.cast hsel hcast) EvArgs.nil)))
      (show Gen.prog 41 = some Gen.ni_jpeg_decode_huffman from rfl)
      (show Gen.ni_jpeg_decode_huffman.params.length = 3 from rfl) hbody
  · intro j hj
    by_cases h : j = 31
    · subst j
      exact False.elim (hj rfl)
    · simp [huffCallFinal, h]

/-- The `ni_jpeg_br_get_bits` call: returns 1 into local 31 when the callee
    succeeds. -/
theorem ni_jpeg_get_bits_call_exs (s : State) (brPtr sym : Nat)
    (hl8 : s.locals 8 = some (.ptr brPtr 0))
    (hl28 : s.locals 28 = some (.int ⟨8, false⟩ sym))
    (hcast : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ sym) =
      .ok (.int ⟨32, false⟩ sym))
    (hbodyS : State)
    (hbody : ExS Gen.prog
      ⟨frameLocals [0, 1] [.ptr brPtr 0, .int ⟨32, false⟩ sym], s.mem, s.ro⟩
      Gen.ni_jpeg_br_get_bits.body (.ret (some (.int ⟨32, true⟩ 1))) hbodyS) :
    ExS Gen.prog s
      (.call (some 31) 40 [.var 8, .cast ⟨32, false⟩ (.var 28)]) .normal
      (getBitsFinal s hbodyS) ∧
      (∀ j, j ≠ 31 → (getBitsFinal s hbodyS).locals j = s.locals j) := by
  refine ⟨?_, ?_⟩
  · exact ExS.call_dst (EvArgs.cons (EvE.var hl8)
      (EvArgs.cons (EvE.cast (EvE.var hl28) hcast) EvArgs.nil))
      (show Gen.prog 40 = some Gen.ni_jpeg_br_get_bits from rfl)
      (show Gen.ni_jpeg_br_get_bits.params.length = 2 from rfl) hbody
  · intro j hj
    by_cases h : j = 31
    · subst j
      exact False.elim (hj rfl)
    · simp [getBitsFinal, h]

/-- Generalized bit-get call: `idx` is the local holding the bit count. -/
theorem ni_jpeg_get_bits_call_exs_at (s : State) (brPtr idx sym : Nat)
    (hl8 : s.locals 8 = some (.ptr brPtr 0))
    (hlidx : s.locals idx = some (.int ⟨8, false⟩ sym))
    (hcast : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ sym) =
      .ok (.int ⟨32, false⟩ sym))
    (hbodyS : State)
    (hbody : ExS Gen.prog
      ⟨frameLocals [0, 1] [.ptr brPtr 0, .int ⟨32, false⟩ sym], s.mem, s.ro⟩
      Gen.ni_jpeg_br_get_bits.body (.ret (some (.int ⟨32, true⟩ 1))) hbodyS) :
    ExS Gen.prog s (.call (some 31) 40 [.var 8, .cast ⟨32, false⟩ (.var idx)]) .normal
      (getBitsFinal s hbodyS) ∧
      (∀ j, j ≠ 31 → (getBitsFinal s hbodyS).locals j = s.locals j) := by
  refine ⟨?_, ?_⟩
  · exact ExS.call_dst (EvArgs.cons (EvE.var hl8)
      (EvArgs.cons (EvE.cast (EvE.var hlidx) hcast) EvArgs.nil))
      (show Gen.prog 40 = some Gen.ni_jpeg_br_get_bits from rfl)
      (show Gen.ni_jpeg_br_get_bits.params.length = 2 from rfl) hbody
  · intro j hj
    by_cases h : j = 31
    · subst j
      exact False.elim (hj rfl)
    · simp [getBitsFinal, h]

/-- Generalized extend expression call with the bit-count local `idx`. -/
theorem ni_jpeg_extend_call_ev_at (s : State) (v bits ext idx : Nat)
    (hv : v < 4294967296) (hbits : bits < 4294967296)
    (hlv : s.locals 29 = some (.int ⟨32, false⟩ v))
    (hlidx : s.locals idx = some (.int ⟨8, false⟩ bits))
    (hcast : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ bits) =
      .ok (.int ⟨32, false⟩ bits))
    (hlext : IntTy.wrap ⟨32, true⟩ (jpegExtend v bits) = ext) :
    EvE Gen.prog s (.call 37 [.var 29, .cast ⟨32, false⟩ (.var idx)])
      (.int ⟨32, true⟩ ext) := by
  obtain ⟨sE, hE⟩ := ni_jpeg_extend_exs s.mem true v bits hv
  change ExS Gen.prog
    ⟨frameLocals [0, 1] [.int ⟨32, false⟩ v, .int ⟨32, false⟩ bits], s.mem, true⟩
    Gen.ni_jpeg_extend.body (.ret (some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ (jpegExtend v bits))))) sE at hE
  rw [hlext] at hE
  exact EvE.call (EvArgs.cons (EvE.var hlv)
    (EvArgs.cons (EvE.cast (EvE.var hlidx) hcast) EvArgs.nil))
    (show Gen.prog 37 = some Gen.ni_jpeg_extend from rfl)
    (show Gen.ni_jpeg_extend.params.length = 2 from rfl) hE

/-- The `ni_jpeg_extend` call used for both DC and AC coefficients. -/
theorem ni_jpeg_extend_call_ev (s : State) (v bits ext : Nat)
    (hv : v < 4294967296) (hbits : bits < 4294967296)
    (hl29 : s.locals 29 = some (.int ⟨32, false⟩ v))
    (hl28 : s.locals 28 = some (.int ⟨8, false⟩ bits))
    (hcast : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ bits) =
      .ok (.int ⟨32, false⟩ bits))
    (hlext : IntTy.wrap ⟨32, true⟩ (jpegExtend v bits) = ext) :
    EvE Gen.prog s (.call 37 [.var 29, .cast ⟨32, false⟩ (.var 28)])
      (.int ⟨32, true⟩ ext) := by
  obtain ⟨sE, hE⟩ := ni_jpeg_extend_exs s.mem true v bits hv
  change ExS Gen.prog
    ⟨frameLocals [0, 1] [.int ⟨32, false⟩ v, .int ⟨32, false⟩ bits], s.mem, true⟩
    Gen.ni_jpeg_extend.body (.ret (some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ (jpegExtend v bits))))) sE at hE
  rw [hlext] at hE
  exact EvE.call (EvArgs.cons (EvE.var hl29)
    (EvArgs.cons (EvE.cast (EvE.var hl28) hcast) EvArgs.nil))
    (show Gen.prog 37 = some Gen.ni_jpeg_extend from rfl)
    (show Gen.ni_jpeg_extend.params.length = 2 from rfl)
    hE

end NANO.C.Proofs
