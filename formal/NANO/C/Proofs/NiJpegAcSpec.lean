/-
  Specification-level facts about the extracted JPEG AC coefficient loop
  (`NANO.jpegAcLoop`) and byte materialization of block words.
-/
import Mathlib
import NANO.Spec
import NANO.Jpeg
import NANO.C.Semantics
import NANO.C.Lemmas
import NANO.C.Proofs.NiJpegIdctSpec

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ## Unfolding equations for `jpegAcLoop` -/

theorem jpegAcLoop_zero (st : JpegSt) (ent : List UInt8) (esize qtbl base acTbl : Nat)
    (k : Nat) (dj : DJ) :
    jpegAcLoop st ent esize qtbl base acTbl 0 k dj = .error 16 := rfl

theorem jpegAcLoop_succ (st : JpegSt) (ent : List UInt8) (esize qtbl base acTbl : Nat)
    (n k : Nat) (dj : DJ) :
    jpegAcLoop st ent esize qtbl base acTbl (n + 1) k dj =
      if k ≥ 64 then .ok dj
      else
        match jpegHuffDecode ent esize st acTbl dj.br with
        | none => .error 15
        | some (sym, br) =>
          let dj := { dj with br := br }
          if sym = 0 then .ok dj
          else if sym = 0xF0 then
            jpegAcLoop st ent esize qtbl base acTbl n (k + 16) dj
          else
            let run := sym / 16
            let sz := sym % 16
            let k := k + run
            if k ≥ 64 ∨ sz = 0 ∨ sz > 10 then .error 16
            else
              match jpegGetBits ent esize sz dj.br with
              | none => .error 17
              | some (bval, br) =>
                let ext := jpegExtend bval sz
                let dj := { dj with br := br }
                let qk := ((st.quant.getD qtbl []).getD k 0 : Int)
                let dj := { dj with blocks := dj.blocks.set (base + jpegZigzagAt k) (jpegWrapI16 (ext * qk)) }
                jpegAcLoop st ent esize qtbl base acTbl n (k + 1) dj := rfl

/-! ## Outcome inversion -/

/-- One-step inversion of a successful `jpegAcLoop` call.  The result either
    stops because `k ≥ 64`, stops on an EOB symbol (`sym = 0`), or recurses on
    a ZRL (`sym = 0xF0`) / normal coefficient symbol. -/
theorem jpegAcLoop_ok_inv (st : JpegSt) (ent : List UInt8) (esize qtbl base acTbl : Nat)
    (n k : Nat) (dj dj' : DJ)
    (h : jpegAcLoop st ent esize qtbl base acTbl (n + 1) k dj = .ok dj') :
    (k ≥ 64 ∧ dj' = dj) ∨
    (∃ sym br, jpegHuffDecode ent esize st acTbl dj.br = some (sym, br) ∧
      sym = 0 ∧ dj' = { dj with br := br }) ∨
    (∃ sym br, jpegHuffDecode ent esize st acTbl dj.br = some (sym, br) ∧
      sym = 0xF0 ∧
      jpegAcLoop st ent esize qtbl base acTbl n (k + 16) { dj with br := br } = .ok dj') ∨
    (∃ sym br run sz bval br2 ext qk,
      jpegHuffDecode ent esize st acTbl dj.br = some (sym, br) ∧
      sym ≠ 0 ∧ sym ≠ 0xF0 ∧ run = sym / 16 ∧ sz = sym % 16 ∧
      ¬ (k + run ≥ 64 ∨ sz = 0 ∨ sz > 10) ∧
      jpegGetBits ent esize sz br = some (bval, br2) ∧
      ext = jpegExtend bval sz ∧
      qk = ((st.quant.getD qtbl []).getD (k + run) 0 : Int) ∧
      jpegAcLoop st ent esize qtbl base acTbl n (k + run + 1)
        { dj with
          br := br2
          blocks := dj.blocks.set (base + jpegZigzagAt (k + run))
            (jpegWrapI16 (ext * qk)) } = .ok dj') := by
  rw [jpegAcLoop_succ] at h
  by_cases hk : k ≥ 64
  · rw [if_pos hk] at h
    simp only [Except.ok.injEq] at h
    exact Or.inl ⟨hk, h.symm⟩
  · rw [if_neg hk] at h
    cases hh : jpegHuffDecode ent esize st acTbl dj.br with
    | none =>
        rw [hh] at h
        simp at h
    | some p =>
        obtain ⟨sym, br⟩ := p
        rw [hh] at h
        simp only at h
        by_cases hs0 : sym = 0
        · rw [if_pos hs0] at h
          simp only [Except.ok.injEq] at h
          exact Or.inr (Or.inl ⟨sym, br, rfl, hs0, h.symm⟩)
        · rw [if_neg hs0] at h
          by_cases hz : sym = 0xF0
          · rw [if_pos hz] at h
            exact Or.inr (Or.inr (Or.inl ⟨sym, br, rfl, hz, h⟩))
          · rw [if_neg hz] at h
            by_cases hbad : (let run := sym / 16
                let sz := sym % 16
                let k := k + run
                k ≥ 64 ∨ sz = 0 ∨ sz > 10)
            · rw [if_pos hbad] at h
              simp at h
            · rw [if_neg hbad] at h
              cases hg : jpegGetBits ent esize (sym % 16) br with
              | none =>
                  rw [hg] at h
                  simp at h
              | some q =>
                  obtain ⟨bval, br2⟩ := q
                  rw [hg] at h
                  simp only at h
                  refine Or.inr (Or.inr (Or.inr ?_))
                  refine ⟨sym, br, sym / 16, sym % 16, bval, br2,
                    jpegExtend bval (sym % 16),
                    ((st.quant.getD qtbl []).getD (k + sym / 16) 0 : Int),
                    rfl, hs0, hz, rfl, rfl, ?_, hg, rfl, rfl, h⟩
                  simpa using hbad

/-- One-step inversion of an erroring `jpegAcLoop` call (positive fuel). -/
theorem jpegAcLoop_error_inv (st : JpegSt) (ent : List UInt8) (esize qtbl base acTbl : Nat)
    (n k : Nat) (dj : DJ) (e : Nat)
    (h : jpegAcLoop st ent esize qtbl base acTbl (n + 1) k dj = .error e) :
    (e = 15 ∧ jpegHuffDecode ent esize st acTbl dj.br = none ∧ k < 64) ∨
    (∃ sym br, jpegHuffDecode ent esize st acTbl dj.br = some (sym, br) ∧
      sym = 0xF0 ∧ k < 64 ∧
      jpegAcLoop st ent esize qtbl base acTbl n (k + 16) { dj with br := br } = .error e) ∨
    (∃ sym br run sz, jpegHuffDecode ent esize st acTbl dj.br = some (sym, br) ∧
      sym ≠ 0 ∧ sym ≠ 0xF0 ∧ run = sym / 16 ∧ sz = sym % 16 ∧
      (k + run ≥ 64 ∨ sz = 0 ∨ sz > 10) ∧ e = 16) ∨
    (∃ sym br run sz, jpegHuffDecode ent esize st acTbl dj.br = some (sym, br) ∧
      sym ≠ 0 ∧ sym ≠ 0xF0 ∧ run = sym / 16 ∧ sz = sym % 16 ∧
      ¬ (k + run ≥ 64 ∨ sz = 0 ∨ sz > 10) ∧
      jpegGetBits ent esize sz br = none ∧ e = 17) ∨
    (∃ sym br run sz bval br2 ext qk,
      jpegHuffDecode ent esize st acTbl dj.br = some (sym, br) ∧
      sym ≠ 0 ∧ sym ≠ 0xF0 ∧ run = sym / 16 ∧ sz = sym % 16 ∧
      ¬ (k + run ≥ 64 ∨ sz = 0 ∨ sz > 10) ∧
      jpegGetBits ent esize sz br = some (bval, br2) ∧
      ext = jpegExtend bval sz ∧
      qk = ((st.quant.getD qtbl []).getD (k + run) 0 : Int) ∧
      jpegAcLoop st ent esize qtbl base acTbl n (k + run + 1)
        { dj with
          br := br2
          blocks := dj.blocks.set (base + jpegZigzagAt (k + run))
            (jpegWrapI16 (ext * qk)) } = .error e) := by
  rw [jpegAcLoop_succ] at h
  by_cases hk : k ≥ 64
  · rw [if_pos hk] at h
    simp at h
  · rw [if_neg hk] at h
    have hklt : k < 64 := by omega
    cases hh : jpegHuffDecode ent esize st acTbl dj.br with
    | none =>
        rw [hh] at h
        simp only [Except.error.injEq] at h
        exact Or.inl ⟨h.symm, rfl, hklt⟩
    | some p =>
        obtain ⟨sym, br⟩ := p
        rw [hh] at h
        simp only at h
        by_cases hs0 : sym = 0
        · rw [if_pos hs0] at h
          simp at h
        · rw [if_neg hs0] at h
          by_cases hz : sym = 0xF0
          · rw [if_pos hz] at h
            exact Or.inr (Or.inl ⟨sym, br, rfl, hz, hklt, h⟩)
          · rw [if_neg hz] at h
            by_cases hbad : (let run := sym / 16
                let sz := sym % 16
                let k := k + run
                k ≥ 64 ∨ sz = 0 ∨ sz > 10)
            · rw [if_pos hbad] at h
              simp only [Except.error.injEq] at h
              refine Or.inr (Or.inr (Or.inl ?_))
              refine ⟨sym, br, sym / 16, sym % 16, rfl, hs0, hz, rfl, rfl,
                ?_, h.symm⟩
              simpa using hbad
            · rw [if_neg hbad] at h
              cases hg : jpegGetBits ent esize (sym % 16) br with
              | none =>
                  rw [hg] at h
                  simp only [Except.error.injEq] at h
                  refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
                  refine ⟨sym, br, sym / 16, sym % 16, rfl, hs0, hz,
                    rfl, rfl, ?_, hg, h.symm⟩
                  simpa using hbad
              | some q =>
                  obtain ⟨bval, br2⟩ := q
                  rw [hg] at h
                  simp only at h
                  refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
                  refine ⟨sym, br, sym / 16, sym % 16, bval, br2,
                    jpegExtend bval (sym % 16),
                    ((st.quant.getD qtbl []).getD (k + sym / 16) 0 : Int),
                    rfl, hs0, hz, rfl, rfl, ?_, hg, rfl, rfl, h⟩
                  simpa using hbad

/-- Every error produced by `jpegAcLoop` is one of `15`, `16`, `17`. -/
theorem jpegAcLoop_error (st : JpegSt) (ent : List UInt8) (esize qtbl base acTbl : Nat)
    (fuel k : Nat) (dj : DJ) (e : Nat)
    (h : jpegAcLoop st ent esize qtbl base acTbl fuel k dj = .error e) :
    e = 15 ∨ e = 16 ∨ e = 17 := by
  induction fuel generalizing k dj with
  | zero =>
      rw [jpegAcLoop_zero] at h
      simp only [Except.error.injEq] at h
      exact Or.inr (Or.inl h.symm)
  | succ n ih =>
      rcases jpegAcLoop_error_inv st ent esize qtbl base acTbl n k dj e h with
        h15 | hzrl | h16 | h17 | hrec
      · rcases h15 with ⟨he, _, _⟩
        exact Or.inl he
      · rcases hzrl with ⟨sym, br, _, _, _, hErr⟩
        rcases ih (k + 16) { dj with br := br } hErr with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rcases h16 with ⟨sym, br, run, sz, _, _, _, _, _, _, he⟩
        exact Or.inr (Or.inl he)
      · rcases h17 with ⟨sym, br, run, sz, _, _, _, _, _, _, _, he⟩
        exact Or.inr (Or.inr he)
      · rcases hrec with ⟨sym, br, run, sz, bval, br2, ext, qk, _, _, _, _,
          _, _, _, _, _, hErr⟩
        rcases ih (k + run + 1)
          { dj with
            br := br2
            blocks := dj.blocks.set (base + jpegZigzagAt (k + run))
              (jpegWrapI16 (ext * qk)) } hErr with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)

/-! ## Signed int16 wrapping facts -/

theorem jpegFloorDiv_65536 (x : Int) : jpegFloorDiv x 65536 = x / 65536 := by
  unfold jpegFloorDiv
  have hb : (65536 : Int) ≠ 0 := by norm_num
  simp only [hb, ↓reduceIte]
  by_cases h : 0 ≤ x
  · simp [h]
  · rw [if_neg h]
    omega

theorem jpegWrapI16_eq_toInt_wrap (x : Int) :
    jpegWrapI16 x = IntTy.toInt (⟨16, true⟩ : IntTy)
      (IntTy.wrap (⟨16, true⟩ : IntTy) x) := by
  unfold jpegWrapI16
  rw [jpegFloorDiv_65536]
  have hmod : x - x / 65536 * 65536 = x % 65536 := by omega
  rw [hmod]
  have h0 : 0 ≤ x % 65536 := Int.emod_nonneg x (by norm_num)
  have hlt : x % 65536 < 65536 := Int.emod_lt_of_pos x (by norm_num)
  unfold IntTy.toInt IntTy.wrap IntTy.modulus
  simp only [IntTy.width, IntTy.signed]
  norm_num
  set m := x % 65536
  have h0' : 0 ≤ m := h0
  have hlt' : m < 65536 := hlt
  have hmto : (m.toNat : Int) = m := Int.toNat_of_nonneg h0'
  have hmax : max m 0 = m := by omega
  rw [hmax]
  by_cases hm : (32768 : Int) ≤ m
  · have hmt : (32768 : Nat) ≤ m.toNat := by omega
    have hgt : 32767 < m := by omega
    simp [hm, hmt, hgt]
  · have hmt : ¬ (32768 : Nat) ≤ m.toNat := by omega
    have hngt : ¬ (32767 < m) := by omega
    simp [hm, hmt, hngt]

theorem IntTy_wrap_toInt_i16 (n : Nat) (hn : n < 65536) :
    IntTy.wrap (⟨16, true⟩ : IntTy) (IntTy.toInt (⟨16, true⟩ : IntTy) n) = n := by
  unfold IntTy.toInt IntTy.wrap IntTy.modulus
  simp only [IntTy.width, IntTy.signed]
  norm_num
  have hnI : (n : Int) < 65536 := by exact_mod_cast hn
  by_cases h : (32768 : Nat) ≤ n
  · have hI : (32768 : Int) ≤ n := by exact_mod_cast h
    simp [h, hI]
    have hmod : (n : Int) % 65536 = n := Int.emod_eq_of_lt (by omega) hnI
    rw [hmod]
    simp
  · have hI : ¬ (32768 : Int) ≤ n := by exact_mod_cast h
    simp [h, hI]
    have hmod : (n : Int) % 65536 = n := Int.emod_eq_of_lt (by omega) hnI
    rw [hmod]
    simp

theorem jpegWrapI16_wrap (x : Int) :
    IntTy.wrap ⟨16, true⟩ (jpegWrapI16 x) = IntTy.wrap ⟨16, true⟩ x := by
  rw [jpegWrapI16_eq_toInt_wrap]
  refine IntTy_wrap_toInt_i16 _ ?_
  unfold IntTy.wrap IntTy.modulus
  simp only [IntTy.width]
  have h0 : 0 ≤ x % (65536 : Int) := Int.emod_nonneg x (by norm_num)
  have h1 : x % (65536 : Int) < 65536 := Int.emod_lt_of_pos x (by norm_num)
  omega

/-! ## Block word byte materialization -/

/-- Little-endian bytes of a list of signed int16 block words (each word is
    wrapped to its 16-bit representation before encoding). -/
def jpegBlockWordsBytes : List Int → List UInt8
  | [] => []
  | w :: ws => encodeLE 2 (IntTy.wrap ⟨16, true⟩ w) ++ jpegBlockWordsBytes ws

@[simp] theorem jpegBlockWordsBytes_length (words : List Int) :
    (jpegBlockWordsBytes words).length = words.length * 2 := by
  induction words with
  | nil => simp [jpegBlockWordsBytes]
  | cons w ws ih =>
      simp [jpegBlockWordsBytes, ih, Nat.add_mul, Nat.add_comm]

/-- Slicing a word's two bytes from `jpegBlockWordsBytes`. -/
theorem jpegBlockWordsBytes_slice (words : List Int) (i : Nat) (hi : i < words.length) :
    ((jpegBlockWordsBytes words).drop (i * 2)).take 2 =
      encodeLE 2 (IntTy.wrap ⟨16, true⟩ (words.getD i 0)) := by
  induction words generalizing i with
  | nil => simp at hi
  | cons w ws ih =>
      cases i with
      | zero => simp [jpegBlockWordsBytes]
      | succ j =>
          have hj : j < ws.length := by simpa using hi
          have hdrop : (jpegBlockWordsBytes (w :: ws)).drop ((j + 1) * 2) =
              (jpegBlockWordsBytes ws).drop (j * 2) := by
            simp only [jpegBlockWordsBytes]
            rw [show (j + 1) * 2 = 2 + j * 2 by omega]
            rw [List.drop_append]
            have hlen : (encodeLE 2 (IntTy.wrap ⟨16, true⟩ w)).length ≤ 2 + j * 2 := by
              simp [encodeLE_length]
            rw [List.drop_eq_nil_of_le hlen, List.nil_append]
            rw [show 2 + j * 2 - (encodeLE 2 (IntTy.wrap ⟨16, true⟩ w)).length = j * 2 by
              rw [encodeLE_length]
              omega]
          rw [hdrop]
          simpa using ih j hj

theorem jpegPatch_append_prefix (p rest bs : List UInt8) (off : Nat) (hp : p.length = 2) :
    jpegPatch (p ++ rest) (2 + off) bs = p ++ jpegPatch rest off bs := by
  have htake : (p ++ rest).take (2 + off) = p ++ rest.take off := by
    rw [List.take_append]
    simp [hp]
  have hdrop : (p ++ rest).drop (2 + off + bs.length) = rest.drop (off + bs.length) := by
    rw [List.drop_append]
    have hlen : p.length ≤ 2 + off + bs.length := by omega
    rw [List.drop_eq_nil_of_le hlen, List.nil_append]
    congr 1
    omega
  unfold jpegPatch
  rw [htake, hdrop]
  simp [List.append_assoc]

/-- Patching one block word with the wrapped bytes of `x` updates exactly that
    word in the spec block list (replacing it by `jpegWrapI16 x`). -/
theorem jpegBlockWordsBytes_patch (words : List Int) (i : Nat) (hi : i < words.length)
    (x : Int) :
    jpegPatch (jpegBlockWordsBytes words) (i * 2)
        (encodeLE 2 (IntTy.wrap ⟨16, true⟩ x)) =
      jpegBlockWordsBytes (words.set i (jpegWrapI16 x)) := by
  induction words generalizing i with
  | nil => simp at hi
  | cons w ws ih =>
      cases i with
      | zero =>
          have hwrap := jpegWrapI16_wrap x
          simp [jpegBlockWordsBytes, jpegPatch, encodeLE_length, hwrap]
      | succ j =>
          have hj : j < ws.length := by simpa using hi
          simp only [List.set_cons_succ]
          change jpegPatch
            (encodeLE 2 (IntTy.wrap ⟨16, true⟩ w) ++ jpegBlockWordsBytes ws)
            ((j + 1) * 2) (encodeLE 2 (IntTy.wrap ⟨16, true⟩ x)) =
            encodeLE 2 (IntTy.wrap ⟨16, true⟩ w) ++
              jpegBlockWordsBytes (ws.set j (jpegWrapI16 x))
          rw [show (j + 1) * 2 = 2 + j * 2 by omega]
          rw [jpegPatch_append_prefix _ _ _ _ (by simp)]
          rw [ih j hj]

end NANO.C.Proofs
