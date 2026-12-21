/-
  Output-buffer agreement between concrete loop-6/5 pixel refinement and the
  specification `jpegMCU` upsampling loops.

  Concrete loop 6 writes exactly the current MCU rectangle, while the spec
  `jpegMCU.ys` / `ys.xs` loops use fuel `mcuH+1` / `mcuW+1` and also write a
  border row/column.  The border writes are outside the committed prefix
  (`jpegCommitted`) and are overwritten by the following MCUs, so the prefix
  relation `JpegOutPrefix` is preserved MCU by MCU.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Spec
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiJpegMcuRefine
import NANO.C.Proofs.NiJpegDecodeOuter

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000000
set_option maxHeartbeats 8000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ## Byte-address and pixel-value helpers -/

def jpegPixelAddr (st : JpegSt) (py px ch : Nat) : Nat :=
  py * (st.width * st.channels) + px * st.channels + ch

def jpegPixelByte (st : JpegSt) (dj : DJ) (k yy ch : Nat) : UInt8 :=
  let s0 := jpegSampleVal st dj 0 k yy
  if st.channels = 1 then s0
  else
    let s1 := jpegSampleVal st dj 1 k yy
    let s2 := jpegSampleVal st dj 2 k yy
    let yv : Int := (s0.toNat : Int)
    let cb : Int := (s1.toNat : Int) - 128
    let cr : Int := (s2.toNat : Int) - 128
    let rr : Int := yv + jpegAshr (91881 * cr) 16
    let gg : Int := yv - jpegAshr (22554 * cb + 46802 * cr) 16
    let bb : Int := yv + jpegAshr (116130 * cb) 16
    if ch = 0 then jpegClamp rr
    else if ch = 1 then jpegClamp gg
    else jpegClamp bb

private theorem pc_getD_set (d : List UInt8) (i j : Nat) (v : UInt8) :
    (d.set i v).getD j 0 = if i = j then (if i < d.length then v else 0) else d.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hij : i = j <;> by_cases hil : i < d.length <;> by_cases hj : j < d.length <;>
    simp [hij, hil, hj]

private theorem pc_getD_set_eq (d : List UInt8) (i : Nat) (v : UInt8) (h : i < d.length) :
    (d.set i v).getD i 0 = v := by
  rw [pc_getD_set]; simp [h]

private theorem pc_getD_set_ne (d : List UInt8) (i j : Nat) (v : UInt8) (h : i ≠ j) :
    (d.set i v).getD j 0 = d.getD j 0 := by
  rw [pc_getD_set]; simp [h]

private theorem pc_length_set (d : List UInt8) (i : Nat) (v : UInt8) :
    (d.set i v).length = d.length := by
  simp

/-- Address injectivity within one row. -/
theorem jpeg_pixel_addr_inj_row (st : JpegSt) (py px ch px' ch' : Nat)
    (hch13 : st.channels = 1 ∨ st.channels = 3)
    (hpx : px < st.width) (hch : ch < st.channels)
    (hpx' : px' < st.width) (hch' : ch' < st.channels)
    (h : jpegPixelAddr st py px ch = jpegPixelAddr st py px' ch') :
    px = px' ∧ ch = ch' := by
  unfold jpegPixelAddr at h
  have h' : px * st.channels + ch = px' * st.channels + ch' := by omega
  rcases hch13 with hc | hc <;> rw [hc] at h' hch hch' <;> omega

/-- Address injectivity across rows. -/
theorem jpeg_pixel_addr_inj (st : JpegSt) (py px ch py' px' ch' : Nat)
    (hwpos : 0 < st.width) (hch13 : st.channels = 1 ∨ st.channels = 3)
    (hpx : px < st.width) (hch : ch < st.channels)
    (hpx' : px' < st.width) (hch' : ch' < st.channels)
    (h : jpegPixelAddr st py px ch = jpegPixelAddr st py' px' ch') :
    py = py' ∧ px = px' ∧ ch = ch' := by
  let stride := st.width * st.channels
  have hcpos : 0 < st.channels := by rcases hch13 with h | h <;> omega
  have hstride : stride = st.width * st.channels := rfl
  have hlt : px * st.channels + ch < stride := by
    rw [hstride]
    have hpx1 : px + 1 ≤ st.width := by omega
    calc px * st.channels + ch < px * st.channels + st.channels := by omega
      _ = (px + 1) * st.channels := by ring
      _ ≤ st.width * st.channels := Nat.mul_le_mul_right _ hpx1
  have hlt' : px' * st.channels + ch' < stride := by
    rw [hstride]
    have hpx1 : px' + 1 ≤ st.width := by omega
    calc px' * st.channels + ch' < px' * st.channels + st.channels := by omega
      _ = (px' + 1) * st.channels := by ring
      _ ≤ st.width * st.channels := Nat.mul_le_mul_right _ hpx1
  have hd : py * stride + (px * st.channels + ch) =
      py' * stride + (px' * st.channels + ch') := by
    unfold jpegPixelAddr at h
    rw [Nat.add_assoc, Nat.add_assoc] at h
    simpa [stride] using h
  have hdiv := congrArg (fun x => x / stride) hd
  have hstrpos : 0 < stride := by rw [hstride]; exact Nat.mul_pos hwpos hcpos
  have hdl : (py * stride + (px * st.channels + ch)) / stride = py := by
    rw [Nat.add_comm, Nat.mul_comm py stride, Nat.add_mul_div_left _ _ hstrpos,
      Nat.div_eq_of_lt hlt, Nat.zero_add]
  have hdr : (py' * stride + (px' * st.channels + ch')) / stride = py' := by
    rw [Nat.add_comm, Nat.mul_comm py' stride, Nat.add_mul_div_left _ _ hstrpos,
      Nat.div_eq_of_lt hlt', Nat.zero_add]
  rw [hdl, hdr] at hdiv
  subst py'
  have hrest : px * st.channels + ch = px' * st.channels + ch' := by omega
  have hrow := jpeg_pixel_addr_inj_row st py px ch px' ch' hch13 hpx hch hpx' hch'
    (by
      unfold jpegPixelAddr
      rw [Nat.add_assoc, Nat.add_assoc, hrest])
  exact ⟨rfl, hrow.1, hrow.2⟩

/-! ## Concrete single-pixel write -/

theorem jpegPixelSet_getD_eq (st : JpegSt) (dj : DJ) (col yy py k : Nat)
    (out : List UInt8) (ch : Nat) (hch13 : st.channels = 1 ∨ st.channels = 3)
    (houtlen : out.length = st.width * st.channels * st.height)
    (hpx : col * (st.maxH * 8) + k < st.width) (hpy : py < st.height)
    (hch : ch < st.channels) :
    (jpegPixelSet st dj col yy py k out).getD
        (jpegPixelAddr st py (col * (st.maxH * 8) + k) ch) 0 =
      jpegPixelByte st dj k yy ch := by
  have hwpos : 0 < st.width := by omega
  have hcpos : 0 < st.channels := by rcases hch13 with h | h <;> omega
  have haddrLt : ∀ c0, c0 < st.channels →
      jpegPixelAddr st py (col * (st.maxH * 8) + k) c0 < out.length := by
    intro c0 hc0
    unfold jpegPixelAddr
    rw [houtlen]
    have hstr : st.width * st.channels = st.width * st.channels := rfl
    have hle : py * (st.width * st.channels) +
        (col * (st.maxH * 8) + k) * st.channels + c0 <
        (py + 1) * (st.width * st.channels) := by
      have : (col * (st.maxH * 8) + k) * st.channels + c0 < st.width * st.channels := by
        have h1 : col * (st.maxH * 8) + k + 1 ≤ st.width := by omega
        calc (col * (st.maxH * 8) + k) * st.channels + c0
            < (col * (st.maxH * 8) + k) * st.channels + st.channels := by omega
          _ = (col * (st.maxH * 8) + k + 1) * st.channels := by ring
          _ ≤ st.width * st.channels := Nat.mul_le_mul_right _ h1
      calc py * (st.width * st.channels) +
            (col * (st.maxH * 8) + k) * st.channels + c0
          < py * (st.width * st.channels) + st.width * st.channels := by omega
        _ = (py + 1) * (st.width * st.channels) := by ring
    have hlt2 : (py + 1) * (st.width * st.channels) ≤
        st.height * (st.width * st.channels) := by
      have := Nat.mul_le_mul_right (st.width * st.channels) (by omega : py + 1 ≤ st.height)
      simpa [Nat.mul_comm] using this
    have hcomm : st.width * st.channels * st.height =
        st.height * (st.width * st.channels) := by ring
    rw [hcomm]
    omega
  rcases hch13 with hc | hc
  · have hch0 : ch = 0 := by omega
    subst ch
    have hset : jpegPixelSet st dj col yy py k out =
        out.set (jpegPixelAddr st py (col * (st.maxH * 8) + k) 0)
          (jpegSampleVal st dj 0 k yy) := by
      simp [jpegPixelSet, jpegPixelAddr, hc]
    rw [hset, pc_getD_set_eq out (jpegPixelAddr st py (col * (st.maxH * 8) + k) 0)
      (jpegSampleVal st dj 0 k yy) (haddrLt 0 (by omega))]
    simp [jpegPixelByte, hc]
  · have hch3 : st.channels = 3 := hc
    have hchle : ch < 3 := by omega
    let A := py * (st.width * 3) + (col * (st.maxH * 8) + k) * 3
    have hA0 : A = jpegPixelAddr st py (col * (st.maxH * 8) + k) 0 := by
      simp [A, jpegPixelAddr, hch3]
    have hA1 : A + 1 = jpegPixelAddr st py (col * (st.maxH * 8) + k) 1 := by
      simp [A, jpegPixelAddr, hch3]
    have hA2 : A + 2 = jpegPixelAddr st py (col * (st.maxH * 8) + k) 2 := by
      simp [A, jpegPixelAddr, hch3]
    have hset3 : jpegPixelSet st dj col yy py k out =
        let s0 := jpegSampleVal st dj 0 k yy
        let s1 := jpegSampleVal st dj 1 k yy
        let s2 := jpegSampleVal st dj 2 k yy
        let yv : Int := (s0.toNat : Int)
        let cb : Int := (s1.toNat : Int) - 128
        let cr : Int := (s2.toNat : Int) - 128
        let rr : Int := yv + jpegAshr (91881 * cr) 16
        let gg : Int := yv - jpegAshr (22554 * cb + 46802 * cr) 16
        let bb : Int := yv + jpegAshr (116130 * cb) 16
        ((out.set A (jpegClamp rr)).set (A + 1) (jpegClamp gg)).set (A + 2) (jpegClamp bb) := by
      simp [jpegPixelSet, A, hch3]
    have h0lt : A < out.length := by rw [hA0]; exact haddrLt 0 (by omega)
    have h1lt : A + 1 < out.length := by rw [hA1]; exact haddrLt 1 (by omega)
    have h2lt : A + 2 < out.length := by rw [hA2]; exact haddrLt 2 (by omega)
    rw [hset3]
    dsimp only
    interval_cases ch
    · rw [← hA0]
      rw [pc_getD_set_ne _ (A + 2) A _ (by omega)]
      rw [pc_getD_set_ne _ (A + 1) A _ (by omega)]
      rw [pc_getD_set_eq out A _ h0lt]
      simp [jpegPixelByte, hch3]
    · rw [← hA1]
      rw [pc_getD_set_ne _ (A + 2) (A + 1) _ (by omega)]
      rw [pc_getD_set_eq (out.set A _) (A + 1) _ (by simpa using h1lt)]
      simp [jpegPixelByte, hch3]
    · rw [← hA2]
      rw [pc_getD_set_eq ((out.set A _).set (A + 1) _) (A + 2) _ (by simpa using h2lt)]
      simp [jpegPixelByte, hch3]

theorem jpegPixelSet_getD_other (st : JpegSt) (dj : DJ) (col yy py k : Nat)
    (out : List UInt8) (i : Nat)
    (hch13 : st.channels = 1 ∨ st.channels = 3)
    (hnot : ∀ ch, ch < st.channels →
      i ≠ jpegPixelAddr st py (col * (st.maxH * 8) + k) ch) :
    (jpegPixelSet st dj col yy py k out).getD i 0 = out.getD i 0 := by
  rcases hch13 with hc | hc
  · have hset : jpegPixelSet st dj col yy py k out =
        out.set (jpegPixelAddr st py (col * (st.maxH * 8) + k) 0)
          (jpegSampleVal st dj 0 k yy) := by
      simp [jpegPixelSet, jpegPixelAddr, hc]
    rw [hset, pc_getD_set_ne out (jpegPixelAddr st py (col * (st.maxH * 8) + k) 0) i
      (jpegSampleVal st dj 0 k yy) (by
        intro h
        exact hnot 0 (by omega) h.symm)]
  · have hch3 : st.channels = 3 := hc
    let A := py * (st.width * 3) + (col * (st.maxH * 8) + k) * 3
    have hA0 : A = jpegPixelAddr st py (col * (st.maxH * 8) + k) 0 := by
      simp [A, jpegPixelAddr, hch3]
    have hA1 : A + 1 = jpegPixelAddr st py (col * (st.maxH * 8) + k) 1 := by
      simp [A, jpegPixelAddr, hch3]
    have hA2 : A + 2 = jpegPixelAddr st py (col * (st.maxH * 8) + k) 2 := by
      simp [A, jpegPixelAddr, hch3]
    have hset3 : jpegPixelSet st dj col yy py k out =
        let s0 := jpegSampleVal st dj 0 k yy
        let s1 := jpegSampleVal st dj 1 k yy
        let s2 := jpegSampleVal st dj 2 k yy
        let yv : Int := (s0.toNat : Int)
        let cb : Int := (s1.toNat : Int) - 128
        let cr : Int := (s2.toNat : Int) - 128
        let rr : Int := yv + jpegAshr (91881 * cr) 16
        let gg : Int := yv - jpegAshr (22554 * cb + 46802 * cr) 16
        let bb : Int := yv + jpegAshr (116130 * cb) 16
        ((out.set A (jpegClamp rr)).set (A + 1) (jpegClamp gg)).set (A + 2) (jpegClamp bb) := by
      simp [jpegPixelSet, A, hch3]
    have hne0 : A ≠ i := by
      intro h; exact hnot 0 (by omega) (h.symm.trans hA0)
    have hne1 : A + 1 ≠ i := by
      intro h; exact hnot 1 (by omega) (h.symm.trans hA1)
    have hne2 : A + 2 ≠ i := by
      intro h; exact hnot 2 (by omega) (h.symm.trans hA2)
    rw [hset3]
    dsimp only
    rw [pc_getD_set_ne _ (A + 2) i _ hne2]
    rw [pc_getD_set_ne _ (A + 1) i _ hne1]
    rw [pc_getD_set_ne _ A i _ hne0]


/-! ## Concrete `jpegXSFixed` pointwise semantics -/

theorem jpegXSFixed_getD_both (st : JpegSt) (dj : DJ) (col yy py : Nat)
    (hch13 : st.channels = 1 ∨ st.channels = 3)
    (hpy : py < st.height) :
    ∀ (m xx : Nat) (out : List UInt8),
      out.length = st.width * st.channels * st.height →
      ((∀ k ch, xx ≤ k → k < xx + m →
          col * (st.maxH * 8) + k < st.width → ch < st.channels →
          (jpegXSFixed st dj col yy py m xx out).getD
            (jpegPixelAddr st py (col * (st.maxH * 8) + k) ch) 0 =
          jpegPixelByte st dj k yy ch) ∧
       (∀ i, (∀ k ch, xx ≤ k → k < xx + m →
          col * (st.maxH * 8) + k < st.width → ch < st.channels →
          i ≠ jpegPixelAddr st py (col * (st.maxH * 8) + k) ch) →
          (jpegXSFixed st dj col yy py m xx out).getD i 0 = out.getD i 0)) := by
  intro m
  induction m with
  | zero =>
      intro xx out houtlen
      constructor
      · intro k ch hklo hkhi
        omega
      · intro i hnot
        simp [jpegXSFixed]
  | succ m ih =>
      intro xx out houtlen
      by_cases hpxge : col * (st.maxH * 8) + xx ≥ st.width
      · constructor
        · intro k ch hklo hkhi hpxk hchk
          have : col * (st.maxH * 8) + xx ≤ col * (st.maxH * 8) + k := by omega
          omega
        · intro i hnot
          have hred : jpegXSFixed st dj col yy py (m + 1) xx out = out := by
            simp [jpegXSFixed, if_pos hpxge]
          rw [hred]
      · constructor
        · intro k ch hklo hkhi hpxk hchk
          have hred : jpegXSFixed st dj col yy py (m + 1) xx out =
              jpegXSFixed st dj col yy py m (xx + 1)
                (jpegPixelSet st dj col yy py xx out) := by
            simp [jpegXSFixed, if_neg hpxge]
          rw [hred]
          by_cases hkeq : k = xx
          · subst k
            have houtlen1 : (jpegPixelSet st dj col yy py xx out).length =
                st.width * st.channels * st.height := by
              rw [jpegPixelSet_length, houtlen]
            have hother := (ih (xx + 1) (jpegPixelSet st dj col yy py xx out) houtlen1).2
            have hnot : ∀ k' ch', xx + 1 ≤ k' → k' < xx + 1 + m →
                col * (st.maxH * 8) + k' < st.width → ch' < st.channels →
                jpegPixelAddr st py (col * (st.maxH * 8) + xx) ch ≠
                  jpegPixelAddr st py (col * (st.maxH * 8) + k') ch' := by
              intro k' ch' hklo' hkhi' hpxk' hchk' haddr
              have hinj := jpeg_pixel_addr_inj_row st py
                (col * (st.maxH * 8) + xx) ch (col * (st.maxH * 8) + k') ch'
                hch13 (by omega) hchk (by omega) hchk' haddr
              omega
            rw [hother _ hnot]
            exact jpegPixelSet_getD_eq st dj col yy py xx out ch hch13 houtlen
              (by omega : col * (st.maxH * 8) + xx < st.width) hpy hchk
          · have hlt : xx < k := by omega
            have hklo' : xx + 1 ≤ k := by omega
            have hkhi' : k < (xx + 1) + m := by omega
            have houtlen1 : (jpegPixelSet st dj col yy py xx out).length =
                st.width * st.channels * st.height := by
              rw [jpegPixelSet_length, houtlen]
            exact (ih (xx + 1) (jpegPixelSet st dj col yy py xx out) houtlen1).1
              k ch hklo' hkhi' hpxk hchk
        · intro i hnot
          have hred : jpegXSFixed st dj col yy py (m + 1) xx out =
              jpegXSFixed st dj col yy py m (xx + 1)
                (jpegPixelSet st dj col yy py xx out) := by
            simp [jpegXSFixed, if_neg hpxge]
          rw [hred]
          have hnot' : ∀ k ch, xx + 1 ≤ k → k < xx + 1 + m →
              col * (st.maxH * 8) + k < st.width → ch < st.channels →
              i ≠ jpegPixelAddr st py (col * (st.maxH * 8) + k) ch := by
            intro k ch hklo hkhi hpxk hchk
            exact hnot k ch (by omega) (by omega) hpxk hchk
          have houtlen1 : (jpegPixelSet st dj col yy py xx out).length =
              st.width * st.channels * st.height := by
            rw [jpegPixelSet_length, houtlen]
          rw [(ih (xx + 1) (jpegPixelSet st dj col yy py xx out) houtlen1).2 i hnot']
          have hnotxx : ∀ ch, ch < st.channels →
              i ≠ jpegPixelAddr st py (col * (st.maxH * 8) + xx) ch := by
            intro ch hch
            exact hnot xx ch (by omega) (by omega) (by omega) hch
          exact jpegPixelSet_getD_other st dj col yy py xx out i hch13 hnotxx

/-! ## Specification `jpegMCU.ys.xs` pointwise semantics -/

theorem jpegMcuXS_getD_both (st : JpegSt) (dj : DJ) (col yy py : Nat)
    (hch13 : st.channels = 1 ∨ st.channels = 3)
    (hpy : py < st.height) :
    ∀ (n xx : Nat) (out : List UInt8),
      out.length = st.width * st.channels * st.height →
      ((∀ k ch, xx ≤ k → k < xx + n →
          col * (st.maxH * 8) + k < st.width → ch < st.channels →
          (NANO.jpegMCU.ys.xs st col dj (st.maxH * 8) (st.width * st.channels)
            yy py n xx out).getD
            (jpegPixelAddr st py (col * (st.maxH * 8) + k) ch) 0 =
          jpegPixelByte st dj k yy ch) ∧
       (∀ i, (∀ k ch, xx ≤ k → k < xx + n →
          col * (st.maxH * 8) + k < st.width → ch < st.channels →
          i ≠ jpegPixelAddr st py (col * (st.maxH * 8) + k) ch) →
          (NANO.jpegMCU.ys.xs st col dj (st.maxH * 8) (st.width * st.channels)
            yy py n xx out).getD i 0 = out.getD i 0)) := by
  intro n
  induction n with
  | zero =>
      intro xx out houtlen
      constructor
      · intro k ch hklo hkhi
        omega
      · intro i hnot
        rw [jpegMcuXS_zero]
  | succ n ih =>
      intro xx out houtlen
      by_cases hpxge : col * (st.maxH * 8) + xx ≥ st.width
      · constructor
        · intro k ch hklo hkhi hpxk hchk
          have : col * (st.maxH * 8) + xx ≤ col * (st.maxH * 8) + k := by omega
          omega
        · intro i hnot
          have hred : NANO.jpegMCU.ys.xs st col dj (st.maxH * 8)
              (st.width * st.channels) yy py (n + 1) xx out = out := by
            rw [jpegMcuXS_succ]
            simp [hpxge]
          rw [hred]
      · constructor
        · intro k ch hklo hkhi hpxk hchk
          have hred : NANO.jpegMCU.ys.xs st col dj (st.maxH * 8)
              (st.width * st.channels) yy py (n + 1) xx out =
              NANO.jpegMCU.ys.xs st col dj (st.maxH * 8)
                (st.width * st.channels) yy py n (xx + 1)
                (jpegPixelSet st dj col yy py xx out) := by
            rw [jpegMcuXS_succ]
            simp [hpxge, jpegPixelSet]
          rw [hred]
          by_cases hkeq : k = xx
          · subst k
            have houtlen1 : (jpegPixelSet st dj col yy py xx out).length =
                st.width * st.channels * st.height := by
              rw [jpegPixelSet_length, houtlen]
            have hother := (ih (xx + 1) (jpegPixelSet st dj col yy py xx out) houtlen1).2
            have hnot : ∀ k' ch', xx + 1 ≤ k' → k' < xx + 1 + n →
                col * (st.maxH * 8) + k' < st.width → ch' < st.channels →
                jpegPixelAddr st py (col * (st.maxH * 8) + xx) ch ≠
                  jpegPixelAddr st py (col * (st.maxH * 8) + k') ch' := by
              intro k' ch' hklo' hkhi' hpxk' hchk' haddr
              have hinj := jpeg_pixel_addr_inj_row st py
                (col * (st.maxH * 8) + xx) ch (col * (st.maxH * 8) + k') ch'
                hch13 (by omega) hchk (by omega) hchk' haddr
              omega
            rw [hother _ hnot]
            exact jpegPixelSet_getD_eq st dj col yy py xx out ch hch13 houtlen
              (by omega : col * (st.maxH * 8) + xx < st.width) hpy hchk
          · have hklo' : xx + 1 ≤ k := by omega
            have hkhi' : k < (xx + 1) + n := by omega
            have houtlen1 : (jpegPixelSet st dj col yy py xx out).length =
                st.width * st.channels * st.height := by
              rw [jpegPixelSet_length, houtlen]
            exact (ih (xx + 1) (jpegPixelSet st dj col yy py xx out) houtlen1).1
              k ch hklo' hkhi' hpxk hchk
        · intro i hnot
          have hred : NANO.jpegMCU.ys.xs st col dj (st.maxH * 8)
              (st.width * st.channels) yy py (n + 1) xx out =
              NANO.jpegMCU.ys.xs st col dj (st.maxH * 8)
                (st.width * st.channels) yy py n (xx + 1)
                (jpegPixelSet st dj col yy py xx out) := by
            rw [jpegMcuXS_succ]
            simp [hpxge, jpegPixelSet]
          rw [hred]
          have hnot' : ∀ k ch, xx + 1 ≤ k → k < xx + 1 + n →
              col * (st.maxH * 8) + k < st.width → ch < st.channels →
              i ≠ jpegPixelAddr st py (col * (st.maxH * 8) + k) ch := by
            intro k ch hklo hkhi hpxk hchk
            exact hnot k ch (by omega) (by omega) hpxk hchk
          have houtlen1 : (jpegPixelSet st dj col yy py xx out).length =
              st.width * st.channels * st.height := by
            rw [jpegPixelSet_length, houtlen]
          rw [(ih (xx + 1) (jpegPixelSet st dj col yy py xx out) houtlen1).2 i hnot']
          have hnotxx : ∀ ch, ch < st.channels →
              i ≠ jpegPixelAddr st py (col * (st.maxH * 8) + xx) ch := by
            intro ch hch
            exact hnot xx ch (by omega) (by omega) (by omega) hch
          exact jpegPixelSet_getD_other st dj col yy py xx out i hch13 hnotxx


theorem jpegMcuXS_length (st : JpegSt) (col : Nat) (dj : DJ)
    (mcuW stride yy py : Nat) (n xx : Nat) (out : List UInt8) :
    (NANO.jpegMCU.ys.xs st col dj mcuW stride yy py n xx out).length = out.length := by
  induction n generalizing xx out with
  | zero =>
      rw [jpegMcuXS_zero]
  | succ n ih =>
      rw [jpegMcuXS_succ]
      by_cases hpx : col * mcuW + xx ≥ st.width
      · simp [hpx]
      · simp only [hpx, if_false]
        rw [ih]
        split_ifs <;> simp [List.length_set]

theorem jpegMcuYS_length (st : JpegSt) (row col : Nat) (dj : DJ)
    (mcuW mcuH stride : Nat) (n yy : Nat) (out : List UInt8) :
    (NANO.jpegMCU.ys st row col dj mcuW mcuH stride n yy out).length = out.length := by
  induction n generalizing yy out with
  | zero =>
      rw [jpegMcuYS_zero]
  | succ n ih =>
      rw [jpegMcuYS_succ]
      dsimp only
      by_cases hpy : row * mcuH + yy ≥ st.height
      · simp [hpy]
      · simp only [hpy, if_false]
        rw [ih]
        exact jpegMcuXS_length st col dj mcuW stride yy (row * mcuH + yy) (mcuW + 1) 0 out


/-! ## Concrete `jpegYSFixed` pointwise semantics -/

theorem jpegYSFixed_getD_both (st : JpegSt) (dj : DJ) (row col : Nat)
    (hch13 : st.channels = 1 ∨ st.channels = 3)
    (hwpos : 0 < st.width) :
    ∀ (m yy : Nat) (out : List UInt8),
      out.length = st.width * st.channels * st.height →
      ((∀ kk xx ch, yy ≤ kk → kk < yy + m →
          row * (st.maxV * 8) + kk < st.height →
          xx < st.maxH * 8 →
          col * (st.maxH * 8) + xx < st.width → ch < st.channels →
          (jpegYSFixed st dj row col m yy out).getD
            (jpegPixelAddr st (row * (st.maxV * 8) + kk)
              (col * (st.maxH * 8) + xx) ch) 0 =
          jpegPixelByte st dj xx kk ch) ∧
       (∀ i, (∀ kk xx ch, yy ≤ kk → kk < yy + m →
          row * (st.maxV * 8) + kk < st.height →
          xx < st.maxH * 8 →
          col * (st.maxH * 8) + xx < st.width → ch < st.channels →
          i ≠ jpegPixelAddr st (row * (st.maxV * 8) + kk)
            (col * (st.maxH * 8) + xx) ch) →
          (jpegYSFixed st dj row col m yy out).getD i 0 = out.getD i 0)) := by
  intro m
  induction m with
  | zero =>
      intro yy out houtlen
      constructor
      · intro kk xx ch hklo hkhi
        omega
      · intro i hnot
        simp [jpegYSFixed]
  | succ m ih =>
      intro yy out houtlen
      let py := row * (st.maxV * 8) + yy
      by_cases hpyge : py ≥ st.height
      · constructor
        · intro kk xx ch hklo hkhi hpyk hxx hpx hch
          have : row * (st.maxV * 8) + yy ≤ row * (st.maxV * 8) + kk := by omega
          omega
        · intro i hnot
          have hred : jpegYSFixed st dj row col (m + 1) yy out = out := by
            simp [jpegYSFixed, py, if_pos hpyge]
          rw [hred]
      · constructor
        · intro kk xx ch hklo hkhi hpyk hxx hpx hch
          have hred : jpegYSFixed st dj row col (m + 1) yy out =
              jpegYSFixed st dj row col m (yy + 1)
                (jpegXSFixed st dj col yy py (st.maxH * 8) 0 out) := by
            simp [jpegYSFixed, py, if_neg hpyge]
          rw [hred]
          have hpyy : yy ≤ kk := hklo
          have hpyy' : kk = yy ∨ yy + 1 ≤ kk := by omega
          rcases hpyy' with hkeq | hkgt
          · subst kk
            have hout1len : (jpegXSFixed st dj col yy py (st.maxH * 8) 0 out).length =
                st.width * st.channels * st.height := by
              rw [jpegXSFixed_length, houtlen]
            have hother := (ih (yy + 1)
              (jpegXSFixed st dj col yy py (st.maxH * 8) 0 out) hout1len).2
            have hnot : ∀ kk' xx' ch', yy + 1 ≤ kk' → kk' < yy + 1 + m →
                row * (st.maxV * 8) + kk' < st.height →
                xx' < st.maxH * 8 →
                col * (st.maxH * 8) + xx' < st.width → ch' < st.channels →
                jpegPixelAddr st (row * (st.maxV * 8) + yy)
                  (col * (st.maxH * 8) + xx) ch ≠
                jpegPixelAddr st (row * (st.maxV * 8) + kk')
                  (col * (st.maxH * 8) + xx') ch' := by
              intro kk' xx' ch' hklo' hkhi' hpyk' hxx' hpx' hch' haddr
              have hinj := jpeg_pixel_addr_inj st
                (row * (st.maxV * 8) + yy) (col * (st.maxH * 8) + xx) ch
                (row * (st.maxV * 8) + kk') (col * (st.maxH * 8) + xx') ch'
                hwpos hch13 hpx hch hpx' hch' haddr
              omega
            rw [hother _ hnot]
            have hxs := (jpegXSFixed_getD_both st dj col yy py hch13 hpyk)
              (st.maxH * 8) 0 out houtlen
            exact hxs.1 xx ch (by omega) (by omega) hpx hch
          · have hklo' : yy + 1 ≤ kk := by omega
            have hkhi' : kk < (yy + 1) + m := by omega
            have hout1len : (jpegXSFixed st dj col yy py (st.maxH * 8) 0 out).length =
                st.width * st.channels * st.height := by
              rw [jpegXSFixed_length, houtlen]
            exact (ih (yy + 1) (jpegXSFixed st dj col yy py (st.maxH * 8) 0 out) hout1len).1
              kk xx ch hklo' hkhi' hpyk hxx hpx hch
        · intro i hnot
          have hred : jpegYSFixed st dj row col (m + 1) yy out =
              jpegYSFixed st dj row col m (yy + 1)
                (jpegXSFixed st dj col yy py (st.maxH * 8) 0 out) := by
            simp [jpegYSFixed, py, if_neg hpyge]
          rw [hred]
          let out1 := jpegXSFixed st dj col yy py (st.maxH * 8) 0 out
          have hnot' : ∀ kk xx ch, yy + 1 ≤ kk → kk < yy + 1 + m →
              row * (st.maxV * 8) + kk < st.height →
              xx < st.maxH * 8 →
              col * (st.maxH * 8) + xx < st.width → ch < st.channels →
              i ≠ jpegPixelAddr st (row * (st.maxV * 8) + kk)
                (col * (st.maxH * 8) + xx) ch := by
            intro kk xx ch hklo hkhi hpyk hxx hpx hch
            exact hnot kk xx ch (by omega) (by omega) hpyk hxx hpx hch
          have hout1len : out1.length = st.width * st.channels * st.height := by
            dsimp [out1]
            rw [jpegXSFixed_length, houtlen]
          have hrec := (ih (yy + 1) out1 hout1len).2 i hnot'
          rw [hrec]
          have hpyylt : py < st.height := by omega
          have hnotyy : ∀ xx ch, 0 ≤ xx → xx < 0 + st.maxH * 8 →
              col * (st.maxH * 8) + xx < st.width → ch < st.channels →
              i ≠ jpegPixelAddr st (row * (st.maxV * 8) + yy)
                (col * (st.maxH * 8) + xx) ch := by
            intro xx ch _ hxx hpx hch
            exact hnot yy xx ch (by omega) (by omega) (by omega) (by simpa using hxx) hpx hch
          have hxsOther := (jpegXSFixed_getD_both st dj col yy py hch13 hpyylt)
            (st.maxH * 8) 0 out houtlen
          exact hxsOther.2 i hnotyy


/-! ## Specification `jpegMCU.ys` pointwise semantics -/

theorem jpegMcuYS_getD_both (st : JpegSt) (dj : DJ) (row col : Nat)
    (hch13 : st.channels = 1 ∨ st.channels = 3)
    (hwpos : 0 < st.width) :
    ∀ (n yy : Nat) (out : List UInt8),
      out.length = st.width * st.channels * st.height →
      ((∀ kk xx ch, yy ≤ kk → kk < yy + n →
          row * (st.maxV * 8) + kk < st.height →
          xx < st.maxH * 8 + 1 →
          col * (st.maxH * 8) + xx < st.width → ch < st.channels →
          (NANO.jpegMCU.ys st row col dj (st.maxH * 8) (st.maxV * 8)
            (st.width * st.channels) n yy out).getD
            (jpegPixelAddr st (row * (st.maxV * 8) + kk)
              (col * (st.maxH * 8) + xx) ch) 0 =
          jpegPixelByte st dj xx kk ch) ∧
       (∀ i, (∀ kk xx ch, yy ≤ kk → kk < yy + n →
          row * (st.maxV * 8) + kk < st.height →
          xx < st.maxH * 8 + 1 →
          col * (st.maxH * 8) + xx < st.width → ch < st.channels →
          i ≠ jpegPixelAddr st (row * (st.maxV * 8) + kk)
            (col * (st.maxH * 8) + xx) ch) →
          (NANO.jpegMCU.ys st row col dj (st.maxH * 8) (st.maxV * 8)
            (st.width * st.channels) n yy out).getD i 0 = out.getD i 0)) := by
  intro n
  induction n with
  | zero =>
      intro yy out houtlen
      constructor
      · intro kk xx ch hklo hkhi
        omega
      · intro i hnot
        rw [jpegMcuYS_zero]
  | succ n ih =>
      intro yy out houtlen
      let py := row * (st.maxV * 8) + yy
      by_cases hpyge : py ≥ st.height
      · constructor
        · intro kk xx ch hklo hkhi hpyk hxx hpx hch
          have : row * (st.maxV * 8) + yy ≤ row * (st.maxV * 8) + kk := by omega
          omega
        · intro i hnot
          have hred : NANO.jpegMCU.ys st row col dj (st.maxH * 8) (st.maxV * 8)
              (st.width * st.channels) (n + 1) yy out = out := by
            rw [jpegMcuYS_succ]
            simp [py, hpyge]
          rw [hred]
      · constructor
        · intro kk xx ch hklo hkhi hpyk hxx hpx hch
          have hred : NANO.jpegMCU.ys st row col dj (st.maxH * 8) (st.maxV * 8)
              (st.width * st.channels) (n + 1) yy out =
              NANO.jpegMCU.ys st row col dj (st.maxH * 8) (st.maxV * 8)
                (st.width * st.channels) n (yy + 1)
                (NANO.jpegMCU.ys.xs st col dj (st.maxH * 8)
                  (st.width * st.channels) yy py (st.maxH * 8 + 1) 0 out) := by
            rw [jpegMcuYS_succ]
            simp [py, hpyge]
          rw [hred]
          have hpyy' : kk = yy ∨ yy + 1 ≤ kk := by omega
          rcases hpyy' with hkeq | hkgt
          · subst kk
            let out1 := NANO.jpegMCU.ys.xs st col dj (st.maxH * 8)
              (st.width * st.channels) yy py (st.maxH * 8 + 1) 0 out
            have hout1len : out1.length = st.width * st.channels * st.height := by
              dsimp [out1]
              rw [jpegMcuXS_length, houtlen]
            have hother := (ih (yy + 1) out1 hout1len).2
            have hnot : ∀ kk' xx' ch', yy + 1 ≤ kk' → kk' < yy + 1 + n →
                row * (st.maxV * 8) + kk' < st.height →
                xx' < st.maxH * 8 + 1 →
                col * (st.maxH * 8) + xx' < st.width → ch' < st.channels →
                jpegPixelAddr st (row * (st.maxV * 8) + yy)
                  (col * (st.maxH * 8) + xx) ch ≠
                jpegPixelAddr st (row * (st.maxV * 8) + kk')
                  (col * (st.maxH * 8) + xx') ch' := by
              intro kk' xx' ch' hklo' hkhi' hpyk' hxx' hpx' hch' haddr
              have hinj := jpeg_pixel_addr_inj st
                (row * (st.maxV * 8) + yy) (col * (st.maxH * 8) + xx) ch
                (row * (st.maxV * 8) + kk') (col * (st.maxH * 8) + xx') ch'
                hwpos hch13 hpx hch hpx' hch' haddr
              omega
            rw [hother _ hnot]
            have hxs := (jpegMcuXS_getD_both st dj col yy py hch13 hpyk)
              (st.maxH * 8 + 1) 0 out houtlen
            exact hxs.1 xx ch (by omega) (by simpa using hxx) hpx hch
          · have hklo' : yy + 1 ≤ kk := by omega
            have hkhi' : kk < (yy + 1) + n := by omega
            let out1 := NANO.jpegMCU.ys.xs st col dj (st.maxH * 8)
              (st.width * st.channels) yy py (st.maxH * 8 + 1) 0 out
            have hout1len : out1.length = st.width * st.channels * st.height := by
              dsimp [out1]
              rw [jpegMcuXS_length, houtlen]
            exact (ih (yy + 1) out1 hout1len).1 kk xx ch hklo' hkhi' hpyk hxx hpx hch
        · intro i hnot
          have hred : NANO.jpegMCU.ys st row col dj (st.maxH * 8) (st.maxV * 8)
              (st.width * st.channels) (n + 1) yy out =
              NANO.jpegMCU.ys st row col dj (st.maxH * 8) (st.maxV * 8)
                (st.width * st.channels) n (yy + 1)
                (NANO.jpegMCU.ys.xs st col dj (st.maxH * 8)
                  (st.width * st.channels) yy py (st.maxH * 8 + 1) 0 out) := by
            rw [jpegMcuYS_succ]
            simp [py, hpyge]
          rw [hred]
          let out1 := NANO.jpegMCU.ys.xs st col dj (st.maxH * 8)
            (st.width * st.channels) yy py (st.maxH * 8 + 1) 0 out
          have hnot' : ∀ kk xx ch, yy + 1 ≤ kk → kk < yy + 1 + n →
              row * (st.maxV * 8) + kk < st.height →
              xx < st.maxH * 8 + 1 →
              col * (st.maxH * 8) + xx < st.width → ch < st.channels →
              i ≠ jpegPixelAddr st (row * (st.maxV * 8) + kk)
                (col * (st.maxH * 8) + xx) ch := by
            intro kk xx ch hklo hkhi hpyk hxx hpx hch
            exact hnot kk xx ch (by omega) (by omega) hpyk hxx hpx hch
          have hout1len : out1.length = st.width * st.channels * st.height := by
            dsimp [out1]
            rw [jpegMcuXS_length, houtlen]
          have hrec := (ih (yy + 1) out1 hout1len).2 i hnot'
          rw [hrec]
          have hpyylt : py < st.height := by omega
          have hnotyy : ∀ xx ch, 0 ≤ xx → xx < 0 + (st.maxH * 8 + 1) →
              col * (st.maxH * 8) + xx < st.width → ch < st.channels →
              i ≠ jpegPixelAddr st (row * (st.maxV * 8) + yy)
                (col * (st.maxH * 8) + xx) ch := by
            intro xx ch h0 hxx hpx hch
            exact hnot yy xx ch (by omega) (by omega) (by omega) (by simpa using hxx) hpx hch
          have hxsOther := (jpegMcuXS_getD_both st dj col yy py hch13 hpyylt)
            (st.maxH * 8 + 1) 0 out houtlen
          exact hxsOther.2 i hnotyy


theorem jpegMcuOutFixed_length (st : JpegSt) (dj : DJ) (out : List UInt8)
    (row col : Nat) : (jpegMcuOutFixed st dj out row col).length = out.length := by
  unfold jpegMcuOutFixed
  exact jpegYSFixed_length st dj row col (st.maxV * 8) 0 out

theorem jpegMcuOut_length (st : JpegSt) (dj : DJ) (out : List UInt8)
    (row col : Nat) : (jpegMcuOut st dj out row col).length = out.length := by
  unfold jpegMcuOut
  exact jpegMcuYS_length st row col dj (st.maxH * 8) (st.maxV * 8)
    (st.width * st.channels) (st.maxV * 8 + 1) 0 out

/-! ## MCU output prefix preservation -/

theorem jpegMcuOut_prefix_step (ctx : JpegCtx) (dj : DJ) (row col : Nat)
    (outM outS : List UInt8)
    (houtMlen : outM.length = ctx.st.width * ctx.st.channels * ctx.st.height)
    (houtSlen : outS.length = ctx.st.width * ctx.st.channels * ctx.st.height)
    (hpre : JpegOutPrefix ctx row col outM outS) :
    JpegOutPrefix ctx row (col + 1)
      (jpegMcuOutFixed ctx.st dj outM row col)
      (jpegMcuOut ctx.st dj outS row col) := by
  intro i hi
  unfold jpegCommitted at hi
  let stride := ctx.st.width * ctx.st.channels
  let py := i / stride
  let rem := i % stride
  let px := rem / ctx.st.channels
  let ch := rem % ctx.st.channels
  dsimp only at hi
  rcases hi with ⟨hch, hpx, hpycond⟩
  have hstrpos : 0 < stride := ctx.hLayout.stride_pos
  have hch13 : ctx.st.channels = 1 ∨ ctx.st.channels = 3 := by
    have h1 := ctx.hLayout.channels_eq
    have h2 := ctx.hLayout.nscan_1or3
    omega
  have hwpos : 0 < ctx.st.width := by
    by_contra h
    have hw0 : ctx.st.width = 0 := by omega
    have := hstrpos
    simp [stride, hw0] at this
  have hremdecomp : rem = px * ctx.st.channels + ch := by
    have := Nat.div_add_mod rem ctx.st.channels
    simpa [px, ch, Nat.mul_comm] using this.symm
  have hidecomp : i = py * stride + rem := by
    have h := Nat.div_add_mod i stride
    simpa [py, rem, Nat.mul_comm] using h.symm
  have hiAddr : i = jpegPixelAddr ctx.st py px ch := by
    unfold jpegPixelAddr
    calc
      i = py * stride + rem := hidecomp
      _ = py * stride + (px * ctx.st.channels + ch) := by rw [hremdecomp]
      _ = py * (ctx.st.width * ctx.st.channels) + px * ctx.st.channels + ch := by
        simp [stride, Nat.add_assoc]
  have hpylt : py < ctx.st.height := by
    rcases hpycond with h | ⟨h, _⟩
    · exact h.trans_le (Nat.min_le_right _ _)
    · exact h.trans_le (Nat.min_le_right _ _)
  have houtMlen' : outM.length = ctx.st.width * ctx.st.channels * ctx.st.height := houtMlen
  have houtSlen' : outS.length = ctx.st.width * ctx.st.channels * ctx.st.height := houtSlen
  have hysM := jpegYSFixed_getD_both ctx.st dj row col hch13 hwpos
    (ctx.st.maxV * 8) 0 outM houtMlen'
  have hysS := jpegMcuYS_getD_both ctx.st dj row col hch13 hwpos
    (ctx.st.maxV * 8 + 1) 0 outS houtSlen'
  -- Helper to compare an address with our index.
  have addr_eq_of : ∀ (yy' xx' ch' : Nat), ch' < ctx.st.channels →
      col * (ctx.st.maxH * 8) + xx' < ctx.st.width →
      i = jpegPixelAddr ctx.st yy' (col * (ctx.st.maxH * 8) + xx') ch' →
      py = yy' ∧ px = col * (ctx.st.maxH * 8) + xx' ∧ ch = ch' := by
    intro yy' xx' ch' hch' hpx' haddr
    have haddr' : jpegPixelAddr ctx.st py px ch =
        jpegPixelAddr ctx.st yy' (col * (ctx.st.maxH * 8) + xx') ch' := by
      rw [← hiAddr]; exact haddr
    exact jpeg_pixel_addr_inj ctx.st py px ch yy' (col * (ctx.st.maxH * 8) + xx') ch'
      hwpos hch13 hpx hch hpx' hch' haddr'
  by_cases hA : py < Nat.min (row * (ctx.st.maxV * 8)) ctx.st.height
  · have hArow : py < row * (ctx.st.maxV * 8) := hA.trans_le (Nat.min_le_left _ _)
    -- Earlier MCU rows: both outputs preserve the previous committed bytes.
    have hcomm_before : jpegCommitted ctx row col i := by
      unfold jpegCommitted
      refine ⟨?_, ?_, Or.inl ?_⟩
      · simpa [stride, py, rem, px, ch] using hch
      · simpa [stride, py, rem, px, ch] using hpx
      · simpa [stride, py, rem] using hA
    have hprei := hpre i hcomm_before
    have hm : (jpegMcuOutFixed ctx.st dj outM row col).getD i 0 = outM.getD i 0 := by
      apply hysM.2
      intro kk xx ch' hklo hkhi hpyk hxx hpx' hch' haddr
      have hcmp := addr_eq_of (row * (ctx.st.maxV * 8) + kk) xx ch' hch' hpx' haddr
      omega
    have hs : (jpegMcuOut ctx.st dj outS row col).getD i 0 = outS.getD i 0 := by
      apply hysS.2
      intro kk xx ch' hklo hkhi hpyk hxx hpx' hch' haddr
      have hcmp := addr_eq_of (row * (ctx.st.maxV * 8) + kk) xx ch' hch' hpx' haddr
      omega
    rw [hm, hs, hprei]
  · have hB : py < Nat.min ((row + 1) * (ctx.st.maxV * 8)) ctx.st.height ∧
        px < Nat.min ((col + 1) * (ctx.st.maxH * 8)) ctx.st.width := by
      rcases hpycond with h | h
      · exact absurd h hA
      · exact h
    rcases hB with ⟨hBpy, hBpx⟩
    have hBpyU : py < (row + 1) * (ctx.st.maxV * 8) :=
      hBpy.trans_le (Nat.min_le_left _ _)
    have hBpxU : px < (col + 1) * (ctx.st.maxH * 8) :=
      hBpx.trans_le (Nat.min_le_left _ _)
    have hBpyU' : py < row * (ctx.st.maxV * 8) + ctx.st.maxV * 8 := by
      have h := hBpyU
      rw [Nat.add_mul, one_mul] at h
      exact h
    have hBpxU' : px < col * (ctx.st.maxH * 8) + ctx.st.maxH * 8 := by
      have h := hBpxU
      rw [Nat.add_mul, one_mul] at h
      exact h
    by_cases hC : px < col * (ctx.st.maxH * 8)
    · -- Earlier column in the current MCU row.
      have hcomm_before : jpegCommitted ctx row col i := by
        unfold jpegCommitted
        refine ⟨?_, ?_, Or.inr ?_⟩
        · simpa [stride, py, rem, px, ch] using hch
        · simpa [stride, py, rem, px, ch] using hpx
        · refine ⟨?_, ?_⟩
          · simpa [stride, py, rem] using hBpy
          · have hmin : px < Nat.min (col * (ctx.st.maxH * 8)) ctx.st.width :=
              Nat.lt_min.mpr ⟨hC, hpx⟩
            simpa [stride, py, rem, px, ch] using hmin
      have hprei := hpre i hcomm_before
      have hm : (jpegMcuOutFixed ctx.st dj outM row col).getD i 0 = outM.getD i 0 := by
        apply hysM.2
        intro kk xx ch' hklo hkhi hpyk hxx hpx' hch' haddr
        have hcmp := addr_eq_of (row * (ctx.st.maxV * 8) + kk) xx ch' hch' hpx' haddr
        omega
      have hs : (jpegMcuOut ctx.st dj outS row col).getD i 0 = outS.getD i 0 := by
        apply hysS.2
        intro kk xx ch' hklo hkhi hpyk hxx hpx' hch' haddr
        have hcmp := addr_eq_of (row * (ctx.st.maxV * 8) + kk) xx ch' hch' hpx' haddr
        omega
      rw [hm, hs, hprei]
    · -- The current MCU rectangle: both sides write the same pixel byte.
      have hpyge_row : row * (ctx.st.maxV * 8) ≤ py := by
        by_contra hlt
        have hlt' : py < row * (ctx.st.maxV * 8) := by omega
        apply hA
        exact Nat.lt_min.mpr ⟨hlt', hpylt⟩
      have hpxge_col : col * (ctx.st.maxH * 8) ≤ px := by omega
      let kk := py - row * (ctx.st.maxV * 8)
      let xx := px - col * (ctx.st.maxH * 8)
      have hpyEq : row * (ctx.st.maxV * 8) + kk = py := by
        dsimp [kk]; omega
      have hpxEq : col * (ctx.st.maxH * 8) + xx = px := by
        dsimp [xx]; omega
      have hkk : kk < ctx.st.maxV * 8 := by
        dsimp [kk]
        omega
      have hxx : xx < ctx.st.maxH * 8 := by
        dsimp [xx]
        omega
      have hpyk : row * (ctx.st.maxV * 8) + kk < ctx.st.height := by rw [hpyEq]; exact hpylt
      have hpxx : col * (ctx.st.maxH * 8) + xx < ctx.st.width := by
        rw [hpxEq]
        exact hpx
      have hM := hysM.1 kk xx ch (by omega) (by simpa using hkk) hpyk hxx hpxx hch
      have hS := hysS.1 kk xx ch (by omega)
        (by simpa using (show kk < ctx.st.maxV * 8 + 1 by omega)) hpyk
        (by simpa using (show xx < ctx.st.maxH * 8 + 1 by omega)) hpxx hch
      have hMeq : (jpegMcuOutFixed ctx.st dj outM row col).getD i 0 =
          jpegPixelByte ctx.st dj xx kk ch := by
        rw [hiAddr]
        have haddrEq : jpegPixelAddr ctx.st py px ch =
            jpegPixelAddr ctx.st (row * (ctx.st.maxV * 8) + kk)
              (col * (ctx.st.maxH * 8) + xx) ch := by
          rw [hpyEq, hpxEq]
        rw [haddrEq]
        exact hM
      have hSeq : (jpegMcuOut ctx.st dj outS row col).getD i 0 =
          jpegPixelByte ctx.st dj xx kk ch := by
        rw [hiAddr]
        have haddrEq : jpegPixelAddr ctx.st py px ch =
            jpegPixelAddr ctx.st (row * (ctx.st.maxV * 8) + kk)
              (col * (ctx.st.maxH * 8) + xx) ch := by
          rw [hpyEq, hpxEq]
        rw [haddrEq]
        exact hS
      rw [hMeq, hSeq]

end NANO.C.Proofs
