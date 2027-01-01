/-
  Extract the `dhtSegsGood` segment list from a successful `jpegDHT` run.

  `dhtSpecGo` is the fuel-indexed form of `jpegDHT`; a successful run visits
  exactly the segments described by `dhtSegsGood`.  The extraction is stated
  with the invariant `p ≤ sdl` and `sdl - p + 1 ≤ n` (enough fuel), and carries
  the well-formed-table hypothesis `dhtBuildValid` for each visited segment
  (the spec does not check the canonical Huffman code stays in 16 bits).
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiJpegHeaderDhtTop3

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 2000000

namespace NANO.C.Proofs.DhtExtract
open NANO NANO.C NANO.C.Proofs

private theorem ex_byteAt_drop (d : List UInt8) (off j : Nat) :
    byteAt (d.drop off) j = byteAt d (off + j) := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem dhtCount_drop (d : List UInt8) (off base n : Nat) :
    dhtCount (d.drop off) base n = dhtCount d (off + base) n := by
  induction n with
  | zero => simp [dhtCount]
  | succ k ih =>
      rw [dhtCount_succ, dhtCount_succ, ih]
      rw [show off + base + k = off + (base + k) by omega, ex_byteAt_drop]

private theorem foldl_count_eq (d : List UInt8) (base n acc : Nat) :
    ((List.range n).map (fun i => byteAt d (base + i))).foldl (fun a b => a + b) acc =
      acc + dhtCount d base n := by
  induction n generalizing acc with
  | zero => simp [dhtCount]
  | succ n ih =>
      rw [List.range_succ, List.map_append]
      simp only [List.map_singleton, List.foldl_append]
      rw [ih]
      simp [dhtCount]
      omega

/-- One unfolding step of the fuel-indexed DHT spec. -/
theorem dhtSpecGo_succ (d : List UInt8) (sdl off n p : Nat) (st : JpegSt) :
    dhtSpecGo d sdl off (n + 1) p st =
      if p < sdl then
        if p + 17 > sdl then .error 25
        else
          let info := byteAt d (off + p)
          let cls := info / 16
          let id := info % 16
          if id > 3 ∨ cls > 1 then .error 26
          else
            let bits := (List.range 16).map (fun i => byteAt d (off + p + 1 + i))
            let count := bits.foldl (fun a b => a + b) 0
            if count = 0 ∨ count > 256 then .error 27
            else if p + 17 + count > sdl then .error 28
            else
              let vals := (List.range count).map (fun i => byteAt d (off + p + 17 + i))
              let idx := cls * 4 + id
              let st' : JpegSt := { st with
                huffBits := st.huffBits.set idx bits,
                huffVals := st.huffVals.set idx vals,
                haveHuff := st.haveHuff.set idx true }
              dhtSpecGo d sdl off n (p + 17 + count) st'
      else .ok st := rfl

/-- Only the count vectors at table boundaries in this DHT payload are
    constrained. The next table follows the declared symbol array. -/
def tablesFit (d : List UInt8) (off sdl : Nat) : Nat → Nat → Prop
  | 0, _ => True
  | n+1, p => p < sdl →
    let bits := (List.range 16).map fun i => byteAt d (off + p + 1 + i)
    dhtBuildValid bits 16 1 0 0 ∧
      tablesFit d off sdl n (p + 17 + bits.foldl (fun a b => a + b) 0)

theorem dhtSegs_of_ok_go (d : List UInt8) (off sdl : Nat)
    (hinst : off + sdl ≤ d.length) (hlen : d.length < 18446744073709551616)
    : ∀ (n p : Nat) (st stF : JpegSt),
      tablesFit d off sdl n p → p ≤ sdl → sdl - p + 1 ≤ n →
      dhtSpecGo d sdl off n p st = .ok stF →
      ∃ segs, dhtSegsGood d off sdl p segs := by
  intro n
  induction n with
  | zero =>
    intro p st stF hvalid hp hfuel hok
    have hpsdl : p = sdl := by
      by_contra hne
      have : p < sdl := by omega
      omega
    subst hpsdl
    exact ⟨[], rfl⟩
  | succ n ih =>
    intro p st stF hvalid hp hfuel hok
    by_cases hplt : p < sdl
    · rw [dhtSpecGo_succ] at hok
      rw [if_pos hplt] at hok
      by_cases h17 : p + 17 > sdl
      · rw [if_pos h17] at hok
        exact absurd hok (by simp)
      rw [if_neg h17] at hok
      by_cases hbad : byteAt d (off + p) % 16 > 3 ∨ byteAt d (off + p) / 16 > 1
      · rw [if_pos hbad] at hok
        exact absurd hok (by simp)
      rw [if_neg hbad] at hok
      by_cases hcnt0 : ((List.range 16).map (fun i => byteAt d (off + p + 1 + i))).foldl (fun a b => a + b) 0 = 0 ∨
          ((List.range 16).map (fun i => byteAt d (off + p + 1 + i))).foldl (fun a b => a + b) 0 > 256
      · rw [if_pos hcnt0] at hok
        exact absurd hok (by simp)
      rw [if_neg hcnt0] at hok
      by_cases h28 : p + 17 +
          ((List.range 16).map (fun i => byteAt d (off + p + 1 + i))).foldl (fun a b => a + b) 0 > sdl
      · rw [if_pos h28] at hok
        exact absurd hok (by simp)
      rw [if_neg h28] at hok
      -- now hok : dhtSpecGo ... n (p + 17 + count) st' = .ok stF
      set bits := (List.range 16).map (fun i => byteAt d (off + p + 1 + i)) with hbits
      set count := bits.foldl (fun a b => a + b) 0 with hcount
      set cls := byteAt d (off + p) / 16 with hcls
      set id := byteAt d (off + p) % 16 with hid
      set idx := cls * 4 + id with hidx
      set st' : JpegSt := { st with
        huffBits := st.huffBits.set idx bits,
        huffVals := st.huffVals.set idx ((List.range count).map (fun i => byteAt d (off + p + 17 + i))),
        haveHuff := st.haveHuff.set idx true } with hst'
      have valid := hvalid hplt
      have hrec := ih (p + 17 + count) st' stF valid.2 (by omega) (by omega) hok
      obtain ⟨rest, hrest⟩ := hrec
      refine ⟨{ p := p, idx := idx, count := count, bits := bits } :: rest, ?_⟩
      refine ⟨rfl, ?_, hrest⟩
      have hid3 : id ≤ 3 := by omega
      have hcls1 : cls ≤ 1 := by omega
      have hcntne : count ≠ 0 := by omega
      have hcnt256 : count ≤ 256 := by omega
      have hcntEq : count = dhtCount (d.drop off) (p + 1) 16 := by
        rw [hcount, hbits]
        rw [foldl_count_eq]
        simp only [Nat.zero_add]
        exact (dhtCount_drop d off (p + 1) 16).symm
      have hbitsEq : bits = dhtSegBits (d.drop off) 0 p := by
        rw [hbits]
        dsimp [dhtSegBits]
        apply List.map_congr_left
        intro i _
        rw [ex_byteAt_drop]
        congr 1
        omega
      have hidxEq : idx = byteAt d (off + p) / 16 * 4 + byteAt d (off + p) % 16 := by
        rw [hidx, hcls, hid]
      exact { hlen_d := by
                have := byteAt_lt d (off + p)
                omega
              hcnt_ne0 := hcntne, hcnt256 := hcnt256, hgate28 := h28,
              hp := hplt, hgate25 := h17, hgate26 := hbad, hidxEq := hidxEq,
              hcnt := hcntEq, hbitsEq := hbitsEq,
              hbuild := valid.1,
              hinst := by omega
              hsdl := by omega
              hoffsdl := by omega }
    · have hpsdl : p = sdl := by omega
      subst hpsdl
      exact ⟨[], rfl⟩

theorem dhtSegs_of_ok (d : List UInt8) (off sdl : Nat) (st stF : JpegSt)
    (hinst : off + sdl ≤ d.length) (hlen : d.length < 18446744073709551616)
    (hvalid : tablesFit d off sdl (sdl + 1) 0)
    (hok : jpegDHT d sdl off st = .ok stF) :
    ∃ segs, dhtSegsGood d off sdl 0 segs := by
  rw [jpegDHT_eq_dhtSpecGo] at hok
  exact dhtSegs_of_ok_go d off sdl hinst hlen (sdl + 1) 0 st stF hvalid (by omega) (by omega) hok

end NANO.C.Proofs.DhtExtract
