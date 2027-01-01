import NANO.C.Proofs.NiPngIdatLoad
import NANO.C.Proofs.NiPngHeaderGeom
import NANO.Png

namespace NANO.C.Proofs
open NANO NANO.C
set_option maxHeartbeats 4000000

private def ParsedSt (sz : Nat) (s : PngSt) : Prop :=
  s.width ≤ 2147483647 ∧ s.height ≤ 2147483647 ∧
  (s.sawIhdr = true → 0 < s.width ∧ 0 < s.height) ∧
  (s.interlace = 0 ∨ s.interlace = 1) ∧ s.palEntries ≤ 256 ∧
  s.trnsCount < 2^32 ∧ s.palOff + s.palEntries*3 ≤ sz ∧ s.trnsOff + s.trnsCount ≤ sz

private theorem step_dims {sz : Nat} {s t : PngSt} {d : List UInt8} {c : PngChunk}
    (fits : c.dataOff + c.clen ≤ sz) (small : c.clen < 2^32)
    (hs : ParsedSt sz s) (ht : pngStep d c s = .ok t) : ParsedSt sz t := by
  unfold pngStep at ht
  simp only [throw, throwThe, MonadExceptOf.throw, Except.bind, bind, pure, Except.pure] at ht
  split_ifs at ht <;> try contradiction
  all_goals
    cases ht
    simp only [ParsedSt] at hs ⊢; grind

private theorem loop_dims {n sz off : Nat} {s t : PngSt} {d : List UInt8}
    (hs : ParsedSt sz s) (ht : pngHeaderLoop n d sz off s = .ok t) : ParsedSt sz t := by
  induction n generalizing off s with
  | zero => simp [pngHeaderLoop] at ht
  | succ n ih =>
    rw [pngHeaderLoop.eq_2] at ht
    split at ht
    · dsimp only at ht
      split at ht
      · contradiction
      split at ht
      · contradiction
      split at ht
      · contradiction
      next t' he =>
        have hd := step_dims (sz := sz) (c := _) (by dsimp; omega) (by dsimp; exact rd32be_lt d off) hs he
        split at ht
        · cases ht; exact hd
        · exact ih hd ht
    · cases ht; exact hs

private theorem pass_le (d start step : Nat) : pngPassSize d start step ≤ d := by
  unfold pngPassSize
  split
  · by_cases zero : step = 0
    · simp [zero]
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega : 0 < step), Nat.succ_mul]
    have := Nat.mul_le_mul_left d (show 1 ≤ step by omega)
    omega
  · omega

private theorem raw_le (w h b i : Nat) (hb : b ≤ 64) :
    pngRawSize w h b i ≤ 7*(8*w+1)*h := by
  have row : ∀ x y, x ≤ w → y ≤ h → (pngRowBytes x b + 1)*y ≤ (8*w+1)*h := by
    intro x y hx hy
    have := Nat.mul_le_mul hx hb
    unfold pngRowBytes
    exact Nat.mul_le_mul (by omega) hy
  rw [Nat.mul_assoc]
  unfold pngRawSize
  split
  · have := row w h le_rfl le_rfl
    omega
  · generalize eq : List.range 7 = ps
    have len : ps.length = 7 := by simp [← eq]
    rw [← len]
    let add := fun (acc pass : Nat) =>
      let pw := pngPassSize w (pngAdam7XStart.getD pass 0) (pngAdam7XStep.getD pass 0)
      let ph := pngPassSize h (pngAdam7YStart.getD pass 0) (pngAdam7YStep.getD pass 0)
      if pw = 0 ∨ ph = 0 then acc else acc + (pngRowBytes pw b + 1) * ph
    suffices aux : ∀ xs : List Nat, ∀ a, xs.foldl add a ≤ a + xs.length*((8*w+1)*h) by
      simpa only [Nat.zero_add] using aux ps 0
    intro xs
    induction xs with
    | nil => simp
    | cons p xs ih =>
      intro a
      have inc : add a p ≤ a + (8*w+1)*h := by
        unfold add
        dsimp only
        split
        · omega
        · exact Nat.add_le_add_left (row _ _ (pass_le ..) (pass_le ..)) _
      rw [List.foldl_cons,List.length_cons,Nat.succ_mul]
      exact (ih _).trans (by omega)

theorem png_header_parsed {sz : Nat} {d : List UInt8} {h : PngInfo}
    (hspec : pngHeader sz d = .ok h) :
    ∃ bc, PdrValid h bc ∧ (h.interlace = 0 ∨ h.interlace = 1) ∧
      h.paletteEntries < 2^32 ∧ h.trnsEntries < 2^32 ∧
      h.paletteOffset + h.paletteEntries * 3 ≤ sz ∧ h.trnsOffset + h.trnsEntries ≤ sz ∧
      0 < h.width ∧ 0 < h.height := by
  unfold pngHeader at hspec
  simp only [throw, throwThe, MonadExceptOf.throw, Except.bind, bind, pure, Except.pure] at hspec
  split at hspec
  · contradiction
  cases hl : pngHeaderLoop sz d sz 8 pngStInit with
  | error e => simp [hl] at hspec
  | ok st =>
    have hd := loop_dims (by simp [ParsedSt, pngStInit]) hl
    rw [hl] at hspec
    simp only at hspec
    split at hspec
    · contradiction
    cases hc : pngBaseChannels st.colorType st.bitDepth st.palEntries with
    | error e => simp [hc] at hspec
    | ok bc =>
      simp only [hc] at hspec
      split at hspec
      · contradiction
      cases hspec
      obtain ⟨w,y,pos,inter,pal,trns,pfit,tfit⟩ := hd
      obtain ⟨hw,hh⟩ := pos (by grind)
      obtain ⟨_,bc4,_,bd16,_⟩ := pngBaseChannels_ok_bounds hc
      have bpp : pngBitsPerPixel bc st.bitDepth ≤ 64 := Nat.mul_le_mul bc4 bd16
      have out : pngOutChannels st.colorType bc (if st.trnsCount > 0 then 1 else 0) ≤ 4 := by
        unfold pngOutChannels
        split_ifs <;> omega
      have sample : pngOutSampleBytes st.bitDepth ≤ 2 := by
        unfold pngOutSampleBytes
        split <;> omega
      have small := Nat.mul_le_mul (Nat.mul_le_mul_left st.width out) sample
      have bound : 7*(8*st.width+8)*st.height < 2^64 := by omega
      refine ⟨bc,?_,inter,?_,trns,pfit,tfit,hw,hh⟩
      · refine ⟨?_,?_,hc,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
        · dsimp; omega
        · dsimp; omega
        · apply Nat.lt_of_le_of_lt _ bound
          unfold pngOutputSize
          apply Nat.mul_le_mul_right
          omega
        · apply Nat.lt_of_le_of_lt (raw_le _ _ _ _ bpp)
          exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) bound
        · dsimp only; split <;> simp
      · dsimp; omega

/-- Seven passes and one filter byte per row leave enough arithmetic
    headroom for the inflater, even at the parser's geometry limit. -/
theorem png_raw_room {sz : Nat} {d : Block} {h : PngInfo}
    (hdr : pngHeader sz d = .ok h) : h.rawSize + 65536 < 2^64 := by
  obtain ⟨w,_,fit⟩ := pngHeader_dims hdr
  obtain ⟨bc,v,_⟩ := png_header_parsed hdr
  obtain ⟨_,bc4,_,bd16,_⟩ := pngBaseChannels_ok_bounds v.baseOk
  have bpp : pngBitsPerPixel bc h.bitDepth ≤ 64 := Nat.mul_le_mul bc4 bd16
  rw [v.rawSizeEq]
  have raw := raw_le h.width h.height _ h.interlace bpp
  by_cases small : h.height ≤ 2048
  · have low := Nat.mul_le_mul (show 7*(8*h.width+1) ≤ 7*(8*2147483647+1) by omega) small
    omega
  · have slack : 7*(8*h.width+8)*h.height = 7*(8*h.width+1)*h.height + 49*h.height := by ring
    omega

open NANO.PngIdat

theorem ni_png_load_parsed_exs (m : Mem) (q : Idat.Input) (h : PngInfo)
    (ip rp op : Nat) (infoInit rb px : List UInt8)
    (hwrite : q.write = true) (hcap : q.cap = (pngIdatSpans q.d).length)
    (hmem : q.m = m.upd ip (pngInfoBlock h))
    (hinfo : m ip = some infoInit) (hlen : infoInit.length = 64)
    (hpad : infoInit.drop 63 = [0])
    (hraw : q.m rp = some rb) (hout : q.m op = some (List.replicate h.outputSize 0))
    (hbi : q.b ≠ ip) (hbp : q.b ≠ q.p)
    (hio : ip ≠ q.o) (hip : ip ≠ q.p)
    (hro : rp ≠ q.o) (hrp : rp ≠ q.p) (hoo : op ≠ q.o) (hop : op ≠ q.p)
    (hor : op ≠ rp) (hob : op ≠ q.b) (hbr : q.b ≠ rp)
    (hsz : q.d.length + 4294967308 < 2^64)
    (hspec : pngHeader q.d.length q.d = .ok h)
    (hInf : PngInflateOk h (payloads q.d (pngIdatSpans q.d)) rb)
    (hdec : pngDecodeRaw q.d h rb = .ok px) :
    ∃ sh sc st sd buf chunks,
      ExS Gen.prog
        ⟨frameLocals [0,1,2] [.ptr q.b 0,.int u64 q.d.length,.ptr ip 0],m,false⟩
        Gen.ni_png_header.body (.ret (some (.int i32 0))) sh ∧
      ExS Gen.prog {(Idat.start (Idat.counter q)) with mem := sh.mem}
        Gen.ni_png_idat_count.body (.ret (some (.int i32 0))) sc ∧
      sc.mem q.p = some (encodeLE 8 q.cap) ∧
      ExS Gen.prog {(Idat.start q) with mem := sc.mem}
        Gen.ni_png_collect_idat.body (.ret (some (.int i32 0))) st ∧
      st.mem q.p = some (encodeLE 8 q.cap) ∧ st.mem q.o = some buf ∧
      Idat.readTable q.b q.d q.cap buf = some chunks ∧ PngInflateOk h chunks rb ∧
      ExS Gen.prog
        (pdrDecodeEntryState q.d.length q.b rp h.rawSize ip op h.outputSize st.mem false)
        Gen.ni_png_decode_raw_into.body (.ret (some (.int i32 0))) sd ∧
      sd.mem op = some px := by
  obtain ⟨bc,hv,inter,pal,trns,hp,ht,hw,hh⟩ := png_header_parsed hspec
  exact ni_png_load_idat_exs m q h ip rp op infoInit rb px hwrite hcap
    hmem hinfo hlen hpad hraw hout hbi hbp hio hip hro hrp hoo hop hor hob hbr
    hv inter pal trns hp ht hw hh hsz hspec hInf hdec


private theorem step_no_fuel (d : List UInt8) (c : PngChunk) (s : PngSt) :
    pngStep d c s ≠ .error 99 := by
  unfold pngStep
  simp only [throw, throwThe, MonadExceptOf.throw, Except.bind, bind, pure, Except.pure]
  split_ifs <;> simp

theorem png_loop_no_fuel (d : List UInt8) (sz off n : Nat) (s : PngSt)
    (budget : sz < off+n) (positive : 0 < n) : pngHeaderLoop n d sz off s ≠ .error 99 := by
  induction n generalizing off s with
  | zero =>
    -- The last step can reach the end, so reserve one call for the final guard.
    omega
  | succ n ih =>
    rw [pngHeaderLoop.eq_2]
    split
    · dsimp only
      split
      · simp
      split
      · simp
      split
      next e he =>
        have no := step_no_fuel d ⟨(d.drop (off+4)).take 4,off+8,rd32be d off⟩ s
        intro eq
        cases eq
        exact no he
      next t he =>
        split
        · simp
        · exact ih _ _ (by omega) (by omega)
    · simp

theorem png_header_no_fuel (d : List UInt8) (sz : Nat) :
    pngHeader sz d ≠ .error 99 := by
  unfold pngHeader
  simp only [throw, throwThe, MonadExceptOf.throw, Except.bind, bind, pure, Except.pure]
  split
  · simp
  cases hl : pngHeaderLoop sz d sz 8 pngStInit with
  | error e =>
    have no := png_loop_no_fuel d sz 8 sz pngStInit (by omega) (by omega)
    intro eq
    cases eq
    exact no hl
  | ok st =>
    simp only
    split
    · simp
    unfold pngBaseChannels
    split_ifs <;> simp

end NANO.C.Proofs
