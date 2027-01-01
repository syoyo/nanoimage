import NANO.C.Proofs.NiJpegKraft
import NANO.C.Proofs.NiJpegDhtExample

namespace NANO.C.Proofs.DhtExtract
open NANO NANO.C

private theorem weight_of_build (bits rest : List Nat) (j code k : Nat)
    (tail : bits.drop j = rest) (room : code < 131072)
    (ok : dhtBuildValid bits rest.length (j+1) code k) :
    code * 2^rest.length + 2 * weight rest < 131072 := by
  induction rest generalizing j code k with
  | nil => simpa [weight] using room
  | cons b bs ih =>
    have head : bits.getD j 0 = b := by
      have eq := congrArg (fun l : List Nat => l[0]?) tail
      simp at eq
      simp [List.getD_eq_getElem?_getD,eq]
    have next : bits.drop (j+1) = bs := by
      rw [← List.drop_drop,tail]; rfl
    rw [List.length_cons,dhtBuildValid] at ok
    simp only [Nat.add_sub_cancel,head] at ok
    obtain ⟨_,_,_,limit,_,_,_,recStep⟩ := ok
    have step : dhtBuildValid bits bs.length (j+1+1) ((code+b)*2) (k+b) := by
      by_cases empty : b = 0 <;> simpa [empty] using recStep
    have h := ih (j+1) _ _ next (by omega : (code+b)*2 < 131072) step
    simp only [List.length_cons,weight,pow_succ]
    convert h using 1
    ring

theorem kraft_of_tablesFit (d : Block) (off sdl fuel p : Nat)
    (fit : tablesFit d off sdl fuel p) : kraftTables d off sdl fuel p := by
  induction fuel generalizing p with
  | zero => trivial
  | succ n ih =>
    rw [kraftTables]
    intro more
    rw [tablesFit] at fit
    obtain ⟨table,rest⟩ := fit more
    refine ⟨?_,ih _ rest⟩
    let bits := dhtSegBits d off p
    have len : bits.length = 16 := by simp [bits,dhtSegBits]
    have w := weight_of_build bits bits 0 0 0 rfl (by decide) (by rw [len]; exact table)
    rw [Nat.zero_mul, Nat.zero_add] at w
    change weight bits < 65536
    omega

end NANO.C.Proofs.DhtExtract

namespace NANO.C.Proofs.Trace
open NANO NANO.C

theorem kraft_of_header_fit (d : Block) (size fuel off : Nat) (st : JpegSt)
    (fit : headerTablesFit d size fuel off st) : headerKraft d size fuel off st := by
  induction fuel generalizing off st with
  | zero => trivial
  | succ n ih =>
    rw [headerTablesFit] at fit
    rw [headerKraft]
    exact ⟨fun h => DhtExtract.kraft_of_tablesFit _ _ _ _ _ (fit.1 h),
      fun h next pos seg => ih _ _ (fit.2 h next pos seg)⟩

theorem jpeg_kraft_iff (d : Block) (size : Nat) (st : JpegSt)
    (ok : jpegHeaderSt size d = .ok st) :
    headerKraft d size (size+1) 2 {} ↔ headerTablesFit d size (size+1) 2 {} :=
  ⟨fun h => header_fit_of_kraft d size st h ok, kraft_of_header_fit _ _ _ _ _⟩

set_option maxRecDepth 30000 in
theorem minimal_kraft : headerKraft minimal minimal.length (minimal.length+1) 2 {} :=
  kraft_of_header_fit minimal minimal.length (minimal.length+1) 2 {} minimal_tables_fit

end NANO.C.Proofs.Trace
