import NANO.C.Proofs.NiJpegHeaderTraceBuild
import NANO.C.Proofs.NiJpegDhtExtract

namespace NANO.C.Proofs.DhtExtract
open NANO NANO.C
set_option maxHeartbeats 2000000

/-- Number of codewords occupied at the deepest level. Each entry is
    the number of symbols of the corresponding length, shortest first. -/
def weight : List Nat → Nat
  | [] => 0
  | b :: rest => b * 2^rest.length + weight rest

private theorem build_of_weight (bits : List Nat) (rest : List Nat)
    (j code k : Nat) (tail : bits.drop j = rest)
    (bytes : ∀ b ∈ rest, b < 256) (count : k + rest.sum ≤ 256)
    (bound : code * 2^rest.length + 2 * weight rest < 131072) :
    dhtBuildValid bits rest.length (j+1) code k := by
  induction rest generalizing j code k with
  | nil => simp [dhtBuildValid]
  | cons b bs ih =>
    have head : bits.getD j 0 = b := by
      have eq := congrArg (fun l : List Nat => l[0]?) tail
      simp at eq
      simp [List.getD_eq_getElem?_getD,eq]
    have next : bits.drop (j+1) = bs := by
      rw [← List.drop_drop,tail]; rfl
    have small := bytes b (by simp)
    simp only [List.sum_cons] at count
    simp only [List.length_cons,weight,pow_succ] at bound
    have step : (code+b)*2 * 2^bs.length + 2*weight bs < 131072 := by
      convert bound using 1
      ring
    have lower : (code+b)*2 ≤ (code+b)*2 * 2^bs.length :=
      Nat.le_mul_of_pos_right _ (by positivity)
    rw [List.length_cons,dhtBuildValid]
    simp only [Nat.add_sub_cancel,head]
    refine ⟨by omega,by omega,small,by omega,by omega,by omega,by omega,?_⟩
    have recStep := ih (j+1) ((code+b)*2) (k+b) next
      (fun x hx => bytes x (by simp [hx])) (by omega) step
    split
    · next zero => simpa [zero] using recStep
    · exact recStep

theorem build_of_kraft (bits : List Nat) (len : bits.length = 16)
    (bytes : ∀ b ∈ bits, b < 256) (count : bits.sum ≤ 256)
    (strict : weight bits < 65536) : dhtBuildValid bits 16 1 0 0 := by
  have h := build_of_weight bits bits 0 0 0 rfl bytes (by omega) (by simp; omega)
  rw [len] at h
  exact h

/-- A condition on the encoded counts alone, checked only at the actual
    start of each table. It makes no reference to the builder's registers. -/
def kraftTables (d : List UInt8) (off sdl : Nat) : Nat → Nat → Prop
  | 0, _ => True
  | n+1, p => p < sdl →
    let bits := dhtSegBits d off p
    weight bits < 65536 ∧
      kraftTables d off sdl n (p + 17 + bits.foldl (fun a b => a + b) 0)

private theorem count_eq (l : List Nat) (acc : Nat) :
    l.foldl (fun a b => a+b) acc = acc + l.sum := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih => simp [ih, Nat.add_assoc]

theorem tablesFit_of_kraft (d : List UInt8) (off sdl fuel p : Nat) (st result : JpegSt)
    (kraft : kraftTables d off sdl fuel p)
    (ok : dhtSpecGo d sdl off fuel p st = .ok result) :
    tablesFit d off sdl fuel p := by
  induction fuel generalizing p st with
  | zero => trivial
  | succ n ih =>
    rw [tablesFit]
    intro more
    rw [kraftTables] at kraft
    obtain ⟨strict,rest⟩ := kraft more
    rw [dhtSpecGo_succ, ite_eq_left more] at ok
    split at ok
    · cases ok
    dsimp only at ok
    split at ok
    · cases ok
    split at ok
    · cases ok
    next count =>
      split at ok
      · cases ok
      refine ⟨build_of_kraft _ (by simp) ?_ ?_ strict, ih _ _ rest ok⟩
      · intro b hb
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
        exact byteAt_lt _ _
      · rw [count_eq, Nat.zero_add] at count
        exact Nat.le_of_not_gt (fun h => count (Or.inr h))

theorem jpeg_dht_tablesFit (d : List UInt8) (off sdl : Nat) (st result : JpegSt)
    (kraft : kraftTables d off sdl (sdl+1) 0)
    (ok : jpegDHT d sdl off st = .ok result) :
    tablesFit d off sdl (sdl+1) 0 :=
  tablesFit_of_kraft d off sdl (sdl+1) 0 st result kraft (by rwa [← jpegDHT_eq_dhtSpecGo])

-- One code of every length leaves exactly the all-ones code unused.
example : weight (List.replicate 16 1) = 65535 := by decide
example : weight (2 :: List.replicate 15 0) = 65536 := by decide

end NANO.C.Proofs.DhtExtract

namespace NANO.C.Proofs.Trace
open NANO NANO.C LoopMark

/-- Only encoded code-length counts at the DHTs visited before SOS. -/
def headerKraft (d : List UInt8) (size : Nat) : Nat → Nat → JpegSt → Prop
  | 0, _, _ => True
  | n+1, off, st =>
    let marker := jpegSkipFF (size+1) d size off
    let mk := byteAt d marker
    let len := rd16be d (marker+1) - 2
    (mk = 196 → DhtExtract.kraftTables d (marker+3) len (len+1) 0) ∧
      (mk ≠ 218 → ∀ next pos, jpegSeg d size mk (marker+1) st = .ok (next,pos) →
        headerKraft d size n pos next)

private theorem fit_loop (d : Block) (size fuel off : Nat) (st final : JpegSt)
    (kraft : headerKraft d size fuel off st)
    (ok : jpegHeaderLoop fuel d size off st = .ok final) :
    headerTablesFit d size fuel off st := by
  induction fuel generalizing off st with
  | zero => trivial
  | succ n ih =>
    obtain ⟨p,mk,_,skip,_,mark,_,_,branch⟩ :=
      loop_step_mark (n+1) size off d st final (by omega) ok
    simp only [headerTablesFit,headerKraft,skip,mark] at kraft ⊢
    rcases branch with ⟨sos,_⟩ | ⟨notSOS,next,pos,seg,_,run,_⟩
    · exact ⟨fun h => by omega,fun h => (h sos).elim⟩
    constructor
    · intro dht
      have table := kraft.1 dht
      rw [dht] at seg
      obtain ⟨t,h,_,_⟩ := SegMarker.jpegSeg_dht_ok d size (p+1) st next pos seg
      exact DhtExtract.jpeg_dht_tablesFit d (p+3) _ st t table h
    · intro _ s q step
      rw [seg] at step
      cases step
      exact ih _ _ (kraft.2 notSOS next pos seg) run

theorem header_fit_of_kraft (d : Block) (size : Nat) (st : JpegSt)
    (kraft : headerKraft d size (size+1) 2 {})
    (hdr : jpegHeaderSt size d = .ok st) :
    headerTablesFit d size (size+1) 2 {} := by
  simp only [jpegHeaderSt,throw,throwThe,MonadExceptOf.throw,Except.bind,bind] at hdr
  split at hdr
  · contradiction
  exact fit_loop d size _ _ _ _ kraft hdr

end NANO.C.Proofs.Trace
