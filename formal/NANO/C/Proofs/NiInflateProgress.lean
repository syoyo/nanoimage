import NANO.C.Proofs.NiInflateSymbol
namespace NANO.C.Proofs.Inflate
open NANO NANO.C
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

def remaining (d : Block) (x : Bits) := (d.length-x.pos)*8+x.count

structure Live (d : Block) (x : Bits) : Prop where
  pos : x.pos ≤ d.length
  cnt : x.count < 32
  buf : x.buf < 2^32

theorem read_progress (d : Block) (k : Nat) (x y : Bits) (v : Nat) (small : k ≤ 24)
    (live : Live d x) (read : readBits d k x = some (v,y)) :
    Live d y ∧ v < 2^k ∧ remaining d y + k = remaining d x := by
  rw [readBits] at read
  split at read
  · split at read
    · rename_i short more
      let u : Bits := ⟨x.buf ||| (byteAt d x.pos <<< x.count),x.count+8,x.pos+1⟩
      have fit : byteAt d x.pos * 2^x.count < 2^32 := by
        have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show x.count ≤ 23 by omega)
        have := Nat.mul_le_mul (Nat.le_of_lt (byteAt_lt d x.pos)) p
        omega
      have lu : Live d u := ⟨more,by dsimp [u]; omega,
        Nat.or_lt_two_pow live.buf (by rwa [Nat.shiftLeft_eq])⟩
      obtain ⟨ly,hv,rem⟩ := read_progress d k u y v small lu read
      exact ⟨ly,hv,rem.trans (by unfold remaining; dsimp [u]; omega)⟩
    · contradiction
  · simp only [Option.some.injEq,Prod.mk.injEq] at read
    obtain ⟨rfl,rfl⟩ := read
    have := live.cnt
    exact ⟨⟨live.pos,by dsimp; omega,Nat.lt_of_le_of_lt (Nat.div_le_self ..) live.buf⟩,
      Nat.mod_lt _ (Nat.pow_pos (by decide)),by unfold remaining; dsimp; omega⟩
termination_by d.length - x.pos
decreasing_by omega

theorem symbol_progress (d r : Block) (tab : Table) (fuel k c f i : Nat)
    (x y : Bits) (z v : Nat) (live : Live d x)
    (read : symbol d r tab fuel k c f i x = some (z,v,y)) :
    Live d y ∧ z < 65536 ∧ v < 2 ∧ remaining d y < remaining d x ∧
    ∃ j, j < tab.cap ∧ z = word16 r tab.symbols j := by
  induction fuel generalizing k c f i x with
  | zero => simp [symbol] at read
  | succ fuel ih =>
    rw [symbol] at read
    cases eq : readBits d 1 x with
    | none => simp [eq] at read
    | some pair =>
      obtain ⟨a,u⟩ := pair
      obtain ⟨lu,ha,rem⟩ := read_progress d 1 x u a (by decide) live eq
      simp only [eq,Option.bind_some,bind] at read
      split at read
      · split at read
        · contradiction
        · simp only [Option.some.injEq,Prod.mk.injEq] at read
          obtain ⟨rfl,rfl,rfl⟩ := read
          exact ⟨lu,wordSmall ..,ha,by omega,_,by omega,rfl⟩
      · obtain ⟨ly,hz,hv,less,src⟩ := ih _ _ _ _ u lu read
        exact ⟨ly,hz,hv,by omega,src⟩
end NANO.C.Proofs.Inflate
