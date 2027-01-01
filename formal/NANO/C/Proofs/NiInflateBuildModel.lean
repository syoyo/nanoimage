import NANO.C.Proofs.NiInflateSymbol
namespace NANO.C.Proofs.Inflate.Build
open NANO NANO.C
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

/-- Counts, symbol base, input slice start and number of lengths. -/
structure Layout where
  c : Nat
  z : Nat
  start : Nat
  n : Nat
  lower : 64 ≤ c
  between : c+32 ≤ z
  upper : z+n*2 ≤ 768
  stop : start+n ≤ 320

def put (b : Block) (o v : Nat) := b.take o ++ encodeLE 2 v ++ b.drop (o+2)

def get (b : Block) (o : Nat) := decodeLE ((b.drop o).take 2)

theorem put_len {b : Block} {o : Nat} (fit : o+2 ≤ b.length) (v : Nat) :
    (put b o v).length = b.length := by
  simp [put,encodeLE_length]; omega

theorem get_put {b : Block} {o : Nat} (fit : o+2 ≤ b.length) (v : Nat) (small : v < 65536) :
    get (put b o v) o = v := by
  have hl : (b.take o).length = o := by simp; omega
  unfold get put
  rw [List.append_assoc,← hl,show b.take (b.take o).length = b.take o by rw [hl],
    List.drop_left]
  simp only [hl]
  have h : (encodeLE 2 v).length = 2 := encodeLE_length ..
  have t : ∀ xs : Block, (encodeLE 2 v ++ xs).take 2 = encodeLE 2 v := by
    intro xs
    simpa only [h] using List.take_left (l₁ := encodeLE 2 v) (l₂ := xs)
  rw [t,decodeLE_encodeLE,Nat.mod_eq_of_lt small]

theorem get_ne {b : Block} {o j : Nat} (fit : o+2 ≤ b.length) (v : Nat)
    (apart : j+2 ≤ o ∨ o+2 ≤ j) : get (put b o v) j = get b j := by
  have hl : (b.take o).length = o := by simp; omega
  have hr : (b.take o ++ encodeLE 2 v).length = o+2 := by simp [hl,encodeLE_length]
  unfold get put
  rcases apart with h|h
  · rw [List.append_assoc,List.drop_append_of_le_length (by omega : j ≤ (b.take o).length)]
    rw [List.take_append_of_le_length (by simp [hl]; omega : 2 ≤ ((b.take o).drop j).length)]
    rw [List.drop_take,List.take_take,Nat.min_eq_left (by omega)]
  · rw [List.drop_append,List.drop_eq_nil_of_le (by omega : (b.take o ++ encodeLE 2 v).length ≤ j)]
    simp only [List.nil_append,hr,List.drop_drop,Nat.add_sub_of_le h]

theorem byte_ne {b : Block} {o j : Nat} (fit : o+2 ≤ b.length) (v : Nat)
    (after : o+2 ≤ j) : byteAt (put b o v) j = byteAt b j := by
  have hl : (b.take o ++ encodeLE 2 v).length = o+2 := by simp [encodeLE_length]; omega
  simp only [byteAt,put,List.getD,List.getElem?_append_right (by omega :
    (b.take o ++ encodeLE 2 v).length ≤ j),hl,List.getElem?_drop,Nat.add_sub_of_le after]

/-- The first i lengths, including unused symbols of length zero. -/
def freq (a : Nat → Nat) (k : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => freq a k i + if a i = k then 1 else 0

/-- Position of the first symbol of length k in length order. -/
def prior (a : Nat → Nat) (k : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => prior a k i + if 0 < a i ∧ a i < k then 1 else 0

theorem prior_succ (a : Nat → Nat) (k n : Nat) (pos : 0 < k) :
    prior a (k+1) n = prior a k n + freq a k n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prior,prior,freq,ih]
    (repeat' split) <;> omega

theorem prior_le (a : Nat → Nat) (k n : Nat) : prior a k n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [prior]; split <;> omega

theorem prior_one (a : Nat → Nat) (n : Nat) : prior a 1 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prior,ih]; split <;> omega

theorem freq_le (a : Nat → Nat) (k n : Nat) : freq a k n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [freq]; split <;> omega

theorem freq_mono (a : Nat → Nat) (k i n : Nat) (le : i ≤ n) : freq a k i ≤ freq a k n := by
  induction n with
  | zero => rw [show i = 0 by omega]; exact Nat.le_refl _
  | succ n ih =>
    by_cases eq : i = n+1
    · rw [eq]; exact Nat.le_refl _
    rw [freq]
    have := ih (by omega)
    omega

def slot (a : Nat → Nat) (n k i : Nat) := prior a k n + freq a k i

theorem slot_le (a : Nat → Nat) (n k i : Nat) (hk : 0 < k) (hi : i ≤ n) :
    slot a n k i ≤ n := by
  have h := prior_le a (k+1) n
  rw [prior_succ _ _ _ hk] at h
  exact Nat.le_trans (Nat.add_le_add_left (freq_mono a k i n hi) _) h

theorem slot_lt (a : Nat → Nat) (n i : Nat) (hk : 0 < a i) (hi : i < n) :
    slot a n (a i) i < n := by
  have h := slot_le a n (a i) (i+1) hk hi
  simp only [slot,freq,ite_true] at h
  unfold slot
  omega

/-- Available leaves after each code length. -/
def space (a : Nat → Nat) (n : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | f+1, k, left =>
    if left*2 < freq a k n then false
    else space a n f (k+1) (left*2-freq a k n)

def clear (c : Nat) : Nat → Nat → Block → Block
  | 0, _, b => b
  | f+1, i, b => clear c f (i+1) (put b (c+i*2) 0)

def histogram (a : Nat → Nat) (c : Nat) : Nat → Nat → Block → Block
  | 0, _, b => b
  | f+1, i, b => histogram a c f (i+1) (put b (c + a i*2) (freq a (a i) i + 1))

def offsets (a : Nat → Nat) (n : Nat) : Nat → Nat → Block → Block
  | 0, _, b => b
  | f+1, k, b => offsets a n f (k+1) (put b (32+(k+1)*2) (prior a (k+1) n))

def insert (a : Nat → Nat) (l : Layout) : Nat → Nat → Block → Block
  | 0, _, b => b
  | f+1, i, b =>
    if a i = 0 then insert a l f (i+1) b else
    let j := slot a l.n (a i) i
    insert a l f (i+1) (put (put b (l.z+j*2) i) (32+a i*2) (j+1))

def build (a : Nat → Nat) (l : Layout) (b : Block) : Bool × Block :=
  let counted := histogram a l.c l.n 0 (clear l.c 16 0 b)
  if space a l.n 15 1 1 then
    (true,insert a l l.n 0 (offsets a l.n 14 1 (put (put counted 32 0) 34 0)))
  else (false,counted)

end NANO.C.Proofs.Inflate.Build
