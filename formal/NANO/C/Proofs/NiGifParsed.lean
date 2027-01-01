import NANO.C.Proofs.NiGifCollect
import NANO.C.Proofs.NiGifDecodeDefs

namespace NANO.C.Proofs
open NANO NANO.C
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

structure GifParsed (h : GifInfo) (size : Nat) : Prop where
  bounds : GifInfoBounds h
  width : 0 < h.width
  height : 0 < h.height
  output : h.outputSize = 4 * (h.width * h.height)
  interlace : h.interlaced = 0 ∨ h.interlaced = 1
  transparent : h.hasTransparent = 0 ∨ h.hasTransparent = 1
  entries : 0 < h.colorEntries
  palette : h.colorOffset + h.colorEntries * 3 ≤ size
  data : h.dataOffset ≤ size

private theorem findParsed (d : List UInt8) (size go ge : Nat) (h : GifInfo)
    (sz : size < 2^64) (global : go + ge*3 ≤ size) :
    ∀ n ti ht off, ti < 256 → (ht = 0 ∨ ht = 1) →
    gifFindImage n d size go ge ti ht off = .ok h → GifParsed h size := by
  intro n
  induction n with
  | zero => simp [gifFindImage]
  | succ n ih =>
    intro ti ht off t flag eq
    by_cases live : off < size
    case neg => simp [gifFindImage,live] at eq
    by_cases trailer : byteAt d off = 0x3b
    case pos => simp [gifFindImage,live,trailer] at eq
    by_cases ext : byteAt d off = 0x21
    · simp [gifFindImage,live,trailer,ext] at eq
      repeat' (split at eq <;> try contradiction)
      all_goals first
        | exact ih _ _ _ t flag eq
        | exact ih _ _ _ (byteAt_lt ..) (by first | exact Or.inl rfl | exact Or.inr rfl | split <;> simp) eq
    · by_cases desc : byteAt d off = 0x2c
      case neg => simp [gifFindImage,live,trailer,ext,desc] at eq
      by_cases localZero : gifTableEntries (byteAt d (off+9)) = 0
      all_goals
        simp [gifFindImage,live,trailer,ext,desc,localZero] at eq
        have w := rd16le_lt d (off+5)
        have y := rd16le_lt d (off+7)
        have area := Nat.mul_le_mul (Nat.le_of_lt w) (Nat.le_of_lt y)
        repeat' (split at eq <;> try contradiction)
      all_goals
        cases eq
        constructor
        · unfold GifInfoBounds
          dsimp only
          have a := byteAt_lt d (off+10)
          have b := byteAt_lt d (off+10+gifTableEntries (byteAt d (off+9))*3)
          omega
        all_goals dsimp only; first | exact Nat.mul_comm _ _ | omega

theorem gif_header_parsed (d : List UInt8) (size : Nat) (h : GifInfo)
    (sz : size < 2^64) (eq : gifHeader size d = .ok h) : GifParsed h size := by
  unfold gifHeader at eq
  simp only [Except.bind, Bind.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at eq
  repeat' (split at eq <;> try contradiction)
  all_goals exact findParsed d size _ _ h sz (by omega) _ _ _ _ (by decide) (Or.inl rfl) eq

theorem gif_initial_memory (mcs : Nat) (small : mcs ≤ 8) :
    GifPrefixMem (List.replicate gifPrefixSize 0) (List.replicate (2^mcs+2) 0) ∧
    GifSuffixMem (List.replicate gifSuffixSize 0) (List.replicate (2^mcs+2) 0) ∧
    GifStackMem (List.replicate gifStackSize 0) [] := by
  have le : 2^mcs ≤ 256 := Nat.pow_le_pow_right (by decide : 0 < 2) small
  refine ⟨⟨List.length_replicate ..,by simp; omega,?_⟩,
    ⟨List.length_replicate ..,by simp; omega,?_⟩,by simp [GifStackMem]⟩
  · intro j hj
    rw [List.length_replicate] at hj
    have bound : 2 ≤ gifPrefixSize - 2*j := by unfold gifPrefixSize; omega
    simp [List.drop_replicate,List.take_replicate,Nat.min_eq_left bound,List.getD,
      List.getElem?_replicate, hj, encodeLE]
  · intro j hj
    rw [List.length_replicate] at hj
    have bound : j < gifSuffixSize := by unfold gifSuffixSize; omega
    simp [byteAt,List.getD,List.getElem?_replicate,hj,bound]

theorem gif_bits_of_collect (d data : List UInt8) (size off stop : Nat)
    (safe : size ≤ (2^64-17)/8)
    (eq : gifCollectSubblocks size d size off = .ok (data,stop)) :
    data.length * 8 + 16 < 2^64 := by
  obtain ⟨a,b⟩ := gifCollect_bounds _ _ _ _ _ _ eq
  omega

private theorem walkCode (p : List Nat) (s : List UInt8) (n c f i : Nat)
    (stk : List UInt8) (e : Nat) (eq : gifWalk p s n c f i stk = .error e) : e = 15 := by
  induction f generalizing i stk with
  | zero => cases eq; rfl
  | succ f ih =>
    rw [gifWalk] at eq
    split at eq
    · split at eq
      · cases eq; rfl
      · exact ih _ _ eq
    · contradiction

private theorem lzwCode (data : List UInt8) (m c endc size f : Nat)
    (st : GifLzwSt) (e : Nat)
    (eq : gifLzwLoop data m c endc size f st = .error e) : 12 ≤ e ∧ e ≤ 17 := by
  induction f generalizing st with
  | zero => cases eq; decide
  | succ f ih =>
    rw [gifLzwLoop] at eq
    dsimp only at eq
    repeat' first
      | exact ih _ eq
      | contradiction
      | (cases eq; decide)
      | split at eq
    all_goals
      cases eq
      rename_i code walk
      have a := walkCode _ _ _ _ _ _ _ _ walk
      omega

theorem gif_decode_error_range (d data : List UInt8) (h : GifInfo) (cap e : Nat)
    (eq : gifDecodeInto d h data cap = .error e) : 12 ≤ e ∧ e ≤ 21 := by
  unfold gifDecodeInto at eq
  repeat' (split at eq <;> try contradiction)
  all_goals try cases eq; decide
  all_goals
    cases eq
    rename_i failed
    unfold gifLzw at failed
    split at failed
    · cases failed; decide
    · have := lzwCode _ _ _ _ _ _ _ _ failed
      omega

end NANO.C.Proofs
