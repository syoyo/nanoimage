import NANO.C.Proofs.NiInflateBuild
namespace NANO.C.Proofs.Inflate.Build
open NANO NANO.C
set_option maxHeartbeats 3000000

def Inside (l : Layout) (o : Nat) : Prop :=
  (32 ≤ o ∧ o+2 ≤ 64) ∨ (l.c ≤ o ∧ o+2 ≤ l.c+32) ∨
  (l.z ≤ o ∧ o+2 ≤ l.z+l.n*2)

theorem preserve (q : Ctx) (b : Block) (P : Block → Prop) (base : P b)
    (step : ∀ x o v, Inside q.lay o → P x → P (put x o v)) :
    P (build q.a q.lay b).2 := by
  have cl : ∀ f i x, f+i = 16 → P x → P (clear q.lay.c f i x) := by
    intro f
    induction f with
    | zero => exact fun _ _ _ h => h
    | succ f ih =>
      intro i x e h
      exact ih (i+1) _ (by omega) (step _ _ _ (.inr (.inl (by constructor <;> omega))) h)
  have hist : ∀ f i x, f+i = q.lay.n → P x → P (histogram q.a q.lay.c f i x) := by
    intro f
    induction f with
    | zero => exact fun _ _ _ h => h
    | succ f ih =>
      intro i x e h
      have := q.lengths i (by omega)
      exact ih (i+1) _ (by omega) (step _ _ _ (.inr (.inl (by constructor <;> omega))) h)
  have off : ∀ f i x, f+i = 15 → P x → P (offsets q.a q.lay.n f i x) := by
    intro f
    induction f with
    | zero => exact fun _ _ _ h => h
    | succ f ih =>
      intro i x e h
      exact ih (i+1) _ (by omega) (step _ _ _ (.inl (by constructor <;> omega)) h)
  have ins : ∀ f i x, f+i = q.lay.n → P x → P (insert q.a q.lay f i x) := by
    intro f
    induction f with
    | zero => exact fun _ _ _ h => h
    | succ f ih =>
      intro i x e h
      have := q.lengths i (by omega)
      rw [insert]
      split
      · exact ih _ _ (by omega) h
      · have bounded := slot_lt q.a q.lay.n i (by omega) (by omega)
        exact ih (i+1) _ (by omega) (step _ _ _ (.inl (by constructor <;> omega))
          (step _ _ _ (.inr (.inr (by constructor <;> omega))) h))
  have c := hist _ 0 _ rfl (cl 16 0 b rfl base)
  simp only [build]
  split
  · exact ins _ 0 _ rfl (off 14 1 _ rfl (step _ 34 0 (.inl (by decide))
      (step _ 32 0 (.inl (by decide)) c)))
  · exact c

theorem keepWord (q : Ctx) (b : Block) (sz : b.length = 1088) (j : Nat)
    (sep : ∀ o, Inside q.lay o → j+2 ≤ o ∨ o+2 ≤ j) :
    get (build q.a q.lay b).2 j = get b j := by
  refine (preserve q b (fun x => x.length = 1088 ∧ get x j = get b j) ⟨sz,rfl⟩ ?_).2
  intro x o v ho hx
  have := q.lay.upper
  have := q.lay.between
  have fit : o+2 ≤ x.length := by unfold Inside at ho; omega
  exact ⟨(put_len fit v).trans hx.1,(get_ne fit v (sep o ho)).trans hx.2⟩

def literals (i : Nat) := if i < 144 then 8 else if i < 256 then 9 else if i < 280 then 7 else 8
def distances (_ : Nat) := 5

set_option maxRecDepth 10000
theorem lit_ok : space literals 288 15 1 1 = true := by decide +kernel
theorem dist_ok : space distances 32 15 1 1 = true := by decide +kernel
end NANO.C.Proofs.Inflate.Build
