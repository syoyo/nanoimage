import NANO.C.Proofs.NiInflateRawInit
namespace NANO.C.Proofs.Inflate.Raw
open NANO NANO.C
set_option maxHeartbeats 4500000
set_option maxRecDepth 9000

def result (q : Ctx) (b out : Block) :=
  run q (left q (initial b out)+1) 0 (initial b out)

def status : Except Nat Cur → Nat
  | .error n => n
  | .ok _ => 0

def output : Except Nat Cur → Block
  | .error _ => []
  | .ok c => c.pre

structure Written (q : Ctx) (m : Mem) (p : Block) : Prop where
  has : ∃ rest, m q.ob = some (p ++ rest) ∧ p.length+rest.length = q.cap
  size : p.length < 2^64
  count : load m (.int u64) (.ptr q.word 0) = .ok (.int u64 p.length)
  keep : ∀ j, j ≠ q.sb → j ≠ q.ob → j ≠ q.word → m j = q.m j

theorem ni_inflate_raw_exs (q : Ctx) (b out word : Block)
    (ms : q.m q.sb = some b) (sz : b.length = 1088)
    (mo : q.m q.ob = some out) (cap : out.length = q.cap)
    (mw : q.m q.word = some word) (fit : 8 ≤ word.length) :
    ∃ t, ExS Gen.prog (entry q) Gen.ni_inflate_raw.body
        (ret (status (result q b out))) t ∧ status (result q b out) < 2^31 ∧
      (status (result q b out) = 0 → Written q t.mem (output (result q b out))) := by
  obtain ⟨s,f,l,go⟩ := init q b out ms sz mo cap
  obtain ⟨u,h⟩ := loop (left q (initial b out)+1) 0 f l (by decide) (by omega)
  unfold result
  cases eq : run q (left q (initial b out)+1) 0 (initial b out) with
  | error n =>
    rw [eq] at h
    obtain ⟨run,pos,sm⟩ := h
    exact ⟨u,go _ _ (ExS.seq_ret run),sm,fun z => False.elim (Nat.ne_of_gt pos z)⟩
  | ok y =>
    rw [eq] at h
    obtain ⟨run,fu⟩ := h
    have wordMem := (fu.keep _ q.ws q.wo).trans mw
    have small : y.pre.length < 2^64 := by have := fu.cap; have := q.room; omega
    have pos := EvE.load (fu.field 24 (by decide))
      (gif_load_u64 _ _ _ y.pre.length _ fu.ms (by rw [fu.size]; decide) rfl small)
    let w := encodeLE 8 y.pre.length ++ word.drop 8
    let t := {u with mem := u.mem.upd q.word w}
    have write : store u.mem (.int u64) (.ptr q.word 0) (.int u64 y.pre.length) =
        .ok (u.mem.upd q.word w) := gif_store_u64 _ _ _ wordMem 0 _ fit small
    refine ⟨t,go _ _ (ExS.seq run (ExS.seq (ExS.store (EvE.var fu.l4) pos fu.ro write)
      (ExS.ret (EvE.const _)))),by simp [status],fun _ => ?_⟩
    change Written q t.mem y.pre
    refine ⟨⟨y.rest,?_,fu.cap⟩,small,?_,?_⟩
    · dsimp only [t]
      rw [Mem.upd_ne _ _ (Ne.symm q.wo),fu.mo]
    · have tw : t.mem q.word = some w := Mem.upd_same ..
      exact gif_load_u64 _ _ _ _ _ tw (by simp [w,encodeLE_length]) rfl small
    · intro j js jo jw
      dsimp only [t]
      rw [Mem.upd_ne _ _ jw,fu.keep j js jo]
end NANO.C.Proofs.Inflate.Raw
