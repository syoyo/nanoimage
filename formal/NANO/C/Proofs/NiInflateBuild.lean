import NANO.C.Proofs.NiInflateInsert

namespace NANO.C.Proofs.Inflate.Build
open NANO NANO.C
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

def entry (q : Ctx) : State :=
  ⟨frameLocals Gen.ni_inflate_build.params [.ptr q.sb 0,.ptr q.sb q.lay.c,
    .ptr q.sb q.lay.z,.int u64 q.lay.start,.int u64 q.lay.n],q.mem,false⟩

theorem ni_inflate_build_exs (q : Ctx) (b : Block) (hm : q.mem q.sb = some b)
    (sz : b.length = 1088) (data : ∀ i, i < q.lay.n → byteAt b (768+(q.lay.start+i)) = q.a i) :
    ∃ t, ExS Gen.prog (entry q) Gen.ni_inflate_build.body
        (.ret (some (.int i32 (if (build q.a q.lay b).1 then 1 else 0)))) t ∧
      Frame q t (build q.a q.lay b).2 ∧ Counts q (build q.a q.lay b).2 q.lay.n ∧
      ((build q.a q.lay b).1 = true → Placed q (build q.a q.lay b).2 q.lay.n) := by
  have f : Frame q (entry q) b := by
    refine ⟨?_,sz,data,rfl,rfl,rfl,rfl,rfl,rfl⟩
    change q.mem = _
    funext j
    by_cases eq : j = q.sb
    · subst j; simp [hm]
    · simp [eq]
  obtain ⟨s,cl,fs,left,z⟩ := clearLoop 16 0
    ((f.set 7 (.int u32 1) (by decide)).set 5 (.int u64 0) (by decide)) rfl rfl rfl (by simp)
  obtain ⟨u,hist,fu,lu,c⟩ := histLoop q.lay.n 0 (fs.set 5 (.int u64 0) (by decide))
    rfl left rfl z
  obtain ⟨v,sp,fv⟩ := spaceLoop 15 1 1 (fu.set 6 (.int u32 1) (by decide))
    rfl lu c rfl (by decide) (by decide)
  unfold build
  cases ok : space q.a q.lay.n 15 1 1 <;>
    simp only [ok,Bool.false_eq_true,ite_false,ite_true] at sp ⊢
  · refine ⟨v,?_,fv,c,by simp⟩
    exact ExS.seq (ExS.set (EvE.const _)) (ExS.seq
      (ExS.seq (ExS.set (EvE.cast (EvE.const _) rfl)) cl)
      (ExS.seq (ExS.seq (ExS.set (EvE.cast (EvE.const _) rfl)) hist)
        (ExS.seq_ret (ExS.seq (ExS.set (EvE.const _)) sp))))
  · have fw := fv.save 32 0 (by decide)
    have fx := fw.save 34 0 (by decide)
    have cw := keepCounts q _ 32 0 fv.size (by decide) (Or.inl (by decide)) c
    have cx := keepCounts q _ 34 0 fw.size (by decide) (Or.inl (by decide)) cw
    obtain ⟨y,off,fy,cy,sy⟩ := offsetLoop 14 1 (fx.set 6 (.int u32 1) (by decide))
      rfl cx (by
        intro j lo hi
        have : j = 1 := by omega
        subst j
        rw [prior_one]
        exact get_put (by rw [fw.size]; decide) 0 (by decide)) (by decide) rfl
    obtain ⟨t,ins,ft,ct,pt⟩ := insertLoop q.lay.n 0 (fy.set 5 (.int u64 0) (by decide))
      rfl rfl cy (by simpa [Cursor,Starts,slot,freq] using sy) (by simp [Placed])
    refine ⟨t,?_,ft,ct,fun _ => pt⟩
    refine ExS.seq (ExS.set (EvE.const _)) (ExS.seq
      (ExS.seq (ExS.set (EvE.cast (EvE.const _) rfl)) cl)
      (ExS.seq (ExS.seq (ExS.set (EvE.cast (EvE.const _) rfl)) hist)
        (ExS.seq (ExS.seq (ExS.set (EvE.const _)) sp)
          (ExS.seq (ExS.store (EvE.index (addr fv.l0 fv.ms 32 (by rw [fv.size]; decide))
            (EvE.const _) ?_) (EvE.cast (EvE.const _) rfl) fv.ro (fv.write 32 0 (by decide) (by decide)))
          (ExS.seq (ExS.store (EvE.index (addr fw.l0 fw.ms 32 (by rw [fw.size]; decide))
            (EvE.const _) ?_) (EvE.cast (EvE.const _) rfl) fw.ro (fw.write 34 0 (by decide) (by decide)))
          (ExS.seq (ExS.seq (ExS.set (EvE.const _)) off)
          (ExS.seq (ExS.seq (ExS.set (EvE.cast (EvE.const _) rfl)) ins)
            (ExS.ret (EvE.const _)))))))))
    · change ptrAdd v.mem (.ptr q.sb 32) 0 = _
      simp [ptrAdd,fv.ms,fv.size]
    · change ptrAdd (v.mem.upd q.sb _) (.ptr q.sb 32) 2 = _
      simp [ptrAdd,put_len,fv.size]
end NANO.C.Proofs.Inflate.Build
