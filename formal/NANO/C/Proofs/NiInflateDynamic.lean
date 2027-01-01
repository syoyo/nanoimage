import NANO.C.Proofs.NiInflateDynTables
namespace NANO.C.Proofs.Inflate.Dyn
open NANO NANO.C
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000

def run (q : Ctx) (c : Cur) :=
  match bits q c 5 with
  | none => none
  | some l =>
    match bits q l 5 with
    | none => none
    | some d =>
      match bits q d 4 with
      | none => none
      | some k =>
        if h : l.v < 32 ∧ d.v < 32 then
          headerTables q ⟨257+l.v,1+d.v,by omega,by omega,by omega,by omega⟩ (4+k.v) k
        else none

def entry (q : Ctx) : State :=
  ⟨frameLocals Gen.ni_inflate_dynamic.params
    [.ptr q.sb 0,.ptr q.db q.pre.length,.int u64 q.d.length],q.m,false⟩

theorem saveSize {s : State} {q : Ctx} {c : Cur} (f : Frame q s c)
    (j base : Nat) (hb : base ≤ 257) (hv : c.v < 32) :
    ExS Gen.prog s (.set j (.bin .add (some u64)
      (.cast u64 (.const (.int u32 base))) (.cast u64 (.load (.int u32) (.field (.var 0) 4)))))
      .normal (set s j (.int u64 (base+c.v))) :=
  ExS.set (EvE.bin (EvE.cast (EvE.const _) (u32_u64_cast _ (by omega)))
    (EvE.cast (f.value (by omega)) (u32_u64_cast _ (by omega))) (bin_u64_add _ _ (by omega)))

theorem ni_inflate_dynamic_exs (q : Ctx) (c : Cur) (sc : q.m q.sb = some c.b)
    (live : Live q.d c.x) (len : c.r.length = 1064) (mark : c.r.take 8 = q.mark)
    (room : remaining q.d c.x ≤ q.budget) :
    Result q (entry q) Gen.ni_inflate_dynamic.body (run q c) := by
  have f : Frame q (entry q) c :=
    ⟨sc,by intros; rfl,rfl,rfl,rfl,rfl,live,len,mark,room⟩
  obtain ⟨u,call,h⟩ := read f 5 (by decide)
  unfold run
  refine Result.seq call ?_
  cases eq : bits q c 5 with
  | none =>
    rw [eq] at h
    exact Result.early h
  | some l =>
    rw [eq] at h
    obtain ⟨ok,fu,hl,_,_⟩ := h
    have fl := fu.set 4 (.int u64 (257+l.v)) (by decide)
    obtain ⟨v,call2,h2⟩ := read fl 5 (by decide)
    refine Result.seq ok (Result.seq (saveSize fu 4 257 (by decide) hl) (Result.seq call2 ?_))
    simp only
    cases eq2 : bits q l 5 with
    | none =>
      rw [eq2] at h2
      exact Result.early h2
    | some d =>
      rw [eq2] at h2
      obtain ⟨ok2,fv,hd,_,loc⟩ := h2
      have fd := fv.set 5 (.int u64 (1+d.v)) (by decide)
      obtain ⟨w,call3,h3⟩ := read fd 4 (by decide)
      refine Result.seq ok2 (Result.seq (saveSize fv 5 1 (by decide) hd) (Result.seq call3 ?_))
      simp only
      cases eq3 : bits q d 4 with
      | none =>
        rw [eq3] at h3
        exact Result.early h3
      | some k =>
        rw [eq3] at h3
        obtain ⟨ok3,fw,hk,_,loc2⟩ := h3
        have fk := fw.set 6 (.int u64 (4+k.v)) (by decide)
        have l4 : v.locals 4 = some (.int u64 (257+l.v)) := loc 4 (by decide)
        simp only [dite_eq_left (show l.v < 32 ∧ d.v < 32 from ⟨hl,hd⟩)]
        refine Result.seq ok3 (Result.seq (saveSize fw 6 4 (by decide) (by omega))
          (headerTablesRun (4+k.v) fk ?_ rfl (by omega)))
        exact ⟨(loc2 4 (by decide)).trans l4,loc2 5 (by decide)⟩
end NANO.C.Proofs.Inflate.Dyn
