import NANO.C.Proofs.NiInfo

namespace NANO.C.Proofs.Info
open NANO NANO.C
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def Refines (k : Format) (m : Mem) (bd n ip o scratch : Nat) (verdict : Except Nat Values) :=
  ∃ u code, ExS Gen.prog (start k m bd n ip o scratch) (entry k).body
    (.ret (some (.int i32 code))) u ∧
    match verdict with
    | .error e => code = e
    | .ok v => code = 0 ∧ u.mem o = some (bytes v scratch)

theorem reject {k : Format} {m : Mem} {bd n ip o scratch e : Nat}
    {t : State} (ne : ip ≠ o) (pos : 0 < e) (small : e < 2^31)
    (run : ExS Gen.prog
      ⟨frameLocals (header k).params [.ptr bd 0,.int u64 n,.ptr ip 0],m,false⟩
      (header k).body (.ret (some (.int i32 e))) t) :
    Refines k m bd n ip o scratch (.error e) := by
  obtain ⟨u,body,_,_⟩ := execute_from_block k m bd n ip o scratch e [] t ne small run
    (fun eq => by omega)
  exact ⟨u,e,body,rfl⟩

theorem accept {k : Format} {m : Mem} {bd n ip o scratch : Nat}
    {t : State} (ne : ip ≠ o) (b : Block) (v : Values)
    (run : ExS Gen.prog
      ⟨frameLocals (header k).params [.ptr bd 0,.int u64 n,.ptr ip 0],m,false⟩
      (header k).body (.ret (some (.int i32 0))) t)
    (out : t.mem o = some (List.replicate 40 0)) (parsed : t.mem ip = some b)
    (size : minimum k ≤ b.length) (eq : fromBlock b k = v) (height : v.h ≠ 0)
    (bound : k = .jpeg → v.size < 2^64) :
    Refines k m bd n ip o scratch (.ok v) := by
  subst v
  obtain ⟨u,body,ok,_⟩ := execute_from_block k m bd n ip o scratch 0 b t ne (by decide) run
    (fun _ => ⟨out,parsed,size,height,bound⟩)
  exact ⟨u,0,body,rfl,ok rfl⟩

end NANO.C.Proofs.Info
