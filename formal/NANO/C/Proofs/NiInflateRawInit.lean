import NANO.C.Proofs.NiInflateRawLoop
namespace NANO.C.Proofs.Inflate.Raw
open NANO NANO.C
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000

theorem encodeAfterDecode (b : Block) : encodeLE b.length (decodeLE b) = b := by
  induction b with
  | nil => rfl
  | cons x xs ih =>
    have := x.toNat_lt
    rw [List.length_cons,decodeLE,encodeLE,show (x.toNat + 256*decodeLE xs)%256 = x.toNat by omega,
      show (x.toNat + 256*decodeLE xs)/256 = decodeLE xs by omega,ih]
    simp

def fieldAt (b : Block) (o n : Nat) := decodeLE ((b.drop o).take n)

theorem first (b : Block) (o n : Nat) (h : o+n ≤ b.length) :
    b.drop o = encodeLE n (fieldAt b o n) ++ b.drop (o+n) := by
  have len : ((b.drop o).take n).length = n := by simp; omega
  have eq := encodeAfterDecode ((b.drop o).take n)
  rw [len] at eq
  rw [fieldAt,eq,← List.drop_drop,List.take_append_drop]

def initial (b out : Block) : Cur :=
  ⟨⟨⟨0,0,0⟩,fieldAt b 4 4,fieldAt b 8 4,[],out⟩,b.drop 32⟩

def entry (q : Ctx) := streamState q.m q.db q.pre.length q.d.length q.ob q.cap q.word q.sb

theorem init (q : Ctx) (b out : Block) (ms : q.m q.sb = some b) (sz : b.length = 1088)
    (mo : q.m q.ob = some out) (cap : out.length = q.cap) :
    ∃ t, Frame q t (initial b out) ∧ t.locals 7 = some (.int i32 0) ∧
      ∀ r u, ExS Gen.prog t (Build.suffix 5 Gen.ni_inflate_raw.body) r u →
        ExS Gen.prog (entry q) Gen.ni_inflate_raw.body r u := by
  let v := fieldAt b 4 4
  let z := fieldAt b 8 4
  let cnt := fieldAt b 12 4
  let pos := fieldAt b 16 8
  let tail := encodeLE 8 (fieldAt b 24 8) ++ b.drop 32
  let a := Build.setL (entry q) 7 (.int i32 0)
  let x := {a with mem := q.m.upd q.sb (scratch 0 v z cnt pos tail)}
  let y := {x with mem := x.mem.upd q.sb (scratch 0 v z 0 pos tail)}
  let w := {y with mem := y.mem.upd q.sb (scratch 0 v z 0 0 tail)}
  let t := {w with mem := w.mem.upd q.sb (initial b out).b}
  have l (s : State) (ls : s.locals 5 = some (.ptr q.sb 0)) (r : Block)
      (m : s.mem q.sb = some r) (i : Nat) (h : i ≤ r.length) :
      EvE Gen.prog s (.field (.var 5) i) (.ptr q.sb i) := by
    simpa using (EvE.field (p := Gen.prog) (s := s) (off := i) (EvE.var ls) (ptrAddN_ok m (by omega)))
  have mx : x.mem q.sb = some (scratch 0 v z cnt pos tail) := Mem.upd_same ..
  have my : y.mem q.sb = some (scratch 0 v z 0 pos tail) := Mem.upd_same ..
  have mw : w.mem q.sb = some (scratch 0 v z 0 0 tail) := Mem.upd_same ..
  have keep (j : Nat) (ne : j ≠ q.sb) : t.mem j = q.m j := by
    simp only [t,w,y,x,Mem.upd_ne _ _ ne]
  refine ⟨t,⟨⟨Mem.upd_same ..,(keep _ q.os).trans mo,fun j h _ => keep j h,
    ⟨Nat.zero_le _,by simp [initial],by simp [initial]⟩,by simp [initial,sz],by simp [initial,cap]⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,?_⟩
  intro r u body
  have tl : tail.length = 1064 := by simp [tail,encodeLE_length,sz]
  refine ExS.seq (s1 := a) (ExS.set (EvE.const _))
    (ExS.seq (s1 := x) (ExS.store (l a rfl b ms 0 (by omega)) (EvE.const _) rfl ?_)
      (ExS.seq (s1 := y) (ExS.store (l x rfl _ mx 12 (by simp; omega)) (EvE.const _) rfl ?_)
        (ExS.seq (s1 := w) (ExS.store (l y rfl _ my 16 (by simp; omega))
          (EvE.cast (EvE.const _) (u32_u64_cast 0 (by decide))) rfl ?_)
          (ExS.seq (ExS.store (l w rfl _ mw 24 (by simp)) (EvE.cast (EvE.const _) (u32_u64_cast 0 (by decide))) rfl ?_) body))))
  · rw [st32 (m := a.mem) ms 0 0 (by omega)]
    have eq : b.drop 4 = encodeLE 4 v ++ encodeLE 4 z ++ encodeLE 4 cnt ++ encodeLE 8 pos ++ tail := by
      rw [first b 4 4 (by omega),first b 8 4 (by omega),first b 12 4 (by omega),
        first b 16 8 (by omega),first b 24 8 (by omega)]
      simp only [List.append_assoc]
      rfl
    rw [eq]; rfl
  · rw [st32 mx 12 0 (by simp; omega)]; rfl
  · rw [gif_store_u64 _ _ _ my 16 0 (by simp) (by decide)]; rfl
  · rw [gif_store_u64 _ _ _ mw 24 0 (by simp [tl]) (by decide)]; rfl
end NANO.C.Proofs.Inflate.Raw
