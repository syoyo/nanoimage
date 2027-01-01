import NANO.C.Proofs.NiGifCollectExec

namespace NANO.C.Proofs
open NANO.C

namespace Collect

def offsetExpr : Expr := .load (.int u64) (.field (.var 2) 24)
def checkCode : Stmt := .ite (.var 3) (.ret (some (.var 3))) .skip
def countCall : Stmt := .call (some 3) Gen.fid_ni_gif_collect_size
  [.var 0, .var 1, offsetExpr, .var 13]
def copyCall : Stmt := .call (some 3) Gen.fid_ni_gif_collect
  [.var 0, .var 1, offsetExpr, .var 4, .var 5, .var 13]

/-- Allocation stays external. Local 13 points to the size word, and local
    5 receives the actual measured length before the optional copy. -/
def calls : Stmt :=
  .seq countCall (.seq checkCode
    (.seq (.set 5 (.load (.int u64) (.var 13)))
      (.ite (.var 5) (.seq copyCall checkCode) .skip)))

theorem offEval (s : State) (info : Nat) (h : GifInfo)
    (hi : s.mem info = some (gifInfoBlock h)) (hl : s.locals 2 = some (.ptr info 0))
    (hb : h.dataOffset < 2^64) :
    EvE Gen.prog s offsetExpr (.int u64 h.dataOffset) := by
  refine EvE.load (EvE.field (EvE.var hl) ?_)
    (gif_load_u64 _ _ 24 _ _ hi (by simp) (gifInfoBlock_u64_24 h) hb)
  exact ptrAddN_ok hi (by simp : 0 + 24 ≤ (gifInfoBlock h).length)

theorem sameLocal {l : Locals} {i : Nat} {v : Val} (h : l i = some v) :
    l.upd i v = l := by
  funext j
  by_cases hj : j = i
  · subst j; rw [Locals.upd_same,h]
  · rw [Locals.upd_ne _ _ hj]

def after (s : State) (o p : Nat) (xs : List UInt8) : State :=
  {s with locals := s.locals.upd 5 (.int u64 xs.length), mem :=
    (s.mem.upd p (encodeLE 8 xs.length)).upd o xs}

theorem callsExec (s : State) (b info o p : Nat) (d dst blk xs : List UInt8)
    (h : GifInfo) (stop : Nat)
    (hd : s.mem b = some d) (hi : s.mem info = some (gifInfoBlock h))
    (ho : s.mem o = some dst) (hp : s.mem p = some blk)
    (hl : blk.length = 8) (hlen : dst.length = xs.length)
    (hbo : b ≠ o) (hbp : b ≠ p) (hip : info ≠ p) (hop : o ≠ p)
    (hs : d.length < 2^64) (hoff : h.dataOffset < 2^64)
    (hr : s.ro = false) (h0 : s.locals 0 = some (.ptr b 0))
    (h1 : s.locals 1 = some (.int u64 d.length)) (h2 : s.locals 2 = some (.ptr info 0))
    (h3 : s.locals 3 = some (.int i32 0)) (h4 : s.locals 4 = some (.ptr o 0))
    (h13 : s.locals 13 = some (.ptr p 0))
    (spec : gifCollectSubblocks d.length d d.length h.dataOffset = .ok (xs,stop)) :
    ExS Gen.prog s calls .normal (after s o p xs) := by
  have bounds := gifCollect_bounds _ _ _ _ _ _ spec
  have small : xs.length < 2^64 := by omega
  obtain ⟨t,ht,mt⟩ := sizeExec s.mem b p h.dataOffset d blk hd hp hl hs hoff
  rw [spec] at ht mt
  have args : EvArgs Gen.prog s [.var 0,.var 1,offsetExpr,.var 13]
      [.ptr b 0,.int u64 d.length,.int u64 h.dataOffset,.ptr p 0] :=
    EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.var h1)
      (EvArgs.cons (offEval s info h hi h2 hoff) (EvArgs.cons (EvE.var h13) EvArgs.nil)))
  let a := {s with mem := s.mem.upd p (encodeLE 8 xs.length)}
  have count : ExS Gen.prog s countCall .normal a := by
    have body : ExS Gen.prog
        ⟨frameLocals Gen.ni_gif_collect_size.params
          [.ptr b 0,.int u64 d.length,.int u64 h.dataOffset,.ptr p 0],s.mem,s.ro⟩
        Gen.ni_gif_collect_size.body (ret 0) t := by rw [hr]; exact ht
    have call := ExS.call_dst (d := 3) args
      (show Gen.prog Gen.fid_ni_gif_collect_size = some Gen.ni_gif_collect_size from rfl)
      rfl body
    rw [sameLocal h3,mt] at call
    exact call
  have len : (encodeLE 8 xs.length).length = 8 := encodeLE_length _ _
  have word : a.mem p = some (encodeLE 8 xs.length) := Mem.upd_same _ _ _
  have ld := EvE.load (p := Gen.prog) (s := a) (EvE.var (i := 13) h13)
    (gif_load_u64 _ _ 0 _ _ word (by omega) (by simp [List.take_of_length_le (Nat.le_of_eq len)]) small)
  let u := {a with locals := a.locals.upd 5 (.int u64 xs.length)}
  have u5 : u.locals 5 = some (.int u64 xs.length) := rfl
  have guard0 : ExS Gen.prog a checkCode .normal a :=
    ExS.ite (EvE.var (i := 3) h3) (bc := false) rfl ExS.skip
  refine ExS.seq count (ExS.seq guard0 (ExS.seq (ExS.set ld) ?_))
  by_cases empty : xs.length = 0
  · have same : after s o p xs = u := by
      have he : dst = xs := by
        rw [List.eq_nil_of_length_eq_zero (hlen.trans empty),List.eq_nil_of_length_eq_zero empty]
      have hu : a.mem o = some xs := by
        simp only [a,Mem.upd_ne _ _ hop,ho,he]
      have eq : a.mem.upd o xs = a.mem := by
        funext j
        by_cases hj : j = o
        · subst j; rw [Mem.upd_same,hu]
        · rw [Mem.upd_ne _ _ hj]
      unfold after
      exact congrArg (fun m => {u with mem := m}) eq
    rw [same]
    exact ExS.ite (EvE.var u5) (bc := false) (by simp [truthy,empty]) ExS.skip
  have ud : u.mem b = some d := by simp only [u,a,Mem.upd_ne _ _ hbp,hd]
  have ui : u.mem info = some (gifInfoBlock h) := by simp only [u,a,Mem.upd_ne _ _ hip,hi]
  have uo : u.mem o = some dst := by simp only [u,a,Mem.upd_ne _ _ hop,ho]
  have u3 : u.locals 3 = some (.int i32 0) := h3
  obtain ⟨v,hv,mv⟩ := copyExec u.mem b o p h.dataOffset xs.length d dst _ ud uo word len
    hbo (Ne.symm hop) hs small (Nat.le_of_eq hlen.symm) hoff
  have success := copySpec_ok d xs.length d.length h.dataOffset [] xs stop (Nat.zero_le _) spec
  simp only [List.length_nil,Nat.zero_add,Nat.le_refl,ite_true,List.nil_append] at success
  rw [success] at hv mv
  have args2 : EvArgs Gen.prog u [.var 0,.var 1,offsetExpr,.var 4,.var 5,.var 13]
      [.ptr b 0,.int u64 d.length,.int u64 h.dataOffset,.ptr o 0,.int u64 xs.length,.ptr p 0] :=
    EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.var h1) (EvArgs.cons (offEval u info h ui h2 hoff)
      (EvArgs.cons (EvE.var h4) (EvArgs.cons (EvE.var u5) (EvArgs.cons (EvE.var h13) EvArgs.nil)))))
  have copy : ExS Gen.prog u copyCall .normal (after s o p xs) := by
    have body : ExS Gen.prog
        ⟨frameLocals Gen.ni_gif_collect.params
          [.ptr b 0,.int u64 d.length,.int u64 h.dataOffset,.ptr o 0,.int u64 xs.length,.ptr p 0],
          u.mem,u.ro⟩ Gen.ni_gif_collect.body (ret 0) v := by
      rw [show u.ro = false from hr]; exact hv
    have call := ExS.call_dst (d := 3) args2
      (show Gen.prog Gen.fid_ni_gif_collect = some Gen.ni_gif_collect from rfl) rfl body
    have mem : v.mem = u.mem.upd o xs := by
      rw [mv]
      simp only [resultMem,patched,ite_true,List.drop_eq_nil_of_le (Nat.le_of_eq hlen),
        List.append_nil]
      funext j
      by_cases hj : j = p
      · subst j; rw [Mem.upd_same,Mem.upd_ne _ _ (Ne.symm hop)]; exact word.symm
      · rw [Mem.upd_ne _ _ hj]
    rw [sameLocal u3,mem] at call
    exact call
  refine ExS.ite (EvE.var u5) (bc := true) (by simp [truthy,empty]) (ExS.seq copy ?_)
  exact ExS.ite (EvE.var (i := 3) u3) (bc := false) rfl ExS.skip

end Collect
end NANO.C.Proofs
