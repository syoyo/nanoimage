import NANO.C.Proofs.NiGifCollect
import NANO.C.Proofs.NiGifDecodeLoops

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
namespace NANO.C.Proofs
open NANO.C

namespace Collect

def ret (k : Nat) : Outcome := .ret (some (.int i32 k))

-- Falling through the loop reaches the trailing return 12.
def Runs (s : State) (loop : Stmt) (k : Nat) (m : Mem) : Prop :=
  ∃ o t, ExS Gen.prog s loop o t ∧ t.mem = m ∧
    (o = ret k ∨ (o = .normal ∧ k = 12))

theorem finish {s loop k m} (h : Runs s loop k m) :
    ∃ t, ExS Gen.prog s (.seq loop (.ret (some (.const (.int i32 12))))) (ret k) t ∧
      t.mem = m := by
  obtain ⟨o,t,he,hm,ho⟩ := h
  rcases ho with rfl | ⟨rfl,rfl⟩
  · exact ⟨_, ExS.seq_ret he, hm⟩
  · exact ⟨_, ExS.seq he (ExS.ret (EvE.const _)), hm⟩

theorem nextIter {s t body k m} (step : ExS Gen.prog s body .normal t)
    (h : Runs t (.loop body .skip) k m) : Runs s (.loop body .skip) k m := by
  obtain ⟨o,u,he,hm,ho⟩ := h
  exact ⟨_,_, ExS.loop_next step (Or.inl rfl) ExS.skip he, hm, ho⟩

theorem read {s : State} {b off : Nat} {d : List UInt8} (hm : s.mem b = some d)
    (h0 : s.locals 0 = some (.ptr b 0)) (h2 : s.locals 2 = some (.int u64 off))
    (ho : off < d.length) :
    EvE Gen.prog s (.load (.int u8) (.index (.var 0) (.var 2) 1))
      (.int u8 (byteAt d off)) := by
  refine EvE.load ?_ (gif_load_u8 _ _ _ _ _ hm ho rfl)
  refine EvE.index (EvE.var h0) (EvE.var h2) ?_
  change ptrAddN s.mem (.ptr b 0) (off * 1) = .ok (.ptr b off)
  simpa using ptrAddN_ok hm (by omega : 0 + off * 1 ≤ d.length)

theorem advance {s : State} {off : Nat} (h2 : s.locals 2 = some (.int u64 off))
    (h : off + 1 < 2^64) :
    EvE Gen.prog s (.cast u64 (.bin .add (some u64) (.cast u64 (.var 2))
      (.cast u64 (.cast u64 (.const (.int u32 1)))))) (.int u64 (off+1)) :=
  EvE.cast (EvE.bin (EvE.cast (EvE.var h2) (gif_cast_u64_u64 _ (by omega)))
    (EvE.cast (EvE.cast (EvE.const _) (u32_u64_cast 1 (by decide)))
      (gif_cast_u64_u64 1 (by decide))) (bin_u64_add _ _ h)) (gif_cast_u64_u64 _ h)

theorem plusN {s : State} {i j x n : Nat} (hx : s.locals i = some (.int u64 x))
    (hn : s.locals j = some (.int u8 n)) (hb : n < 256) (h : x+n < 2^64) :
    EvE Gen.prog s (.cast u64 (.bin .add (some u64) (.cast u64 (.var i))
      (.cast u64 (.cast u64 (.var j))))) (.int u64 (x+n)) :=
  EvE.cast (EvE.bin (EvE.cast (EvE.var hx) (gif_cast_u64_u64 _ (by omega)))
    (EvE.cast (EvE.cast (EvE.var hn) (gif_cast_u8_u64 _ hb))
      (gif_cast_u64_u64 _ (by omega))) (bin_u64_add _ _ h)) (gif_cast_u64_u64 _ h)

theorem writeSize {s : State} {p i j v : Nat} {blk : List UInt8}
    (hp : s.locals i = some (.ptr p 0)) (hv : s.locals j = some (.int u64 v))
    (hm : s.mem p = some blk) (hl : blk.length = 8) (hr : s.ro = false) (hb : v < 2^64) :
    ExS Gen.prog s (.store (.int u64) (.var i) (.var j)) .normal
      {s with mem := s.mem.upd p (encodeLE 8 v)} := by
  refine ExS.store (EvE.var hp) (EvE.var hv) hr ?_
  simpa [List.drop_eq_nil_of_le (show 0+8 ≥ blk.length by omega)] using
    gif_store_u64 _ _ _ hm 0 v (by omega) hb

def sizePost (s : State) (p total : Nat) (result : Except Nat (List UInt8 × Nat)) : Prop :=
  match result with
  | .error e => Runs s Gen.ni_gif_collect_size_loop0 e s.mem
  | .ok (xs, _) => Runs s Gen.ni_gif_collect_size_loop0 0 (s.mem.upd p (encodeLE 8 (total + xs.length)))

theorem sizeLoop (fuel : Nat) (d : List UInt8) (s : State) (b p off total : Nat)
    (blk : List UInt8) (hd : s.mem b = some d) (hp : s.mem p = some blk)
    (hl : blk.length = 8) (hr : s.ro = false)
    (h0 : s.locals 0 = some (.ptr b 0)) (h1 : s.locals 1 = some (.int u64 d.length))
    (h2 : s.locals 2 = some (.int u64 off)) (h3 : s.locals 3 = some (.ptr p 0))
    (h4 : s.locals 4 = some (.int u64 total))
    (ht : total ≤ off) (hs : d.length < 2^64) (hf : d.length ≤ off + fuel) :
    sizePost s p total (gifCollectSubblocks fuel d d.length off) := by
  induction fuel generalizing s off total
  all_goals
    by_cases ho : off < d.length
    case neg =>
      have hc := EvE.bin (p := Gen.prog) (s := s) (EvE.var h2) (EvE.var h1) (bin_u64_lt _ _)
      simp only [decide_eq_false ho] at hc
      simp only [gifCollectSubblocks, ho, ite_false, sizePost]
      exact ⟨_,_,ExS.loop_brk (ExS.ite hc (truthy_boolVal false) ExS.brk),rfl,Or.inr ⟨rfl,rfl⟩⟩
    try omega
  · rename_i fuel ih
    have hc := EvE.bin (p := Gen.prog) (s := s) (EvE.var h2) (EvE.var h1) (bin_u64_lt _ _)
    simp only [decide_eq_true ho] at hc
    let n := byteAt d off
    have hn : n < 256 := byteAt_lt d off
    let a := {s with locals := s.locals.upd 5 (.int u8 n)}
    let t := {a with locals := a.locals.upd 2 (.int u64 (off+1))}
    have ha := ExS.set (i := 5) (read hd h0 h2 ho)
    have ht2 : a.locals 2 = some (.int u64 off) := h2
    have hb := ExS.set (i := 2) (advance (s := a) ht2 (by omega))
    have tn : t.locals 5 = some (.int u8 n) := rfl
    have hz := EvE.bin (p := Gen.prog) (s := t)
      (EvE.cast (EvE.var tn) (gif_cast_u8_u32 _ hn)) (EvE.const _) (bin_u32_eq n 0)
    rw [gifCollectSubblocks, ite_eq_left ho]
    by_cases he : n = 0
    · rw [ite_eq_left he]
      rw [decide_eq_true he] at hz
      have hw := writeSize (s := t) (i := 3) (j := 4) h3 h4 hp hl hr (by omega)
      exact ⟨_,_,ExS.loop_ret (ExS.ite hc (truthy_boolVal true)
        (ExS.seq ha (ExS.seq hb (ExS.seq_ret (ExS.ite hz (truthy_boolVal true)
          (ExS.seq hw (ExS.ret (EvE.const _)))))))),rfl,Or.inl rfl⟩
    rw [ite_eq_right he]
    rw [decide_eq_false he] at hz
    have hg := EvE.bin (p := Gen.prog) (s := t)
      (EvE.cast (EvE.var tn) (gif_cast_u8_u64 _ hn))
      (EvE.bin (EvE.var (i := 1) h1) (EvE.var (i := 2) rfl) (bin_u64_sub d.length (off+1) ho))
      (bin_u64_gt _ _)
    by_cases hg' : off+1+n ≤ d.length
    case neg =>
      rw [ite_eq_right hg']
      rw [decide_eq_true (show n > d.length - (off+1) by omega)] at hg
      exact ⟨_,_,ExS.loop_ret (ExS.ite hc (truthy_boolVal true)
        (ExS.seq ha (ExS.seq hb (ExS.seq (ExS.ite hz (truthy_boolVal false) ExS.skip)
          (ExS.seq_ret (ExS.ite hg (truthy_boolVal true) (ExS.ret (EvE.const _)))))))),rfl,Or.inl rfl⟩
    rw [ite_eq_left hg']
    rw [decide_eq_false (show ¬n > d.length - (off+1) by omega)] at hg
    let u := {t with locals := t.locals.upd 4 (.int u64 (total+n))}
    let v := {u with locals := u.locals.upd 2 (.int u64 (off+1+n))}
    have add := ExS.set (i := 4) (plusN (s := t) (i := 4) h4 tn hn (by omega))
    have adv := ExS.set (i := 2) (plusN (s := u) (i := 2) (j := 5) (x := off+1) rfl rfl hn (by omega))
    have recStep := ih v (off+1+n) (total+n) hd hp hr h0 h1 rfl h3 rfl (by omega) (by omega)
    have step : ∀ k m, Runs v Gen.ni_gif_collect_size_loop0 k m →
        Runs s Gen.ni_gif_collect_size_loop0 k m := by
      intro k m h
      exact nextIter (ExS.ite hc (truthy_boolVal true) (ExS.seq ha (ExS.seq hb
        (ExS.seq (ExS.ite hz (truthy_boolVal false) ExS.skip)
          (ExS.seq (ExS.ite hg (truthy_boolVal false) ExS.skip) (ExS.seq add adv)))))) h
    change sizePost v p (total+n) (gifCollectSubblocks fuel d d.length (off+1+byteAt d off)) at recStep
    cases hres : gifCollectSubblocks fuel d d.length (off+1+byteAt d off) with
    | error e => rw [hres] at recStep; exact step _ _ recStep
    | ok pair =>
      obtain ⟨xs,stop⟩ := pair
      rw [hres] at recStep
      simp only [sizePost, List.length_append, List.length_take, List.length_drop,
        Nat.min_eq_left (show byteAt d off ≤ d.length - (off+1) by unfold n at hg'; omega),
        ← Nat.add_assoc]
      exact step _ _ recStep

def sizeEntry (m : Mem) (b p len off : Nat) : State :=
  ⟨frameLocals Gen.ni_gif_collect_size.params
    [.ptr b 0, .int u64 len, .int u64 off, .ptr p 0], m, false⟩

theorem sizeExec (m : Mem) (b p off : Nat) (d blk : List UInt8)
    (hd : m b = some d) (hp : m p = some blk) (hl : blk.length = 8)
    (hs : d.length < 2^64) (ho : off < 2^64) :
    ∃ t, ExS Gen.prog (sizeEntry m b p d.length off) Gen.ni_gif_collect_size.body
      (ret (match gifCollectSubblocks d.length d d.length off with
            | .ok _ => 0 | .error e => e)) t ∧
      t.mem = match gifCollectSubblocks d.length d d.length off with
        | .ok (xs, _) => m.upd p (encodeLE 8 xs.length)
        | .error _ => m := by
  let s := sizeEntry m b p d.length off
  let a := {s with locals := s.locals.upd 4 (.int u64 0)}
  have start := ExS.set (p := Gen.prog) (s := s) (i := 4)
    (EvE.cast (EvE.const _) (u32_u64_cast 0 (by decide)))
  have h := sizeLoop d.length d a b p off 0 blk hd hp hl rfl rfl rfl rfl rfl rfl
    (Nat.zero_le _) hs (by omega)
  cases he : gifCollectSubblocks d.length d d.length off with
  | error e =>
    rw [he] at h
    obtain ⟨t,ht,hm⟩ := finish (k := e) (m := m) (s := a) (loop := Gen.ni_gif_collect_size_loop0) h
    exact ⟨_,ExS.seq start ht,hm⟩
  | ok pair =>
    obtain ⟨xs,stop⟩ := pair
    rw [he] at h
    simp only [sizePost, Nat.zero_add] at h
    obtain ⟨t,ht,hm⟩ := finish h
    exact ⟨_,ExS.seq start ht,hm⟩

def copied (pre d dst : List UInt8) (off i : Nat) :=
  pre ++ (d.drop off).take i ++ dst.drop (pre.length + i)

theorem copyByte (m : Mem) (o : Nat) (pre d dst : List UInt8) (off i : Nat)
    (hi : off+i < d.length) (hc : pre.length+i < dst.length) :
    store (m.upd o (copied pre d dst off i)) (.int u8) (.ptr o (pre.length+i))
      (.int u8 (byteAt d (off+i))) =
      .ok (m.upd o (copied pre d dst off (i+1))) := by
  have h : i < (d.drop off).length := by simp; omega
  have hl : (pre ++ (d.drop off).take i).length = pre.length + i := by
    rw [List.length_append,List.length_take,Nat.min_eq_left (Nat.le_of_lt h)]
  have hb : pre.length+i < (copied pre d dst off i).length := by
    unfold copied
    rw [List.length_append,hl,List.length_drop]
    omega
  rw [gif_store_u8_set _ _ _ (Mem.upd_same _ _ _) _ _ hb (byteAt_lt _ _), Mem.upd_upd]
  unfold copied
  rw [List.set_append_right _ _ (Nat.le_of_eq hl),hl,Nat.sub_self,List.take_succ_eq_append_getElem h]
  rw [List.drop_eq_getElem_cons hc]
  simp [byteAt, List.getD, List.getElem?_eq_getElem hi, Nat.add_assoc]

theorem inner (m : Mem) (b o : Nat) (d pre dst : List UInt8) (off n cap i : Nat)
    (s : State) (hbo : b ≠ o) (hd : m b = some d)
    (hm : s.mem = m.upd o (copied pre d dst off i)) (hr : s.ro = false)
    (h0 : s.locals 0 = some (.ptr b 0)) (h2 : s.locals 2 = some (.int u64 off))
    (h3 : s.locals 3 = some (.ptr o 0)) (h4 : s.locals 4 = some (.int u64 cap))
    (h6 : s.locals 6 = some (.int u64 (pre.length+i)))
    (h7 : s.locals 7 = some (.int u8 n)) (h8 : s.locals 8 = some (.int u64 i))
    (hs : d.length < 2^64) (hc : cap < 2^64) (hc' : cap ≤ dst.length)
    (hb : n < 256) (hn : off+n ≤ d.length) (ht : pre.length+n ≤ cap) (hi : i ≤ n) :
    ∃ t, ExS Gen.prog s Gen.ni_gif_collect_loop0 .normal t ∧
      t.mem = m.upd o (copied pre d dst off n) ∧ t.ro = false ∧
      t.locals 6 = some (.int u64 (pre.length+n)) ∧
      ∀ j, j ≠ 6 → j ≠ 8 → t.locals j = s.locals j := by
  have test := EvE.bin (p := Gen.prog) (s := s) (EvE.var h8)
    (EvE.cast (EvE.var h7) (gif_cast_u8_u64 _ hb)) (bin_u64_lt _ _)
  by_cases hi' : i < n
  case neg =>
    rw [decide_eq_false hi'] at test
    have : i = n := by omega
    subst i
    exact ⟨s,ExS.loop_brk (ExS.ite test (truthy_boolVal false) ExS.brk),hm,hr,h6,
      fun _ _ _ => rfl⟩
  rw [decide_eq_true hi'] at test
  have guardE := EvE.bin (p := Gen.prog) (s := s) (EvE.var h6) (EvE.var h4)
    (bin_u64_ge_false _ _ (by omega))
  have md : s.mem b = some d := by rw [hm,Mem.upd_ne _ _ hbo,hd]
  have mo : s.mem o = some (copied pre d dst off i) := by rw [hm,Mem.upd_same]
  have hlen : (copied pre d dst off i).length = dst.length := by
    simp only [copied,List.length_append,List.length_take,List.length_drop]
    omega
  have addr : EvE Gen.prog s (.index (.var 3) (.var 6) 1) (.ptr o (pre.length+i)) := by
    refine EvE.index (EvE.var h3) (EvE.var h6) ?_
    change ptrAddN s.mem (.ptr o 0) ((pre.length+i)*1) = .ok (.ptr o (pre.length+i))
    simpa using ptrAddN_ok mo (by omega : 0+(pre.length+i)*1 ≤ (copied pre d dst off i).length)
  have src : EvE Gen.prog s (.index (.var 0) (.bin .add (some u64) (.var 2) (.var 8)) 1)
      (.ptr b (off+i)) := by
    refine EvE.index (EvE.var h0) (EvE.bin (EvE.var h2) (EvE.var h8)
      (bin_u64_add _ _ (by omega))) ?_
    change ptrAddN s.mem (.ptr b 0) ((off+i)*1) = .ok (.ptr b (off+i))
    simpa using ptrAddN_ok md (by omega : 0+(off+i)*1 ≤ d.length)
  have val := EvE.load src (gif_load_u8 _ _ _ _ _ md (by omega) rfl)
  let a := {s with mem := m.upd o (copied pre d dst off (i+1))}
  have wr := ExS.store (ty := .int u8) (m' := a.mem) addr val hr
    (by rw [hm]; exact copyByte m o pre d dst off i (by omega) (by omega))
  let u := {a with locals := a.locals.upd 6 (.int u64 (pre.length+i+1))}
  let v := {u with locals := u.locals.upd 8 (.int u64 (i+1))}
  have inc := ExS.set (p := Gen.prog) (s := a) (i := 6)
    (EvE.cast (EvE.bin (EvE.cast (EvE.var (i := 6) h6) (gif_cast_u64_u64 _ (by omega)))
      (EvE.cast (EvE.cast (EvE.const _) (u32_u64_cast 1 (by decide)))
        (gif_cast_u64_u64 _ (by decide))) (bin_u64_add _ _ (by omega)))
      (gif_cast_u64_u64 _ (by omega)))
  have step := ExS.set (p := Gen.prog) (s := u) (i := 8)
    (EvE.cast (EvE.bin (EvE.cast (EvE.var (i := 8) h8) (gif_cast_u64_u64 _ (by omega)))
      (EvE.const (.int u64 1)) (bin_u64_add _ _ (by omega))) (gif_cast_u64_u64 _ (by omega)))
  obtain ⟨t,he,htm,htr,ht6,keep⟩ := inner m b o d pre dst off n cap (i+1) v hbo hd
    rfl hr h0 h2 h3 h4 rfl h7 rfl hs hc hc' hb hn ht (by omega)
  refine ⟨t, ExS.loop_next (ExS.ite test (truthy_boolVal true)
    (ExS.seq (ExS.ite guardE (truthy_boolVal false) ExS.skip)
      (ExS.seq wr inc))) (Or.inl rfl) step he, htm,htr,ht6,?_⟩
  intro j h6' h8'
  rw [keep j h6' h8']
  simp [v,u,a,h6',h8']
termination_by n-i
decreasing_by omega

/-- Block-at-a-time specification. Failure preserves the completed prefix.
    The current block is never partially written. -/
def copySpec (d : List UInt8) (cap : Nat) : Nat → Nat → List UInt8 → Nat × List UInt8
  | 0, _, pre => (12, pre)
  | fuel+1, off, pre =>
    if off < d.length then
      let n := byteAt d off
      if n = 0 then (0, pre)
      else if off + 1 + n ≤ d.length then
        if pre.length + n ≤ cap then
          copySpec d cap fuel (off+1+n) (pre ++ (d.drop (off+1)).take n)
        else (17, pre)
      else (12, pre)
    else (12, pre)

def patched (m : Mem) (o : Nat) (dst pre : List UInt8) :=
  m.upd o (pre ++ dst.drop pre.length)

def resultMem (m : Mem) (o p : Nat) (dst : List UInt8) (r : Nat × List UInt8) :=
  let out := patched m o dst r.2
  if r.1 = 0 then out.upd p (encodeLE 8 r.2.length) else out

theorem copyLoop (fuel : Nat) (d dst : List UInt8) (m : Mem) (b o p cap : Nat)
    (blk : List UInt8) (hd : m b = some d) (hp : m p = some blk) (hl : blk.length = 8)
    (hbo : b ≠ o) (hpo : p ≠ o) (hs : d.length < 2^64) (hc : cap < 2^64)
    (hc' : cap ≤ dst.length)
    (s : State) (off : Nat) (pre : List UInt8) (hm : s.mem = patched m o dst pre)
    (hr : s.ro = false)
    (h0 : s.locals 0 = some (.ptr b 0)) (h1 : s.locals 1 = some (.int u64 d.length))
    (h2 : s.locals 2 = some (.int u64 off)) (h3 : s.locals 3 = some (.ptr o 0))
    (h4 : s.locals 4 = some (.int u64 cap)) (h5 : s.locals 5 = some (.ptr p 0))
    (h6 : s.locals 6 = some (.int u64 pre.length))
    (ht : pre.length ≤ cap) (hf : d.length ≤ off + fuel) :
    Runs s Gen.ni_gif_collect_loop1 (copySpec d cap fuel off pre).1
      (resultMem m o p dst (copySpec d cap fuel off pre)) := by
  induction fuel generalizing s off pre
  all_goals
    by_cases ho : off < d.length
    case neg =>
      have test := EvE.bin (p := Gen.prog) (s := s) (EvE.var h2) (EvE.var h1) (bin_u64_lt _ _)
      simp only [decide_eq_false ho] at test
      simp only [copySpec, ho, ite_false]
      exact ⟨_,_,ExS.loop_brk (ExS.ite test (truthy_boolVal false) ExS.brk),hm,Or.inr ⟨rfl,rfl⟩⟩
    try omega
  · rename_i fuel ih
    have test := EvE.bin (p := Gen.prog) (s := s) (EvE.var h2) (EvE.var h1) (bin_u64_lt _ _)
    simp only [decide_eq_true ho] at test
    let n := byteAt d off
    have hn : n < 256 := byteAt_lt d off
    let a := {s with locals := s.locals.upd 7 (.int u8 n)}
    let t := {a with locals := a.locals.upd 2 (.int u64 (off+1))}
    have md : s.mem b = some d := by rw [hm,patched,Mem.upd_ne _ _ hbo,hd]
    have mp : s.mem p = some blk := by rw [hm,patched,Mem.upd_ne _ _ hpo,hp]
    have ha := ExS.set (i := 7) (read md h0 h2 ho)
    have hb := ExS.set (i := 2) (advance (s := a) h2 (by omega))
    have tn : t.locals 7 = some (.int u8 n) := rfl
    have hz := EvE.bin (p := Gen.prog) (s := t)
      (EvE.cast (EvE.var tn) (gif_cast_u8_u32 _ hn)) (EvE.const _) (bin_u32_eq n 0)
    simp only [copySpec, ite_eq_left ho]
    by_cases he : n = 0
    · rw [ite_eq_left he]
      rw [decide_eq_true he] at hz
      have hw := writeSize (s := t) (i := 5) (j := 6) h5 h6 mp hl hr (by omega)
      refine ⟨_,_,ExS.loop_ret (ExS.ite test (truthy_boolVal true)
        (ExS.seq ha (ExS.seq hb (ExS.seq_ret (ExS.ite hz (truthy_boolVal true)
          (ExS.seq hw (ExS.ret (EvE.const _)))))))),?_,Or.inl rfl⟩
      change s.mem.upd p (encodeLE 8 pre.length) = _
      rw [hm]; rfl
    rw [ite_eq_right he]
    rw [decide_eq_false he] at hz
    have hg := EvE.bin (p := Gen.prog) (s := t)
      (EvE.cast (EvE.var tn) (gif_cast_u8_u64 _ hn))
      (EvE.bin (EvE.var (i := 1) h1) (EvE.var (i := 2) rfl) (bin_u64_sub d.length (off+1) ho))
      (bin_u64_gt _ _)
    by_cases hg' : off+1+n ≤ d.length
    case neg =>
      rw [ite_eq_right hg']
      rw [decide_eq_true (show n > d.length - (off+1) by omega)] at hg
      exact ⟨_,_,ExS.loop_ret (ExS.ite test (truthy_boolVal true)
        (ExS.seq ha (ExS.seq hb (ExS.seq (ExS.ite hz (truthy_boolVal false) ExS.skip)
          (ExS.seq_ret (ExS.ite hg (truthy_boolVal true) (ExS.ret (EvE.const _)))))))),hm,Or.inl rfl⟩
    rw [ite_eq_left hg']
    rw [decide_eq_false (show ¬n > d.length - (off+1) by omega)] at hg
    have space := EvE.bin (p := Gen.prog) (s := t)
      (EvE.bin (EvE.var (i := 4) h4) (EvE.var (i := 6) h6) (bin_u64_sub _ _ ht))
      (EvE.cast (EvE.var tn) (gif_cast_u8_u64 _ hn)) (bin_u64_lt _ _)
    by_cases fits : pre.length+n ≤ cap
    case neg =>
      rw [ite_eq_right fits]
      rw [decide_eq_true (show cap - pre.length < n by omega)] at space
      exact ⟨_,_,ExS.loop_ret (ExS.ite test (truthy_boolVal true)
        (ExS.seq ha (ExS.seq hb (ExS.seq (ExS.ite hz (truthy_boolVal false) ExS.skip)
          (ExS.seq (ExS.ite hg (truthy_boolVal false) ExS.skip)
            (ExS.seq_ret (ExS.ite space (truthy_boolVal true) (ExS.ret (EvE.const _))))))))),hm,Or.inl rfl⟩
    rw [ite_eq_left fits]
    rw [decide_eq_false (show ¬cap - pre.length < n by omega)] at space
    let u := {t with locals := t.locals.upd 8 (.int u64 0)}
    have init := ExS.set (s := t) (p := Gen.prog) (i := 8)
      (EvE.cast (EvE.const _) (u32_u64_cast 0 (by decide)))
    have mu : u.mem = m.upd o (copied pre d dst (off+1) 0) := by
      simpa [copied,patched,u,t,a] using hm
    obtain ⟨v,hv,mv,rv,v6,keep⟩ := inner m b o d pre dst (off+1) n cap 0 u hbo hd
      mu hr h0 rfl h3 h4 h6 tn rfl hs hc hc' hn hg' fits (Nat.zero_le _)
    have v2 : v.locals 2 = some (.int u64 (off+1)) := keep 2 (by decide) (by decide)
    have v7 : v.locals 7 = some (.int u8 n) := keep 7 (by decide) (by decide)
    have adv := ExS.set (i := 2) (plusN (s := v) v2 v7 hn (by omega))
    let w := {v with locals := v.locals.upd 2 (.int u64 (off+1+n))}
    let xs := pre ++ (d.drop (off+1)).take n
    have hx : xs.length = pre.length+n := by
      rw [show xs = _ from rfl, List.length_append,List.length_take,List.length_drop,
        Nat.min_eq_left (by omega)]
    have mw : w.mem = patched m o dst xs := by
      unfold patched
      rw [hx]
      exact mv
    have cont := ih w (off+1+n) xs mw rv
      ((keep 0 (by decide) (by decide)).trans h0)
      ((keep 1 (by decide) (by decide)).trans h1) rfl
      ((keep 3 (by decide) (by decide)).trans h3)
      ((keep 4 (by decide) (by decide)).trans h4)
      ((keep 5 (by decide) (by decide)).trans h5)
      (by rw [hx]; exact v6) (by omega) (by omega)
    exact nextIter (ExS.ite test (truthy_boolVal true) (ExS.seq ha (ExS.seq hb
      (ExS.seq (ExS.ite hz (truthy_boolVal false) ExS.skip)
        (ExS.seq (ExS.ite hg (truthy_boolVal false) ExS.skip)
          (ExS.seq (ExS.ite space (truthy_boolVal false) ExS.skip)
            (ExS.seq (ExS.seq init hv) adv))))))) cont

def copyEntry (m : Mem) (b o p len off cap : Nat) : State :=
  ⟨frameLocals Gen.ni_gif_collect.params
    [.ptr b 0, .int u64 len, .int u64 off, .ptr o 0, .int u64 cap, .ptr p 0], m, false⟩

theorem copyExec (m : Mem) (b o p off cap : Nat) (d dst blk : List UInt8)
    (hd : m b = some d) (ho : m o = some dst) (hp : m p = some blk) (hl : blk.length = 8)
    (hbo : b ≠ o) (hpo : p ≠ o) (hs : d.length < 2^64) (hc : cap < 2^64)
    (hc' : cap ≤ dst.length) (hoff : off < 2^64) :
    ∃ t, ExS Gen.prog (copyEntry m b o p d.length off cap) Gen.ni_gif_collect.body
      (ret (copySpec d cap d.length off []).1) t ∧
      t.mem = resultMem m o p dst (copySpec d cap d.length off []) := by
  let s := copyEntry m b o p d.length off cap
  let a := {s with locals := s.locals.upd 6 (.int u64 0)}
  have start := ExS.set (p := Gen.prog) (s := s) (i := 6)
    (EvE.cast (EvE.const _) (u32_u64_cast 0 (by decide)))
  have hm : a.mem = patched m o dst [] := by
    change m = m.upd o dst
    funext j
    by_cases h : j = o
    · subst j; rw [Mem.upd_same,ho]
    · rw [Mem.upd_ne _ _ h]
  have h := copyLoop d.length d dst m b o p cap blk hd hp hl hbo hpo hs hc hc'
    a off [] hm rfl rfl rfl rfl rfl rfl rfl rfl (Nat.zero_le _) (by omega)
  obtain ⟨t,ht,mt⟩ := finish h
  exact ⟨_,ExS.seq start ht,mt⟩

theorem copySpec_ok (d : List UInt8) (cap fuel off : Nat) (pre xs : List UInt8) (stop : Nat)
    (hp : pre.length ≤ cap)
    (h : gifCollectSubblocks fuel d d.length off = .ok (xs,stop)) :
    if pre.length + xs.length ≤ cap then copySpec d cap fuel off pre = (0,pre ++ xs)
    else (copySpec d cap fuel off pre).1 = 17 := by
  induction fuel generalizing off pre xs with
  | zero => simp [gifCollectSubblocks] at h
  | succ fuel ih =>
    rw [gifCollectSubblocks] at h
    split at h
    case isFalse => contradiction
    case isTrue ho =>
      simp only [copySpec,ite_eq_left ho]
      split at h
      case isTrue hz =>
        cases h
        simp [hz]
        exact hp
      case isFalse hz =>
        rw [ite_eq_right hz]
        split at h
        case isFalse => contradiction
        case isTrue hn =>
          rw [ite_eq_left hn]
          cases he : gifCollectSubblocks fuel d d.length (off+1+byteAt d off) with
          | error e => simp [he] at h
          | ok pair =>
            obtain ⟨ys,endOff⟩ := pair
            rw [he] at h
            cases h
            have hl : ((d.drop (off+1)).take (byteAt d off)).length = byteAt d off := by
              rw [List.length_take,List.length_drop,Nat.min_eq_left (by omega)]
            simp only [List.length_append,hl,Nat.add_assoc]
            by_cases fits : pre.length + byteAt d off ≤ cap
            · rw [ite_eq_left fits]
              have recStep := ih _ (pre ++ (d.drop (off+1)).take (byteAt d off)) _
                (by rw [List.length_append,hl]; exact fits) he
              simpa only [List.length_append,hl,Nat.add_assoc,List.append_assoc] using recStep
            · rw [ite_eq_right fits, ite_eq_right (by omega)]

/-- When the destination can hold all remaining input bytes, a malformed
    stream reaches its truncation error before capacity can be exhausted. -/
theorem copySpec_truncated (d : List UInt8) (cap fuel off : Nat) (pre : List UInt8)
    (space : pre.length + (d.length - off) ≤ cap)
    (h : gifCollectSubblocks fuel d d.length off = .error 12) :
    (copySpec d cap fuel off pre).1 = 12 := by
  induction fuel generalizing off pre with
  | zero => rfl
  | succ fuel ih =>
    rw [gifCollectSubblocks] at h
    by_cases ho : off < d.length
    case neg => simp [copySpec,ho]
    by_cases hz : byteAt d off = 0
    · simp [ho,hz] at h
    by_cases hn : off+1+byteAt d off ≤ d.length
    case neg => simp [copySpec,ho,hz,hn]
    have fits : pre.length + byteAt d off ≤ cap := by omega
    simp only [copySpec,ite_eq_left ho,ite_eq_right hz,ite_eq_left hn,ite_eq_left fits]
    apply ih
    · simp only [List.length_append,List.length_take,List.length_drop]
      omega
    · simp only [ite_eq_left ho,ite_eq_right hz,ite_eq_left hn] at h
      cases he : gifCollectSubblocks fuel d d.length (off+1+byteAt d off) with
      | error e => simp [he] at h; rw [h]
      | ok pair => simp [he] at h

end Collect
end NANO.C.Proofs
