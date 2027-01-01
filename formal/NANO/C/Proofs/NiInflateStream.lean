import NANO.C.Proofs.NiInflateRaw
namespace NANO.C.Proofs.Inflate
open NANO NANO.C
set_option maxHeartbeats 4000000
set_option maxRecDepth 9000

structure Stream where
  m : Mem
  db : Nat
  sb : Nat
  ob : Nat
  word : Nat
  d : Block
  b : Block
  out : Block
  w : Block
  md : m db = some d
  ms : m sb = some b
  sz : b.length = 1088
  mo : m ob = some out
  mw : m word = some w
  fit : 8 ≤ w.length
  size : d.length+65540 < 2^64
  room : out.length+65536 < 2^64
  ds : db ≠ sb
  dout : db ≠ ob
  os : ob ≠ sb
  ws : word ≠ sb
  wo : word ≠ ob
  dw : db ≠ word

def Stream.ctx (s : Stream) (raw : Bool) : Raw.Ctx :=
  ⟨s.m,s.db,s.sb,s.ob,s.word,if raw then [] else s.d.take 2,
    if raw then s.d else deflatePayload s.d,
    if raw then [] else (s.d.drop 2).drop (s.d.length-6),s.out.length,by
      cases raw
      · simp only [Bool.false_eq_true,ite_false,deflatePayload,List.append_assoc,List.take_append_drop,s.md]
      · simp [s.md],
    by have := s.size; cases raw <;> simp [deflatePayload] <;> omega,
    s.room,s.ds,s.dout,s.os,s.ws,s.wo,s.dw⟩

def Stream.data (s : Stream) (raw : Bool) := Raw.result (s.ctx raw) s.b s.out
def Stream.bytes (s : Stream) (raw : Bool) := Raw.output (s.data raw)
def Stream.code (s : Stream) (raw : Bool) :=
  if raw then Raw.status (s.data raw) else zStatus s.d (s.bytes raw) (Raw.status (s.data raw))

private theorem zSmall (d p : Block) (n : Nat) (sm : n < 2^31) : zStatus d p n < 2^31 := by
    unfold zStatus
    have bound {a b : Nat} {g : Prop} [Decidable g] (ha : a < 2^31) (hb : b < 2^31) :
        (if g then a else b) < 2^31 := by split <;> assumption
    exact bound (by decide) (bound (by decide) (bound (by decide) (bound (by decide)
      (bound sm (bound (by decide) (by decide))))))

private theorem combine (s : Stream) (raw : Bool) (p : Block) (n : Nat)
    (u : State) (run : ExS Gen.prog (Raw.entry (s.ctx raw)) Gen.ni_inflate_raw.body (Raw.ret n) u)
    (sm : n < 2^31) (ok : n = 0 → Raw.Written (s.ctx raw) u.mem p) :
    ∃ t, ExS Gen.prog (streamState s.m s.db 0 s.d.length s.ob s.out.length s.word s.sb)
        (if raw then Gen.ni_inflate_raw.body else Gen.ni_inflate_zlib.body)
        (.ret (some (.int i32 ((if raw then n else zStatus s.d p n))))) t ∧ (if raw then n else zStatus s.d p n) < 2^31 ∧
      ((if raw then n else zStatus s.d p n) = 0 → Raw.Written (s.ctx raw) t.mem (p)) := by
  cases raw with
  | true => simp only [ite_true]; exact ⟨u,run,sm,ok⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    have small : n < 2^31 := sm
    have size := s.size
    obtain ⟨t,h,_,post⟩ := ni_inflate_zlib_exs s.m s.db s.ob s.out.length s.word s.sb
      s.d p n (fun m => Raw.Written (s.ctx false) m p) s.md (by omega) (by
        intro header
        refine ⟨u,?_,small,?_⟩
        · have big := header.1
          have l : (s.ctx false).pre.length = 2 := by simp [Stream.ctx]; omega
          have d : (s.ctx false).d.length = s.d.length-6 := by
            simp [Stream.ctx,deflatePayload]; omega
          have st : Raw.entry (s.ctx false) = streamState s.m s.db 2 (s.d.length-6) s.ob s.out.length s.word s.sb := by
            unfold Raw.entry
            rw [l,d]; rfl
          rw [st] at run
          exact run
        · intro pass
          have written := ok pass
          obtain ⟨tail,out,_⟩ := written.has
          exact ⟨(written.keep s.db s.ds s.dout s.dw).trans s.md,⟨tail,out⟩,
            written.size,written.count,written⟩)
    refine ⟨t,h,?_,fun pass => (post pass).2.2⟩
    exact zSmall s.d p n sm

theorem ni_inflate_stream_exs (s : Stream) (raw : Bool) :
    ∃ t, ExS Gen.prog (streamState s.m s.db 0 s.d.length s.ob s.out.length s.word s.sb)
        (if raw then Gen.ni_inflate_raw.body else Gen.ni_inflate_zlib.body)
        (.ret (some (.int i32 (s.code raw)))) t ∧ s.code raw < 2^31 ∧
      (s.code raw = 0 → Raw.Written (s.ctx raw) t.mem (s.bytes raw)) := by
  obtain ⟨u,run,sm,ok⟩ := Raw.ni_inflate_raw_exs (s.ctx raw) s.b s.out s.w
    s.ms s.sz s.mo rfl s.mw s.fit
  exact combine s raw (s.bytes raw) (Raw.status (s.data raw)) u run sm ok

theorem Stream.full {s : Stream} {raw : Bool} {m : Mem} {p : Block}
    (w : Raw.Written (s.ctx raw) m p)
    (exactSize : p.length = s.out.length) : m s.ob = some p := by
  obtain ⟨rest,eq,cap⟩ := w.has
  change p.length+rest.length = s.out.length at cap
  have empty : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [empty,List.append_nil] at eq
  exact eq

end NANO.C.Proofs.Inflate
