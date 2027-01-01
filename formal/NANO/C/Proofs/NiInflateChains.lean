import NANO.C.Proofs.NiInflateReference
import NANO.C.Proofs.NiInflateStream

namespace NANO.C.Proofs.Inflate.Compare
open NANO NANO.C NiZlib Raw Zip.Spec.DeflateStoredCorrect
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

/-- A byte-aligned prefix of stored blocks, up to the final block or
    the first rejection. No constraint on padding bits or trailing bytes. -/
inductive StoredPath (d : Block) : Nat → Nat → Prop where
  | short {i avail} (endOfInput : d.length ≤ i) : StoredPath d i avail
  | reserved {i avail} (live : i < d.length) (kind : tag d i = 3) : StoredPath d i avail
  | block {i avail} (live : i < d.length) (kind : tag d i = 0)
      (more : storedOK d (i+1) avail → flag d i = 0 →
        StoredPath d (nextPos d (i+1)) (avail-rd16le d (i+1))) : StoredPath d i avail

def Agrees (native : Except Nat Cur) (reference : Except String (ByteArray × Nat)) : Prop :=
  ∀ p : Block, (∃ j, reference = .ok (listToByteArray p,j)) ↔ status native = 0 ∧ output native = p

theorem fail {n : Nat} {r : Except String (ByteArray × Nat)} (bad : n ≠ 0)
    (err : ∃ e, r = .error e) : Agrees (.error n) r := by
  obtain ⟨e,rfl⟩ := err
  simp [Agrees,status,bad]

theorem done (c : Cur) (j : Nat) : Agrees (.ok c) (.ok (listToByteArray c.pre,j)) := by
  intro p
  constructor
  · rintro ⟨_,eq⟩
    have same := congrArg byteArrayToList (congrArg Prod.fst (Except.ok.inj eq))
    simp only [byteArrayToList_listToByteArray] at same
    exact ⟨rfl,same⟩
  · rintro ⟨_,rfl⟩
    exact ⟨j,rfl⟩

theorem simulate (q : Ctx) (lit dist : Tree) (i avail : Nat) (path : StoredPath q.d i avail) :
    ∀ (fuel : Nat) (c : Cur), c.x.pos = i → c.rest.length = avail →
    c.x.count = 0 → c.x.buf = 0 → c.pre.length + avail = q.cap →
    q.d.length - i < fuel →
    Agrees (run q fuel 0 c) (loop q.d c.pre i q.cap lit dist) := by
  induction path with
  | @short i avail short =>
    intro fuel c pos rest cnt empty cap room
    subst i
    cases fuel with
    | zero => omega
    | succ n =>
      rw [nativeShort _ _ _ cnt short]
      exact fail (by decide) (refShort _ _ _ _ _ _ short)
  | @reserved i avail live kind =>
    intro fuel c pos rest cnt empty cap room
    subst i
    cases fuel with
    | zero => omega
    | succ n =>
      rw [nativeReserved _ _ _ cnt empty live kind]
      exact fail (by decide) (refReserved _ _ _ _ _ _ live kind)
  | @block i avail live kind more ih =>
    intro fuel c pos rest cnt empty cap room
    subst i avail
    cases fuel with
    | zero => omega
    | succ n =>
      obtain ⟨good,bad⟩ := nativeStored q c n cnt empty live kind
      have z := refStep q.d c.pre c.x.pos q.cap lit dist (by omega) live kind
      rw [show q.cap - c.pre.length = c.rest.length by omega] at z
      by_cases ok : storedOK q.d (c.x.pos+1) c.rest.length
      case neg =>
        rw [bad ok]
        exact fail (by decide) (z.2 ok)
      rw [good ok,z.1 ok]
      have grow : c.x.pos < nextPos q.d (c.x.pos+1) := by unfold nextPos; omega
      have fits : nextPos q.d (c.x.pos+1) ≤ q.d.length := ok.2.2.1
      have buf := ok.2.2.2
      by_cases last : flag q.d c.x.pos = 0
      · rw [ite_eq_left last,last]
        apply ih ok last n (advance q c) rfl _ rfl rfl _ (by omega)
        · change (c.rest.drop (rd16le q.d (c.x.pos+1))).length = _
          rw [List.length_drop]
        · change (c.pre ++ chunk q.d (c.x.pos+1)).length + _ = _
          unfold chunk nextPos at *
          rw [List.length_append,List.length_take,List.length_drop,Nat.min_eq_left (by omega)]
          omega
      · rw [ite_eq_right last]
        cases n with
        | zero => omega
        | succ n =>
          rw [run,ite_eq_right last]
          exact done _ _

private def trees (d : Block) (cap : Nat) (l r : Except String Tree) := do
  let lit ← l
  let dist ← r
  loop d [] 0 cap lit dist

private def project (r : Except String (ByteArray × Nat)) :=
  match (do let (x,_) ← r; pure x : Except String ByteArray) with
  | .ok out => Except.ok (byteArrayToList out)
  | .error e => .error e

private theorem proj (r : Except String (ByteArray × Nat)) (p : Block) :
    project r = .ok p ↔ ∃ j, r = .ok (listToByteArray p,j) := by
  cases r with
  | error e => simp [project,bind,Except.bind]
  | ok pair =>
    obtain ⟨b,j⟩ := pair
    simp only [project,bind,Except.bind,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq]
    constructor
    · intro eq; subst p; exact ⟨j,by simp⟩
    · rintro ⟨_,eq,_⟩
      rw [eq]
      simp

theorem reference_loop (d p : Block) (cap : Nat) (lit dist : Tree)
    (fl : Zip.Native.HuffTree.fromLengths Zip.Native.Inflate.fixedLitLengths = .ok lit)
    (fd : Zip.Native.HuffTree.fromLengths Zip.Native.Inflate.fixedDistLengths = .ok dist) :
    niZlibInflateRaw d cap = .ok p ↔ ∃ j, loop d [] 0 cap lit dist = .ok (listToByteArray p,j) := by
  have eq := congr (congrArg (trees d cap) fl) fd
  exact (iff_of_eq (congrArg (fun r => project r = .ok p) eq)).trans (proj _ p)

theorem raw_reference (q : Ctx) (b out : Block) (cap : out.length = q.cap)
    (path : StoredPath q.d 0 q.cap) (p : Block) :
    niZlibInflateRaw q.d q.cap = .ok p ↔
      status (result q b out) = 0 ∧ output (result q b out) = p := by
  obtain ⟨lit,fl⟩ := fromLengths_fixedLit_ok
  obtain ⟨dist,fd⟩ := fromLengths_fixedDist_ok
  rw [reference_loop _ _ _ _ _ fl fd]
  exact simulate q lit dist _ _ path _ (initial b out) rfl cap rfl rfl
    (by simp [initial]) (by simp [left,remaining,initial];omega) p
end NANO.C.Proofs.Inflate.Compare

namespace NANO.C.Proofs.Inflate.Compare
open NANO NANO.C NiZlib

/-- Agreement for stored DEFLATE streams in both native PNG modes. -/
theorem stream_reference (s : Stream) (raw : Bool)
    (path : StoredPath (s.ctx raw).d 0 s.out.length) (p : Block) :
    (if raw then niZlibInflateRaw s.d s.out.length else niZlibInflateStored s.d s.out.length) =
      .ok p ↔ s.code raw = 0 ∧ s.bytes raw = p := by
  have rawEq (v : Block) := raw_reference (s.ctx raw) s.b s.out rfl path v
  change ∀ v, niZlibInflateRaw (if raw then s.d else deflatePayload s.d) s.out.length = .ok v ↔
    Raw.status (s.data raw) = 0 ∧ s.bytes raw = v at rawEq
  cases raw with
  | true =>
    simp only [Stream.code,ite_true] at rawEq ⊢
    exact rawEq p
  | false =>
    simp only [Stream.code,Bool.false_eq_true,ite_false] at rawEq ⊢
    exact zlib_reference s.d (s.bytes false) s.out.length (Raw.status (s.data false))
      (fun _ => rawEq) p

/-- For stored chains, the independent result determines acceptance and
    every byte written on success by the generated entry. -/
theorem stored_entry_reference (s : Stream) (raw : Bool)
    (path : StoredPath (s.ctx raw).d 0 s.out.length) :
    ∃ t, ExS Gen.prog (streamState s.m s.db 0 s.d.length s.ob s.out.length s.word s.sb)
        (if raw then Gen.ni_inflate_raw.body else Gen.ni_inflate_zlib.body)
        (.ret (some (.int i32 (s.code raw)))) t ∧ s.code raw < 2^31 ∧
      ∀ p, (if raw then niZlibInflateRaw s.d s.out.length else niZlibInflateStored s.d s.out.length) =
        .ok p ↔ s.code raw = 0 ∧ s.bytes raw = p ∧ Raw.Written (s.ctx raw) t.mem p := by
  obtain ⟨t,run,small,written⟩ := ni_inflate_stream_exs s raw
  refine ⟨t,run,small,fun p => ?_⟩
  rw [stream_reference s raw path p]
  exact ⟨fun ⟨ok,eq⟩ => ⟨ok,eq,eq ▸ written ok⟩,fun ⟨ok,eq,_⟩ => ⟨ok,eq⟩⟩

end NANO.C.Proofs.Inflate.Compare
