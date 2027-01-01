import NANO.C.Proofs.NiTgaLoad
import NANO.C.Proofs.NiBmpLoop

namespace NANO.C.Proofs.Info
open NANO NANO.C
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

inductive Format where
  | bmp | tga | gif | jpeg | png
  deriving DecidableEq

def entry : Format → Func
  | .bmp => Gen.ni_bmp_info_core
  | .tga => Gen.ni_tga_info_core
  | .gif => Gen.ni_gif_info_core
  | .jpeg => Gen.ni_jpeg_info_core
  | .png => Gen.ni_png_info_core

def header : Format → Func
  | .bmp => Gen.ni_bmp_header
  | .tga => Gen.ni_tga_header
  | .gif => Gen.ni_gif_header
  | .jpeg => Gen.ni_jpeg_header
  | .png => Gen.ni_png_header

def fid : Format → Nat
  | .bmp => 15 | .tga => 21 | .gif => 27 | .jpeg => 38 | .png => 31

structure Fields where
  row : Expr
  width : Expr
  height : Expr
  channels : Expr
  depth : Expr
  size : Expr

def field (t : IntTy) (off : Nat) : Expr := .load (.int t) (.field (.var 2) off)
def byteConst (n : Nat) : Expr := .cast u8 (.const (.int u32 n))
def divRow (o y : Nat) : Expr :=
  .bin .div (some u64) (field u64 o) (.cast u64 (field u32 y))

def fields : Format → Fields
  | .bmp => ⟨divRow 8 28,field u32 24,field u32 28,field u8 42,byteConst 8,field u64 8⟩
  | .tga => ⟨divRow 0 20,field u32 16,field u32 20,field u8 24,byteConst 8,field u64 0⟩
  | .gif => ⟨.bin .div (some u64) (field u64 0) (.cast u64 (field u16 34)),
      .cast u32 (field u16 32),.cast u32 (field u16 34),byteConst 4,byteConst 8,field u64 0⟩
  | .jpeg => ⟨.bin .mul (some u64) (.cast u64 (field u32 8)) (.cast u64 (field u8 18)),
      field u32 8,field u32 12,field u8 18,byteConst 8,
      .bin .mul (some u64) (.var 6) (.cast u64 (field u32 12))⟩
  | .png => ⟨divRow 0 44,field u32 40,field u32 44,field u8 60,
      .cast u8 (.cond (.bin .eq (some u32) (.cast u32 (field u8 57)) (.const (.int u32 3)))
       (.const (.int u32 8)) (.cast u32 (field u8 56))),field u64 0⟩

def stores (f : Fields) : Stmt :=
  .seq (.store (.int u32) (.field (.var 3) 0) f.width)
  (.seq (.store (.int u32) (.field (.var 3) 4) f.height)
  (.seq (.store (.int u8) (.field (.var 3) 8) f.channels)
  (.seq (.store (.int u8) (.field (.var 3) 9) f.depth)
  (.seq (.store (.int u64) (.field (.var 3) 16) (.var 6))
  (.seq (.store (.int u64) (.field (.var 3) 24) f.size)
  (.seq (.store (.int u64) (.field (.var 3) 32) (.var 4))
    (.ret (some (.const (.int i32 0))))))))))

def check : Stmt := .ite (.bin .ne (some i32) (.var 5) (.const (.int i32 0)))
  (.ret (some (.var 5))) .skip

theorem body (k : Format) :
    (entry k).body = .seq (.call (some 5) (fid k) [.var 0,.var 1,.var 2])
      (.seq check (.seq (.set 6 (fields k).row) (stores (fields k)))) := by
  cases k <;> rfl

structure Values where
  w : Nat
  h : Nat
  c : Nat
  depth : Nat
  row : Nat
  size : Nat

def bytes (v : Values) (scratch : Nat) : Block :=
  encodeLE 4 v.w ++ encodeLE 4 v.h ++ encodeLE 1 v.c ++ encodeLE 1 v.depth ++
    List.replicate 6 0 ++ encodeLE 8 v.row ++ encodeLE 8 v.size ++ encodeLE 8 scratch

private theorem put (s : State) (o offset : Nat) (pre : Block) (t : IntTy) (x : Nat) (e : Expr)
    (local3 : s.locals 3 = some (.ptr o 0)) (writable : s.ro = false)
    (m : s.mem o = some (pre ++ List.replicate (40-offset) 0))
    (len : pre.length = offset) (fit : offset+t.bytes ≤ 40)
    (ev : EvE Gen.prog s e (.int t x)) :
    ExS Gen.prog s (.store (.int t) (.field (.var 3) offset) e) .normal
      {s with mem := s.mem.upd o (pre ++ encodeLE t.bytes x ++ List.replicate (40-(offset+t.bytes)) 0)} := by
  subst offset
  have a : EvE Gen.prog s (.field (.var 3) pre.length) (.ptr o pre.length) := by
    simpa using (EvE.field (p := Gen.prog) (s := s) (off := pre.length) (EvE.var local3)
      (ptrAddN_ok m (by simp)))
  refine ExS.store a ev writable ?_
  simp only [store,ite_true,writeBytes,m,encodeLE_length,List.length_append,List.length_replicate,
    List.take_left,← List.drop_drop,List.drop_left,List.drop_replicate]
  rw [ite_eq_left (by omega)]
  simp [Nat.sub_sub]

structure Reads (f : Fields) (v : Values) (ip : Nat) (blk : Block) : Prop where
  row : ∀ s : State, s.locals 2 = some (.ptr ip 0) → s.mem ip = some blk →
    EvE Gen.prog s f.row (.int u64 v.row)
  values : ∀ s : State, s.locals 2 = some (.ptr ip 0) → s.mem ip = some blk →
    s.locals 6 = some (.int u64 v.row) →
    EvE Gen.prog s f.width (.int u32 v.w) ∧ EvE Gen.prog s f.height (.int u32 v.h) ∧
    EvE Gen.prog s f.channels (.int u8 v.c) ∧ EvE Gen.prog s f.depth (.int u8 v.depth) ∧
    EvE Gen.prog s f.size (.int u64 v.size)

theorem fill (s : State) (f : Fields) (v : Values) (ip o scratch : Nat) (blk : Block)
    (l2 : s.locals 2 = some (.ptr ip 0)) (l3 : s.locals 3 = some (.ptr o 0))
    (l4 : s.locals 4 = some (.int u64 scratch)) (l6 : s.locals 6 = some (.int u64 v.row))
    (mi : s.mem ip = some blk) (mo : s.mem o = some (List.replicate 40 0))
    (ne : ip ≠ o) (ro : s.ro = false) (r : Reads f v ip blk) :
    ∃ t, ExS Gen.prog s (stores f) (.ret (some (.int i32 0))) t ∧
      t.mem o = some (bytes v scratch) := by
  let s0 := s
  let b0 : Block := []
  have m0 : s0.mem o = some (b0 ++ List.replicate (40-0) 0) := mo
  have i0 : s0.mem ip = some blk := mi
  have e0 := put s0 o 0 b0 u32 v.w _ l3 ro m0
    (by simp [b0]) (by decide) ((r.values s0 l2 i0 l6).1)
  let b1 := b0 ++ encodeLE (IntTy.bytes u32) v.w
  let s1 : State := {s0 with mem := s0.mem.upd o (b1 ++ List.replicate (40-4) 0)}
  have m1 : s1.mem o = some (b1 ++ List.replicate (40-4) 0) := Mem.upd_same _ _ _
  have i1 : s1.mem ip = some blk := by
    change (s0.mem.upd o _) ip = _
    rw [Mem.upd_ne _ _ ne,i0]
  have e1 := put s1 o 4 b1 u32 v.h _ l3 ro m1
    (by simp [b1,b0,encodeLE_length] <;> decide) (by decide) ((r.values s1 l2 i1 l6).2.1)
  let b2 := b1 ++ encodeLE (IntTy.bytes u32) v.h
  let s2 : State := {s1 with mem := s1.mem.upd o (b2 ++ List.replicate (40-8) 0)}
  have m2 : s2.mem o = some (b2 ++ List.replicate (40-8) 0) := Mem.upd_same _ _ _
  have i2 : s2.mem ip = some blk := by
    change (s1.mem.upd o _) ip = _
    rw [Mem.upd_ne _ _ ne,i1]
  have e2 := put s2 o 8 b2 u8 v.c _ l3 ro m2
    (by simp [b2,b1,b0,encodeLE_length] <;> decide) (by decide) ((r.values s2 l2 i2 l6).2.2.1)
  let b3 := b2 ++ encodeLE (IntTy.bytes u8) v.c
  let s3 : State := {s2 with mem := s2.mem.upd o (b3 ++ List.replicate (40-9) 0)}
  have m3 : s3.mem o = some (b3 ++ List.replicate (40-9) 0) := Mem.upd_same _ _ _
  have i3 : s3.mem ip = some blk := by
    change (s2.mem.upd o _) ip = _
    rw [Mem.upd_ne _ _ ne,i2]
  have e3 := put s3 o 9 b3 u8 v.depth _ l3 ro m3
    (by simp [b3,b2,b1,b0,encodeLE_length] <;> decide) (by decide) ((r.values s3 l2 i3 l6).2.2.2.1)
  let b4 := b3 ++ encodeLE (IntTy.bytes u8) v.depth ++ List.replicate 6 0
  let s4 : State := {s3 with mem := s3.mem.upd o (b4 ++ List.replicate (40-16) 0)}
  have pad : b3 ++ encodeLE (IntTy.bytes u8) v.depth ++ List.replicate (40-(9+IntTy.bytes u8)) 0 =
      b4 ++ List.replicate (40-16) 0 := by
    unfold b4
    rw [List.append_assoc]
    rfl
  rw [pad] at e3
  have m4 : s4.mem o = some (b4 ++ List.replicate (40-16) 0) := Mem.upd_same _ _ _
  have i4 : s4.mem ip = some blk := by
    change (s3.mem.upd o _) ip = _
    rw [Mem.upd_ne _ _ ne,i3]
  have e4 := put s4 o 16 b4 u64 v.row _ l3 ro m4
    (by simp [b4,b3,b2,b1,b0,encodeLE_length] <;> decide) (by decide) (EvE.var l6)
  let b5 := b4 ++ encodeLE (IntTy.bytes u64) v.row
  let s5 : State := {s4 with mem := s4.mem.upd o (b5 ++ List.replicate (40-24) 0)}
  have m5 : s5.mem o = some (b5 ++ List.replicate (40-24) 0) := Mem.upd_same _ _ _
  have i5 : s5.mem ip = some blk := by
    change (s4.mem.upd o _) ip = _
    rw [Mem.upd_ne _ _ ne,i4]
  have e5 := put s5 o 24 b5 u64 v.size _ l3 ro m5
    (by simp [b5,b4,b3,b2,b1,b0,encodeLE_length] <;> decide) (by decide) ((r.values s5 l2 i5 l6).2.2.2.2)
  let b6 := b5 ++ encodeLE (IntTy.bytes u64) v.size
  let s6 : State := {s5 with mem := s5.mem.upd o (b6 ++ List.replicate (40-32) 0)}
  have m6 : s6.mem o = some (b6 ++ List.replicate (40-32) 0) := Mem.upd_same _ _ _
  have i6 : s6.mem ip = some blk := by
    change (s5.mem.upd o _) ip = _
    rw [Mem.upd_ne _ _ ne,i5]
  have e6 := put s6 o 32 b6 u64 scratch _ l3 ro m6
    (by simp [b6,b5,b4,b3,b2,b1,b0,encodeLE_length] <;> decide) (by decide) (EvE.var l4)
  let b7 := b6 ++ encodeLE (IntTy.bytes u64) scratch
  let s7 : State := {s6 with mem := s6.mem.upd o (b7 ++ List.replicate (40-40) 0)}
  refine ⟨s7,?_,?_⟩
  · exact ExS.seq e0 (ExS.seq e1 (ExS.seq e2 (ExS.seq e3 (ExS.seq e4 (ExS.seq e5 (ExS.seq e6 (ExS.ret (EvE.const _))))))))
  · change (s6.mem.upd o _) o = _
    rw [Mem.upd_same]
    simp [b7,b6,b5,b4,b3,b2,b1,b0,bytes,IntTy.bytes]


def start (k : Format) (m : Mem) (bd n ip o scratch : Nat) : State :=
  ⟨frameLocals (entry k).params
    [.ptr bd 0,.int u64 n,.ptr ip 0,.ptr o 0,.int u64 scratch],m,false⟩

/-- A nonzero header code returns immediately, without writing metadata.
    Successful parsing supplies the layout facts for the seven fields. -/
theorem execute (k : Format) (m : Mem) (bd n ip o scratch code : Nat) (v : Values)
    (t : State) (ne : ip ≠ o) (small : code < 2^31)
    (run : ExS Gen.prog
      ⟨frameLocals (header k).params [.ptr bd 0,.int u64 n,.ptr ip 0],m,false⟩
      (header k).body (.ret (some (.int i32 code))) t)
    (success : code = 0 → t.mem o = some (List.replicate 40 0) ∧
      ∃ blk, t.mem ip = some blk ∧ Reads (fields k) v ip blk) :
    ∃ u, ExS Gen.prog (start k m bd n ip o scratch) (entry k).body
      (.ret (some (.int i32 code))) u ∧
      (code = 0 → u.mem o = some (bytes v scratch)) ∧
      (code ≠ 0 → u.mem = t.mem) := by
  let s := start k m bd n ip o scratch
  have args : EvArgs Gen.prog s [.var 0,.var 1,.var 2] [.ptr bd 0,.int u64 n,.ptr ip 0] := by
    cases k <;> exact EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl)
      (EvArgs.cons (EvE.var rfl) EvArgs.nil))
  have call := ExS.call_dst (d := 5) args
    (show Gen.prog (fid k) = some (header k) from by cases k <;> rfl)
    (by cases k <;> rfl) run
  let a : State := {s with mem := t.mem,locals := s.locals.upd 5 (.int i32 code)}
  have loc : a.locals 5 = some (.int i32 code) := rfl
  have c := EvE.bin (p := Gen.prog) (s := a) (EvE.var loc) (EvE.const _) (bin_i32_ne code 0)
  rw [body]
  by_cases ok : code = 0
  · rw [decide_eq_false (by simp [ok] : ¬ i32.toInt code ≠ i32.toInt 0)] at c
    obtain ⟨mo,blk,mi,r⟩ := success ok
    have la : a.locals 2 = some (.ptr ip 0) := by cases k <;> rfl
    have row := r.row a la mi
    let b : State := {a with locals := a.locals.upd 6 (.int u64 v.row)}
    obtain ⟨u,tail,mem⟩ := fill b _ v ip o scratch blk (by cases k <;> rfl)
      (by cases k <;> rfl) (by cases k <;> rfl) rfl mi mo ne rfl r
    refine ⟨u,?_,fun _ => mem,fun bad => absurd ok bad⟩
    rw [← ok] at tail
    exact ExS.seq call (ExS.seq (ExS.ite c (truthy_boolVal false) ExS.skip)
      (ExS.seq (ExS.set row) tail))
  · have nz : i32.toInt code ≠ i32.toInt 0 := by
      rw [toInt_i32_small small,toInt_i32_small (by decide : 0 < 2147483648)]
      omega
    rw [decide_eq_true nz] at c
    refine ⟨a,?_,fun z => absurd z ok,fun _ => rfl⟩
    exact ExS.seq call (ExS.seq_ret (ExS.ite c (truthy_boolVal true) (ExS.ret (EvE.var loc))))

def get (b : Block) (t : IntTy) (o : Nat) := decodeLE ((b.drop o).take t.bytes)

private theorem getSmall (b : Block) (t : IntTy) (o : Nat) :
    get b t o < 256^t.bytes := by
  suffices ∀ (xs : Block) (n : Nat), decodeLE (xs.take n) < 256^n from this _ _
  intro xs n
  induction n generalizing xs with
  | zero => simp [decodeLE]
  | succ n ih =>
    cases xs with
    | nil => simp [decodeLE,Nat.pow_pos]
    | cons a xs =>
      have := ih xs
      have := a.toNat_lt
      rw [List.take_succ_cons,decodeLE,Nat.pow_succ]
      omega

private theorem read (s : State) (ip : Nat) (b : Block) (t : IntTy) (o : Nat)
    (l : s.locals 2 = some (.ptr ip 0)) (m : s.mem ip = some b)
    (fit : o+t.bytes ≤ b.length) :
    EvE Gen.prog s (field t o) (.int t (get b t o)) := by
  have a : EvE Gen.prog s (.field (.var 2) o) (.ptr ip o) := by
    simpa using EvE.field (s := s) (p := Gen.prog) (off := o) (EvE.var l) (ptrAddN_ok m (by omega))
  exact EvE.load a (load_int_some _ _ _ _ _ m fit)

private theorem widen {s : State} {e : Expr} {t : IntTy} {x : Nat}
    (u : IntTy) (ev : EvE Gen.prog s e (.int t x))
    (sign : t.signed = false) (lt : x < u.modulus) :
    EvE Gen.prog s (.cast u e) (.int u x) :=
  EvE.cast ev (by simp [evalCast,sign,Nat.mod_eq_of_lt lt])

def fromBlock (b : Block) : Format → Values
  | .bmp => ⟨get b u32 24,get b u32 28,get b u8 42,8,get b u64 8 / get b u32 28,get b u64 8⟩
  | .tga => ⟨get b u32 16,get b u32 20,get b u8 24,8,get b u64 0 / get b u32 20,get b u64 0⟩
  | .gif => ⟨get b u16 32,get b u16 34,4,8,get b u64 0 / get b u16 34,get b u64 0⟩
  | .jpeg =>
    let row := get b u32 8 * get b u8 18
    ⟨get b u32 8,get b u32 12,get b u8 18,8,row,row * get b u32 12⟩
  | .png => ⟨get b u32 40,get b u32 44,get b u8 60,if get b u8 57 = 3 then 8 else get b u8 56,
      get b u64 0 / get b u32 44,get b u64 0⟩

def minimum : Format → Nat
  | .bmp => 43 | .tga => 25 | .gif => 36 | .jpeg => 19 | .png => 61

theorem readback (k : Format) (b : Block) (ip : Nat)
    (size : minimum k ≤ b.length)
    (height : (fromBlock b k).h ≠ 0)
    (product : k = .jpeg → (fromBlock b k).size < 2^64) :
    Reads (fields k) (fromBlock b k) ip b := by
  have w8 (i : Nat) : get b u8 i < 256 := getSmall b u8 i
  have w16 (i : Nat) : get b u16 i < 65536 := getSmall b u16 i
  have w32 (i : Nat) : get b u32 i < 4294967296 := getSmall b u32 i
  have m32 : u32.modulus = 4294967296 := rfl
  have m64 : u64.modulus = 18446744073709551616 := rfl
  have m8 : u8.modulus = 256 := rfl
  have b8 : u8.bytes = 1 := rfl
  have b16 : u16.bytes = 2 := rfl
  have b32 : u32.bytes = 4 := rfl
  have b64 : u64.bytes = 8 := rfl
  have const (s : State) (n : Nat) (lt : n < 256) :
      EvE Gen.prog s (byteConst n) (.int u8 n) :=
    widen u8 (EvE.const _) rfl lt
  cases k <;> simp only [minimum,fromBlock] at size height product <;> constructor
  · intro s l m
    exact EvE.bin (read s ip b u64 8 l m (by omega))
      (widen u64 (read s ip b u32 28 l m (by omega)) rfl (by have := w32 28; omega)) (bin_u64_div _ _ height)
  · intro s l m row
    exact ⟨(read s ip b u32 24 l m (by omega)),
      (read s ip b u32 28 l m (by omega)),
      (read s ip b u8 42 l m (by omega)),
      const s 8 (by decide),
      (read s ip b u64 8 l m (by omega))⟩
  · intro s l m
    exact EvE.bin (read s ip b u64 0 l m (by omega))
      (widen u64 (read s ip b u32 20 l m (by omega)) rfl (by have := w32 20; omega)) (bin_u64_div _ _ height)
  · intro s l m row
    exact ⟨(read s ip b u32 16 l m (by omega)),
      (read s ip b u32 20 l m (by omega)),
      (read s ip b u8 24 l m (by omega)),
      const s 8 (by decide),
      (read s ip b u64 0 l m (by omega))⟩
  · intro s l m
    exact EvE.bin (read s ip b u64 0 l m (by omega))
      (widen u64 (read s ip b u16 34 l m (by omega)) rfl (by have := w16 34; omega)) (bin_u64_div _ _ height)
  · intro s l m row
    exact ⟨(widen u32 (read s ip b u16 32 l m (by omega)) rfl (by simp only [fromBlock]; have := w16 32; omega)),
      (widen u32 (read s ip b u16 34 l m (by omega)) rfl (by simp only [fromBlock]; have := w16 34; omega)),
      const s 4 (by decide),
      const s 8 (by decide),
      (read s ip b u64 0 l m (by omega))⟩
  · intro s l m
    have bound := Nat.mul_le_mul (Nat.le_of_lt (w32 8)) (Nat.le_of_lt (w8 18))
    exact EvE.bin (widen u64 (read s ip b u32 8 l m (by omega)) rfl (by have := w32 8; omega))
      (widen u64 (read s ip b u8 18 l m (by omega)) rfl (by have := w8 18; omega)) (bin_u64_mul _ _ (by omega))
  · intro s l m row
    exact ⟨(read s ip b u32 8 l m (by omega)),
      (read s ip b u32 12 l m (by omega)),
      (read s ip b u8 18 l m (by omega)),
      const s 8 (by decide),
      EvE.bin (EvE.var row) (widen u64 (read s ip b u32 12 l m (by omega)) rfl (by have := w32 12; omega)) (bin_u64_mul _ _ (product trivial))⟩
  · intro s l m
    exact EvE.bin (read s ip b u64 0 l m (by omega))
      (widen u64 (read s ip b u32 44 l m (by omega)) rfl (by have := w32 44; omega)) (bin_u64_div _ _ height)
  · intro s l m row
    have depth : EvE Gen.prog s (fields .png).depth (.int u8 (fromBlock b .png).depth) := by
      have test := EvE.bin (widen u32 (read s ip b u8 57 l m (by omega)) rfl (by have := w8 57; omega))
        (EvE.const _) (bin_u32_eq _ 3)
      by_cases eq : get b u8 57 = 3
      · rw [decide_eq_true eq] at test
        simp only [fromBlock,ite_eq_left eq]
        exact widen u8 (EvE.cond test (truthy_boolVal true) (EvE.const _)) rfl (by decide)
      · rw [decide_eq_false eq] at test
        simp only [fromBlock,ite_eq_right eq]
        exact widen u8 (EvE.cond test (truthy_boolVal false) (widen u32 (read s ip b u8 56 l m (by omega)) rfl (by have := w8 56; omega))) rfl (w8 56)
    exact ⟨(read s ip b u32 40 l m (by omega)),
      (read s ip b u32 44 l m (by omega)),
      (read s ip b u8 60 l m (by omega)),
      depth,
      (read s ip b u64 0 l m (by omega))⟩

/-- The generated metadata entry reads the actual header result and writes
    the public fields. Failure requires no initialized metadata or parsed fields. -/
theorem execute_from_block (k : Format) (m : Mem) (bd n ip o scratch code : Nat) (b : Block)
    (t : State) (ne : ip ≠ o) (small : code < 2^31)
    (run : ExS Gen.prog
      ⟨frameLocals (header k).params [.ptr bd 0,.int u64 n,.ptr ip 0],m,false⟩
      (header k).body (.ret (some (.int i32 code))) t)
    (success : code = 0 → t.mem o = some (List.replicate 40 0) ∧
      t.mem ip = some b ∧ minimum k ≤ b.length ∧ (fromBlock b k).h ≠ 0 ∧
      (k = .jpeg → (fromBlock b k).size < 2^64)) :
    ∃ u, ExS Gen.prog (start k m bd n ip o scratch) (entry k).body
      (.ret (some (.int i32 code))) u ∧
      (code = 0 → u.mem o = some (bytes (fromBlock b k) scratch)) ∧
      (code ≠ 0 → u.mem = t.mem) := by
  apply execute k m bd n ip o scratch code (fromBlock b k) t ne small run
  intro ok
  obtain ⟨out,parsed,size,height,bound⟩ := success ok
  exact ⟨out,b,parsed,readback k b ip size height bound⟩

end NANO.C.Proofs.Info
