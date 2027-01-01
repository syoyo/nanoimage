import NANO.C.Proofs.NiPngParsed

namespace NANO.C.Proofs
open NANO NANO.C

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def pngCoreState (m : Mem) (d i src raw out scratch word size n rlen cap : Nat) : State :=
  ⟨frameLocals Gen.ni_png_load_core.params
    [.ptr d 0,.int u64 size,.ptr i 0,.ptr src 0,.int u64 n,.ptr raw 0,.int u64 rlen,
     .ptr out 0,.int u64 cap,.ptr scratch 0,.ptr word 0],m,false⟩

def pngCoreVerdict (d rb : List UInt8) (h : PngInfo) (status written : Nat) :
    Except Nat (List UInt8) :=
  if status ≠ 0 then .error 4294967291
  else if written ≠ h.rawSize then .error 15
  else pngDecodeRaw d h rb

def pngCoreCode : Except Nat (List UInt8) → Nat
  | .error e => e
  | .ok _ => 0

/-- From a native stream execution to the generated PNG return and output.
    The stream postcondition is used only after its success and length checks. -/
theorem ni_png_core_result (m : Mem) (d rb : List UInt8) (h : PngInfo)
    (bd i src raw out scratch word n status written : Nat) (v : State)
    (hdr : pngHeader d.length d = .ok h) (sz : d.length < 2^64)
    (mi : m i = some (pngInfoBlock h))
    (stream : ExS Gen.prog
      ⟨frameLocals [0,1,2,3,4,5]
        [.ptr src 0,.int u64 n,.ptr raw 0,.int u64 h.rawSize,.ptr word 0,.ptr scratch 0],m,false⟩
      (if h.cgbi ≠ 0 then Gen.ni_inflate_raw.body else Gen.ni_inflate_zlib.body)
      (.ret (some (.int i32 status))) v)
    (code : status < 2^31)
    (lengthWord : status = 0 → load v.mem (.int u64) (.ptr word 0) = .ok (.int u64 written))
    (buffers : status = 0 → written = h.rawSize →
      v.mem bd = some d ∧ v.mem raw = some rb ∧ rb.length = h.rawSize ∧
      v.mem i = some (pngInfoBlock h) ∧ v.mem out = some (List.replicate h.outputSize 0))
    (hor : out ≠ raw) (hob : out ≠ bd) (hbr : bd ≠ raw) :
    ∃ t, ExS Gen.prog (pngCoreState m bd i src raw out scratch word d.length n h.rawSize h.outputSize)
      Gen.ni_png_load_core.body
      (.ret (some (.int i32 (pngCoreCode (pngCoreVerdict d rb h status written))))) t ∧
      ∀ px, pngCoreVerdict d rb h status written = .ok px → t.mem out = some px := by
  obtain ⟨bc,hv,inter,pal,trns,hp,ht,hw,hh⟩ := png_header_parsed hdr
  let s := pngCoreState m bd i src raw out scratch word d.length n h.rawSize h.outputSize
  let a : State := {s with mem := v.mem,locals := s.locals.upd 11 (.int i32 status)}
  have args : EvArgs Gen.prog s [.var 3,.var 4,.var 5,.var 6,.var 10,.var 9]
      [.ptr src 0,.int u64 n,.ptr raw 0,.int u64 h.rawSize,.ptr word 0,.ptr scratch 0] := by
    repeat' first | exact EvArgs.nil | refine EvArgs.cons (EvE.var rfl) ?_
  have small : h.cgbi < 256 := by rcases hv.cgbi01 with e|e <;> omega
  have field : EvE Gen.prog s (.field (.var 2) 59) (.ptr i 59) :=
    EvE.field (EvE.var rfl) (ptrAddN_ok mi (by simp))
  have byte := pdr_ev_load_u8_at mi field (by simp)
  have slice := pdr_info_slice h _ (pngInfoAgrees_pngInfoBlock h) 59 1 h.cgbi (by simp [pngInfoFields])
  rw [pdr_byteAt_of_slice1 _ _ _ slice small] at byte
  have cg := EvE.bin (EvE.cast byte (pdr_cast_u8_u32 _ small)) (EvE.const _) (pdr_bin_u32_ne h.cgbi 0)
  have call : ExS Gen.prog s
      (.ite (.bin .ne (some u32) (.cast u32 (.load (.int u8) (.field (.var 2) 59))) (.const (.int u32 0)))
       (.call (some 11) 66 [.var 3,.var 4,.var 5,.var 6,.var 10,.var 9])
       (.call (some 11) 68 [.var 3,.var 4,.var 5,.var 6,.var 10,.var 9])) .normal a := by
    split at stream
    · rename_i ne
      rw [decide_eq_true ne] at cg
      exact ExS.ite cg (truthy_boolVal true) (ExS.call_dst args
        (show Gen.prog 66 = some Gen.ni_inflate_raw from rfl) rfl stream)
    · rename_i eq
      rw [decide_eq_false eq] at cg
      exact ExS.ite cg (truthy_boolVal false) (ExS.call_dst args
        (show Gen.prog 68 = some Gen.ni_inflate_zlib from rfl) rfl stream)
  have test := EvE.bin (p := Gen.prog) (s := a)
    (EvE.var (show a.locals 11 = some (.int i32 status) from rfl)) (EvE.const _) (bin_i32_ne status 0)
  unfold pngCoreVerdict
  by_cases fail : status ≠ 0
  · rw [ite_eq_left fail]
    have nz : i32.toInt status ≠ i32.toInt 0 := by
      rw [toInt_i32_small code,toInt_i32_small (by decide : 0 < 2147483648)]
      omega
    rw [decide_eq_true nz] at test
    refine ⟨a,?_,by intro p eq; contradiction⟩
    exact ExS.seq call (ExS.seq_ret (ExS.ite test (truthy_boolVal true)
      (ExS.ret (EvE.un (EvE.const _) (by rfl)))))
  rw [ite_eq_right fail]
  have ok : status = 0 := by omega
  rw [decide_eq_false (by simp [ok] : ¬ i32.toInt status ≠ i32.toInt 0)] at test
  have count := EvE.bin (p := Gen.prog) (s := a)
    (EvE.load (EvE.var (show a.locals 10 = some (.ptr word 0) from rfl)) (lengthWord ok))
    (EvE.var (show a.locals 6 = some (.int u64 h.rawSize) from rfl)) (pdr_bin_u64_ne written h.rawSize)
  by_cases wrong : written ≠ h.rawSize
  · rw [ite_eq_left wrong]
    rw [decide_eq_true wrong] at count
    refine ⟨a,?_,by intro p eq; contradiction⟩
    exact ExS.seq call (ExS.seq (ExS.ite test (truthy_boolVal false) ExS.skip)
      (ExS.seq_ret (ExS.ite count (truthy_boolVal true) (ExS.ret (EvE.const _)))))
  rw [ite_eq_right wrong]
  rw [decide_eq_false wrong] at count
  obtain ⟨md,mr,lr,info,mo⟩ := buffers ok (by omega)
  have finish (e : Nat) (u : State) (run : ExS Gen.prog
      (pdrDecodeEntryState d.length bd raw h.rawSize i out h.outputSize v.mem false)
      Gen.ni_png_decode_raw_into.body (.ret (some (.int i32 e))) u) :
      ExS Gen.prog s Gen.ni_png_load_core.body (.ret (some (.int i32 e)))
        {a with mem := u.mem,locals := a.locals.upd 11 (.int i32 e)} := by
    have dec : EvArgs Gen.prog a [.var 0,.var 5,.var 6,.var 2,.var 7,.var 8,.var 1]
        [.ptr bd 0,.ptr raw 0,.int u64 h.rawSize,.ptr i 0,.ptr out 0,.int u64 h.outputSize,
         .int u64 d.length] := by
      repeat' first | exact EvArgs.nil | refine EvArgs.cons (EvE.var rfl) ?_
    have rawCall := ExS.call_dst (d := 11) dec
      (show Gen.prog 33 = some Gen.ni_png_decode_raw_into from rfl) rfl run
    exact ExS.seq call (ExS.seq (ExS.ite test (truthy_boolVal false) ExS.skip)
      (ExS.seq (ExS.ite count (truthy_boolVal false) ExS.skip)
        (ExS.seq rawCall (ExS.ret (EvE.var rfl)))))
  rcases ni_png_decode_raw_into_exs v.mem h bd raw i out h.outputSize h.rawSize d rb _ _
      false hv inter (pngInfoAgrees_pngInfoBlock h) (by simp) sz pal trns hp ht
      (by omega) rfl md mr mo info lr (by simp) rfl hor hob hbr hdr hw hh with
      ⟨px,eq,u,run,mem⟩ | ⟨eq,u,run⟩ | ⟨eq,u,run⟩
  · rw [eq]
    refine ⟨_,finish 0 u run,?_⟩
    intro q same
    cases same
    exact mem
  · rw [eq]
    exact ⟨_,finish 28 u run,by intro q same; contradiction⟩
  · rw [eq]
    exact ⟨_,finish 29 u run,by intro q same; contradiction⟩

end NANO.C.Proofs
