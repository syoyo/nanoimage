import NANO.C.Proofs.NiGifHeaderOk
import NANO.C.Proofs.NiGifParsed
import NANO.C.Proofs.NiGifLoad

namespace NANO.C.Proofs
open NANO NANO.C
set_option maxHeartbeats 2000000

open Collect
set_option maxRecDepth 8000

def gifCoreState (m : Mem) (bd info data outp dp ds stk word size len cap : Nat) : State :=
  ⟨frameLocals Gen.ni_gif_load_core.params
    [.ptr bd 0,.int u64 size,.ptr info 0,.ptr data 0,.int u64 len,.ptr outp 0,.int u64 cap,
     .ptr dp 0,.ptr ds 0,.ptr stk 0,.ptr word 0],m,false⟩

private theorem checkedZero (u : State) (l : u.locals 11 = some (.int i32 0)) :
    ExS Gen.prog u (.ite (.bin .ne (some i32) (.var 11) (.const (.int i32 0)))
      (.ret (some (.var 11))) .skip) .normal u :=
  ExS.ite (EvE.bin (EvE.var l) (EvE.const _) (bin_i32_ne 0 0)) (bc := false) rfl ExS.skip

/-- After collection, the decoder can reject an invalid palette reference
before a later LZW error. This is the remaining error-order alternative. -/
theorem ni_gif_core_collected (m : Mem) (h : GifInfo)
    (bd infoBd dataB outp dpp dsp stp imageBd word stop : Nat)
    (d infoBlk data : List UInt8)
    (hdr : gifHeader d.length d = .ok h)
    (inputMem : m bd = some d) (initial : m infoBd = some infoBlk) (lenInfo : infoBlk.length = 40)
    (safe : d.length ≤ (2^64-17)/8)
    (collect : gifCollectSubblocks d.length d d.length h.dataOffset = .ok (data,stop))
    (buf : GifCollectBuffers m word bd infoBd dataB outp dpp dsp stp imageBd data.length)
    (bases : GifBasesDistinct bd dataB outp dpp dsp stp)
    (extra : GifLoadBasesDistinct infoBd imageBd bd dataB outp dpp dsp stp)
    (out : m outp = some (List.replicate h.outputSize 0))
    (p : m dpp = some (List.replicate gifPrefixSize 0))
    (s : m dsp = some (List.replicate gifSuffixSize 0))
    (stk : m stp = some (List.replicate gifStackSize 0)) :
    ∃ t code, ExS Gen.prog
      (gifCoreState m bd infoBd dataB outp dpp dsp stp word d.length data.length h.outputSize)
      Gen.ni_gif_load_core.body (.ret (some (.int i32 code))) t ∧ t.ro = false ∧
      match gifDecodeInto d h data h.outputSize with
      | .ok px => code = 0 ∧ t.mem outp = some px
      | .error e => code = e ∨ code = 14 := by
  have sz : d.length < 2^64 := by omega
  have a := gif_header_parsed d _ h sz hdr
  have b := gif_bits_of_collect _ _ _ _ _ safe collect
  have col := Nat.lt_of_le_of_lt a.palette sz
  have init := gif_initial_memory h.minCodeSize
  have z := (gif_initial_memory 0 (by decide)).2.2

  let u := gifCoreState m bd infoBd dataB outp dpp dsp stp word d.length data.length h.outputSize
  obtain ⟨v,_,hv,vi,_,vd,_,vm,ve⟩ := ni_gif_header_ok_exs m bd infoBd d.length d infoBlk h
    inputMem initial lenInfo extra.info_bd.symm (Nat.le_refl _) sz hdr
  have args : EvArgs Gen.prog u [.var 0,.var 1,.var 2]
      [.ptr bd 0,.int u64 d.length,.ptr infoBd 0] :=
    EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) EvArgs.nil))
  have first := ExS.call_dst (d := 11) args (show Gen.prog 27 = some Gen.ni_gif_header from rfl)
    rfl hv
  let sh : State := {u with mem := v.mem, locals := u.locals.upd 11 (.int i32 0)}
  obtain ⟨dst,mdst,ldst⟩ := buf.output
  obtain ⟨blk,mblk,lblk⟩ := buf.scratch
  have mi : sh.mem infoBd = some (gifInfoBlock h) := ve ▸ vi
  have mo : sh.mem dataB = some dst := by
    change v.mem dataB = _
    rw [vm, Mem.upd_ne _ _ (Ne.symm extra.info_data), mdst]
  have mp : sh.mem word = some blk := by
    change v.mem word = _
    rw [vm, Mem.upd_ne _ _ (Ne.symm buf.info_ne), mblk]
  have hoff := a.bounds.2.2.2.1
  have bound := gifCollect_bounds _ _ _ _ _ _ collect
  have small : data.length < 2^64 := by omega
  obtain ⟨w,hw,mw⟩ := copyExec sh.mem bd dataB word h.dataOffset data.length d dst blk vd mo mp
    lblk bases.ab buf.data_ne.symm sz small (Nat.le_of_eq ldst.symm) hoff
  have success := copySpec_ok d data.length d.length h.dataOffset [] data stop (Nat.zero_le _) collect
  simp only [List.length_nil,Nat.zero_add,Nat.le_refl,ite_true,List.nil_append] at success
  rw [success] at hw mw
  have args2 : EvArgs Gen.prog sh [.var 0,.var 1,offsetExpr,.var 3,.var 4,.var 10]
      [.ptr bd 0,.int u64 d.length,.int u64 h.dataOffset,.ptr dataB 0,.int u64 data.length,.ptr word 0] :=
    EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) (EvArgs.cons (offEval sh infoBd h mi rfl hoff)
      (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) EvArgs.nil)))))
  have second := ExS.call_dst (d := 11) args2
    (show Gen.prog 84 = some Gen.ni_gif_collect from rfl) rfl hw
  simp only [resultMem,patched,ite_true,List.drop_eq_nil_of_le (Nat.le_of_eq ldst),
    List.append_nil] at mw
  let sc : State := {sh with mem := w.mem, locals := sh.locals.upd 11 (.int i32 0)}
  have wordVal : sc.mem word = some (encodeLE 8 data.length) := by
    change w.mem word = _
    rw [mw,Mem.upd_same]
  have len : (encodeLE 8 data.length).length = 8 := encodeLE_length _ _
  have ld := EvE.load (p := Gen.prog) (s := sc)
    (EvE.var (i := 10) (show sc.locals 10 = some (.ptr word 0) from rfl))
    (gif_load_u64 _ _ 0 _ _ wordVal (by omega) (by simp [List.take_of_length_le (Nat.le_of_eq len)]) small)
  let s1 : State := {sc with locals := sc.locals.upd 12 (.int u64 data.length)}
  have cmp := EvE.bin (p := Gen.prog) (s := s1)
    (EvE.var (show s1.locals 12 = some (.int u64 data.length) from rfl))
    (EvE.var (show s1.locals 4 = some (.int u64 data.length) from rfl))
    (bin_u64_gt data.length data.length)
  rw [decide_eq_false (show ¬ data.length > data.length by omega)] at cmp
  have keep : ∀ j, j ≠ infoBd → j ≠ dataB → j ≠ word → s1.mem j = m j := by
    intro j hj hd hw'
    simp only [s1,sc,mw,sh,vm,Mem.upd_ne _ _ hw',Mem.upd_ne _ _ hd,Mem.upd_ne _ _ hj]
  have input : s1.mem bd = some d := by
    simp only [s1,sc,mw,Mem.upd_ne _ _ buf.input_ne,Mem.upd_ne _ _ bases.ab]
    exact vd
  have info : s1.mem infoBd = some (gifInfoBlock h) := by
    simp only [s1,sc,mw,Mem.upd_ne _ _ buf.info_ne,Mem.upd_ne _ _ extra.info_data,mi]
  have compressed : s1.mem dataB = some data := by
    simp only [s1,sc,mw,Mem.upd_ne _ _ buf.data_ne,Mem.upd_same]
  rw [← keep outp extra.info_out.symm bases.bc.symm buf.out_ne] at out
  rw [← keep dpp extra.info_p.symm bases.bd.symm buf.dp_ne] at p
  rw [← keep dsp extra.info_s.symm bases.be.symm buf.ds_ne] at s
  rw [← keep stp extra.info_stk.symm bases.bf.symm buf.stk_ne] at stk

  have args3 : EvArgs Gen.prog s1
      [.var 0,.var 3,.var 12,.var 2,.var 5,.var 6,.var 7,.var 8,.var 9,.var 1]
      [.ptr bd 0,.ptr dataB 0,.int u64 data.length,.ptr infoBd 0,.ptr outp 0,
       .int u64 h.outputSize,.ptr dpp 0,.ptr dsp 0,.ptr stp 0,.int u64 d.length] := by
    repeat' first | exact EvArgs.nil | refine EvArgs.cons (EvE.var rfl) ?_
  have finish (e : Nat) (t : State)
      (body : ExS Gen.prog ⟨frameLocals Gen.ni_gif_decode_into.params
        [.ptr bd 0,.ptr dataB 0,.int u64 data.length,.ptr infoBd 0,.ptr outp 0,
         .int u64 h.outputSize,.ptr dpp 0,.ptr dsp 0,.ptr stp 0,.int u64 d.length],s1.mem,s1.ro⟩
        Gen.ni_gif_decode_into.body (.ret (some (.int i32 e))) t) :
      ExS Gen.prog u Gen.ni_gif_load_core.body (.ret (some (.int i32 e)))
        {s1 with mem := t.mem, locals := s1.locals.upd 11 (.int i32 e)} := by
    have third := ExS.call_dst (d := 11) args3
      (show Gen.prog 28 = some Gen.ni_gif_decode_into from rfl) rfl body
    exact ExS.seq first (ExS.seq (checkedZero sh rfl) (ExS.seq second
      (ExS.seq (checkedZero sc rfl) (ExS.seq (ExS.set ld) (ExS.seq
        (ExS.ite cmp (truthy_boolVal false) ExS.skip) (ExS.seq third (ExS.ret (EvE.var rfl))))))))
  cases eq : gifDecodeInto d h data h.outputSize with
  | ok px =>
    have smallCode : h.minCodeSize ≤ 8 := by
      by_cases bad : h.minCodeSize > 8
      · simp [gifDecodeInto,bad] at eq
      · omega
    obtain ⟨t,body,mem,_,_⟩ := ni_gif_decode_into_exs d.length (m := s1.mem) (h := h) (ro := false)
      (d := d) (data := data) (pblk := _) (sblk := _) (stkblk := _)
      (db := bd) (dataB := dataB) (infoBd := infoBd) (outp := outp)
      (dpp := dpp) (dsp := dsp) (stp := stp) (outCap := h.outputSize) (px := px)
      input compressed info out p s stk (init smallCode).1 (init smallCode).2.1 z bases
      a.bounds a.width a.output a.interlace a.transparent col a.palette b rfl eq
    exact ⟨_,0,finish 0 t body,rfl,rfl,mem⟩
  | error e =>
    rcases ni_gif_decode_into_err_exs d.length (m := s1.mem) (h := h) (ro := false)
      (d := d) (data := data) (pblk := _) (sblk := _) (stkblk := _)
      (db := bd) (dataB := dataB) (infoBd := infoBd) (outp := outp)
      (dpp := dpp) (dsp := dsp) (stp := stp) (outCap := h.outputSize)
      input compressed info out p s stk (fun l => (init l).1) (fun l => (init l).2.1) z bases
      a.bounds a.width a.output a.interlace a.transparent col a.palette b rfl e eq with
      ⟨t,body⟩ | ⟨t,body⟩
    · exact ⟨_,e,finish e t body,rfl,Or.inl rfl⟩
    · exact ⟨_,14,finish 14 t body,rfl,Or.inr rfl⟩

end NANO.C.Proofs
