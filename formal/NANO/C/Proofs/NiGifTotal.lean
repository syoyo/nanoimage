import NANO.C.Proofs.NiGifBadHeader
import NANO.C.Proofs.NiGifCore

namespace NANO.C.Proofs
open NANO NANO.C Collect
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

theorem ni_gif_core_bad_header (m : Mem)
    (bd info data outp dp ds stk word len cap e : Nat) (d : Block)
    (hm : m bd = some d) (sz : d.length + 1024 < 2^64)
    (err : gifHeader d.length d = .error e) :
    ∃ t, ExS Gen.prog (gifCoreState m bd info data outp dp ds stk word d.length len cap)
      Gen.ni_gif_load_core.body (.ret (some (.int i32 e))) t := by
  let u := gifCoreState m bd info data outp dp ds stk word d.length len cap
  obtain ⟨v,run⟩ := ni_gif_header_error_exs m bd info d e hm sz err
  obtain ⟨pos,small⟩ := gif_header_error_range _ _ err
  have args : EvArgs Gen.prog u [.var 0,.var 1,.var 2]
      [.ptr bd 0,.int u64 d.length,.ptr info 0] :=
    EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) EvArgs.nil))
  have first := ExS.call_dst (d := 11) args (show Gen.prog 27 = some Gen.ni_gif_header from rfl)
    rfl run
  have neq : evalBin .ne (some i32) (.int i32 e) (.int i32 0) = .ok (boolVal true) := by
    rw [bin_i32_ne,toInt_i32_small (n := e) (by omega),toInt_i32_small (n := 0) (by decide),
      decide_eq_true (by omega)]
  exact ⟨_,ExS.seq first (ExS.seq_ret (ExS.ite
    (EvE.bin (EvE.var rfl) (EvE.const _) neq) (truthy_boolVal true) (ExS.ret (EvE.var rfl))))⟩

theorem gif_collect_code (d : Block) (fuel off e : Nat)
    (err : gifCollectSubblocks fuel d d.length off = .error e) : e = 12 := by
  induction fuel generalizing off with
  | zero => cases err; rfl
  | succ n ih =>
    rw [gifCollectSubblocks] at err
    split at err
    · split at err
      · contradiction
      · split at err
        · split at err
          · contradiction
          · cases err; apply ih; assumption
        · cases err; rfl
    · cases err; rfl

theorem ni_gif_core_truncated (m : Mem) (h : GifInfo)
    (bd infoBd dataB outp dpp dsp stp word cap : Nat) (d infoBlk dst blk : Block)
    (hdr : gifHeader d.length d = .ok h)
    (inputMem : m bd = some d) (initial : m infoBd = some infoBlk) (lenInfo : infoBlk.length = 40)
    (sz : d.length < 2^64)
    (collect : gifCollectSubblocks d.length d d.length h.dataOffset = .error 12)
    (oi : bd ≠ infoBd) (od : dataB ≠ infoBd) (ow : word ≠ infoBd)
    (bo : bd ≠ dataB) (wo : word ≠ dataB)
    (mdst : m dataB = some dst) (ldst : dst.length = d.length)
    (mblk : m word = some blk) (lblk : blk.length = 8) :
    ∃ t, ExS Gen.prog (gifCoreState m bd infoBd dataB outp dpp dsp stp word d.length d.length cap)
      Gen.ni_gif_load_core.body (.ret (some (.int i32 12))) t := by
  let u := gifCoreState m bd infoBd dataB outp dpp dsp stp word d.length d.length cap
  obtain ⟨v,_,hv,vi,_,vd,_,vm,ve⟩ := ni_gif_header_ok_exs m bd infoBd d.length d infoBlk h
    inputMem initial lenInfo oi (Nat.le_refl _) sz hdr
  have args : EvArgs Gen.prog u [.var 0,.var 1,.var 2]
      [.ptr bd 0,.int u64 d.length,.ptr infoBd 0] :=
    EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) EvArgs.nil))
  have first := ExS.call_dst (d := 11) args (show Gen.prog 27 = some Gen.ni_gif_header from rfl)
    rfl hv
  let sh : State := {u with mem := v.mem, locals := u.locals.upd 11 (.int i32 0)}
  have mi : sh.mem infoBd = some (gifInfoBlock h) := ve ▸ vi
  have mo : sh.mem dataB = some dst := by
    change v.mem dataB = _
    rw [vm, Mem.upd_ne _ _ od, mdst]
  have mp : sh.mem word = some blk := by
    change v.mem word = _
    rw [vm, Mem.upd_ne _ _ ow, mblk]
  have hoff := (gif_header_parsed d _ h sz hdr).bounds.2.2.2.1
  obtain ⟨w,hw,_⟩ := copyExec sh.mem bd dataB word h.dataOffset d.length d dst blk vd mo mp
    lblk bo wo sz sz (Nat.le_of_eq ldst.symm) hoff
  have bad := copySpec_truncated d d.length d.length h.dataOffset [] (by simp) collect
  rw [bad] at hw
  have args2 : EvArgs Gen.prog sh [.var 0,.var 1,offsetExpr,.var 3,.var 4,.var 10]
      [.ptr bd 0,.int u64 d.length,.int u64 h.dataOffset,.ptr dataB 0,.int u64 d.length,.ptr word 0] :=
    EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) (EvArgs.cons (offEval sh infoBd h mi rfl hoff)
      (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) EvArgs.nil)))))
  have second := ExS.call_dst (d := 11) args2
    (show Gen.prog 84 = some Gen.ni_gif_collect from rfl) rfl hw
  exact ⟨_,ExS.seq first (ExS.seq
    (ExS.ite (EvE.bin (EvE.var rfl) (EvE.const _) (bin_i32_ne 0 0)) (bc := false) rfl ExS.skip)
    (ExS.seq second (ExS.seq_ret (ExS.ite
      (EvE.bin (EvE.var rfl) (EvE.const _) (bin_i32_ne 12 0)) (bc := true) rfl
      (ExS.ret (EvE.var rfl))))))⟩

/-- Size the data buffer from the count pass. A failed count can be replayed
with a full input-sized buffer. No buffers are accessed on header failure. -/
def gifCoreSizes (d : Block) : Nat × Nat :=
  match gifHeader d.length d with
  | .error _ => (0,0)
  | .ok g =>
    match gifCollectSubblocks d.length d d.length g.dataOffset with
    | .error _ => (d.length,0)
    | .ok (data,_) => (data.length,g.outputSize)

def gifCoreVerdict (d : Block) (code outp : Nat) (t : State) : Prop :=
  match gifHeader d.length d with
  | .error e => code = e
  | .ok g =>
    match gifCollectSubblocks d.length d d.length g.dataOffset with
    | .error e => code = e
    | .ok (data,_) =>
      match gifDecodeInto d g data g.outputSize with
      | .ok px => code = 0 ∧ t.mem outp = some px
      | .error e => code = e ∨ code = 14

theorem ni_gif_core_total (m : Mem)
    (bd infoBd dataB outp dpp dsp stp imageBd word : Nat) (d infoBlk : Block)
    (inputMem : m bd = some d) (initial : m infoBd = some infoBlk) (lenInfo : infoBlk.length = 40)
    (safe : d.length ≤ (2^64-17)/8)
    (buf : GifCollectBuffers m word bd infoBd dataB outp dpp dsp stp imageBd (gifCoreSizes d).1)
    (bases : GifBasesDistinct bd dataB outp dpp dsp stp)
    (extra : GifLoadBasesDistinct infoBd imageBd bd dataB outp dpp dsp stp)
    (out : m outp = some (List.replicate (gifCoreSizes d).2 0))
    (p : m dpp = some (List.replicate gifPrefixSize 0))
    (s : m dsp = some (List.replicate gifSuffixSize 0))
    (stk : m stp = some (List.replicate gifStackSize 0)) :
    ∃ t code, ExS Gen.prog
      (gifCoreState m bd infoBd dataB outp dpp dsp stp word d.length
        (gifCoreSizes d).1 (gifCoreSizes d).2)
      Gen.ni_gif_load_core.body (.ret (some (.int i32 code))) t ∧ gifCoreVerdict d code outp t := by
  unfold gifCoreVerdict gifCoreSizes at *
  cases hdr : gifHeader d.length d with
  | error e =>
    obtain ⟨t,run⟩ := ni_gif_core_bad_header m bd infoBd dataB outp dpp dsp stp word 0 0 e d
      inputMem (by omega) hdr
    exact ⟨t,e,run,rfl⟩
  | ok g =>
    cases col : gifCollectSubblocks d.length d d.length g.dataOffset with
    | error e =>
      have eq := gif_collect_code _ _ _ _ col
      subst e
      simp only [hdr,col] at buf ⊢
      obtain ⟨dst,md,ld⟩ := buf.output
      obtain ⟨blk,mw,lw⟩ := buf.scratch
      obtain ⟨t,run⟩ := ni_gif_core_truncated m g bd infoBd dataB outp dpp dsp stp word 0
        d infoBlk dst blk hdr inputMem initial lenInfo (by omega) col extra.info_bd.symm
        extra.info_data.symm buf.info_ne.symm bases.ab buf.data_ne.symm md ld mw lw
      exact ⟨t,12,run,rfl⟩
    | ok pair =>
      obtain ⟨data,stop⟩ := pair
      simp only [hdr,col] at buf out ⊢
      obtain ⟨t,code,run,_,res⟩ := ni_gif_core_collected m g bd infoBd dataB outp dpp dsp stp
        imageBd word stop d infoBlk data hdr inputMem initial lenInfo safe col buf bases extra
        out p s stk
      exact ⟨t,code,run,res⟩

end NANO.C.Proofs
