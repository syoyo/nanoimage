import NANO.C.Proofs.NiInfoSpec
import NANO.C.Proofs.NiGifTotal
import NANO.C.Proofs.NiBmpTotal
import NANO.C.Proofs.NiTgaLoadCompose

namespace NANO.C.Proofs.Info
open NANO NANO.C
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def gifValues (h : GifInfo) : Values := ⟨h.width,h.height,4,8,h.outputSize/h.height,h.outputSize⟩

theorem gif_total (m : Mem) (bd ip o scratch : Nat) (d init : Block)
    (input : m bd = some d) (sz : d.length + 1024 < 2^64)
    (parsed : m ip = some init) (len : init.length = 40)
    (out : m o = some (List.replicate 40 0)) (bi : bd ≠ ip) (io : ip ≠ o) :
    Refines .gif m bd d.length ip o scratch ((gifHeader d.length d).map gifValues) := by
  cases hdr : gifHeader d.length d with
  | error e =>
    obtain ⟨t,run⟩ := ni_gif_header_error_exs m bd ip d e input sz hdr
    obtain ⟨pos,small⟩ := gif_header_error_range d e hdr
    exact reject (k := .gif) io pos (by omega) run
  | ok h =>
    have a := gif_header_parsed d _ h (by omega) hdr
    obtain ⟨t,b,run,read,_,_,_,mem,eq⟩ := ni_gif_header_ok_exs m bd ip _ d init h input parsed
      len bi (Nat.le_refl _) (by omega) hdr
    subst b
    apply accept (k := .gif) io (gifInfoBlock h) (gifValues h) run _ read
    · simp [minimum]
    · have ⟨s,_,_,_,w,y,_⟩ := a.bounds
      unfold gifValues fromBlock get
      simp only [show u16.bytes = 2 from rfl,show u64.bytes = 8 from rfl,
        gifInfoBlock_u16_32,gifInfoBlock_u16_34,gifInfoBlock_u64_0,decodeLE_encodeLE,
        Nat.mod_eq_of_lt (show h.width < 256^2 from w),
        Nat.mod_eq_of_lt (show h.height < 256^2 from y),
        Nat.mod_eq_of_lt (show h.outputSize < 256^8 from s)]
    · exact Nat.ne_of_gt a.height
    · intro eq; cases eq
    · rw [mem,Mem.upd_ne _ _ io.symm,out]

theorem get_of_load {m : Mem} {ip off val : Nat} {t : IntTy} {b : Block}
    (mem : m ip = some b) (len : off+t.bytes ≤ b.length)
    (ld : load m (.int t) (.ptr ip off) = .ok (.int t val)) :
    get b t off = val := by
  rw [load_int_some _ _ _ _ _ mem len] at ld
  cases ld
  rfl

def tgaValues (h : TgaInfo) : Values :=
  ⟨h.width,h.height,h.channels,8,h.outputSize/h.height,h.outputSize⟩

private theorem tga_range (d : Block) (size e : Nat)
    (hHdr : tgaHeader size d = .error e) : 0 < e ∧ e ≤ 7 := by
  unfold tgaHeader at hHdr
  by_cases a : size < 18
  · rw [ite_eq_left a] at hHdr; cases hHdr; decide
  by_cases b : rd16le d 12 = 0 ∨ rd16le d 14 = 0
  · rw [ite_eq_right a] at hHdr; simp only [ite_eq_left b, Except.bind, Bind.bind, pure, Except.pure] at hHdr; cases hHdr; decide
  by_cases c : byteAt d 1 ≠ 0
  · simp only [ite_eq_right a, ite_eq_right b, ite_eq_left c, Except.bind, Bind.bind, pure, Except.pure] at hHdr; cases hHdr; decide
  by_cases e : byteAt d 2 ≠ 2 ∧ byteAt d 2 ≠ 3 ∧ byteAt d 2 ≠ 10 ∧ byteAt d 2 ≠ 11
  · simp only [ite_eq_right a, ite_eq_right b, ite_eq_right c, ite_eq_left e, Except.bind, Bind.bind, pure, Except.pure] at hHdr; cases hHdr; decide
  simp only [ite_eq_right a, ite_eq_right b, ite_eq_right c, ite_eq_right e, Except.bind, Bind.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at hHdr
  repeat' (split at hHdr <;> try contradiction)
  all_goals cases hHdr <;> decide

theorem tga_total (m : Mem) (bd o scratch : Nat) (d init : Block)
    (input : m bd = some d) (sz : d.length < 2^64)
    (parsed : m 3 = some init) (len : init.length = 32)
    (out : m o = some (List.replicate 40 0)) (io : 3 ≠ o) :
    Refines .tga m bd d.length 3 o scratch ((tgaHeader d.length d).map tgaValues) := by
  obtain ⟨t,run,other,read⟩ := ni_tga_header_exs m bd d input _ (Nat.le_refl _) sz init parsed len false rfl
  cases hHdr : tgaHeader d.length d with
  | error e =>
    have bounds := tga_range d d.length e hHdr
    simp only [tgaHeaderCode,hHdr] at run
    exact reject (k := .tga) (e := e) (bd := bd) (n := d.length) (t := t) io bounds.1 (by omega) run
  | ok h =>
    simp only [tgaHeaderCode,hHdr] at read run
    obtain ⟨_,w,y,ys,_,_,_,_,_,eq,ch⟩ := tga_parsed _ _ h hHdr
    have len' := tgaHeaderBlock_length init h len
    have small : h.outputSize < 2^64 := by
      have := Nat.mul_le_mul (Nat.le_of_lt w) (Nat.le_of_lt ys)
      rcases ch with q|q|q <;> rw [eq,q] <;> omega
    have rw' := get_of_load read (by rw [len']; decide) (tgaHeaderBlock_load16 _ _ _ read len (by omega))
    have ry := get_of_load read (by rw [len']; decide) (tgaHeaderBlock_load20 _ _ _ read len (by omega))
    have rc := get_of_load read (by rw [len']; decide) (tgaHeaderBlock_load24 _ _ _ read len (by omega))
    have rs : get (tgaHeaderBlock init h) u64 0 = h.outputSize := by
      unfold get tgaHeaderBlock
      rw [List.drop_zero]
      simp only [List.append_assoc,show u64.bytes = 8 from rfl]
      have take (tail : Block) : (encodeLE 8 h.outputSize ++ tail).take 8 = encodeLE 8 h.outputSize := by
        simpa only [encodeLE_length] using List.take_left (l₁ := encodeLE 8 h.outputSize) (l₂ := tail)
      rw [take,decodeLE_enc8 _ small]
    refine accept (k := .tga) (t := t) io (tgaHeaderBlock init h) (tgaValues h) run
      (by rw [other o io.symm,out]) read ?_ ?_ ?_ ?_
    · rw [len']; decide
    · simp only [fromBlock,tgaValues,rw',ry,rc,rs]
    · exact Nat.ne_of_gt y
    · intro eq; cases eq

def bmpValues (h : BmpInfo) : Values :=
  ⟨h.width,h.height,h.channels,8,h.outSize/h.height,h.outSize⟩

theorem bmp_total (m : Mem) (bd o scratch : Nat) (d init : Block)
    (input : m bd = some d) (sz : d.length < 2^64)
    (parsed : m 3 = some init) (len : init.length = 48)
    (out : m o = some (List.replicate 40 0)) (io : 3 ≠ o) :
    Refines .bmp m bd d.length 3 o scratch ((bmpHeader d.length d).map bmpValues) := by
  obtain ⟨t,run,post⟩ := ni_bmp_header_exs m bd d input _ (Nat.le_refl _) sz init parsed len false rfl
  rcases bmp_header_cases d.length d with ⟨sig,lay,geo,arith,pal⟩ | ⟨ne,le⟩
  · have hdr := bmpHeader_ok_of_stages _ _ sig lay geo arith pal
    simp only [bmpHeaderCode,hdr] at run ⊢
    obtain ⟨b,read,blen⟩ := post.1 sig lay geo arith pal
    obtain ⟨_,_,_,s,_,_,w,y,_,_,_,_,_,ch,_⟩ := bmpHeaderInfoOf_stage_facts d sz geo arith pal
    have pos : (bmpHeaderInfoOf d).height ≠ 0 := by
      have h : NANO.toInt32 (rd32le d 22) ≠ 0 := by
        intro z
        simp [bmpGeometryCode,z] at geo
      exact Int.natAbs_ne_zero.mpr h
    apply accept (k := .bmp) io _ (bmpValues (bmpHeaderInfoOf d)) run _ read
    · rw [bmpHeaderFinalBlock_length _ _ blen]; decide
    · have c : (bmpHeaderInfoOf d).channels < 256 := by omega
      simp only [bmpHeaderInfoOf] at s w y c
      simp only [fromBlock,get,show u32.bytes = 4 from rfl,show u8.bytes = 1 from rfl,
        show u64.bytes = 8 from rfl,bmpHeaderFinalBlock_width d b blen,bmpHeaderFinalBlock_height d b blen,
        bmpHeaderFinalBlock_channels d b blen,bmpHeaderFinalBlock_outSize d b blen,
        decodeLE_enc4 _ w,decodeLE_enc4 _ y,decodeLE_enc1 _ c,decodeLE_enc8 _ s]
      rfl
    · exact pos
    · intro eq; cases eq
    · rw [post.2 sig lay geo arith pal o io.symm,out]
  · unfold bmpHeaderCode at ne le run
    cases hdr : bmpHeader d.length d with
    | ok h => simp [hdr] at ne
    | error e =>
      simp only [hdr] at ne le run
      exact reject (k := .bmp) (e := e) (bd := bd) (n := d.length) (t := t) io (by omega) (by omega) run

end NANO.C.Proofs.Info
