/-
  GIF load tail with generated header, size, collection and decode calls.
  Allocation remains external. The compressed buffer starts with arbitrary
  contents and has the exact payload length. Empty streams skip the copy.
-/
import NANO.C.Proofs.NiGifCollectCalls
import NANO.C.Proofs.NiGifDecodeTop

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ### The 32-byte `ni_image` block -/

/-- The metadata block written by the GIF load tail: width@0, height@4,
    channels@8, bit_depth@9, data_size@16, data@24 (LP64 layout). -/
def gifImageBlock (h : GifInfo) (pixels : Nat) : List UInt8 :=
  encodeLE 4 h.width ++ encodeLE 4 h.height ++ [4, 8] ++
    List.replicate 6 0 ++ encodeLE 8 h.outputSize ++
      encodeLE 8 (ptrPack (.ptr pixels 0))

@[simp] theorem gifImageBlock_length (h : GifInfo) (pixels : Nat) :
    (gifImageBlock h pixels).length = 32 := by
  simp [gifImageBlock, encodeLE_length]

/-! ### Load predicates and buffer requirements -/

/-- Header-success conclusion consumed by the load composition.  The memory
    after the header call is the initial memory with the 40-byte info block
    written at `infoBd`, and that block is exactly `gifInfoBlock h`. -/
def GifHeaderOkExs (m : Mem) (bd infoBd size : Nat) (d infoBlk : List UInt8)
    (h : GifInfo) (ro : Bool) : Prop :=
  ∃ sH, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr infoBd 0], m, ro⟩
      Gen.ni_gif_header.body (.ret (some (.int i32 0))) sH ∧
    sH.mem infoBd = some infoBlk ∧ sH.mem bd = some d ∧
    sH.mem = m.upd infoBd infoBlk ∧ sH.ro = ro ∧
    infoBlk = gifInfoBlock h

/-- Header error conclusion consumed by the load error companion. -/
def GifHeaderErrExs (m : Mem) (bd infoBd size e : Nat) (ro : Bool) : Prop :=
  ∃ sH blkF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr infoBd 0], m, ro⟩
      Gen.ni_gif_header.body (.ret (some (.int i32 e))) sH ∧
    sH.mem = m.upd infoBd blkF

/-- Caller-owned compressed storage and a separate eight-byte size word.
    Neither buffer is assumed to contain the result. -/
structure GifCollectBuffers (m : Mem) (word bd info data outp dp ds stk image len : Nat) : Prop where
  output : ∃ dst, m data = some dst ∧ dst.length = len
  scratch : ∃ blk, m word = some blk ∧ blk.length = 8
  input_ne : bd ≠ word
  info_ne : info ≠ word
  data_ne : data ≠ word
  out_ne : outp ≠ word
  dp_ne : dp ≠ word
  ds_ne : ds ≠ word
  stk_ne : stk ≠ word
  image_ne : image ≠ word

/-- The collector/info/image bases are distinct from the decoder's six bases
    (which the decoder may write). -/
structure GifLoadBasesDistinct (infoBd imageBd bd dataB outp dpp dsp stp : Nat) : Prop where
  info_bd : infoBd ≠ bd
  info_data : infoBd ≠ dataB
  info_out : infoBd ≠ outp
  info_p : infoBd ≠ dpp
  info_s : infoBd ≠ dsp
  info_stk : infoBd ≠ stp
  info_image : infoBd ≠ imageBd
  image_bd : imageBd ≠ bd
  image_data : imageBd ≠ dataB
  image_out : imageBd ≠ outp
  image_p : imageBd ≠ dpp
  image_s : imageBd ≠ dsp
  image_stk : imageBd ≠ stp

/-! ### Hand-written load statement and entry state -/

/-- Locals for the GIF load tail: bytes, size, info pointer, header code,
    collected stream, stream length, pixels, capacity, three scratch tables,
    output `ni_image` pointer, decode code, and size word. -/
def gifLoadState (bd infoBd dataB outp dpp dsp stp imageBd size word outCap : Nat)
    (m : Mem) (ro : Bool) : State :=
  ⟨frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
    ([.ptr bd 0, .int u64 size, .ptr infoBd 0, .int i32 0,
      .ptr dataB 0, .int u64 0, .ptr outp 0, .int u64 outCap,
      .ptr dpp 0, .ptr dsp 0, .ptr stp 0, .ptr imageBd 0,
      .int i32 0, .ptr word 0] : List Val), m, ro⟩

/-- Metadata tail storing the `ni_image` fields after a successful decode. -/
def gifMetaTail : Stmt :=
  .seq (.store (.int u32) (.field (.var 11) 0)
      (.cast u32 (.load (.int ⟨16, false⟩) (.field (.var 2) 32))))
  (.seq (.store (.int u32) (.field (.var 11) 4)
      (.cast u32 (.load (.int ⟨16, false⟩) (.field (.var 2) 34))))
  (.seq (.store (.int ⟨8, false⟩) (.field (.var 11) 8) (.const (.int ⟨8, false⟩ 4)))
  (.seq (.store (.int ⟨8, false⟩) (.field (.var 11) 9) (.const (.int ⟨8, false⟩ 8)))
  (.seq (.store (.int u64) (.field (.var 11) 16)
      (.load (.int ⟨64, false⟩) (.field (.var 2) 0)))
    (.store .ptr (.field (.var 11) 24) (.var 6))))))

/-- Header call, header-error gate, collection, decode call, decode-error gate, metadata
    tail, return 0 — matching the verified load-tail shape. -/
def gifLoadStmt : Stmt :=
  .seq (.call (some 3) 27 [(.var 0), (.var 1), (.var 2)])
    (.seq (.seq (.ite (.bin .ne (some i32) (.var 3) (.const (.int i32 0)))
            (.ret (some (.var 3))) .skip)
      Collect.calls) (.seq (.call (some 12) 28
              [(.var 0), (.var 4), (.var 5), (.var 2), (.var 6),
               (.var 7), (.var 8), (.var 9), (.var 10), (.var 1)])
        (.seq (.ite (.bin .ne (some i32) (.var 12) (.const (.int i32 0)))
                (.ret (some (.var 12))) .skip)
          (.seq gifMetaTail
            (.ret (some (.const (.int i32 0))))))))

/-! ### Arithmetic and memory helper lemmas -/

private theorem gifCast_u16_u32_small (n : Nat) (h : n < 65536) :
    evalCast u32 (.int ⟨16, false⟩ n) = .ok (.int u32 n) := by
  have hp : n < 4294967296 := by omega
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hp]

private theorem gifSplice_len4 (blk : List UInt8) (o v : Nat) (ho : o + 4 ≤ blk.length) :
    (blk.take o ++ encodeLE 4 v ++ blk.drop (o + 4)).length = blk.length := by
  simp [List.length_append, List.length_take, List.length_drop, encodeLE_length]
  omega

private theorem gifSplice_len8 (blk : List UInt8) (o v : Nat) (ho : o + 8 ≤ blk.length) :
    (blk.take o ++ encodeLE 8 v ++ blk.drop (o + 8)).length = blk.length := by
  simp [List.length_append, List.length_take, List.length_drop, encodeLE_length]
  omega

private theorem gifSplice_len1 (blk : List UInt8) (o v : Nat) (ho : o + 1 ≤ blk.length) :
    (blk.take o ++ encodeLE 1 v ++ blk.drop (o + 1)).length = blk.length := by
  simp [List.length_append, List.length_take, List.length_drop, encodeLE_length]
  omega

private theorem gifStore_u32 (m : Mem) (b : Nat) (obl : List UInt8) (hm : m b = some obl)
    (off v : Nat) (ho : off + 4 ≤ obl.length) (hv : v < 4294967296) :
    store m (.int u32) (.ptr b off) (.int u32 v) =
      .ok (m.upd b (obl.take off ++ encodeLE 4 v ++ obl.drop (off + 4))) := by
  have hbytes : IntTy.bytes u32 = 4 := rfl
  have hlen : (encodeLE 4 v).length = 4 := encodeLE_length 4 v
  simp only [store, writeBytes, hm, hbytes, hlen]
  rw [ite_true, if_pos ho]

private theorem gifStore_ptr (m : Mem) (b : Nat) (obl : List UInt8) (hm : m b = some obl)
    (off : Nat) (v : Val) (ho : off + 8 ≤ obl.length) :
    store m .ptr (.ptr b off) v =
      .ok (m.upd b (obl.take off ++ encodeLE 8 (ptrPack v) ++ obl.drop (off + 8))) := by
  have hlen : (encodeLE 8 (ptrPack v)).length = 8 := encodeLE_length 8 (ptrPack v)
  simp only [store, writeBytes, hm, hlen]
  rw [if_pos ho]

private theorem gifLoad_field_u16 (h : GifInfo) (s : State) (b off v : Nat)
    (hl : s.locals 2 = some (.ptr b 0))
    (hm : s.mem b = some (gifInfoBlock h))
    (ho : off + 2 ≤ 40)
    (hsl : ((gifInfoBlock h).drop off).take 2 = encodeLE 2 v)
    (hv : v < 65536) :
    EvE Gen.prog s (.load (.int ⟨16, false⟩) (.field (.var 2) off))
      (.int ⟨16, false⟩ v) := by
  have hlen : (gifInfoBlock h).length = 40 := gifInfoBlock_length h
  have hk : 0 + off ≤ (gifInfoBlock h).length := by omega
  have hp : EvE Gen.prog s (.field (.var 2) off) (.ptr b off) :=
    EvE.field (EvE.var hl) (by simpa [hlen] using ptrAddN_ok (m := s.mem) hm hk)
  have ho' : off + 2 ≤ (gifInfoBlock h).length := by omega
  exact EvE.load hp (gif_load_u16 s.mem b off v (gifInfoBlock h) hm ho' hsl hv)

private theorem gifLoad_field_u64 (h : GifInfo) (s : State) (b off v : Nat)
    (hl : s.locals 2 = some (.ptr b 0))
    (hm : s.mem b = some (gifInfoBlock h))
    (ho : off + 8 ≤ 40)
    (hsl : ((gifInfoBlock h).drop off).take 8 = encodeLE 8 v)
    (hv : v < 18446744073709551616) :
    EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 2) off))
      (.int ⟨64, false⟩ v) := by
  have hlen : (gifInfoBlock h).length = 40 := gifInfoBlock_length h
  have hk : 0 + off ≤ (gifInfoBlock h).length := by omega
  have hp : EvE Gen.prog s (.field (.var 2) off) (.ptr b off) :=
    EvE.field (EvE.var hl) (by simpa [hlen] using ptrAddN_ok (m := s.mem) hm hk)
  have ho' : off + 8 ≤ (gifInfoBlock h).length := by omega
  exact EvE.load hp (gif_load_u64 s.mem b off v (gifInfoBlock h) hm ho' hsl hv)

/-- The six metadata stores transform a zeroed 32-byte block into
    `gifImageBlock h outp`. -/
private theorem gifImageBlock_of_stores (h : GifInfo) (outp : Nat)
    (m : Mem) (imageBd : Nat) (infoBd : Nat)
    (hImage0 : m imageBd = some (List.replicate 32 0))
    (s : State) (hmem : s.mem = m) (hro : s.ro = false)
    (h2 : s.locals 2 = some (.ptr infoBd 0))
    (h6 : s.locals 6 = some (.ptr outp 0))
    (h11 : s.locals 11 = some (.ptr imageBd 0))
    (hInfo : m infoBd = some (gifInfoBlock h))
    (hne_oi : outp ≠ infoBd) (hne_pi : imageBd ≠ infoBd)
    (hWidthLt : h.width < 65536) (hHeightLt : h.height < 65536)
    (hOut64 : h.outputSize < 18446744073709551616) :
    ∃ s', ExS Gen.prog s gifMetaTail .normal s' ∧
      s'.mem imageBd = some (gifImageBlock h outp) ∧ s'.ro = false ∧
      (∀ j, j ≠ imageBd → s'.mem j = s.mem j) := by
  let blk0 : List UInt8 := List.replicate 32 0
  have hMem0 : s.mem imageBd = some blk0 := by rw [hmem]; exact hImage0
  have hInfo0 : s.mem infoBd = some (gifInfoBlock h) := by rw [hmem]; exact hInfo
  have hMemInfo : ∀ (sK : State), sK.locals = s.locals →
      sK.mem infoBd = some (gifInfoBlock h) →
      sK.locals 2 = some (.ptr infoBd 0) →
      EvE Gen.prog sK (.load (.int ⟨16, false⟩) (.field (.var 2) 32))
        (.int ⟨16, false⟩ h.width) := by
    intro sK _ hmK hlK
    exact gifLoad_field_u16 h sK infoBd 32 h.width hlK hmK (by omega)
      (gifInfoBlock_u16_32 h) hWidthLt
  have hLoadW : EvE Gen.prog s (.load (.int ⟨16, false⟩) (.field (.var 2) 32))
      (.int ⟨16, false⟩ h.width) :=
    hMemInfo s rfl hInfo0 h2
  have hCastW : EvE Gen.prog s (.cast u32 (.load (.int ⟨16, false⟩) (.field (.var 2) 32)))
      (.int u32 h.width) := EvE.cast hLoadW (gifCast_u16_u32_small h.width hWidthLt)
  have hFieldImg0 : EvE Gen.prog s (.field (.var 11) 0) (.ptr imageBd 0) :=
    EvE.field (EvE.var h11)
      (by simpa using ptrAddN_ok (m := s.mem) hMem0 (by simp [blk0]))
  let blk1 : List UInt8 := blk0.take 0 ++ encodeLE 4 h.width ++ blk0.drop 4
  let s1 : State := { s with mem := s.mem.upd imageBd blk1 }
  have hSt1 : ExS Gen.prog s (.store (.int u32) (.field (.var 11) 0)
      (.cast u32 (.load (.int ⟨16, false⟩) (.field (.var 2) 32)))) .normal s1 := by
    refine ExS.store hFieldImg0 hCastW hro ?_
    show store s.mem (.int u32) (.ptr imageBd 0) (.int u32 h.width) =
      .ok (s.mem.upd imageBd blk1)
    exact gifStore_u32 s.mem imageBd blk0 hMem0 0 h.width (by simp [blk0])
      (by omega)
  have hMem1 : s1.mem imageBd = some blk1 := by simp [s1, Mem.upd]
  have hInfo1 : s1.mem infoBd = some (gifInfoBlock h) := by
    show (s.mem.upd imageBd blk1) infoBd = some (gifInfoBlock h)
    simp [Mem.upd, Ne.symm hne_pi, hInfo0]
  have h2_1 : s1.locals 2 = some (.ptr infoBd 0) := h2
  have h11_1 : s1.locals 11 = some (.ptr imageBd 0) := h11
  have hLen1 : blk1.length = 32 := by
    dsimp only [blk1]
    rw [gifSplice_len4 blk0 0 h.width (by simp [blk0])]
    simp [blk0]
  have hLoadH : EvE Gen.prog s1 (.load (.int ⟨16, false⟩) (.field (.var 2) 34))
      (.int ⟨16, false⟩ h.height) :=
    gifLoad_field_u16 h s1 infoBd 34 h.height h2_1 hInfo1 (by omega)
      (gifInfoBlock_u16_34 h) hHeightLt
  have hCastH : EvE Gen.prog s1 (.cast u32 (.load (.int ⟨16, false⟩) (.field (.var 2) 34)))
      (.int u32 h.height) := EvE.cast hLoadH (gifCast_u16_u32_small h.height hHeightLt)
  have hk4 : 0 + 4 ≤ blk1.length := by omega
  have hFieldImg4 : EvE Gen.prog s1 (.field (.var 11) 4) (.ptr imageBd 4) :=
    EvE.field (EvE.var h11_1)
      (by simpa using ptrAddN_ok (m := s1.mem) hMem1 hk4)
  let blk2 : List UInt8 := blk1.take 4 ++ encodeLE 4 h.height ++ blk1.drop 8
  let s2 : State := { s1 with mem := s1.mem.upd imageBd blk2 }
  have hSt2 : ExS Gen.prog s1 (.store (.int u32) (.field (.var 11) 4)
      (.cast u32 (.load (.int ⟨16, false⟩) (.field (.var 2) 34)))) .normal s2 := by
    refine ExS.store hFieldImg4 hCastH (by simpa [s1] using hro) ?_
    show store s1.mem (.int u32) (.ptr imageBd 4) (.int u32 h.height) =
      .ok (s1.mem.upd imageBd blk2)
    exact gifStore_u32 s1.mem imageBd blk1 hMem1 4 h.height (by rw [hLen1]; omega)
      (by omega)
  have hMem2 : s2.mem imageBd = some blk2 := by simp [s2, Mem.upd]
  have hInfo2 : s2.mem infoBd = some (gifInfoBlock h) := by
    show (s1.mem.upd imageBd blk2) infoBd = some (gifInfoBlock h)
    simp [Mem.upd, Ne.symm hne_pi, hInfo1]
  have h2_2 : s2.locals 2 = some (.ptr infoBd 0) := h2_1
  have h11_2 : s2.locals 11 = some (.ptr imageBd 0) := h11_1
  have hLen2 : blk2.length = 32 := by
    dsimp only [blk2]
    rw [gifSplice_len4 blk1 4 h.height (by rw [hLen1]; omega)]
    exact hLen1
  have hk8 : 0 + 8 ≤ blk2.length := by omega
  have hFieldImg8 : EvE Gen.prog s2 (.field (.var 11) 8) (.ptr imageBd 8) :=
    EvE.field (EvE.var h11_2)
      (by simpa using ptrAddN_ok (m := s2.mem) hMem2 hk8)
  have hValC : EvE Gen.prog s2 (.const (.int ⟨8, false⟩ 4)) (.int ⟨8, false⟩ 4) :=
    EvE.const _
  let blk3 : List UInt8 := blk2.take 8 ++ encodeLE 1 4 ++ blk2.drop 9
  let s3 : State := { s2 with mem := s2.mem.upd imageBd blk3 }
  have hSt3 : ExS Gen.prog s2
      (.store (.int ⟨8, false⟩) (.field (.var 11) 8) (.const (.int ⟨8, false⟩ 4)))
      .normal s3 := by
    refine ExS.store hFieldImg8 hValC (by simpa [s2, s1] using hro) ?_
    show store s2.mem (.int ⟨8, false⟩) (.ptr imageBd 8) (.int ⟨8, false⟩ 4) =
      .ok (s2.mem.upd imageBd blk3)
    exact gif_store_u8 s2.mem imageBd blk2 hMem2 8 4 (by rw [hLen2]; omega) (by decide)
  have hMem3 : s3.mem imageBd = some blk3 := by simp [s3, Mem.upd]
  have h011_3 : s3.locals 11 = some (.ptr imageBd 0) := h11_2
  have hLen3 : blk3.length = 32 := by
    dsimp only [blk3]
    rw [gifSplice_len1 blk2 8 4 (by rw [hLen2]; omega)]
    exact hLen2
  have hk9 : 0 + 9 ≤ blk3.length := by omega
  have hFieldImg9 : EvE Gen.prog s3 (.field (.var 11) 9) (.ptr imageBd 9) :=
    EvE.field (EvE.var h011_3)
      (by simpa using ptrAddN_ok (m := s3.mem) hMem3 hk9)
  have hValD : EvE Gen.prog s3 (.const (.int ⟨8, false⟩ 8)) (.int ⟨8, false⟩ 8) :=
    EvE.const _
  let blk4 : List UInt8 := blk3.take 9 ++ encodeLE 1 8 ++ blk3.drop 10
  let s4 : State := { s3 with mem := s3.mem.upd imageBd blk4 }
  have hSt4 : ExS Gen.prog s3
      (.store (.int ⟨8, false⟩) (.field (.var 11) 9) (.const (.int ⟨8, false⟩ 8)))
      .normal s4 := by
    refine ExS.store hFieldImg9 hValD (by simpa [s3, s2, s1] using hro) ?_
    show store s3.mem (.int ⟨8, false⟩) (.ptr imageBd 9) (.int ⟨8, false⟩ 8) =
      .ok (s3.mem.upd imageBd blk4)
    exact gif_store_u8 s3.mem imageBd blk3 hMem3 9 8 (by rw [hLen3]; omega) (by decide)
  have hMem4 : s4.mem imageBd = some blk4 := by simp [s4, Mem.upd]
  have hInfo4 : s4.mem infoBd = some (gifInfoBlock h) := by
    show (s3.mem.upd imageBd blk4) infoBd = some (gifInfoBlock h)
    have hs3 : s3.mem infoBd = some (gifInfoBlock h) := by
      show (s2.mem.upd imageBd blk3) infoBd = some (gifInfoBlock h)
      simp [Mem.upd, Ne.symm hne_pi, hInfo2]
    simp [Mem.upd, Ne.symm hne_pi, hs3]
  have h2_4 : s4.locals 2 = some (.ptr infoBd 0) := h2_2
  have h11_4 : s4.locals 11 = some (.ptr imageBd 0) := h11_2
  have hLen4 : blk4.length = 32 := by
    dsimp only [blk4]
    rw [gifSplice_len1 blk3 9 8 (by rw [hLen3]; omega)]
    exact hLen3
  have hLoadS : EvE Gen.prog s4 (.load (.int ⟨64, false⟩) (.field (.var 2) 0))
      (.int ⟨64, false⟩ h.outputSize) :=
    gifLoad_field_u64 h s4 infoBd 0 h.outputSize h2_4 hInfo4 (by omega)
      (gifInfoBlock_u64_0 h) hOut64
  have hk16 : 0 + 16 ≤ blk4.length := by omega
  have hFieldImg16 : EvE Gen.prog s4 (.field (.var 11) 16) (.ptr imageBd 16) :=
    EvE.field (EvE.var h11_4)
      (by simpa using ptrAddN_ok (m := s4.mem) hMem4 hk16)
  let blk5 : List UInt8 := blk4.take 16 ++ encodeLE 8 h.outputSize ++ blk4.drop 24
  let s5 : State := { s4 with mem := s4.mem.upd imageBd blk5 }
  have hSt5 : ExS Gen.prog s4 (.store (.int u64) (.field (.var 11) 16)
      (.load (.int ⟨64, false⟩) (.field (.var 2) 0))) .normal s5 := by
    refine ExS.store hFieldImg16 hLoadS (by simpa [s4, s3, s2, s1] using hro) ?_
    show store s4.mem (.int u64) (.ptr imageBd 16) (.int u64 h.outputSize) =
      .ok (s4.mem.upd imageBd blk5)
    exact gif_store_u64 s4.mem imageBd blk4 hMem4 16 h.outputSize (by rw [hLen4]; omega)
      hOut64
  have hMem5 : s5.mem imageBd = some blk5 := by simp [s5, Mem.upd]
  have h11_5 : s5.locals 11 = some (.ptr imageBd 0) := h11_4
  have h6_5 : s5.locals 6 = some (.ptr outp 0) := h6
  have hLen5 : blk5.length = 32 := by
    dsimp only [blk5]
    rw [gifSplice_len8 blk4 16 h.outputSize (by rw [hLen4]; omega)]
    exact hLen4
  have hk24 : 0 + 24 ≤ blk5.length := by omega
  have hFieldImg24 : EvE Gen.prog s5 (.field (.var 11) 24) (.ptr imageBd 24) :=
    EvE.field (EvE.var h11_5)
      (by simpa using ptrAddN_ok (m := s5.mem) hMem5 hk24)
  have hValPix : EvE Gen.prog s5 (.var 6) (.ptr outp 0) := EvE.var h6_5
  let blk6 : List UInt8 := blk5.take 24 ++ encodeLE 8 (ptrPack (.ptr outp 0)) ++ blk5.drop 32
  let s6 : State := { s5 with mem := s5.mem.upd imageBd blk6 }
  have hSt6 : ExS Gen.prog s5 (.store .ptr (.field (.var 11) 24) (.var 6)) .normal s6 := by
    refine ExS.store hFieldImg24 hValPix (by simpa [s5, s4, s3, s2, s1] using hro) ?_
    show store s5.mem .ptr (.ptr imageBd 24) (.ptr outp 0) =
      .ok (s5.mem.upd imageBd blk6)
    exact gifStore_ptr s5.mem imageBd blk5 hMem5 24 (.ptr outp 0)
      (by rw [hLen5]; omega)
  have hMem6 : s6.mem imageBd = some blk6 := by simp [s6, Mem.upd]
  let blkW : List UInt8 := encodeLE 4 h.width ++ List.replicate 28 0
  let blkWH : List UInt8 := encodeLE 4 h.width ++ encodeLE 4 h.height ++ List.replicate 24 0
  let blkC : List UInt8 := encodeLE 4 h.width ++ encodeLE 4 h.height ++ [4] ++ List.replicate 23 0
  let blkD : List UInt8 := encodeLE 4 h.width ++ encodeLE 4 h.height ++ [4, 8] ++ List.replicate 22 0
  let blkS : List UInt8 := encodeLE 4 h.width ++ encodeLE 4 h.height ++ [4, 8] ++
    List.replicate 6 0 ++ encodeLE 8 h.outputSize ++ List.replicate 8 0
  have hE4 : encodeLE 1 4 = [4] := by simp [encodeLE]
  have hE8 : encodeLE 1 8 = [8] := by simp [encodeLE]
  have hblk1 : blk1 = blkW := by
    simp [blk1, blkW, blk0, encodeLE_length]
  have hblk2 : blk2 = blkWH := by
    simp [blk2, hblk1, blkWH, blkW, encodeLE_length, List.take_append,
      List.drop_append, List.length_append, List.length_replicate,
      List.take_of_length_le, List.drop_of_length_le, List.take_left,
      List.drop_left, List.take_replicate, List.drop_replicate,
      List.append_assoc]
  have hblk3 : blk3 = blkC := by
    simp [blk3, hblk2, blkC, blkWH, encodeLE_length, hE4, List.take_append,
      List.drop_append, List.length_append, List.length_replicate,
      List.take_of_length_le, List.drop_of_length_le, List.take_left,
      List.drop_left, List.take_replicate, List.drop_replicate,
      List.append_assoc]
  have hblk4 : blk4 = blkD := by
    simp [blk4, hblk3, blkD, blkC, encodeLE_length, hE8, List.take_append,
      List.drop_append, List.length_append, List.length_replicate,
      List.take_of_length_le, List.drop_of_length_le, List.take_left,
      List.drop_left, List.take_replicate, List.drop_replicate,
      List.append_assoc]
  have hblk5 : blk5 = blkS := by
    simp [blk5, hblk4, blkS, blkD, encodeLE_length, List.take_append,
      List.drop_append, List.length_append, List.length_replicate,
      List.take_of_length_le, List.drop_of_length_le, List.take_left,
      List.drop_left, List.take_replicate, List.drop_replicate,
      List.append_assoc]
  have hblk6 : blk6 = gifImageBlock h outp := by
    simp [blk6, hblk5, blkS, gifImageBlock, encodeLE_length, List.take_append,
      List.drop_append, List.length_append, List.length_replicate,
      List.take_of_length_le, List.drop_of_length_le, List.take_left,
      List.drop_left, List.take_replicate, List.drop_replicate,
      List.append_assoc]
  refine ⟨s6, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq hSt1 (ExS.seq hSt2 (ExS.seq hSt3 (ExS.seq hSt4 (ExS.seq hSt5 hSt6))))
  · rw [← hblk6]; exact hMem6
  · simpa [s6, s5, s4, s3, s2, s1] using hro
  · intro j hj
    simp [s6, s5, s4, s3, s2, s1, Mem.upd, hj]

/-! ### Success composition -/

theorem ni_gif_load_exs
    (m : Mem) (h : GifInfo)
    (bd infoBd dataB outp dpp dsp stp imageBd : Nat)
    (d infoBlk data pblk sblk stkblk px : List UInt8)
    (size word endOff outCap : Nat) (ro : Bool)
    (hro : ro = false)
    (hHeader : GifHeaderOkExs m bd infoBd size d infoBlk h ro)
    (hSize : size = d.length) (hSize64 : size < 2^64)
    (hCollect : gifCollectSubblocks size d size h.dataOffset = .ok (data,endOff))
    (hBuf : GifCollectBuffers m word bd infoBd dataB outp dpp dsp stp imageBd data.length)
    (hImageZero : m imageBd = some (List.replicate 32 0))
    (hBases : GifBasesDistinct bd dataB outp dpp dsp stp)
    (hExtra : GifLoadBasesDistinct infoBd imageBd bd dataB outp dpp dsp stp)
    (hmOut : m outp = some (List.replicate h.outputSize 0))
    (hmP : m dpp = some pblk) (hmS : m dsp = some sblk) (hmStk : m stp = some stkblk)
    (hpm0 : GifPrefixMem pblk (List.replicate (2 ^ h.minCodeSize + 2) 0))
    (hsm0 : GifSuffixMem sblk (List.replicate (2 ^ h.minCodeSize + 2) 0))
    (hstk0 : GifStackMem stkblk [])
    (hbounds : GifInfoBounds h) (hw : 0 < h.width)
    (houtSize : h.outputSize = 4 * (h.width * h.height))
    (hinter : h.interlaced = 0 ∨ h.interlaced = 1)
    (hhas : h.hasTransparent = 0 ∨ h.hasTransparent = 1)
    (hcol64 : h.colorOffset + h.colorEntries * 3 < 18446744073709551616)
    (hcolpal : h.colorOffset + h.colorEntries * 3 ≤ d.length)
    (hdataSafe : data.length * 8 + 16 < 18446744073709551616)
    (houtCap : outCap = h.outputSize)
    (hdec : gifDecodeInto d h data outCap = .ok px) :
    ∃ s', ExS Gen.prog
        (gifLoadState bd infoBd dataB outp dpp dsp stp imageBd size word outCap m ro)
        gifLoadStmt (.ret (some (.int i32 0))) s' ∧
      s'.mem outp = some px ∧
      s'.mem imageBd = some (gifImageBlock h outp) ∧
      s'.ro = false := by
  have hBoundsAll : GifInfoBounds h := hbounds
  obtain ⟨hOut64, _hColOff64, _hColEnt64, _hDataOff64, hWidthLt, hHeightLt,
    _hMcsLt, _hTransLt, _hHasLt, _hInterLt⟩ := hBoundsAll
  let s0 : State := gifLoadState bd infoBd dataB outp dpp dsp stp imageBd size word outCap m ro
  have h0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have h1 : s0.locals 1 = some (.int u64 size) := rfl
  have h2 : s0.locals 2 = some (.ptr infoBd 0) := rfl
  have h4 : s0.locals 4 = some (.ptr dataB 0) := rfl
  have h6 : s0.locals 6 = some (.ptr outp 0) := rfl
  have h7 : s0.locals 7 = some (.int u64 outCap) := rfl
  have h8 : s0.locals 8 = some (.ptr dpp 0) := rfl
  have h9 : s0.locals 9 = some (.ptr dsp 0) := rfl
  have h10 : s0.locals 10 = some (.ptr stp 0) := rfl
  have h11 : s0.locals 11 = some (.ptr imageBd 0) := rfl
  have h12 : s0.locals 12 = some (.int i32 0) := rfl
  obtain ⟨sH, hHdrBody, hHdrInfo, hHdrBd, hHdrMem, _hHdrRo, hInfoEq⟩ := hHeader
  -- header call
  have hHdrArgs : EvArgs Gen.prog s0 [(.var 0), (.var 1), (.var 2)]
      [.ptr bd 0, .int u64 size, .ptr infoBd 0] :=
    EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.var h1) (EvArgs.cons (EvE.var h2) EvArgs.nil))
  have hHdrBody' : ExS Gen.prog
      ⟨frameLocals Gen.ni_gif_header.params
        [.ptr bd 0, .int u64 size, .ptr infoBd 0], s0.mem, s0.ro⟩
      Gen.ni_gif_header.body (.ret (some (.int i32 0))) sH := by
    have hp : Gen.ni_gif_header.params = [0, 1, 2] := rfl
    simpa [hp, s0, gifLoadState] using hHdrBody
  have hHdrCall : ExS Gen.prog s0
      (.call (some 3) 27 [(.var 0), (.var 1), (.var 2)]) .normal
      { s0 with mem := sH.mem, locals := s0.locals.upd 3 (.int i32 0) } :=
    ExS.call_dst hHdrArgs (show Gen.prog 27 = some Gen.ni_gif_header from rfl)
      (show Gen.ni_gif_header.params.length = 3 from rfl) hHdrBody'
  let sh : State := { s0 with mem := sH.mem, locals := s0.locals.upd 3 (.int i32 0) }
  have h3_1 : sh.locals 3 = some (.int i32 0) := by
    rw [show sh.locals = s0.locals.upd 3 (.int i32 0) from rfl, Locals.upd_same]
  have hE : EvE Gen.prog sh
      (.bin .ne (some i32) (.var 3) (.const (.int i32 0))) (boolVal false) := by
    have e : EvE Gen.prog sh
        (.bin .ne (some i32) (.var 3) (.const (.int i32 0)))
        (boolVal (decide (IntTy.toInt i32 0 ≠ IntTy.toInt i32 0))) :=
      EvE.bin (EvE.var h3_1) (EvE.const _) (bin_i32_ne 0 0)
    rw [show (decide (IntTy.toInt i32 0 ≠ IntTy.toInt i32 0)) = false from by decide] at e
    exact e
  have hIteHdr : ExS Gen.prog sh
      (.ite (.bin .ne (some i32) (.var 3) (.const (.int i32 0)))
        (.ret (some (.var 3))) .skip) .normal sh :=
    ExS.ite hE (truthy_boolVal false) ExS.skip
  obtain ⟨dst,mdst,ldst⟩ := hBuf.output
  obtain ⟨blk,mblk,lblk⟩ := hBuf.scratch
  have mi : sh.mem infoBd = some (gifInfoBlock h) := hInfoEq ▸ hHdrInfo
  have mo : sh.mem dataB = some dst := by
    change sH.mem dataB = _
    rw [hHdrMem, Mem.upd_ne _ _ (Ne.symm hExtra.info_data), mdst]
  have mp : sh.mem word = some blk := by
    change sH.mem word = _
    rw [hHdrMem, Mem.upd_ne _ _ (Ne.symm hBuf.info_ne), mblk]
  let s1 := Collect.after sh dataB word data
  have hCalls : ExS Gen.prog sh Collect.calls .normal s1 :=
    Collect.callsExec sh bd infoBd dataB word d dst blk data h endOff hHdrBd mi mo mp
      lblk ldst hBases.ab hBuf.input_ne hBuf.info_ne hBuf.data_ne
      (hSize ▸ hSize64) _hDataOff64 hro rfl (by rw [← hSize]; rfl) rfl rfl rfl rfl
      (by rw [← hSize]; exact hCollect)
  have h0_1 : s1.locals 0 = some (.ptr bd 0) := rfl
  have h1_1 : s1.locals 1 = some (.int u64 size) := rfl
  have h2_1 : s1.locals 2 = some (.ptr infoBd 0) := rfl
  have h4_1 : s1.locals 4 = some (.ptr dataB 0) := rfl
  have h5_1 : s1.locals 5 = some (.int u64 data.length) := rfl
  have h6_1 : s1.locals 6 = some (.ptr outp 0) := rfl
  have h7_1 : s1.locals 7 = some (.int u64 outCap) := rfl
  have h8_1 : s1.locals 8 = some (.ptr dpp 0) := rfl
  have h9_1 : s1.locals 9 = some (.ptr dsp 0) := rfl
  have h10_1 : s1.locals 10 = some (.ptr stp 0) := rfl
  have h11_1 : s1.locals 11 = some (.ptr imageBd 0) := rfl
  have h12_1 : s1.locals 12 = some (.int i32 0) := rfl
  have hm1_bd : s1.mem bd = some d := by
    simp only [s1, Collect.after, Mem.upd_ne _ _ hBases.ab, Mem.upd_ne _ _ hBuf.input_ne]
    exact hHdrBd
  have hm1_info : s1.mem infoBd = some (gifInfoBlock h) := by
    simp only [s1, Collect.after, Mem.upd_ne _ _ hExtra.info_data, Mem.upd_ne _ _ hBuf.info_ne, mi]
  have hNoUpd : ∀ j, j ≠ infoBd → j ≠ dataB → j ≠ word → s1.mem j = m j := by
    intro j hj hd hw
    simp only [s1, Collect.after, sh, hHdrMem, Mem.upd_ne _ _ hd, Mem.upd_ne _ _ hw, Mem.upd_ne _ _ hj]
  have hm1_data : s1.mem dataB = some data := Mem.upd_same _ _ _
  have hm1_out : s1.mem outp = some (List.replicate h.outputSize 0) := by
    rw [hNoUpd outp (Ne.symm hExtra.info_out) (Ne.symm hBases.bc) hBuf.out_ne]; exact hmOut
  have hm1_p : s1.mem dpp = some pblk := by
    rw [hNoUpd dpp (Ne.symm hExtra.info_p) (Ne.symm hBases.bd) hBuf.dp_ne]; exact hmP
  have hm1_s : s1.mem dsp = some sblk := by
    rw [hNoUpd dsp (Ne.symm hExtra.info_s) (Ne.symm hBases.be) hBuf.ds_ne]; exact hmS
  have hm1_stk : s1.mem stp = some stkblk := by
    rw [hNoUpd stp (Ne.symm hExtra.info_stk) (Ne.symm hBases.bf) hBuf.stk_ne]; exact hmStk
  have hm1_image : s1.mem imageBd = some (List.replicate 32 0) := by
    rw [hNoUpd imageBd (Ne.symm hExtra.info_image) hExtra.image_data hBuf.image_ne]; exact hImageZero
  -- decode call
  have hDecArgs : EvArgs Gen.prog s1
      [(.var 0), (.var 4), (.var 5), (.var 2), (.var 6), (.var 7), (.var 8), (.var 9), (.var 10), (.var 1)]
      [.ptr bd 0, .ptr dataB 0, .int u64 data.length, .ptr infoBd 0, .ptr outp 0,
       .int u64 outCap, .ptr dpp 0, .ptr dsp 0, .ptr stp 0, .int u64 size] :=
    EvArgs.cons (EvE.var h0_1) (EvArgs.cons (EvE.var h4_1) (EvArgs.cons (EvE.var h5_1)
      (EvArgs.cons (EvE.var h2_1) (EvArgs.cons (EvE.var h6_1)
        (EvArgs.cons (EvE.var h7_1) (EvArgs.cons (EvE.var h8_1)
          (EvArgs.cons (EvE.var h9_1) (EvArgs.cons (EvE.var h10_1) (EvArgs.cons (EvE.var h1_1) EvArgs.nil)))))))))
  have hDecRes := ni_gif_decode_into_exs size (m := s1.mem) (h := h)
    (d := d) (data := data) (pblk := pblk) (sblk := sblk) (stkblk := stkblk) (px := px)
    (db := bd) (dataB := dataB) (infoBd := infoBd) (outp := outp)
    (dpp := dpp) (dsp := dsp) (stp := stp) (outCap := outCap) (ro := s1.ro)
    hm1_bd hm1_data hm1_info hm1_out hm1_p hm1_s hm1_stk hpm0 hsm0 hstk0 hBases
    hbounds hw houtSize hinter hhas hcol64 hcolpal hdataSafe
    hro hdec
  obtain ⟨sD, hDecBody, hDecOut, hDecRo, hDecFrame⟩ := hDecRes
  have hDecParams : Gen.ni_gif_decode_into.params = [0, 1, 2, 3, 4, 5, 6, 7, 8, 41] := rfl
  have hDecBody' : ExS Gen.prog
      ⟨frameLocals Gen.ni_gif_decode_into.params
        [.ptr bd 0, .ptr dataB 0, .int u64 data.length, .ptr infoBd 0, .ptr outp 0,
         .int u64 outCap, .ptr dpp 0, .ptr dsp 0, .ptr stp 0, .int u64 size], s1.mem, s1.ro⟩
      Gen.ni_gif_decode_into.body (.ret (some (.int i32 0))) sD := by
    simpa [hDecParams] using hDecBody
  have hDecCall : ExS Gen.prog s1
      (.call (some 12) 28 [(.var 0), (.var 4), (.var 5), (.var 2), (.var 6),
        (.var 7), (.var 8), (.var 9), (.var 10), (.var 1)]) .normal
      { s1 with mem := sD.mem, locals := s1.locals.upd 12 (.int i32 0) } :=
    ExS.call_dst hDecArgs (show Gen.prog 28 = some Gen.ni_gif_decode_into from rfl)
      (show Gen.ni_gif_decode_into.params.length = 10 from rfl) hDecBody'
  let s2 : State := { s1 with mem := sD.mem, locals := s1.locals.upd 12 (.int i32 0) }
  have h12_2 : s2.locals 12 = some (.int i32 0) := by
    rw [show s2.locals = s1.locals.upd 12 (.int i32 0) from rfl, Locals.upd_same]
  have hE2 : EvE Gen.prog s2
      (.bin .ne (some i32) (.var 12) (.const (.int i32 0))) (boolVal false) := by
    have e : EvE Gen.prog s2
        (.bin .ne (some i32) (.var 12) (.const (.int i32 0)))
        (boolVal (decide (IntTy.toInt i32 0 ≠ IntTy.toInt i32 0))) :=
      EvE.bin (EvE.var h12_2) (EvE.const _) (bin_i32_ne 0 0)
    rw [show (decide (IntTy.toInt i32 0 ≠ IntTy.toInt i32 0)) = false from by decide] at e
    exact e
  have hIteDec : ExS Gen.prog s2
      (.ite (.bin .ne (some i32) (.var 12) (.const (.int i32 0)))
        (.ret (some (.var 12))) .skip) .normal s2 :=
    ExS.ite hE2 (truthy_boolVal false) ExS.skip
  have h2_2 : s2.locals 2 = some (.ptr infoBd 0) := by
    rw [show s2.locals = s1.locals.upd 12 (.int i32 0) from rfl]
    exact locals_upd_extract 12 (.int i32 0) 2 (by decide) h2_1
  have h6_2 : s2.locals 6 = some (.ptr outp 0) := by
    rw [show s2.locals = s1.locals.upd 12 (.int i32 0) from rfl]
    exact locals_upd_extract 12 (.int i32 0) 6 (by decide) h6_1
  have h11_2 : s2.locals 11 = some (.ptr imageBd 0) := by
    rw [show s2.locals = s1.locals.upd 12 (.int i32 0) from rfl]
    exact locals_upd_extract 12 (.int i32 0) 11 (by decide) h11_1
  -- memory after decode
  have hInfo2 : s2.mem infoBd = some (gifInfoBlock h) :=
    (hDecFrame infoBd hExtra.info_bd hExtra.info_data hExtra.info_out
      hExtra.info_p hExtra.info_s hExtra.info_stk).trans hm1_info
  have hImage2 : s2.mem imageBd = some (List.replicate 32 0) :=
    (hDecFrame imageBd hExtra.image_bd hExtra.image_data hExtra.image_out
      hExtra.image_p hExtra.image_s hExtra.image_stk).trans hm1_image
  have hOut2 : s2.mem outp = some px := hDecOut
  have hro2 : s2.ro = false := by
    show s1.ro = false
    show s0.ro = false
    exact hro
  -- metadata tail
  obtain ⟨sMeta, hMetaExs, hMetaMem, hMetaRo, hMetaFrame⟩ :=
    gifImageBlock_of_stores h outp s2.mem imageBd infoBd hImage2 s2 rfl hro2
      h2_2 h6_2 h11_2 hInfo2 (Ne.symm hExtra.info_out)
      (Ne.symm hExtra.info_image) hWidthLt hHeightLt hOut64
  have hOutFinal : sMeta.mem outp = some px := by
    rw [hMetaFrame outp (Ne.symm hExtra.image_out)]
    exact hOut2
  have hRet : ExS Gen.prog sMeta (.ret (some (.const (.int i32 0))))
      (.ret (some (.int i32 0))) sMeta := ExS.ret (EvE.const _)
  refine ⟨sMeta, ?_, ?_, hMetaMem, hMetaRo⟩
  · exact ExS.seq hHdrCall (ExS.seq (ExS.seq hIteHdr hCalls) (ExS.seq hDecCall
      (ExS.seq hIteDec (ExS.seq hMetaExs hRet))))
  · exact hOutFinal

/-- Decode-error companion of `ni_gif_load_exs`: when the header and
    collector succeed but the LZW decode fails, the load tail returns the decode
    code (or 14 if the palette check fires first) and skips the metadata. -/
theorem ni_gif_load_decode_err_exs
    (m : Mem) (h : GifInfo)
    (bd infoBd dataB outp dpp dsp stp imageBd : Nat)
    (d infoBlk data pblk sblk stkblk : List UInt8)
    (size word endOff outCap e : Nat) (ro : Bool)
    (hro : ro = false) (he0 : e ≠ 0) (he31 : e < 2147483648)
    (hHeader : GifHeaderOkExs m bd infoBd size d infoBlk h ro)
    (hSize : size = d.length) (hSize64 : size < 2^64)
    (hCollect : gifCollectSubblocks size d size h.dataOffset = .ok (data,endOff))
    (hBuf : GifCollectBuffers m word bd infoBd dataB outp dpp dsp stp imageBd data.length)
    (hImageZero : m imageBd = some (List.replicate 32 0))
    (hBases : GifBasesDistinct bd dataB outp dpp dsp stp)
    (hExtra : GifLoadBasesDistinct infoBd imageBd bd dataB outp dpp dsp stp)
    (hmOut : m outp = some (List.replicate h.outputSize 0))
    (hmP : m dpp = some pblk) (hmS : m dsp = some sblk) (hmStk : m stp = some stkblk)
    (hpm0 : h.minCodeSize ≤ 8 → GifPrefixMem pblk (List.replicate (2 ^ h.minCodeSize + 2) 0))
    (hsm0 : h.minCodeSize ≤ 8 → GifSuffixMem sblk (List.replicate (2 ^ h.minCodeSize + 2) 0))
    (hstk0 : GifStackMem stkblk [])
    (hbounds : GifInfoBounds h) (hw : 0 < h.width)
    (houtSize : h.outputSize = 4 * (h.width * h.height))
    (hinter : h.interlaced = 0 ∨ h.interlaced = 1)
    (hhas : h.hasTransparent = 0 ∨ h.hasTransparent = 1)
    (hcol64 : h.colorOffset + h.colorEntries * 3 < 18446744073709551616)
    (hcolpal : h.colorOffset + h.colorEntries * 3 ≤ d.length)
    (hdataSafe : data.length * 8 + 16 < 18446744073709551616)
    (hdec : gifDecodeInto d h data outCap = .error e) :
    (∃ s', ExS Gen.prog
        (gifLoadState bd infoBd dataB outp dpp dsp stp imageBd size word outCap m ro)
        gifLoadStmt (.ret (some (.int i32 e))) s' ∧ s'.ro = false) ∨
    (∃ s', ExS Gen.prog
        (gifLoadState bd infoBd dataB outp dpp dsp stp imageBd size word outCap m ro)
        gifLoadStmt (.ret (some (.int i32 14))) s' ∧ s'.ro = false) := by
  have hBoundsAll : GifInfoBounds h := hbounds
  obtain ⟨hOut64, _hColOff64, _hColEnt64, _hDataOff64, hWidthLt, hHeightLt,
    _hMcsLt, _hTransLt, _hHasLt, _hInterLt⟩ := hBoundsAll
  let s0 : State := gifLoadState bd infoBd dataB outp dpp dsp stp imageBd size word outCap m ro
  have h0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have h1 : s0.locals 1 = some (.int u64 size) := rfl
  have h2 : s0.locals 2 = some (.ptr infoBd 0) := rfl
  have h4 : s0.locals 4 = some (.ptr dataB 0) := rfl
  have h6 : s0.locals 6 = some (.ptr outp 0) := rfl
  have h7 : s0.locals 7 = some (.int u64 outCap) := rfl
  have h8 : s0.locals 8 = some (.ptr dpp 0) := rfl
  have h9 : s0.locals 9 = some (.ptr dsp 0) := rfl
  have h10 : s0.locals 10 = some (.ptr stp 0) := rfl
  have h11 : s0.locals 11 = some (.ptr imageBd 0) := rfl
  have h12 : s0.locals 12 = some (.int i32 0) := rfl
  obtain ⟨sH, hHdrBody, hHdrInfo, hHdrBd, hHdrMem, _hHdrRo, hInfoEq⟩ := hHeader
  -- header call
  have hHdrArgs : EvArgs Gen.prog s0 [(.var 0), (.var 1), (.var 2)]
      [.ptr bd 0, .int u64 size, .ptr infoBd 0] :=
    EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.var h1) (EvArgs.cons (EvE.var h2) EvArgs.nil))
  have hHdrBody' : ExS Gen.prog
      ⟨frameLocals Gen.ni_gif_header.params
        [.ptr bd 0, .int u64 size, .ptr infoBd 0], s0.mem, s0.ro⟩
      Gen.ni_gif_header.body (.ret (some (.int i32 0))) sH := by
    have hp : Gen.ni_gif_header.params = [0, 1, 2] := rfl
    simpa [hp, s0, gifLoadState] using hHdrBody
  have hHdrCall : ExS Gen.prog s0
      (.call (some 3) 27 [(.var 0), (.var 1), (.var 2)]) .normal
      { s0 with mem := sH.mem, locals := s0.locals.upd 3 (.int i32 0) } :=
    ExS.call_dst hHdrArgs (show Gen.prog 27 = some Gen.ni_gif_header from rfl)
      (show Gen.ni_gif_header.params.length = 3 from rfl) hHdrBody'
  let sh : State := { s0 with mem := sH.mem, locals := s0.locals.upd 3 (.int i32 0) }
  have h3_1 : sh.locals 3 = some (.int i32 0) := by
    rw [show sh.locals = s0.locals.upd 3 (.int i32 0) from rfl, Locals.upd_same]
  have hE : EvE Gen.prog sh
      (.bin .ne (some i32) (.var 3) (.const (.int i32 0))) (boolVal false) := by
    have e : EvE Gen.prog sh
        (.bin .ne (some i32) (.var 3) (.const (.int i32 0)))
        (boolVal (decide (IntTy.toInt i32 0 ≠ IntTy.toInt i32 0))) :=
      EvE.bin (EvE.var h3_1) (EvE.const _) (bin_i32_ne 0 0)
    rw [show (decide (IntTy.toInt i32 0 ≠ IntTy.toInt i32 0)) = false from by decide] at e
    exact e
  have hIteHdr : ExS Gen.prog sh
      (.ite (.bin .ne (some i32) (.var 3) (.const (.int i32 0)))
        (.ret (some (.var 3))) .skip) .normal sh :=
    ExS.ite hE (truthy_boolVal false) ExS.skip
  obtain ⟨dst,mdst,ldst⟩ := hBuf.output
  obtain ⟨blk,mblk,lblk⟩ := hBuf.scratch
  have mi : sh.mem infoBd = some (gifInfoBlock h) := hInfoEq ▸ hHdrInfo
  have mo : sh.mem dataB = some dst := by
    change sH.mem dataB = _
    rw [hHdrMem, Mem.upd_ne _ _ (Ne.symm hExtra.info_data), mdst]
  have mp : sh.mem word = some blk := by
    change sH.mem word = _
    rw [hHdrMem, Mem.upd_ne _ _ (Ne.symm hBuf.info_ne), mblk]
  let s1 := Collect.after sh dataB word data
  have hCalls : ExS Gen.prog sh Collect.calls .normal s1 :=
    Collect.callsExec sh bd infoBd dataB word d dst blk data h endOff hHdrBd mi mo mp
      lblk ldst hBases.ab hBuf.input_ne hBuf.info_ne hBuf.data_ne
      (hSize ▸ hSize64) _hDataOff64 hro rfl (by rw [← hSize]; rfl) rfl rfl rfl rfl
      (by rw [← hSize]; exact hCollect)
  have h0_1 : s1.locals 0 = some (.ptr bd 0) := rfl
  have h1_1 : s1.locals 1 = some (.int u64 size) := rfl
  have h2_1 : s1.locals 2 = some (.ptr infoBd 0) := rfl
  have h4_1 : s1.locals 4 = some (.ptr dataB 0) := rfl
  have h5_1 : s1.locals 5 = some (.int u64 data.length) := rfl
  have h6_1 : s1.locals 6 = some (.ptr outp 0) := rfl
  have h7_1 : s1.locals 7 = some (.int u64 outCap) := rfl
  have h8_1 : s1.locals 8 = some (.ptr dpp 0) := rfl
  have h9_1 : s1.locals 9 = some (.ptr dsp 0) := rfl
  have h10_1 : s1.locals 10 = some (.ptr stp 0) := rfl
  have h11_1 : s1.locals 11 = some (.ptr imageBd 0) := rfl
  have h12_1 : s1.locals 12 = some (.int i32 0) := rfl
  have hm1_bd : s1.mem bd = some d := by
    simp only [s1, Collect.after, Mem.upd_ne _ _ hBases.ab, Mem.upd_ne _ _ hBuf.input_ne]
    exact hHdrBd
  have hm1_info : s1.mem infoBd = some (gifInfoBlock h) := by
    simp only [s1, Collect.after, Mem.upd_ne _ _ hExtra.info_data, Mem.upd_ne _ _ hBuf.info_ne, mi]
  have hNoUpd : ∀ j, j ≠ infoBd → j ≠ dataB → j ≠ word → s1.mem j = m j := by
    intro j hj hd hw
    simp only [s1, Collect.after, sh, hHdrMem, Mem.upd_ne _ _ hd, Mem.upd_ne _ _ hw, Mem.upd_ne _ _ hj]
  have hm1_data : s1.mem dataB = some data := Mem.upd_same _ _ _
  have hm1_out : s1.mem outp = some (List.replicate h.outputSize 0) := by
    rw [hNoUpd outp (Ne.symm hExtra.info_out) (Ne.symm hBases.bc) hBuf.out_ne]; exact hmOut
  have hm1_p : s1.mem dpp = some pblk := by
    rw [hNoUpd dpp (Ne.symm hExtra.info_p) (Ne.symm hBases.bd) hBuf.dp_ne]; exact hmP
  have hm1_s : s1.mem dsp = some sblk := by
    rw [hNoUpd dsp (Ne.symm hExtra.info_s) (Ne.symm hBases.be) hBuf.ds_ne]; exact hmS
  have hm1_stk : s1.mem stp = some stkblk := by
    rw [hNoUpd stp (Ne.symm hExtra.info_stk) (Ne.symm hBases.bf) hBuf.stk_ne]; exact hmStk
  have hm1_image : s1.mem imageBd = some (List.replicate 32 0) := by
    rw [hNoUpd imageBd (Ne.symm hExtra.info_image) hExtra.image_data hBuf.image_ne]; exact hImageZero
  -- decode call
  have hDecArgs : EvArgs Gen.prog s1
      [(.var 0), (.var 4), (.var 5), (.var 2), (.var 6), (.var 7), (.var 8), (.var 9), (.var 10), (.var 1)]
      [.ptr bd 0, .ptr dataB 0, .int u64 data.length, .ptr infoBd 0, .ptr outp 0,
       .int u64 outCap, .ptr dpp 0, .ptr dsp 0, .ptr stp 0, .int u64 size] :=
    EvArgs.cons (EvE.var h0_1) (EvArgs.cons (EvE.var h4_1) (EvArgs.cons (EvE.var h5_1)
      (EvArgs.cons (EvE.var h2_1) (EvArgs.cons (EvE.var h6_1)
        (EvArgs.cons (EvE.var h7_1) (EvArgs.cons (EvE.var h8_1)
          (EvArgs.cons (EvE.var h9_1) (EvArgs.cons (EvE.var h10_1) (EvArgs.cons (EvE.var h1_1) EvArgs.nil)))))))))
  have hDecErrRes := ni_gif_decode_into_err_exs size (m := s1.mem) (h := h)
    (d := d) (data := data) (pblk := pblk) (sblk := sblk) (stkblk := stkblk)
    (db := bd) (dataB := dataB) (infoBd := infoBd) (outp := outp)
    (dpp := dpp) (dsp := dsp) (stp := stp) (outCap := outCap) (ro := s1.ro)
    hm1_bd hm1_data hm1_info hm1_out hm1_p hm1_s hm1_stk hpm0 hsm0 hstk0 hBases
    hbounds hw houtSize hinter hhas hcol64 hcolpal hdataSafe
    hro e hdec
  have hDecParams : Gen.ni_gif_decode_into.params = [0, 1, 2, 3, 4, 5, 6, 7, 8, 41] := rfl
  rcases hDecErrRes with ⟨sD, hDecBody⟩ | ⟨sD, hDecBody⟩
  · have hDecBody' : ExS Gen.prog
        ⟨frameLocals Gen.ni_gif_decode_into.params
          [.ptr bd 0, .ptr dataB 0, .int u64 data.length, .ptr infoBd 0, .ptr outp 0,
           .int u64 outCap, .ptr dpp 0, .ptr dsp 0, .ptr stp 0, .int u64 size], s1.mem, s1.ro⟩
        Gen.ni_gif_decode_into.body (.ret (some (.int i32 e))) sD := by
      simpa [hDecParams] using hDecBody
    have hDecCall : ExS Gen.prog s1
        (.call (some 12) 28 [(.var 0), (.var 4), (.var 5), (.var 2), (.var 6),
          (.var 7), (.var 8), (.var 9), (.var 10), (.var 1)]) .normal
        { s1 with mem := sD.mem, locals := s1.locals.upd 12 (.int i32 e) } :=
      ExS.call_dst hDecArgs (show Gen.prog 28 = some Gen.ni_gif_decode_into from rfl)
        (show Gen.ni_gif_decode_into.params.length = 10 from rfl) hDecBody'
    let s2 : State := { s1 with mem := sD.mem, locals := s1.locals.upd 12 (.int i32 e) }
    have h12_2 : s2.locals 12 = some (.int i32 e) := by
      rw [show s2.locals = s1.locals.upd 12 (.int i32 e) from rfl, Locals.upd_same]
    have hE2 : EvE Gen.prog s2
        (.bin .ne (some i32) (.var 12) (.const (.int i32 0))) (boolVal true) := by
      have ee : EvE Gen.prog s2
          (.bin .ne (some i32) (.var 12) (.const (.int i32 0)))
          (boolVal (decide (IntTy.toInt i32 e ≠ IntTy.toInt i32 0))) :=
        EvE.bin (EvE.var h12_2) (EvE.const _) (bin_i32_ne e 0)
      rw [show (decide (IntTy.toInt i32 e ≠ IntTy.toInt i32 0)) = true from by
        rw [toInt_i32_small he31]
        simp [IntTy.toInt, he0]] at ee
      exact ee
    have hIteDec : ExS Gen.prog s2
        (.ite (.bin .ne (some i32) (.var 12) (.const (.int i32 0)))
          (.ret (some (.var 12))) .skip) (.ret (some (.int i32 e))) s2 :=
      ExS.ite hE2 (truthy_boolVal true) (ExS.ret (EvE.var h12_2))
    have hFull : ExS Gen.prog s0 gifLoadStmt
        (.ret (some (.int i32 e))) s2 :=
      ExS.seq hHdrCall (ExS.seq (ExS.seq hIteHdr hCalls) (ExS.seq hDecCall (ExS.seq_ret hIteDec)))
    refine Or.inl ⟨s2, ?_, ?_⟩
    · simpa [s0] using hFull
    · show s1.ro = false
      show s0.ro = false
      exact hro
  · have hDecBody' : ExS Gen.prog
        ⟨frameLocals Gen.ni_gif_decode_into.params
          [.ptr bd 0, .ptr dataB 0, .int u64 data.length, .ptr infoBd 0, .ptr outp 0,
           .int u64 outCap, .ptr dpp 0, .ptr dsp 0, .ptr stp 0, .int u64 size], s1.mem, s1.ro⟩
        Gen.ni_gif_decode_into.body (.ret (some (.int i32 14))) sD := by
      simpa [hDecParams] using hDecBody
    have hDecCall : ExS Gen.prog s1
        (.call (some 12) 28 [(.var 0), (.var 4), (.var 5), (.var 2), (.var 6),
          (.var 7), (.var 8), (.var 9), (.var 10), (.var 1)]) .normal
        { s1 with mem := sD.mem, locals := s1.locals.upd 12 (.int i32 14) } :=
      ExS.call_dst hDecArgs (show Gen.prog 28 = some Gen.ni_gif_decode_into from rfl)
        (show Gen.ni_gif_decode_into.params.length = 10 from rfl) hDecBody'
    let s2 : State := { s1 with mem := sD.mem, locals := s1.locals.upd 12 (.int i32 14) }
    have h12_2 : s2.locals 12 = some (.int i32 14) := by
      rw [show s2.locals = s1.locals.upd 12 (.int i32 14) from rfl, Locals.upd_same]
    have hE2 : EvE Gen.prog s2
        (.bin .ne (some i32) (.var 12) (.const (.int i32 0))) (boolVal true) := by
      have ee : EvE Gen.prog s2
          (.bin .ne (some i32) (.var 12) (.const (.int i32 0)))
          (boolVal (decide (IntTy.toInt i32 14 ≠ IntTy.toInt i32 0))) :=
        EvE.bin (EvE.var h12_2) (EvE.const _) (bin_i32_ne 14 0)
      rw [show (decide (IntTy.toInt i32 14 ≠ IntTy.toInt i32 0)) = true from by
        rw [toInt_i32_small (by omega)]
        simp [IntTy.toInt]] at ee
      exact ee
    have hIteDec : ExS Gen.prog s2
        (.ite (.bin .ne (some i32) (.var 12) (.const (.int i32 0)))
          (.ret (some (.var 12))) .skip) (.ret (some (.int i32 14))) s2 :=
      ExS.ite hE2 (truthy_boolVal true) (ExS.ret (EvE.var h12_2))
    have hFull : ExS Gen.prog s0 gifLoadStmt
        (.ret (some (.int i32 14))) s2 :=
      ExS.seq hHdrCall (ExS.seq (ExS.seq hIteHdr hCalls) (ExS.seq hDecCall (ExS.seq_ret hIteDec)))
    refine Or.inr ⟨s2, ?_, ?_⟩
    · simpa [s0] using hFull
    · show s1.ro = false
      show s0.ro = false
      exact hro

/-! ### Header-error short-circuit -/

theorem ni_gif_load_short_exs
    (m : Mem) (bd infoBd dataB outp dpp dsp stp imageBd : Nat)
    (size word outCap e : Nat) (ro : Bool) (hro : ro = false)
    (he0 : e ≠ 0) (he31 : e < 2147483648)
    (hHeader : GifHeaderErrExs m bd infoBd size e ro) :
    ∃ s', ExS Gen.prog
        (gifLoadState bd infoBd dataB outp dpp dsp stp imageBd size word outCap m ro)
        gifLoadStmt (.ret (some (.int i32 e))) s' ∧
      (∃ blkF, s'.mem = m.upd infoBd blkF) ∧ s'.ro = ro := by
  let s0 : State :=
    gifLoadState bd infoBd dataB outp dpp dsp stp imageBd size word outCap m ro
  have h0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have h1 : s0.locals 1 = some (.int u64 size) := rfl
  have h2 : s0.locals 2 = some (.ptr infoBd 0) := rfl
  obtain ⟨sH, blkF, hHdrBody, hHdrMem⟩ := hHeader
  have hHdrArgs : EvArgs Gen.prog s0 [(.var 0), (.var 1), (.var 2)]
      [.ptr bd 0, .int u64 size, .ptr infoBd 0] :=
    EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.var h1) (EvArgs.cons (EvE.var h2) EvArgs.nil))
  have hHdrBody' : ExS Gen.prog
      ⟨frameLocals Gen.ni_gif_header.params
        [.ptr bd 0, .int u64 size, .ptr infoBd 0], s0.mem, s0.ro⟩
      Gen.ni_gif_header.body (.ret (some (.int i32 e))) sH := by
    have hp : Gen.ni_gif_header.params = [0, 1, 2] := rfl
    simpa [hp, s0, gifLoadState] using hHdrBody
  have hHdrCall : ExS Gen.prog s0
      (.call (some 3) 27 [(.var 0), (.var 1), (.var 2)]) .normal
      { s0 with mem := sH.mem, locals := s0.locals.upd 3 (.int i32 e) } :=
    ExS.call_dst hHdrArgs (show Gen.prog 27 = some Gen.ni_gif_header from rfl)
      (show Gen.ni_gif_header.params.length = 3 from rfl) hHdrBody'
  let s1 : State := { s0 with mem := sH.mem, locals := s0.locals.upd 3 (.int i32 e) }
  have h3_1 : s1.locals 3 = some (.int i32 e) := by
    rw [show s1.locals = s0.locals.upd 3 (.int i32 e) from rfl, Locals.upd_same]
  have hE : EvE Gen.prog s1
      (.bin .ne (some i32) (.var 3) (.const (.int i32 0))) (boolVal true) := by
    have e' : EvE Gen.prog s1
        (.bin .ne (some i32) (.var 3) (.const (.int i32 0)))
        (boolVal (decide (IntTy.toInt i32 e ≠ IntTy.toInt i32 0))) :=
      EvE.bin (EvE.var h3_1) (EvE.const _) (bin_i32_ne e 0)
    rw [show (decide (IntTy.toInt i32 e ≠ IntTy.toInt i32 0)) = true from by
      rw [toInt_i32_small he31]
      simp [IntTy.toInt, he0]] at e'
    exact e'
  have hIte : ExS Gen.prog s1
      (.ite (.bin .ne (some i32) (.var 3) (.const (.int i32 0)))
        (.ret (some (.var 3))) .skip) (.ret (some (.int i32 e))) s1 :=
    ExS.ite hE (truthy_boolVal true) (ExS.ret (EvE.var h3_1))
  refine ⟨s1, ?_, ?_, ?_⟩
  · exact ExS.seq hHdrCall (ExS.seq_ret (ExS.seq_ret hIte))
  · exact ⟨blkF, hHdrMem⟩
  · simp [s1, s0, gifLoadState]

/-- A truncated sub-block chain stops the load after sizing. No compressed
    buffer, output or decoding scratch has to be allocated on this path. -/
theorem ni_gif_load_collect_err_exs (m : Mem) (h : GifInfo)
    (bd infoBd dataB outp dpp dsp stp imageBd word outCap : Nat)
    (d infoBlk blk : List UInt8)
    (hHeader : GifHeaderOkExs m bd infoBd d.length d infoBlk h false)
    (hs : d.length < 2^64) (hoff : h.dataOffset < 2^64)
    (hw : word ≠ infoBd) (hp : m word = some blk) (hl : blk.length = 8)
    (he : gifCollectSubblocks d.length d d.length h.dataOffset = .error 12) :
    ∃ t, ExS Gen.prog
      (gifLoadState bd infoBd dataB outp dpp dsp stp imageBd d.length word outCap m false)
      gifLoadStmt (.ret (some (.int i32 12))) t ∧ t.mem = m.upd infoBd infoBlk := by
  let s := gifLoadState bd infoBd dataB outp dpp dsp stp imageBd d.length word outCap m false
  obtain ⟨sh,header,mi,md,mh,_,eq⟩ := hHeader
  let a := {s with mem := sh.mem, locals := s.locals.upd 3 (.int i32 0)}
  have args : EvArgs Gen.prog s [.var 0,.var 1,.var 2]
      [.ptr bd 0,.int u64 d.length,.ptr infoBd 0] :=
    EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) EvArgs.nil))
  have call : ExS Gen.prog s (.call (some 3) 27 [.var 0,.var 1,.var 2]) .normal a :=
    ExS.call_dst args (show Gen.prog 27 = some Gen.ni_gif_header from rfl) rfl header
  have gate : ExS Gen.prog a
      (.ite (.bin .ne (some i32) (.var 3) (.const (.int i32 0))) (.ret (some (.var 3))) .skip)
      .normal a :=
    ExS.ite (EvE.bin (EvE.var rfl) (EvE.const _) (bin_i32_ne 0 0)) (bc := false) rfl ExS.skip
  have mp : a.mem word = some blk := by
    change sh.mem word = _
    rw [mh,Mem.upd_ne _ _ hw,hp]
  have args' : EvArgs Gen.prog a [.var 0,.var 1,Collect.offsetExpr,.var 13]
      [.ptr bd 0,.int u64 d.length,.int u64 h.dataOffset,.ptr word 0] :=
    EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl)
      (EvArgs.cons (Collect.offEval a infoBd h (eq ▸ mi) rfl hoff) (EvArgs.cons (EvE.var rfl) EvArgs.nil)))
  obtain ⟨v,hv,mv⟩ := Collect.sizeExec a.mem bd word h.dataOffset d blk md mp hl hs hoff
  rw [he] at hv mv
  let t := {a with mem := v.mem, locals := a.locals.upd 3 (.int i32 12)}
  have count : ExS Gen.prog a Collect.countCall .normal t :=
    ExS.call_dst args' (show Gen.prog Gen.fid_ni_gif_collect_size = some Gen.ni_gif_collect_size from rfl)
      rfl hv
  have check : ExS Gen.prog t Collect.checkCode (.ret (some (.int i32 12))) t :=
    ExS.ite (EvE.var (v := .int i32 12) rfl) (bc := true) rfl (ExS.ret (EvE.var rfl))
  exact ⟨t, ExS.seq call (ExS.seq_ret (ExS.seq gate (ExS.seq count (ExS.seq_ret check)))),
    mv.trans mh⟩

end NANO.C.Proofs
