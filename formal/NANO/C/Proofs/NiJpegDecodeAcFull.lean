/-
  Full AC coefficient iteration: entropy prefix + scattered store + k increment.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Spec
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiGeometryTail
import NANO.C.Proofs.NiBmpLoop
import NANO.C.Proofs.NiJpegBrFill
import NANO.C.Proofs.NiJpegPure
import NANO.C.Proofs.NiJpegDecodeEntry
import NANO.C.Proofs.NiJpegDecodeDc
import NANO.C.Proofs.NiJpegDecodeBlock
import NANO.C.Proofs.NiJpegDecodeAc
import NANO.C.Proofs.NiJpegDecodeAcStore

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

def acStoreStmt : Stmt :=
  .store (.int ⟨16, true⟩) (.index (.var 5)
    (.bin .add (some ⟨64, false⟩) (.var 37) (.cast ⟨64, false⟩ (.call 42 [.cast ⟨32, true⟩ (.var 26)]))) 2)
    (.cast ⟨16, true⟩ (.bin .mul (some ⟨32, true⟩) (.var 30)
      (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
        (.index (.index (.field (.var 2) 39) (.var 33) 64) (.var 26) 1)))))

def acIncStmt : Stmt :=
  .set 26 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
    (.cast ⟨32, false⟩ (.var 26)) (.const (.int ⟨32, false⟩ 1))))

def niJpegDecodeAcIter : Stmt :=
  niJpegDecodePrologueAux [niJpegDecodeAcEntropy, acStoreStmt, acIncStmt]

/-- One normal AC coefficient iteration, composed from the verified entropy
    prefix and the standalone scattered store. -/
theorem ni_jpeg_decode_ac_step_exs (s : State) (brPtr infoPtr blockPtr : Nat)
    (tbl acTbl sym run sz k k1 z val ext q dc base : Nat)
    (blk infoBlk tail : List UInt8) (bd esize bp bb bc saw : Nat)
    (hl2 : s.locals 2 = some (.ptr infoPtr 0))
    (hl5 : s.locals 5 = some (.ptr blockPtr 0))
    (hl8 : s.locals 8 = some (.ptr brPtr 0))
    (hl21 : s.locals 21 = some (.int ⟨8, false⟩ 0))
    (hl26 : s.locals 26 = some (.int ⟨32, false⟩ k))
    (hl33 : s.locals 33 = some (.int ⟨32, true⟩ 0))
    (hl37 : s.locals 37 = some (.int ⟨64, false⟩ base))
    (hro : s.ro = false)
    (hsel : EvE Gen.prog s
      (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3319) (.var 21) 1))
      (.int ⟨8, false⟩ acTbl))
    (hacTbl32 : acTbl < 4294967296)
    (hselAdd : evalBin .add (some ⟨32, false⟩) (.int ⟨32, false⟩ 4) (.int ⟨32, false⟩ acTbl) =
      .ok (.int ⟨32, false⟩ (4 + acTbl)))
    (hselCast : evalCast ⟨32, true⟩ (.int ⟨32, false⟩ (4 + acTbl)) =
      .ok (.int ⟨32, true⟩ tbl))
    (hsymGe1 : 1 ≤ sym) (hsymLt240 : sym < 240) (hsym32 : sym < 4294967296)
    (hbr0 : s.mem brPtr = some (jbrBlockV bd esize bp bb bc saw 0 0 tail))
    (sH : State)
    (hbrH : ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr brPtr 0, .ptr infoPtr 0, .int ⟨32, true⟩ tbl], s.mem, s.ro⟩
      Gen.ni_jpeg_decode_huffman.body (.ret (some (.int ⟨32, true⟩ 1))) sH ∧
      sH.mem brPtr = some (jbrBlockV bd esize bp bb bc saw 0 sym tail))
    (hrun : sym / 16 = run) (hsz : sym % 16 = sz)
    (hShr : evalBin .shr (some ⟨32, true⟩) (.int ⟨32, true⟩ sym) (.int ⟨32, false⟩ 4) =
      .ok (.int ⟨32, true⟩ run))
    (hCastRun : evalCast ⟨8, false⟩ (.int ⟨32, true⟩ run) = .ok (.int ⟨8, false⟩ run))
    (hBand : evalBin .band (some ⟨32, false⟩) (.int ⟨32, false⟩ sym) (.int ⟨32, false⟩ 15) =
      .ok (.int ⟨32, false⟩ sz))
    (hCastSz : evalCast ⟨8, false⟩ (.int ⟨32, false⟩ sz) = .ok (.int ⟨8, false⟩ sz))
    (hk1 : k1 = k + run) (hk1lt : k1 < 64) (hszpos : 0 < sz) (hszle : sz ≤ 10)
    (sB : State)
    (hbrB : ExS Gen.prog
      ⟨frameLocals [0, 1] [.ptr brPtr 0, .int ⟨32, false⟩ sz], sH.mem, s.ro⟩
      Gen.ni_jpeg_br_get_bits.body (.ret (some (.int ⟨32, true⟩ 1))) sB ∧
      sB.mem brPtr = some (jbrBlockV bd esize bp bb bc saw val sym tail))
    (hval : val < 4294967296) (hsz32 : sz < 4294967296)
    (hextend : IntTy.wrap ⟨32, true⟩ (jpegExtend val sz) = ext)
    (hext32 : ext < 2147483648)
    (hb8 : (acEntropyFinal s sH sB sym run sz k1 val ext).mem blockPtr = some blk)
    (hinfo8 : (acEntropyFinal s sH sB sym run sz k1 val ext).mem infoPtr = some infoBlk)
    (hinfoLen : 40 + 64 + k1 ≤ infoBlk.length)
    (hz31 : z < 2147483648) (hbasez64 : base + z < 18446744073709551616)
    (hoff : (base + z) * 2 + 2 ≤ blk.length)
    (hprod31 : ext * q < 2147483648)
    (hMulVal : evalBin .mul (some ⟨32, true⟩) (.int ⟨32, true⟩ ext) (.int ⟨32, true⟩ q) =
      .ok (.int ⟨32, true⟩ (ext * q)))
    (hcQ : evalCast ⟨32, true⟩ (.int ⟨8, false⟩ q) = .ok (.int ⟨32, true⟩ q))
    (hcastDc : evalCast ⟨16, true⟩ (.int ⟨32, true⟩ (ext * q)) = .ok (.int ⟨16, true⟩ dc))
    (hdc16 : dc < 65536)
    (hvq : EvE Gen.prog (acEntropyFinal s sH sB sym run sz k1 val ext)
      (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 2) 39) (.var 33) 64) (.var 26) 1))
      (.int ⟨8, false⟩ q))
    (hz : EvE Gen.prog (acEntropyFinal s sH sB sym run sz k1 val ext)
      (.call 42 [.cast ⟨32, true⟩ (.var 26)]) (.int ⟨32, true⟩ z))
    (hinfoNeBlock : infoPtr ≠ blockPtr) :
    ExS Gen.prog s niJpegDecodeAcIter .normal
      ({ acStoreFinal (acEntropyFinal s sH sB sym run sz k1 val ext) blockPtr base z dc blk
          with locals := (acStoreFinal (acEntropyFinal s sH sB sym run sz k1 val ext)
            blockPtr base z dc blk).locals.upd 26 (.int ⟨32, false⟩ (k1 + 1)) } : State) ∧
      ({ acStoreFinal (acEntropyFinal s sH sB sym run sz k1 val ext) blockPtr base z dc blk
          with locals := (acStoreFinal (acEntropyFinal s sH sB sym run sz k1 val ext)
            blockPtr base z dc blk).locals.upd 26 (.int ⟨32, false⟩ (k1 + 1)) } : State).locals 26 =
        some (.int ⟨32, false⟩ (k1 + 1)) ∧
      (acStoreFinal (acEntropyFinal s sH sB sym run sz k1 val ext) blockPtr base z dc blk).mem blockPtr =
        some (jbrPatch blk ((base + z) * 2) (encodeLE 2 dc)) := by
  have hPrefix := ni_jpeg_decode_ac_entropy_exs s brPtr infoPtr tbl acTbl sym run sz k k1 val ext base
    tail bd esize bp bb bc saw hl2 hl8 hl21 hl26 hl33 hl37 hro hsel hacTbl32 hselAdd hselCast
    hsymGe1 hsymLt240 hsym32 hbr0 sH hbrH hrun hsz hShr hCastRun hBand hCastSz hk1 hk1lt
    hszpos hszle sB hbrB hval hsz32 hextend hext32
  let s8 := acEntropyFinal s sH sB sym run sz k1 val ext
  have hb8' : s8.locals 2 = some (.ptr infoPtr 0) := by
    simpa [s8, acEntropyFinal, getBitsFinal, huffCallFinal] using hl2
  have hb2' : s8.locals 2 = some (.ptr infoPtr 0) := by
    simpa [s8, acEntropyFinal, getBitsFinal, huffCallFinal] using hl2
  have hb5' : s8.locals 5 = some (.ptr blockPtr 0) := by
    simpa [s8, acEntropyFinal, getBitsFinal, huffCallFinal] using hl5
  have hb26' : s8.locals 26 = some (.int ⟨32, false⟩ k1) := hPrefix.2.1
  have hb30' : s8.locals 30 = some (.int ⟨32, true⟩ ext) := hPrefix.2.2.1
  have hb33' : s8.locals 33 = some (.int ⟨32, true⟩ 0) := by
    simpa [s8, acEntropyFinal, getBitsFinal, huffCallFinal] using hl33
  have hb37' : s8.locals 37 = some (.int ⟨64, false⟩ base) := by
    simpa [s8, acEntropyFinal, getBitsFinal, huffCallFinal] using hl37
  have hro8 : s8.ro = false := by
    simpa [s8, acEntropyFinal, getBitsFinal, huffCallFinal] using hro
  have hStore := ni_jpeg_ac_store_exs s8 blockPtr infoPtr k1 z ext q dc base blk infoBlk
    hb2' hb5' hb26' hb30' hb33' hb37' hro8 hb8 hinfo8 hinfoLen hz31 hbasez64 hoff
    hprod31 hMulVal hcQ hcastDc hdc16 hvq hz hinfoNeBlock
  let s9 := acStoreFinal s8 blockPtr base z dc blk
  have hIncCast : evalBin .add (some ⟨32, false⟩) (.int ⟨32, false⟩ k1)
      (.int ⟨32, false⟩ 1) = .ok (.int ⟨32, false⟩ (k1 + 1)) := by
    simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus,
      Nat.mod_eq_of_lt (by omega : k1 + 1 < 4294967296)]
  have hSetInc : ExS Gen.prog s9 acIncStmt .normal
      ({ s9 with locals := s9.locals.upd 26 (.int ⟨32, false⟩ (k1 + 1)) } : State) := by
    dsimp [acIncStmt]
    exact ExS.set (EvE.cast (EvE.bin
      (EvE.cast (EvE.var (by simp [s9, acStoreFinal, s8, acEntropyFinal, getBitsFinal, huffCallFinal] : s9.locals 26 = some (.int ⟨32, false⟩ k1)))
        (u32_u32_cast k1 (by omega))) (EvE.const _) hIncCast)
      (u32_u32_cast (k1 + 1) (by omega)))
  have hChain : ExS Gen.prog s niJpegDecodeAcIter .normal
      ({ s9 with locals := s9.locals.upd 26 (.int ⟨32, false⟩ (k1 + 1)) } : State) := by
    dsimp [niJpegDecodeAcIter, acStoreStmt, acIncStmt]
    change ExS Gen.prog s (.seq niJpegDecodeAcEntropy (acStoreStmt.seq acIncStmt)) .normal _
    exact ExS.seq hPrefix.1 (ExS.seq hStore hSetInc)
  refine ⟨hChain, ?_, ?_⟩
  · simp [s9, acStoreFinal, Mem.upd]
  · simp [s9, acStoreFinal, Mem.upd]

end NANO.C.Proofs
