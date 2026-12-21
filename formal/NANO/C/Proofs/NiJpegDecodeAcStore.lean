/-
  Standalone scattered-coefficient store of one AC iteration of
  `ni_jpeg_decode_into` (fid 43).  The exact pre-store state is a parameter,
  so this composes with `ni_jpeg_decode_ac_entropy_exs`.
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

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

def acStoreFinal (s : State) (blockPtr base z dc : Nat) (blk : List UInt8) : State :=
  { s with mem := s.mem.upd blockPtr (jbrPatch blk ((base + z) * 2) (encodeLE 2 dc)) }

/-- The scattered `block[base + zigzag(k1)] = (int16)(ext * quant[k1])`
    store. -/
theorem ni_jpeg_ac_store_gen_exs (s : State) (blockPtr infoPtr : Nat)
    (k1 z ext q p dc base : Nat) (blk infoBlk : List UInt8)
    (hl2 : s.locals 2 = some (.ptr infoPtr 0))
    (hl5 : s.locals 5 = some (.ptr blockPtr 0))
    (hl26 : s.locals 26 = some (.int ⟨32, false⟩ k1))
    (hl30 : s.locals 30 = some (.int ⟨32, true⟩ ext))
    (hl37 : s.locals 37 = some (.int ⟨64, false⟩ base))
    (hro : s.ro = false)
    (hb : s.mem blockPtr = some blk)
    (hinfo : s.mem infoPtr = some infoBlk)
    (hinfoLen : 40 + 64 + k1 ≤ infoBlk.length)
    (hz31 : z < 2147483648) (hbasez64 : base + z < 18446744073709551616)
    (hoff : (base + z) * 2 + 2 ≤ blk.length)
    (hMulVal : evalBin .mul (some ⟨32, true⟩) (.int ⟨32, true⟩ ext) (.int ⟨32, true⟩ q) =
      .ok (.int ⟨32, true⟩ p))
    (hcQ : evalCast ⟨32, true⟩ (.int ⟨8, false⟩ q) = .ok (.int ⟨32, true⟩ q))
    (hcastDc : evalCast ⟨16, true⟩ (.int ⟨32, true⟩ p) = .ok (.int ⟨16, true⟩ dc))
    (hdc16 : dc < 65536)
    (hvq : EvE Gen.prog s
      (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 2) 39) (.var 33) 64) (.var 26) 1))
      (.int ⟨8, false⟩ q))
    (hz : EvE Gen.prog s (.call 42 [.cast ⟨32, true⟩ (.var 26)]) (.int ⟨32, true⟩ z))
    (hinfoNeBlock : infoPtr ≠ blockPtr) :
    ExS Gen.prog s
      (.store (.int ⟨16, true⟩) (.index (.var 5)
        (.bin .add (some ⟨64, false⟩) (.var 37) (.cast ⟨64, false⟩ (.call 42 [.cast ⟨32, true⟩ (.var 26)]))) 2)
        (.cast ⟨16, true⟩ (.bin .mul (some ⟨32, true⟩) (.var 30)
          (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
            (.index (.index (.field (.var 2) 39) (.var 33) 64) (.var 26) 1))))))
      .normal (acStoreFinal s blockPtr base z dc blk) := by
  have hcZig64 : evalCast ⟨64, false⟩ (.int ⟨32, true⟩ z) =
      .ok (.int ⟨64, false⟩ z) := by
    simp [evalCast, toInt_i32_small hz31, IntTy.modulus, Nat.mod_eq_of_lt (by omega : z < 18446744073709551616)]
  have hIdxVal : EvE Gen.prog s
      (.bin .add (some ⟨64, false⟩) (.var 37) (.cast ⟨64, false⟩ (.call 42 [.cast ⟨32, true⟩ (.var 26)])))
      (.int ⟨64, false⟩ (base + z)) := by
    refine EvE.bin (EvE.var hl37) (EvE.cast hz hcZig64) ?_
    rw [bin_u64_add_wrap]
    rw [Nat.mod_eq_of_lt hbasez64]
  have hle : (base + z) * 2 ≤ blk.length := by omega
  have hp : ptrAddN s.mem (.ptr blockPtr 0) ((base + z) * 2) =
      .ok (.ptr blockPtr ((base + z) * 2)) := by
    simp [ptrAddN, hb, hle]
  have haddr : EvE Gen.prog s (.index (.var 5)
      (.bin .add (some ⟨64, false⟩) (.var 37) (.cast ⟨64, false⟩ (.call 42 [.cast ⟨32, true⟩ (.var 26)]))) 2)
      (.ptr blockPtr ((base + z) * 2)) := by
    refine EvE.index (EvE.var hl5) hIdxVal ?_
    exact hp
  have hval : EvE Gen.prog s
      (.cast ⟨16, true⟩ (.bin .mul (some ⟨32, true⟩) (.var 30)
        (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
          (.index (.index (.field (.var 2) 39) (.var 33) 64) (.var 26) 1)))))
      (.int ⟨16, true⟩ dc) := by
    exact EvE.cast (EvE.bin (EvE.var hl30) (EvE.cast hvq hcQ) hMulVal) hcastDc
  apply ExS.store haddr hval hro
  rw [jpeg_store_i16_at s.mem blockPtr ((base + z) * 2) dc blk hb hoff hdc16]

/-- Legacy nonnegative interface (the product bound is unused). -/
theorem ni_jpeg_ac_store_exs (s : State) (blockPtr infoPtr : Nat)
    (k1 z ext q dc base : Nat) (blk infoBlk : List UInt8)
    (hl2 : s.locals 2 = some (.ptr infoPtr 0))
    (hl5 : s.locals 5 = some (.ptr blockPtr 0))
    (hl26 : s.locals 26 = some (.int ⟨32, false⟩ k1))
    (hl30 : s.locals 30 = some (.int ⟨32, true⟩ ext))
    (hl33 : s.locals 33 = some (.int ⟨32, true⟩ 0))
    (hl37 : s.locals 37 = some (.int ⟨64, false⟩ base))
    (hro : s.ro = false)
    (hb : s.mem blockPtr = some blk)
    (hinfo : s.mem infoPtr = some infoBlk)
    (hinfoLen : 40 + 64 + k1 ≤ infoBlk.length)
    (hz31 : z < 2147483648) (hbasez64 : base + z < 18446744073709551616)
    (hoff : (base + z) * 2 + 2 ≤ blk.length)
    (hprod31 : ext * q < 2147483648)
    (hMulVal : evalBin .mul (some ⟨32, true⟩) (.int ⟨32, true⟩ ext) (.int ⟨32, true⟩ q) =
      .ok (.int ⟨32, true⟩ (ext * q)))
    (hcQ : evalCast ⟨32, true⟩ (.int ⟨8, false⟩ q) = .ok (.int ⟨32, true⟩ q))
    (hcastDc : evalCast ⟨16, true⟩ (.int ⟨32, true⟩ (ext * q)) = .ok (.int ⟨16, true⟩ dc))
    (hdc16 : dc < 65536)
    (hvq : EvE Gen.prog s
      (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 2) 39) (.var 33) 64) (.var 26) 1))
      (.int ⟨8, false⟩ q))
    (hz : EvE Gen.prog s (.call 42 [.cast ⟨32, true⟩ (.var 26)]) (.int ⟨32, true⟩ z))
    (hinfoNeBlock : infoPtr ≠ blockPtr) :
    ExS Gen.prog s
      (.store (.int ⟨16, true⟩) (.index (.var 5)
        (.bin .add (some ⟨64, false⟩) (.var 37) (.cast ⟨64, false⟩ (.call 42 [.cast ⟨32, true⟩ (.var 26)]))) 2)
        (.cast ⟨16, true⟩ (.bin .mul (some ⟨32, true⟩) (.var 30)
          (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
            (.index (.index (.field (.var 2) 39) (.var 33) 64) (.var 26) 1))))))
      .normal (acStoreFinal s blockPtr base z dc blk) := by
  exact ni_jpeg_ac_store_gen_exs s blockPtr infoPtr k1 z ext q (ext * q) dc base blk infoBlk
    hl2 hl5 hl26 hl30 hl37 hro hb hinfo hinfoLen hz31 hbasez64 hoff
    hMulVal hcQ hcastDc hdc16 hvq hz hinfoNeBlock

end NANO.C.Proofs
