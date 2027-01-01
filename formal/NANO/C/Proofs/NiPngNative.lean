import NANO.C.Proofs.NiPngCore
import NANO.C.Proofs.NiInflateStream

namespace NANO.C.Proofs
open NANO NANO.C
set_option maxHeartbeats 4000000
set_option maxRecDepth 9000

def pngNativeVerdict (d : Block) (h : PngInfo) (s : Inflate.Stream) :=
  let mode := decide (h.cgbi ≠ 0)
  pngCoreVerdict d (s.bytes mode) h (s.code mode) (s.bytes mode).length

def OutsideStream (s : Inflate.Stream) (j : Nat) :=
  j ≠ s.sb ∧ j ≠ s.ob ∧ j ≠ s.word

/-- The parsed PNG core for both CgBI and ordinary zlib, from compressed
    bytes in the source block. No execution premise for inflate. -/
theorem ni_png_native_exs (s : Inflate.Stream) (d : Block) (h : PngInfo) (bd i out : Nat)
    (hdr : pngHeader d.length d = .ok h) (sz : d.length < 2^64)
    (cap : s.out.length = h.rawSize) (md : s.m bd = some d)
    (mi : s.m i = some (pngInfoBlock h)) (mo : s.m out = some (List.replicate h.outputSize 0))
    (data : OutsideStream s bd) (info : OutsideStream s i) (pixels : OutsideStream s out)
    (hob : out ≠ bd) :
    ∃ t, ExS Gen.prog (pngCoreState s.m bd i s.db s.ob out s.sb s.word
      d.length s.d.length h.rawSize h.outputSize) Gen.ni_png_load_core.body
      (.ret (some (.int i32 (pngCoreCode (pngNativeVerdict d h s))))) t ∧
      ∀ px, pngNativeVerdict d h s = .ok px → t.mem out = some px := by
  let mode := decide (h.cgbi ≠ 0)
  obtain ⟨v,run,small,post⟩ := Inflate.ni_inflate_stream_exs s mode
  rw [cap] at run
  have eq : (if mode then Gen.ni_inflate_raw.body else Gen.ni_inflate_zlib.body) =
      (if h.cgbi ≠ 0 then Gen.ni_inflate_raw.body else Gen.ni_inflate_zlib.body) := by
    simp only [mode,decide_eq_true_eq]
  rw [eq] at run
  refine ni_png_core_result s.m d (s.bytes mode) h bd i s.db s.ob out s.sb s.word
    s.d.length (s.code mode) (s.bytes mode).length v hdr sz mi run small
    (fun ok => (post ok).count) ?_ pixels.2.1 hob data.2.1
  intro ok exactSize
  have w := post ok
  have keep (j : Nat) (ne : OutsideStream s j) : v.mem j = s.m j :=
    w.keep j ne.1 ne.2.1 ne.2.2
  exact ⟨(keep bd data).trans md,Inflate.Stream.full (s := s) (raw := mode) w (exactSize.trans cap.symm),
    exactSize,(keep i info).trans mi,(keep out pixels).trans mo⟩

end NANO.C.Proofs
