import NANO.C.Proofs.NiInfoSpec
import NANO.C.Proofs.NiPngParsed
import NANO.C.Proofs.NiPngCode
import NANO.C.Proofs.NiPngHeaderTop

namespace NANO.C.Proofs.Info
open NANO NANO.C
set_option maxHeartbeats 4000000
set_option maxRecDepth 9000

def pngValues (h : PngInfo) : Values :=
  ⟨h.width,h.height,h.outChannels,if h.colorType = 3 then 8 else h.bitDepth,
    h.outputSize/h.height,h.outputSize⟩

theorem png_total (m : Mem) (bd ip o scratch : Nat) (d init : Block)
    (input : m bd = some d) (sz : d.length + 4294967308 < 2^64)
    (parsed : m ip = some init) (len : init.length = 64) (pad : init.drop 63 = [0])
    (out : m o = some (List.replicate 40 0)) (bi : bd ≠ ip) (io : ip ≠ o) :
    Refines .png m bd d.length ip o scratch ((pngHeader d.length d).map pngValues) := by
  have small : d.length < 18446744073709551616 := by omega
  cases hdr : pngHeader d.length d with
  | error e =>
    have no : e ≠ 99 := by intro eq; subst e; exact png_header_no_fuel d _ hdr
    obtain ⟨t,run,_,_⟩ := ni_png_header_exs m bd ip _ d init input parsed bi
      (Nat.le_refl _) small sz small e hdr no
    obtain ⟨pos,le⟩ := png_header_range d _ _ hdr
    exact reject (k := .png) io pos (by omega) run
  | ok h =>
    obtain ⟨bc,v,_,_,_,_,_,_,y⟩ := png_header_parsed hdr
    obtain ⟨t,run,read,_,_,mem⟩ := ni_png_header_ok_exs m bd ip _ d init h input parsed
      bi len pad (Nat.le_refl _) small sz small hdr
    have slice (t : IntTy) (off val : Nat) (bound : val < 256^t.bytes)
        (inside : (off,encodeLE t.bytes val) ∈ pngInfoFields h) :
        get (pngInfoBlock h) t off = val := by
      have eq := pngInfoAgrees_pngInfoBlock h _ inside
      simp only [encodeLE_length] at eq
      unfold get
      rw [eq,decodeLE_encodeLE,Nat.mod_eq_of_lt bound]
    have w := slice u32 40 h.width v.width32 (by simp [pngInfoFields,show u32.bytes = 4 from rfl])
    have ht := slice u32 44 h.height v.height32 (by simp [pngInfoFields,show u32.bytes = 4 from rfl])
    have os := slice u64 0 h.outputSize v.output64 (by simp [pngInfoFields,show u64.bytes = 8 from rfl])
    have ct := slice u8 57 h.colorType (pdr_colorType_lt256 v) (by simp [pngInfoFields,show u8.bytes = 1 from rfl])
    have dep := slice u8 56 h.bitDepth (pdr_bitDepth_lt256 v) (by simp [pngInfoFields,show u8.bytes = 1 from rfl])
    have ch := slice u8 60 h.outChannels (pdr_outChannels_lt256 v) (by simp [pngInfoFields,show u8.bytes = 1 from rfl])
    apply accept (k := .png) io (pngInfoBlock h) (pngValues h) run _ read
    · simp [minimum]
    · simp only [pngValues,fromBlock,w,ht,os,ct,dep,ch]
    · exact Nat.ne_of_gt y
    · intro bad; contradiction
    · rw [mem,Mem.upd_ne _ _ io.symm,out]

end NANO.C.Proofs.Info
