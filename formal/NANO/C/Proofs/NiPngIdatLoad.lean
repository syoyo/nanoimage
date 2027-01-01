import NANO.C.Proofs.NiPngIdat
import NANO.C.Proofs.NiPngDecodeRawTop

set_option maxHeartbeats 2000000
namespace NANO.C.Proofs
open NANO.C NANO.PngIdat

/-- A successful header implies that this independent CRC walk succeeds. -/
def pngIdatSpans (d : List UInt8) : List Span :=
  match pngWalkChunks d.length d d.length 8 with
  | .ok cs => spans cs
  | .error _ => []

/-- Composition across the inflate boundary. The four generated bodies
    share memory in order. The oracle supplies the inflated bytes in a
    separate block, and consumes precisely the spans read from the table.
    The caller supplies the span array and an eight-byte count word. -/
theorem ni_png_load_idat_exs (m : Mem) (q : Idat.Input) (h : PngInfo) {bc : Nat}
    (ip rp op : Nat) (infoInit rb px : List UInt8)
    (hwrite : q.write = true) (hcap : q.cap = (pngIdatSpans q.d).length)
    (hmem : q.m = m.upd ip (pngInfoBlock h))
    (hinfo : m ip = some infoInit) (hlen : infoInit.length = 64)
    (hpad : infoInit.drop 63 = [0])
    (hraw : q.m rp = some rb) (hout : q.m op = some (List.replicate h.outputSize 0))
    (hbi : q.b ≠ ip) (hbp : q.b ≠ q.p)
    (hio : ip ≠ q.o) (hip : ip ≠ q.p)
    (hro : rp ≠ q.o) (hrp : rp ≠ q.p) (hoo : op ≠ q.o) (hop : op ≠ q.p)
    (hor : op ≠ rp) (hob : op ≠ q.b) (hbr : q.b ≠ rp)
    (hv : PdrValid h bc) (hinter : h.interlace = 0 ∨ h.interlace = 1)
    (hpal : h.paletteEntries < 2^32) (htrns : h.trnsEntries < 2^32)
    (hp : h.paletteOffset + h.paletteEntries * 3 ≤ q.d.length)
    (ht : h.trnsOffset + h.trnsEntries ≤ q.d.length)
    (hw : 0 < h.width) (hh : 0 < h.height)
    (hsz : q.d.length + 4294967308 < 2^64)
    (hspec : pngHeader q.d.length q.d = .ok h)
    (hInf : PngInflateOk h (payloads q.d (pngIdatSpans q.d)) rb)
    (hdec : pngDecodeRaw q.d h rb = .ok px) :
    ∃ sh sc st sd buf chunks,
      ExS Gen.prog
        ⟨frameLocals [0,1,2] [.ptr q.b 0,.int u64 q.d.length,.ptr ip 0],m,false⟩
        Gen.ni_png_header.body (.ret (some (.int i32 0))) sh ∧
      ExS Gen.prog {(Idat.start (Idat.counter q)) with mem := sh.mem}
        Gen.ni_png_idat_count.body (.ret (some (.int i32 0))) sc ∧
      sc.mem q.p = some (encodeLE 8 q.cap) ∧
      ExS Gen.prog {(Idat.start q) with mem := sc.mem}
        Gen.ni_png_collect_idat.body (.ret (some (.int i32 0))) st ∧
      st.mem q.p = some (encodeLE 8 q.cap) ∧ st.mem q.o = some buf ∧
      Idat.readTable q.b q.d q.cap buf = some chunks ∧ PngInflateOk h chunks rb ∧
      ExS Gen.prog
        (pdrDecodeEntryState q.d.length q.b rp h.rawSize ip op h.outputSize st.mem false)
        Gen.ni_png_decode_raw_into.body (.ret (some (.int i32 0))) sd ∧
      sd.mem op = some px := by
  have hd := q.data
  rw [hmem,Mem.upd_ne _ _ hbi] at hd
  obtain ⟨sh,header,_,_,mh,_,agree⟩ := pngHeaderOkExs_of_header m q.b ip q.d.length q.d
    infoInit h hd hinfo hbi hlen hpad (Nat.le_refl _) q.size hsz q.size hspec
  obtain ⟨cs,walk⟩ := Idat.chunksOfHeader q.d h hspec
  have eq : pngIdatSpans q.d = spans cs := by rw [pngIdatSpans,walk]
  have both := Idat.twoPass q cs hwrite hbp (hcap.trans (congrArg List.length eq))
    walk
  rw [← eq] at both
  obtain ⟨sc,st,buf,count,mc,collect,mt,mb,md,read,frame⟩ := both
  have info : st.mem ip = some (pngInfoBlock h) := by
    rw [frame _ hio hip,hmem,Mem.upd_same]
  have decode := pngDecodeOkExs_of_top st.mem h q.b rp ip op h.outputSize h.rawSize
    q.d rb (pngInfoBlock h) (List.replicate h.outputSize 0) (payloads q.d (pngIdatSpans q.d))
    false hv hinter agree (by simp) q.size hpal htrns hp ht (by omega) rfl md
    ((frame _ hro hrp).trans hraw) ((frame _ hoo hop).trans hout) info hInf.2
    (by simp) rfl hor hob hbr hspec hw hh hInf px hdec
  obtain ⟨_,px',hs,sd,ex,out⟩ := decode
  rw [hdec] at hs
  cases hs
  refine ⟨sh,sc,st,sd,buf,_,header,?_,?_,collect,?_,mb,?_,hInf,ex,out⟩
  · rw [mh,← hmem]; exact count
  · rw [mc,hcap,Mem.upd_same]
  · rw [hcap]; exact mt
  · rw [hcap]; exact read

end NANO.C.Proofs
