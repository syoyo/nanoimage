import NANO.C.Proofs.NiPngPayload
import NANO.C.Proofs.NiPngNative

namespace NANO.C.Proofs
open NANO NANO.C NANO.PngIdat
set_option maxHeartbeats 5000000
set_option maxRecDepth 9000

/-- The count word is reused by inflate after the last table read.
    The source is a logical view of the concatenated spans. -/
structure NativeBuffers (q : Idat.Input) (h : PngInfo) (ip op : Nat) where
  source : Nat
  raw : Nat
  work : Nat
  rawBytes : Block
  workBytes : Block
  rawMem : q.m raw = some rawBytes
  workMem : q.m work = some workBytes
  output : q.m op = some (List.replicate h.outputSize 0)
  capacity : rawBytes.length = h.rawSize
  space : workBytes.length = 1088
  rawSep : raw ≠ q.o ∧ raw ≠ q.p ∧ raw ≠ work ∧ raw ≠ source
  workSep : work ≠ q.o ∧ work ≠ q.p ∧ work ≠ source
  wordSep : source ≠ q.p
  image : q.b ≠ work ∧ q.b ≠ raw ∧ q.b ≠ source
  info : ip ≠ work ∧ ip ≠ raw ∧ ip ≠ source ∧ ip ≠ q.o ∧ ip ≠ q.p
  pixels : op ≠ work ∧ op ≠ raw ∧ op ≠ source ∧ op ≠ q.o ∧ op ≠ q.p ∧ op ≠ q.b

/-- The successful-header contract reaches either pixels or a native
    error. Host materialization is the one explicit memory update between
    the last table read and the generated allocation-free load core. -/
theorem ni_png_native_load (m : Mem) (q : Idat.Input) (h : PngInfo)
    (ip op : Nat) (infoInit : Block) (bufs : NativeBuffers q h ip op)
    (hwrite : q.write = true) (hcap : q.cap = (pngIdatSpans q.d).length)
    (hmem : q.m = m.upd ip (pngInfoBlock h))
    (hinfo : m ip = some infoInit) (hlen : infoInit.length = 64)
    (hpad : infoInit.drop 63 = [0])
    (hbi : q.b ≠ ip) (hbp : q.b ≠ q.p)
    (hsz : q.d.length + 4294967308 < 2^64)
    (hspec : pngHeader q.d.length q.d = .ok h) :
    ∃ sh sc st sd buf chunks, ∃ s : Inflate.Stream,
      ExS Gen.prog ⟨frameLocals [0,1,2] [.ptr q.b 0,.int u64 q.d.length,.ptr ip 0],m,false⟩
        Gen.ni_png_header.body (.ret (some (.int i32 0))) sh ∧
      ExS Gen.prog {(Idat.start (Idat.counter q)) with mem := sh.mem}
        Gen.ni_png_idat_count.body (.ret (some (.int i32 0))) sc ∧
      sc.mem q.p = some (encodeLE 8 q.cap) ∧
      ExS Gen.prog {(Idat.start q) with mem := sc.mem}
        Gen.ni_png_collect_idat.body (.ret (some (.int i32 0))) st ∧
      st.mem q.p = some (encodeLE 8 q.cap) ∧ st.mem q.o = some buf ∧
      Idat.readTable q.b q.d q.cap buf = some chunks ∧
      chunks = payloads q.d (pngIdatSpans q.d) ∧
      s.m = st.mem.upd bufs.source chunks.flatten ∧ s.d = chunks.flatten ∧
      s.b = bufs.workBytes ∧ s.out = bufs.rawBytes ∧
      ExS Gen.prog (pngCoreState s.m q.b ip bufs.source bufs.raw op bufs.work q.p
        q.d.length chunks.flatten.length h.rawSize h.outputSize) Gen.ni_png_load_core.body
        (.ret (some (.int i32 (pngCoreCode (pngNativeVerdict q.d h s))))) sd ∧
      ∀ px, pngNativeVerdict q.d h s = .ok px → sd.mem op = some px := by
  have hd := q.data
  rw [hmem,Mem.upd_ne _ _ hbi] at hd
  obtain ⟨sh,header,_,_,mh,_,_⟩ := pngHeaderOkExs_of_header m q.b ip q.d.length q.d
    infoInit h hd hinfo hbi hlen hpad (Nat.le_refl _) q.size hsz q.size hspec
  obtain ⟨cs,walk⟩ := Idat.chunksOfHeader q.d h hspec
  have eq : pngIdatSpans q.d = spans cs := by rw [pngIdatSpans,walk]
  have both := Idat.twoPass q cs hwrite hbp (hcap.trans (congrArg List.length eq)) walk
  rw [← eq] at both
  obtain ⟨sc,st,buf,count,mc,collect,mt,mb,md,read,frame⟩ := both
  let chunks := payloads q.d (pngIdatSpans q.d)
  let start := st.mem.upd bufs.source chunks.flatten
  obtain ⟨ro,rp,rw',rs⟩ := bufs.rawSep
  obtain ⟨wo,wp,ws⟩ := bufs.workSep
  obtain ⟨bw,br,bs⟩ := bufs.image
  obtain ⟨iw,ir,is',io,ip'⟩ := bufs.info
  obtain ⟨ow,orr,os,oo,op',ob⟩ := bufs.pixels
  have saved (j : Nat) (js : j ≠ bufs.source) (jo : j ≠ q.o) (jp : j ≠ q.p) :
      start j = q.m j := (Mem.upd_ne _ _ js).trans (frame j jo jp)
  let stream : Inflate.Stream := ⟨start,bufs.source,bufs.work,bufs.raw,q.p,
    chunks.flatten,bufs.workBytes,bufs.rawBytes,encodeLE 8 (pngIdatSpans q.d).length,
    Mem.upd_same ..,(saved _ ws wo wp).trans bufs.workMem,bufs.space,
    (saved _ rs ro rp).trans bufs.rawMem,(Mem.upd_ne _ _ (Ne.symm bufs.wordSep)).trans mt,
    by simp [encodeLE_length],by
      unfold chunks
      rw [eq]
      have := png_payload_bound q.d _ _ cs walk
      omega,by rw [bufs.capacity]; exact png_raw_room hspec,
    Ne.symm ws,Ne.symm rs,rw',Ne.symm wp,Ne.symm rp,bufs.wordSep⟩
  have mi : start ip = some (pngInfoBlock h) := by
    rw [saved _ is' io ip',hmem,Mem.upd_same]
  obtain ⟨sd,core,px⟩ := ni_png_native_exs stream q.d h q.b ip op hspec q.size bufs.capacity
    ((Mem.upd_ne _ _ bs).trans md) mi ((saved _ os oo op').trans bufs.output)
    ⟨bw,br,hbp⟩ ⟨iw,ir,ip'⟩ ⟨ow,orr,op'⟩ ob
  refine ⟨sh,sc,st,sd,buf,chunks,stream,header,?_,?_,collect,?_,mb,?_,rfl,rfl,rfl,rfl,rfl,core,px⟩
  · rw [mh,← hmem]; exact count
  · rw [mc,hcap,Mem.upd_same]
  · rw [hcap]; exact mt
  · rw [hcap]; exact read
end NANO.C.Proofs
