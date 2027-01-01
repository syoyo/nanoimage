import NANO.C.Proofs.NiPngNativeLoad
import NANO.C.Proofs.NiPngHeaderTop

namespace NANO.C.Proofs
open NANO NANO.C NANO.PngIdat
set_option maxHeartbeats 5000000
set_option maxRecDepth 9000

/-- Caller-owned buffers before header execution. The source address
    identifies the logical concatenation after reading the span table. -/
structure PngStorage (m : Mem) (d : Block) (bd ip op : Nat) (h : PngInfo) where
  table : Nat
  count : Nat
  source : Nat
  raw : Nat
  work : Nat
  tableBytes : Block
  countBytes : Block
  rawBytes : Block
  workBytes : Block
  tableMem : m table = some tableBytes
  countMem : m count = some countBytes
  rawMem : m raw = some rawBytes
  workMem : m work = some workBytes
  output : m op = some (List.replicate h.outputSize 0)
  countLen : countBytes.length = 8
  tableLen : (pngIdatSpans d).length * 16 ≤ tableBytes.length
  tableLimit : tableBytes.length < 2^64
  capacity : rawBytes.length = h.rawSize
  space : workBytes.length = 1088
  tableSep : table ≠ bd ∧ table ≠ count ∧ table ≠ source
  rawSep : raw ≠ table ∧ raw ≠ count ∧ raw ≠ work ∧ raw ≠ source
  workSep : work ≠ table ∧ work ≠ count ∧ work ≠ source
  wordSep : source ≠ count
  image : bd ≠ work ∧ bd ≠ raw ∧ bd ≠ source ∧ bd ≠ count
  info : ip ≠ work ∧ ip ≠ raw ∧ ip ≠ source ∧ ip ≠ table ∧ ip ≠ count ∧ ip ≠ op
  pixels : op ≠ work ∧ op ≠ raw ∧ op ≠ source ∧ op ≠ table ∧ op ≠ count ∧ op ≠ bd

def PngPipeline (m : Mem) (d : Block) (bd ip op : Nat) (h : PngInfo)
    (bufs : PngStorage m d bd ip op h) : Prop :=
  ∃ q : Idat.Input, q.d = d ∧ q.b = bd ∧ q.o = bufs.table ∧ q.p = bufs.count ∧
    q.write = true ∧ q.cap = (pngIdatSpans d).length ∧ q.m = m.upd ip (pngInfoBlock h) ∧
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
      ∀ px, pngNativeVerdict q.d h s = .ok px → sd.mem op = some px

/-- Header failures require no payload storage. For accepted headers the
    caller supplies buffers sized by the parsed geometry and IDAT count. -/
theorem ni_png_load_total (m : Mem) (d init : Block) (bd ip op : Nat)
    (input : m bd = some d) (parsed : m ip = some init)
    (len : init.length = 64) (pad : init.drop 63 = [0]) (bi : bd ≠ ip)
    (size : d.length + 4294967308 < 2^64)
    (storage : ∀ h, pngHeader d.length d = .ok h → PngStorage m d bd ip op h) :
    match e : pngHeader d.length d with
    | .error code =>
      ∃ t, ExS Gen.prog ⟨frameLocals [0,1,2] [.ptr bd 0,.int u64 d.length,.ptr ip 0],m,false⟩
        Gen.ni_png_header.body (.ret (some (.int i32 code))) t ∧ t.mem bd = some d ∧ t.ro = false
    | .ok h => PngPipeline m d bd ip op h (storage h e) := by
  have small : d.length < 2^64 := by omega
  split
  next code err =>
    exact ni_png_header_exs m bd ip _ d init input parsed bi (Nat.le_refl _) small size small
      code err (fun eq => png_header_no_fuel d _ (eq ▸ err))
  next h hdr =>
    let b := storage h hdr
    obtain ⟨iw,ir,isrc,it,ic,io⟩ := b.info
    have keep (j : Nat) (ne : ip ≠ j) :
        (m.upd ip (pngInfoBlock h)) j = m j := Mem.upd_ne _ _ ne.symm
    let q : Idat.Input := ⟨m.upd ip (pngInfoBlock h),bd,b.table,b.count,d,b.tableBytes,
      b.countBytes,true,(pngIdatSpans d).length,(keep bd bi.symm).trans input,
      (keep _ ic).trans b.countMem,b.countLen,small,fun _ => (keep _ it).trans b.tableMem,
      fun _ => b.tableLen,fun _ => b.tableSep.1.symm,fun _ => b.tableSep.2.1.symm,
      by have := b.tableLen;have := b.tableLimit;omega⟩
    let a : NativeBuffers q h ip op := ⟨b.source,b.raw,b.work,b.rawBytes,b.workBytes,
      (keep _ ir).trans b.rawMem,(keep _ iw).trans b.workMem,(keep _ io).trans b.output,
      b.capacity,b.space,b.rawSep,b.workSep,b.wordSep,⟨b.image.1,b.image.2.1,b.image.2.2.1⟩,
      ⟨iw,ir,isrc,it,ic⟩,b.pixels⟩
    exact ⟨q,rfl,rfl,rfl,rfl,rfl,rfl,rfl,ni_png_native_load m q h ip op init a
      rfl rfl rfl parsed len pad bi b.image.2.2.2 size hdr⟩

end NANO.C.Proofs
