import NANO.C.Proofs.NiInflateRaw
import Zip.Spec.DeflateStoredCorrect
namespace NANO.C.Proofs.Inflate.Compare
open NANO NANO.C NiZlib Zip.Spec.DeflateStoredCorrect ZipCommon
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

abbrev R := Zip.Native.Inflate.inflateLoop
abbrev Tree := Zip.Native.HuffTree

theorem lengthEq (d : Block) : (listToByteArray d).size = d.length := by
  simp [listToByteArray,ByteArray.size]

theorem atEq (d : Block) (i : Nat) (fit : i < d.length) :
    (listToByteArray d)[i]!.toNat = byteAt d i := by
  rw [getElem!_pos _ _ (by rw [lengthEq];exact fit)]
  change (d.toArray[i]'(by simpa using fit)).toNat = _
  simp [byteAt,List.getD,List.getElem?_eq_getElem fit]

theorem len16 (d : Block) (i : Nat) (fit : i+2 ≤ d.length) :
    ((listToByteArray d)[i]!.toUInt16 ||| ((listToByteArray d)[i+1]!.toUInt16 <<< 8)).toNat =
      rd16le d i := by
  rw [UInt16.toNat_or,UInt16.toNat_shiftLeft,UInt8.toNat_toUInt16,UInt8.toNat_toUInt16,
    atEq d _ (by omega),atEq d _ (by omega)]
  change byteAt d i ||| (byteAt d (i+1) <<< 8) % 65536 = _
  rw [Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by have := byteAt_lt d (i+1);omega)]
  exact or_mul_two_pow (byteAt_lt ..)

theorem complement (x y : UInt16) :
    (x ^^^ y != 65535) = true ↔ ¬(x.toNat ^^^ 65535 = y.toNat) := by
  rw [bne_iff_ne,ne_eq,← UInt16.toNat_inj,UInt16.toNat_xor]
  change ¬ (x.toNat ^^^ y.toNat = 65535) ↔ _
  apply not_congr
  constructor
  · intro h; rw [← h,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  · intro h; rw [← h,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

def br (d : Block) (i k : Nat) : BitReader := ⟨listToByteArray d,i,k⟩

def chunk (d : Block) (i : Nat) := (d.drop (i+4)).take (rd16le d i)
def nextPos (d : Block) (i : Nat) := i+4+rd16le d i

theorem extract (d pre : Block) (i n : Nat) :
    listToByteArray pre ++ (listToByteArray d).extract i (i+n) =
      listToByteArray (pre ++ (d.drop i).take n) := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp [listToByteArray,ByteArray.data_extract]

theorem refStored (d pre : Block) (i cap : Nat) (space : pre.length ≤ cap) :
    let r := Zip.Native.Inflate.decodeStored (br d i 0) (listToByteArray pre) cap
    (storedOK d i (cap-pre.length) → r =
      .ok (listToByteArray (pre ++ chunk d i),br d (nextPos d i) 0)) ∧
    (¬storedOK d i (cap-pre.length) → ∃ e, r = .error e) := by
  dsimp only [br]
  by_cases a : i+2 ≤ d.length
  case neg =>
    have no : ¬storedOK d i (cap-pre.length) := fun h => by have := h.1;omega
    simp [no,Zip.Native.Inflate.decodeStored,BitReader.readUInt16LE,BitReader.alignToByte,
      lengthEq,show i+2 > d.length by omega,bind,Except.bind]
  have r1 := readUInt16LE_at_aligned (listToByteArray d) i (by rw [lengthEq];omega)
  by_cases b : i+4 ≤ d.length
  case neg =>
    have no : ¬storedOK d i (cap-pre.length) := fun h => b h.1
    simp only [Zip.Native.Inflate.decodeStored,bind,Except.bind,r1]
    simp [no,BitReader.readUInt16LE,BitReader.alignToByte,lengthEq,
      show i+2+2 > d.length by omega]
  have r2 := readUInt16LE_at_aligned (listToByteArray d) (i+2) (by rw [lengthEq];omega)
  simp only [Zip.Native.Inflate.decodeStored,bind,Except.bind,r1,r2,complement,len16 d i a,
    len16 d (i+2) b,lengthEq,throw,throwThe,MonadExceptOf.throw,pure,Except.pure]
  by_cases c : rd16le d i ^^^ 65535 = rd16le d (i+2)
  case neg => simp [storedOK,c]
  by_cases fit : pre.length + rd16le d i ≤ cap
  case neg =>
    have no : ¬storedOK d i (cap-pre.length) := fun h => by have := h.2.2.2;omega
    simp [no,c,show pre.length + rd16le d i > cap by omega]
  have le : rd16le d i ≤ cap-pre.length := by omega
  by_cases full : i+4+rd16le d i ≤ d.length
  · have r3 := readBytes_at_aligned (listToByteArray d) (i+2+2) (rd16le d i)
      (by rw [lengthEq];exact full)
    simp [storedOK,b,c,le,full,Nat.not_lt_of_ge fit,r3,extract,chunk,nextPos]
  · simp [storedOK,full,c,Nat.not_lt_of_ge fit,BitReader.readBytes,BitReader.alignToByte,
      lengthEq,show i+2+2+rd16le d i > d.length by omega]

def tag (d : Block) (i : Nat) := byteAt d i / 2 % 4
def flag (d : Block) (i : Nat) := byteAt d i % 2

theorem headerBits (d : Block) (i : Nat) (live : i < d.length) :
    (br d i 0).readBits 1 = .ok ((flag d i).toUInt32,br d i 1) ∧
    (br d i 1).readBits 2 = .ok ((tag d i).toUInt32,br d i 3) := by
  have pos : i < (listToByteArray d).size := by rw [lengthEq];exact live
  have eq := atEq d i live
  rw [getElem!_pos (listToByteArray d) i pos] at eq
  constructor
  · unfold br
    rw [readBits_1_at_0 _ _ pos]
    congr 2
    apply UInt32.toNat_inj.mp
    simp [flag,UInt32.toNat_and,eq]
    omega
  · unfold br BitReader.readBits
    rw [BitReader.readBits.go]
    simp only [BitReader.readBit,show ¬i ≥ (listToByteArray d).size by omega,
      ite_false,show ¬(1+1 ≥ 8) by decide,bind,Except.bind]
    rw [BitReader.readBits.go]
    simp only [BitReader.readBit,show ¬i ≥ (listToByteArray d).size by omega,
      ite_false,show ¬(2+1 ≥ 8) by decide,bind,Except.bind]
    rw [BitReader.readBits.go,getElem!_pos (listToByteArray d) i pos]
    congr 2
    apply UInt32.toNat_inj.mp
    simp only [show Nat.toUInt32 0 = (0:UInt32) from rfl,UInt32.shiftLeft_zero,UInt32.zero_or,UInt32.toNat_or,UInt32.toNat_shiftLeft,
      UInt32.toNat_and,UInt32.toNat_shiftRight,UInt8.toNat_toUInt32,eq]
    change (byteAt d i >>> 1 &&& 1) ||| ((byteAt d i >>> 2 &&& 1) <<< 1) % 4294967296 =
      (byteAt d i / 2 % 4) % 4294967296
    rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
      Nat.and_one_is_mod,Nat.and_one_is_mod,Nat.mod_eq_of_lt (show byteAt d i / 2^2 % 2 * 2^1 < 4294967296 by omega),
      or_mul_two_pow (k := 1) (a := byteAt d i / 2^1 % 2) (by omega)]
    omega

def loop (d pre : Block) (i cap : Nat) (lit dist : Tree) :=
  R (br d i 0) (listToByteArray pre) lit dist cap (listToByteArray d).size

theorem refStep (d pre : Block) (i cap : Nat) (lit dist : Tree)
    (space : pre.length ≤ cap) (live : i < d.length) (kind : tag d i = 0) :
    let r := loop d pre i cap lit dist
    (storedOK d (i+1) (cap-pre.length) → r =
      if flag d i = 0 then loop d (pre ++ chunk d (i+1)) (nextPos d (i+1)) cap lit dist
      else .ok (listToByteArray (pre ++ chunk d (i+1)),nextPos d (i+1))) ∧
    (¬storedOK d (i+1) (cap-pre.length) → ∃ e, r = .error e) := by
  obtain ⟨a,b⟩ := headerBits d i live
  rw [kind] at b
  have alg := decodeStored_align (listToByteArray d) i 3 (by decide) (listToByteArray pre) cap
  change Zip.Native.Inflate.decodeStored (br d i 3) _ _ =
    Zip.Native.Inflate.decodeStored (br d (i+1) 0) _ _ at alg
  dsimp only
  unfold loop R
  rw [Zip.Native.Inflate.inflateLoop]
  simp only [bind,Except.bind,a,b,show Nat.toUInt32 0 = (0:UInt32) from rfl,alg]
  obtain ⟨ok,bad⟩ := refStored d pre (i+1) cap space
  constructor
  · intro h
    have fit : nextPos d (i+1) ≤ d.length := h.2.2.1
    have adv : i < nextPos d (i+1) := by unfold nextPos; omega
    rw [ok h]
    have f : flag d i = 0 ∨ flag d i = 1 := by unfold flag; omega
    rcases f with f|f
    · simp [f,br,BitReader.bitPos,lengthEq,
        show ¬nextPos d (i+1)*8 ≤ i*8 by omega,show ¬d.length*8 < nextPos d (i+1)*8 by omega]
    · simp [f,br,BitReader.alignToByte,pure,Except.pure]
  · intro h
    obtain ⟨e,err⟩ := bad h
    rw [err]
    exact ⟨e,rfl⟩

theorem refShort (d pre : Block) (i cap : Nat) (lit dist : Tree) (short : d.length ≤ i) :
    ∃ e, loop d pre i cap lit dist = .error e := by
  have r : (br d i 0).readBits 1 = .error "BitReader: unexpected end of input" := by
    unfold br BitReader.readBits
    rw [BitReader.readBits.go]
    simp [BitReader.readBit,lengthEq,short,bind,Except.bind]
  unfold loop R
  rw [Zip.Native.Inflate.inflateLoop]
  simp only [bind,Except.bind,r]
  exact ⟨_,rfl⟩

theorem refReserved (d pre : Block) (i cap : Nat) (lit dist : Tree) (live : i < d.length)
    (kind : tag d i = 3) : ∃ e, loop d pre i cap lit dist = .error e := by
  obtain ⟨a,b⟩ := headerBits d i live
  rw [kind] at b
  unfold loop R
  rw [Zip.Native.Inflate.inflateLoop]
  simp only [bind,Except.bind,a,b,show Nat.toUInt32 3 = (3:UInt32) from rfl]
  exact ⟨_,rfl⟩

open Raw

def afterHeader (q : Ctx) (c : Cur) :=
  {c with x := ⟨byteAt q.d c.x.pos / 2 / 4,5,c.x.pos+1⟩, val := tag q.d c.x.pos}

theorem nativeStep (q : Ctx) (c : Cur) (fuel : Nat) (cnt : c.x.count = 0)
    (empty : c.x.buf = 0) (live : c.x.pos < q.d.length) :
    run q (fuel+1) 0 c =
      match dispatch q (afterHeader q c) with
      | .error e => .error e
      | .ok y => run q fuel (flag q.d c.x.pos) y := by
  let x : Bits := ⟨byteAt q.d c.x.pos / 2,7,c.x.pos+1⟩
  have a : readBits q.d 1 c.x = some (flag q.d c.x.pos,x) := by
    rw [readBits]
    simp only [cnt,empty,live,ite_true,Nat.zero_or,Nat.shiftLeft_zero,
      show (0:Nat) < 1 by decide]
    rw [readBits]
    rfl
  have b : readBits q.d 2 x = some (tag q.d c.x.pos,(afterHeader q c).x) := by
    rw [readBits]
    rfl
  rw [run]
  simp only [bits,a,b,bind,Option.bind,pure,ite_true]
  rfl

def advance (q : Ctx) (c : Cur) := storeCur q (afterHeader q c)

theorem nativeStored (q : Ctx) (c : Cur) (fuel : Nat) (cnt : c.x.count = 0)
    (empty : c.x.buf = 0) (live : c.x.pos < q.d.length) (kind : tag q.d c.x.pos = 0) :
    (storedOK q.d (c.x.pos+1) c.rest.length → run q (fuel+1) 0 c =
        run q fuel (flag q.d c.x.pos) (advance q c)) ∧
    (¬storedOK q.d (c.x.pos+1) c.rest.length → run q (fuel+1) 0 c = .error 3) := by
  rw [nativeStep q c fuel cnt empty live,dispatch,ite_eq_left (show (afterHeader q c).val = 0 from kind)]
  unfold stored
  constructor
  · intro ok
    rw [ite_eq_left (show storedOK q.d (afterHeader q c).x.pos (afterHeader q c).rest.length from ok)]
    rfl
  · intro bad
    rw [ite_eq_right (show ¬storedOK q.d (afterHeader q c).x.pos (afterHeader q c).rest.length from bad)]
    rfl

theorem nativeShort (q : Ctx) (c : Cur) (fuel : Nat) (cnt : c.x.count = 0)
    (short : q.d.length ≤ c.x.pos) : run q (fuel+1) 0 c = .error 1 := by
  have r : readBits q.d 1 c.x = none := by
    rw [readBits]
    simp [cnt,Nat.not_lt_of_ge short]
  rw [run]
  simp only [bits,r,bind,Option.bind,ite_true]

theorem nativeReserved (q : Ctx) (c : Cur) (fuel : Nat) (cnt : c.x.count = 0)
    (empty : c.x.buf = 0) (live : c.x.pos < q.d.length) (kind : tag q.d c.x.pos = 3) :
    run q (fuel+1) 0 c = .error 2 := by
  rw [nativeStep q c fuel cnt empty live]
  have k : (afterHeader q c).val = 3 := kind
  simp [dispatch,k]
end NANO.C.Proofs.Inflate.Compare
