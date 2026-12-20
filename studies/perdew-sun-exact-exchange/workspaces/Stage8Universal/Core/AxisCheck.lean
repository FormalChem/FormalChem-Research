import Stage8Universal.Core.MatrixD128

namespace Stage8Universal.D128.Basis
open Core Contraction

def vec (n : Nat) (f : Nat → Int) := (List.range n).map f
def left (n i : Nat) (a : Table) :=
  encode (8737*(i+1)) (vec n fun k => a k i)
def right (n i : Nat) (a : Table) :=
  encode (6667*(i+1)) (vec n fun k => a k i).reverse
def front (a : Table) := (List.range 61).map fun i => left 130 i a
def back (n : Nat) (a : Table) := (List.range 61).map fun i => right n i a

namespace AxisCheck
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 50000

abbrev Data := List Nat
def read (ds : Data) (i j : Nat) : Int :=
  ((Nat.land (Nat.shiftRight (ds[i]?.getD 0) (100*j)) (2^100-1) : Nat) : Int) - 2^98
def old (f : Nat → Int) : Nat → Int
  | 0 => 0
  | i+1 => f i

def validGrid (z : Interval) (c h : Int) : Bool :=
  decide (c*Q = ((z.1:Int)+z.2)*gridScale ∧ h*Q = ((z.2:Int)-z.1)*gridScale ∧
    c.natAbs ≤ 2*gridScale ∧ z.1 ≤ Q ∧ z.2 ≤ Q)

def xcell (i : Nat) := radialGrid[i]?.getD (0,0)
def ycell (i : Nat) := angleGrid[i%25]?.getD (0,0)
def flip (i : Nat) := decide (25 ≤ i)
def bounded (f : Nat → Int) (n m : Nat) :=
  every (fun i => decide ((f i).natAbs ≤ m)) n

def radStep (c : Int) (h : Nat) (f : Table) (i : Nat) :=
  every (fun k => f (i+2) k ==
    radialCoeff c h (f i k) (f (i+1) k) (old (f (i+1)) k)) 61

def radCharge (h : Nat) (f : Table) :=
  ((List.range 257).map fun i => (257-i)*radialCharge 60 h (f (i+1) 60)).sum

def radialOK (z : Interval) (f : Table) :=
  let c := (grid z).1
  let h := (grid z).2.toNat
  validGrid z c h &&
    every (fun k => f 0 k == (if k = 0 then 2^79 else 0) &&
      f 1 k == (if k = 0 then 2^64*c else if k = 1 then (2:Int)^64*h else 0)) 61 &&
    every (radStep c h f) 257 &&
    decide (radCharge h f ≤ 2101268)

def initX (a : Table) (k : Nat) := if k = 0 then (2:Int)^79 else a (k-1) 0
def initY (b : Table) (k : Nat) := if k = 0 then (0:Int) else b (k-1) 0

def angStep (c h : Int) (a b : Table) (k : Nat) :=
  let x := initX a k
  let y := initY b k
  let u := 4*(gridScale:Int)^2 - c^2
  let v := 4*(gridScale:Int)*c
  let d := 4*(gridScale:Int)^2 + c^2
  a k 0 == (x*u-y*v).tdiv d && b k 0 == (y*u+x*v).tdiv d &&
    a k 59 == 0 && b k 59 == 0 && a k 60 == 0 && b k 60 == 0 &&
    every (fun i =>
      a k (i+1) == angleCoeff c h (k+1:Nat) i (a k i) (old (a k) i) (-b k i) &&
      b k (i+1) == angleCoeff c h (k+1:Nat) i (b k i) (old (b k) i) (a k i)) 60

def angularOK (z : Interval) (a b : Table) :=
  let c := (grid z).1
  let h := (grid z).2
  validGrid z c h && every (angStep c h a b) 258

def bias (z : Int) := (z + 2^97).toNat
def pack (a : List Int) :=
  a.foldr (fun z r => Nat.add (bias z) (Nat.shiftLeft r 216)) 0

def taylor (f : Nat → Int) : Nat × Int :=
  let v := vec 61 f
  (pack v, v.sum*2^97)

def weights (p : Nat) : Nat × Int :=
  let v := vec 61 (bern p)
  (pack v.reverse, (v.sum + 61*2^97)*2^97)

def dot (v w : Nat × Int) : Int :=
  ((middle 216 61 v.1 w.1:Int) - (v.2 + w.2)) / 2^115

def project (ws : List (Nat × Int)) (f : Table) (k p : Nat) :=
  dot (taylor (f k)) (ws[p]?.getD (0,0))

def orient (inv : Bool) (a : Table) (k p : Nat) :=
  if inv then (-1:Int)^k * a k p else a k p

def evenRows (f : Table) (i : Nat) := f (2*i)

def intermediateOK (ys : List Row) :=
  ys.all fun v => packedC.all fun x =>
    let z := entry 144 260 66 x.1 x.2 v.1 v.2
    decide (2^63 - 2^58 ≤ z ∧ z ≤ 2^63 + 2^58)

end AxisCheck
end Stage8Universal.D128.Basis

namespace Stage8Universal.D128.Basis.AxisCheck
open Core

def block (f : Nat → Bool) (i n : Nat) := every (fun j => f (i+j)) n

theorem join {f : Nat → Bool} {i n m : Nat}
    (a : block f i n = true) (b : block f (i+n) m = true) :
    block f i (n+m) = true := by
  unfold block at *
  induction m with
  | zero => exact a
  | succ m ih =>
    rw [every, Bool.and_eq_true] at b
    rw [← Nat.add_assoc, every, Bool.and_eq_true, ← Nat.add_assoc]
    exact ⟨ih b.1,b.2⟩

theorem full {f : Nat → Bool} {n : Nat} (h : block f 0 n = true) :
    every f n = true := by simpa only [block, Nat.zero_add] using h

def radChecks (i : Nat) (ds : Data) :=
  radStep (grid (xcell i)).1 (grid (xcell i)).2.toNat (read ds)

def angChecks (j : Nat) (as bs : Data) :=
  angStep (grid (ycell j)).1 (grid (ycell j)).2 (read as) (read bs)

end Stage8Universal.D128.Basis.AxisCheck

namespace Stage8Universal.D128.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768

theorem merge {f : Nat → Bool} {n i j k : Nat}
    (a : block f 0 i = true) (b : block f j k = true)
    (hj : j = i) (hn : n = i+k) : block f 0 n = true := by
  subst j n
  exact join a (by simpa only [Nat.zero_add] using b)

def radEnds (i : Nat) (ds : Data) :=
  let z := xcell i
  let c := (grid z).1
  let h := (grid z).2.toNat
  let f := read ds
  validGrid z c h &&
    every (fun k => f 0 k == (if k = 0 then 2^79 else 0) &&
      f 1 k == (if k = 0 then 2^64*c else if k = 1 then (2:Int)^64*h else 0)) 61 &&
    decide (radCharge h f ≤ 2101268)

theorem radFull {i : Nat} {ds : Data} (h : block (radChecks i ds) 0 257 = true)
    (he : radEnds i ds = true) : radialOK (xcell i) (read ds) = true := by
  have hh := full h
  simp only [radialOK, radEnds, Bool.and_eq_true] at he ⊢
  exact ⟨⟨⟨he.1.1, he.1.2⟩, hh⟩, he.2⟩

theorem angFull {i : Nat} {as bs : Data} (h : block (angChecks i as bs) 0 258 = true)
    (he : validGrid (ycell i) (grid (ycell i)).1 (grid (ycell i)).2 = true) :
    angularOK (ycell i) (read as) (read bs) = true :=
  Bool.and_eq_true_iff.mpr ⟨he, full h⟩

abbrev PackedRows := List (Nat × Int)

def taylorOK (f : Table) (vs : PackedRows) (k : Nat) :=
  bounded (f k) 61 (2^97) && vs[k]? == some (taylor (f k))

def convert (inv : Bool) (w : Nat × Int) : PackedRows → Nat → List Int
  | [], _ => []
  | v :: vs, k => (if inv then (-1:Int)^k * dot v w else dot v w) :: convert inv w vs (k+1)

def convertColumn (inv : Bool) (vs : PackedRows) (w : Nat × Int) := convert inv w vs 0

theorem convert_eq (inv : Bool) (vs : PackedRows) (w : Nat × Int) (i : Nat) :
    convert inv w vs i = vs.mapIdx fun k v => if inv then (-1:Int)^(i+k) * dot v w else dot v w := by
  induction vs generalizing i with
  | nil => rfl
  | cons v vs ih =>
    rw [convert, ih, List.mapIdx_cons]
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

def columnOK (rev inv : Bool) (vs : PackedRows) (ws : PackedRows) (rs : List Row) (p : Nat) :=
  let v := convertColumn inv vs (ws[p]?.getD (0,0))
  v.all (fun z => decide (z.natAbs ≤ 2^59)) &&
    rs[p]? == some (if rev then encode (6667*(p+1)) v.reverse else encode (8737*(p+1)) v)

def link (n : Nat) (rev inv : Bool) (f : Table) (vs ws : PackedRows) (rs : List Row) :=
  vs.length == n && rs.length == 61 && every (taylorOK f vs) n &&
    every (columnOK rev inv vs ws rs) 61

end Stage8Universal.D128.Basis.AxisCheck

namespace Stage8Universal.D128.Basis.AxisCheck
open Core Contraction
theorem linkFull {n : Nat} {rev inv : Bool} {f : Table} {vs ws : PackedRows} {rs : List Row}
    (ht : every (taylorOK f vs) n = true)
    (hc : every (columnOK rev inv vs ws rs) 61 = true)
    (hl : (vs.length == n && rs.length == 61) = true) :
    link n rev inv f vs ws rs = true := by
  unfold link
  rw [hl,ht,hc]
  rfl
end Stage8Universal.D128.Basis.AxisCheck
