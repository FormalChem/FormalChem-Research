import Stage8Universal.D512.Core.Partition
import Stage8Universal.D512.Core.AssembleGram
import Stage8Universal.Core.Rounding
import Stage8Universal.Core.Contraction

/- Witness generation for the two axes. The angular and radial data are
   candidates. The product equations are separate kernel obligations. -/
namespace Stage8Universal.D512.Basis
open Core Contraction

def bern (i k : Nat) : Int :=
  let a := ((List.range (k+1)).map fun j =>
    if j ≤ i ∧ k-j ≤ 60-i then
      (-1:Int)^(k-j) * (binom i j : Int) * binom (60-i) (k-j) else 0).sum
  a*2^94 / (binom 60 k : Int)

def change : List (List Int) :=
  (List.range 61).map fun i => (List.range 61).map (bern i)

def fixed (f w : List Int) : Int :=
  let (a,b,c,d) := (f.zip w).foldl (fun (a,b,c,d) (v,m) =>
    let x := v >>> 40
    let y := v % 2^40
    let h := m >>> 32
    let l := m % 2^32
    (a+x*h,b+y*h,c+x*l,d+y*l)) (0,0,0,0)
  store a b c d

def grid (x : Interval) : Int × Int :=
  ((x.1+x.2:Int) / (Q/gridScale:Nat), ((x.2-x.1:Nat):Int) / (Q/gridScale:Nat))

def radial (z : Interval) : List (List Int) :=
  let (c,h) := grid z
  let a := (2: Int)^79 :: List.replicate 60 0
  let b := (2: Int)^64*c :: 2^64*h :: List.replicate 59 0
  let (_,_,out) := (List.range 1025).foldl (fun (p,q,out) i =>
    let f := ((p.zip q).zip (0 :: q)).map fun ((a,b),prev) => radialCoeff c h a b prev
    (q,f,if i%2 = 0 then f :: out else out)) (a,b,[a])
  out.reverse

def angular (z : Interval) : List (List Int) :=
  let (c,h) := grid z
  let u := 4*(gridScale:Int)^2 - c^2
  let v := 4*(gridScale:Int)*c
  let d := 4*(gridScale:Int)^2+c^2
  let (_,_,out) := (List.range 1026).foldl (fun (a,b,out) i =>
    let x := (a*u-b*v).tdiv d
    let y := (b*u+a*v).tdiv d
    let (_,_,_,_,ys) := (List.range 60).foldl (fun (x,y,p,q,ys) k =>
      let r := angleCoeff c h (i+1:Nat) k x p (-y)
      let s := angleCoeff c h (i+1:Nat) k y q x
      (r,s,x,y,s :: ys)) (x,y,(0:Int),(0:Int),[y])
    (x,y,ys.reverse :: out)) ((2:Int)^79,(0:Int),([] : List (List Int)))
  out.reverse

def transform (f : List (List Int)) : List (List Int) :=
  change.map fun w => f.map fun p => fixed p w

def offset : Nat := 2^61
def encode (index : Nat) (a : List Int) : Row :=
  let w := a.foldr (fun (z : Int) (w : Nat) => (z+(offset:Int)).toNat + (w <<< 144)) 0
  ((index+1) + (w <<< 144), (a.sum + (a.length/2:Nat)*offset).toNat <<< 61)

theorem columns_decode_eq (i : Nat) :
    columns.map (fun z => decode z i) = (List.range 1026).map (fun k => Ctab i (k+1)) := by
  have hlen : (columns.map (fun z => decode z i)).length =
      ((List.range 1026).map (fun k => Ctab i (k+1))).length := by
    rw [List.length_map, List.length_map, List.length_range, columns_length]
  apply List.ext_getElem hlen
  intro j hj1 hj2
  rw [List.getElem_map, List.getElem_map, List.getElem_range]
  unfold Ctab
  have hj : j < columns.length := by
    rw [List.length_map] at hj1
    exact hj1
  rw [Nat.add_sub_cancel, List.getElem?_eq_getElem hj, Option.getD_some]

def source (i : Nat) : Row :=
  encode (8737*(i+1)) (columns.map fun z => decode z i)

def matrixRows : List Row := (List.range 514).map source

def angularRows (i : Nat) (inv : Bool) : List Row :=
  let a := transform (angular (angleGrid[i]?.getD (0,0)))
  a.mapIdx fun j v => encode (6667*(j+1)) <|
    (v.mapIdx fun k z => if inv && k%2 == 1 then -z else z).reverse

def radialRows (i : Nat) : List Row :=
  (transform (radial (radialGrid[i]?.getD (0,0)))).mapIdx fun j v => encode (8737*(j+1)) v

def preRow (j : Nat) (v : Row) (c : List Row) : Row :=
  encode (6667*(j+1)) ((c.map fun (x,p) =>
    (entry 144 1028 66 x p v.1 v.2 : Int) - 2^63).reverse)

def preRows (i : Nat) (inv : Bool) : List Row :=
  (angularRows i inv).mapIdx fun j v => preRow j v matrixRows

end Stage8Universal.D512.Basis
