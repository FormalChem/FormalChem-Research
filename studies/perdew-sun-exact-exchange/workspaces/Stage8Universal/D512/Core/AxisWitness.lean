import Stage8Universal.D512.Core.AxisCheck

namespace Stage8Universal.D512.Basis.AxisCheck
open Lean Core
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def word (v : List Int) : Nat :=
  v.foldr (fun z r => (z+2^98).toNat + (r <<< 100)) 0

private def proposeX (z : Interval) : Data :=
  let (c,h) := grid z
  let a := (2:Int)^79 :: List.replicate 60 0
  let b := (2:Int)^64*c :: 2^64*h :: List.replicate 59 0
  let (_,_,out) := (List.range 1025).foldl (fun (p,q,out) _ =>
    let f := ((p.zip q).zip (0 :: q)).map fun ((a,b),prev) => radialCoeff c h a b prev
    (q,f,word f :: out)) (a,b,[word b,word a])
  out.reverse

private def proposeY (z : Interval) (re : Bool) : Data :=
  let (c,h) := grid z
  let u := 4*(gridScale:Int)^2 - c^2
  let v := 4*(gridScale:Int)*c
  let d := 4*(gridScale:Int)^2+c^2
  let (_,_,out) := (List.range 1026).foldl (fun (a,b,out) i =>
    let x := (a*u-b*v).tdiv d
    let y := (b*u+a*v).tdiv d
    let (_,_,_,_,vs) := (List.range 60).foldl (fun (x,y,p,q,vs) k =>
      let r := angleCoeff c h (i+1:Nat) k x p (-y)
      let s := angleCoeff c h (i+1:Nat) k y q x
      (r,s,x,y,(if re then r else s) :: vs)) (x,y,(0:Int),(0:Int),[if re then x else y])
    (x,y,word vs.reverse :: out)) ((2:Int)^79,(0:Int),([] : Data))
  out.reverse

private def listTerm (xs : Data) : MacroM (TSyntax `term) := do
  let data ← xs.toArray.mapM proposedNat
  `([$data,*])

macro "xTaylor " i:num : term => listTerm (proposeX (xcell i.getNat))
macro "yReal " i:num : term => listTerm (proposeY (ycell i.getNat) true)
macro "yImag " i:num : term => listTerm (proposeY (ycell i.getNat) false)

macro "basisWeights" : term => do
  let data ← (List.range 61).toArray.mapM fun i => do
    let (a,b) := weights i
    let w ← proposedNat a
    `(($w,$(quote b)))
  `([$data,*])

end Stage8Universal.D512.Basis.AxisCheck

namespace Stage8Universal.D512.Basis.AxisCheck
open Lean

private def packedRows (ds : Data) (stride n : Nat) : List (Nat × Nat) :=
  let arr := ds.toArray
  (List.range n).map fun k =>
    let x := (arr[stride * k]?).getD 0
    taylor (fun j => readNat x j)

private def packedTerm (rows : List (Nat × Nat)) : MacroM (TSyntax `term) := do
  let data ← rows.toArray.mapM fun (a,b) => do
    let w ← proposedNat a
    let v := quote b
    `(($w, $v))
  `([$data,*])

macro "xPacked " i:num : term =>
  packedTerm (packedRows (proposeX (xcell i.getNat)) 2 514)
macro "yPacked " i:num : term =>
  packedTerm (packedRows (proposeY (ycell i.getNat) false) 1 1026)

end Stage8Universal.D512.Basis.AxisCheck
