import BoxNumericRows

namespace RefinedBMV.AllNCubic.Interior
open Finset

def boxHornerPiece (b : ℤ) (start size : ℕ) (f : ℕ → ℤ) :=
  boxHorner b size fun i => f (start+i)

def BoxSeedLayout.sourceColumn (c : BoxSeedLayout) (raw : ℤ) (l : ℕ) : ℤ :=
  let x:=raw+boxLaneBias c.sourceWidth (c.sourceStride*(c.qCap+1))
  (x/((1 <<< (c.sourceWidth*(c.sourceStride*l)):ℕ):ℤ))%((1 <<< (c.sourceWidth*(c.degree+1)):ℕ):ℤ)

def BoxSeedLayout.roundColumn (c : BoxSeedLayout) (raw : ℤ) (k : ℕ) (major : Bool) (l : ℕ) :=
  let col:=c.sourceColumn raw l
  boxHorner ((1 <<< c.jetWidth:ℕ):ℤ) (c.degree+1) fun j =>
    let v:=(col/((1 <<< (c.sourceWidth*j):ℕ):ℤ))%c.sourceBase-c.sourceBase/2
    c.round (if major then (-1)^j*v else v) k l j

def BoxSeedLayout.normColumn (c : BoxSeedLayout) (raw : ℤ) (k : ℕ) (δ : BoxScalarTable) (l : ℕ) :=
  let col:=c.sourceColumn raw l
  (∑ j ∈ range (c.degree+1), |c.round (((col/((1 <<< (c.sourceWidth*j):ℕ):ℤ))%c.sourceBase)-c.sourceBase/2) k l j|) +
    (c.degree+1:ℕ)*δ k l

theorem box_round_as_columns (c : BoxSeedLayout) (raw : ℤ) (k : ℕ) (m : Bool) :
    c.roundedWord raw k m =
      boxHorner (((1 <<< c.jetWidth:ℕ):ℤ)^c.jetStride) (c.qCap+1) (c.roundColumn raw k m) := rfl

theorem box_norm_as_columns (c : BoxSeedLayout) (raw : ℤ) (k w : ℕ) (δ : BoxScalarTable) :
    c.normWord raw k w δ = boxHorner ((1 <<< w:ℕ):ℤ) (c.qCap+1) (c.normColumn raw k δ) := rfl

end RefinedBMV.AllNCubic.Interior
