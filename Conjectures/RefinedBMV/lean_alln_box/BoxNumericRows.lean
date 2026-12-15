import BoxSeedRows
import BoxIntegerPlane

namespace RefinedBMV.AllNCubic.Interior
open Finset

def BoxSeedLayout.roundedWord (c : BoxSeedLayout) (raw : ℤ) (k : ℕ) (major : Bool) : ℤ :=
  let bits := c.sourceWidth
  let b := c.sourceBase
  let x := raw+boxLaneBias bits (c.sourceStride*(c.qCap+1))
  let target : ℤ := (1 <<< c.jetWidth : ℕ)
  boxHorner (target^c.jetStride) (c.qCap+1) fun l =>
    let col := (x / ((1 <<< (bits*(c.sourceStride*l)):ℕ):ℤ)) %
                 ((1 <<< (bits*(c.degree+1)):ℕ):ℤ)
    boxHorner target (c.degree+1) fun j =>
      let v := (col / ((1 <<< (bits*j):ℕ):ℤ)) % b - b/2
      c.round (if major then (-1)^j*v else v) k l j

def BoxSeedLayout.normWord (c : BoxSeedLayout) (raw : ℤ) (k w : ℕ) (δ : BoxScalarTable) : ℤ :=
  let b := c.sourceBase
  let x := raw+boxLaneBias c.sourceWidth (c.sourceStride*(c.qCap+1))
  boxHorner ((1 <<< w:ℕ):ℤ) (c.qCap+1) fun l =>
    let col := (x / ((1 <<< (c.sourceWidth*(c.sourceStride*l)):ℕ):ℤ)) %
                  ((1 <<< (c.sourceWidth*(c.degree+1)):ℕ):ℤ)
    (∑ j ∈ range (c.degree+1), |c.round (((col/((1 <<< (c.sourceWidth*j):ℕ):ℤ))%b)-b/2) k l j|) +
      (c.degree+1:ℕ)*δ k l

end RefinedBMV.AllNCubic.Interior
