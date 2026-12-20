import BoxSeedSound

namespace RefinedBMV.AllNCubic.Interior

/-- Majorant signs are removed before the Euclidean floor at each lane. -/
def BoxSeedLayout.makeMajorRow (c : BoxSeedLayout) (s : List BoxAtom) (k : ℕ) : ℤ :=
  let bits := c.sourceWidth
  let b := c.sourceBase
  let x := c.groupPacked (s.map BoxAtom.majorSigned) k + boxLaneBias bits (c.sourceStride*(c.qCap+1))
  let target : ℤ := (1 <<< c.jetWidth : ℕ)
  boxHorner (target^c.jetStride) (c.qCap+1) fun l =>
    let col := (x / ((1 <<< (bits*(c.sourceStride*l)) : ℕ):ℤ))
                 % ((1 <<< (bits*(c.degree+1)) : ℕ):ℤ)
    boxHorner target (c.degree+1) fun j =>
      let lane := (col / ((1 <<< (bits*j) : ℕ):ℤ)) % b - b/2
      c.round ((-1)^j*lane) k l j

theorem box_make_major_row_sound (c : BoxSeedLayout) (s : List BoxAtom) (k : ℕ)
    (hw : 0 < c.sourceWidth) (hr : c.degree < c.sourceStride)
    (hmax : ∀ a ∈ s.map BoxAtom.majorSigned, 2*c.degree+a.epsDegree < c.sourceStride)
    (hm : c.groupMass (s.map BoxAtom.majorSigned) k < c.sourceBase/2) :
    c.makeMajorRow s k =
      boxHorner (((1 <<< c.jetWidth : ℕ):ℤ)^c.jetStride) (c.qCap+1) fun l =>
        boxHorner ((1 <<< c.jetWidth : ℕ):ℤ) (c.degree+1) fun j =>
          boxMajorSeed s c.betaCap c.qCap c.precision k l j := by
  unfold BoxSeedLayout.makeMajorRow
  apply box_horner_congr; intro l hl
  apply box_horner_congr; intro j hj
  simp only [box_shift_as_power]
  have H := congrArg (fun z => c.round ((-1)^j*z) k l j)
    (box_read_source_cell c (s.map BoxAtom.majorSigned) k l j hw hr hmax hm hl hj)
  refine H.trans ?_
  simp [BoxSeedLayout.round,boxMajorSeed,mul_assoc]

end RefinedBMV.AllNCubic.Interior
