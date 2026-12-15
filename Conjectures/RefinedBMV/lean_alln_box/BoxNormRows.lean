import BoxSeedSound
import BoxIntegerPlane

namespace RefinedBMV.AllNCubic.Interior
open Finset

/-- The norm and raised norm use the same raw integer contraction as the
signed row. The charge is zero on the identically zero Q inputs. -/
def BoxSeedLayout.normRow (c : BoxSeedLayout) (s : List BoxAtom) (k width : ℕ)
    (delta : BoxScalarTable) : ℤ :=
  let b := c.sourceBase
  let x := c.groupPacked s k + boxLaneBias c.sourceWidth (c.sourceStride*(c.qCap+1))
  boxHorner ((1 <<< width:ℕ):ℤ) (c.qCap+1) fun l =>
    let col := (x / ((1 <<< (c.sourceWidth*(c.sourceStride*l)):ℕ):ℤ)) %
                  ((1 <<< (c.sourceWidth*(c.degree+1)):ℕ):ℤ)
    (∑ j ∈ range (c.degree+1),
        |c.round (((col/((1 <<< (c.sourceWidth*j):ℕ):ℤ))%b)-b/2) k l j|)
      + (c.degree+1:ℕ)*delta k l

theorem box_norm_row_sound (c : BoxSeedLayout) (s : List BoxAtom) (k w : ℕ)
    (delta : BoxScalarTable) (hw : 0 < c.sourceWidth) (hr : c.degree<c.sourceStride)
    (hd : ∀ a ∈ s, 2*c.degree+a.epsDegree<c.sourceStride)
    (hm : c.groupMass s k < c.sourceBase/2) :
    c.normRow s k w delta =
      boxHorner ((1 <<< w:ℕ):ℤ) (c.qCap+1) (fun l =>
        (∑ j ∈ range (c.degree+1), |boxSeed s c.betaCap c.qCap c.precision k l j|)+
          (c.degree+1:ℕ)*delta k l) := by
  unfold BoxSeedLayout.normRow
  apply box_horner_congr; intro l hl
  dsimp only
  apply congrArg (fun z : ℤ => z+(c.degree+1:ℕ)*delta k l)
  apply sum_congr rfl; intro j hj
  simp only [box_shift_as_power]
  apply congrArg (fun z => |c.round z k l j|)
  exact box_read_source_cell c s k l j hw hr hd hm hl (mem_range.mp hj)

theorem box_major_raw_mass (s : List BoxAtom) (kb lb k d : ℕ) :
    boxBoundRaw (s.map BoxAtom.majorSigned) kb lb k d = boxBoundRaw s kb lb k d := by
  have h (a : BoxAtom) : a.majorSigned.rawMass kb lb k d = a.rawMass kb lb k d := by
    simp [BoxAtom.rawMass,BoxAtom.majorSigned,abs_mul,abs_pow]
  induction s with
  | nil => rfl
  | cons a t ih =>
    change a.majorSigned.rawMass kb lb k d + boxBoundRaw (t.map BoxAtom.majorSigned) kb lb k d = _
    rw [h,ih]; rfl

end RefinedBMV.AllNCubic.Interior
