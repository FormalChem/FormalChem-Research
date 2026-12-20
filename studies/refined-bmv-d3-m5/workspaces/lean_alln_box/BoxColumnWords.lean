import BoxRawGridData
import BoxMaterialColumns

namespace RefinedBMV.AllNCubic.Interior

theorem box_word_columns_read (c : BoxSeedLayout) (raw : ℤ) (words : Array ℤ)
    (step : c.degree+1≤c.sourceStride) (size : c.qCap+1≤words.size)
    (bounds : ∀ z ∈ words.toList, 0≤z ∧ z<(2:ℤ)^(c.sourceWidth*c.sourceStride))
    (packed : raw+boxLaneBias c.sourceWidth (c.sourceStride*(c.qCap+1)) =
      boxShiftedColumns (c.sourceWidth*c.sourceStride) words)
    (l : ℕ) (hl : l<c.qCap+1) :
    c.sourceColumn raw l = words[l]?.getD 0 % ((2:ℤ)^(c.sourceWidth*(c.degree+1))) := by
  refine box_material_column c raw words step size bounds ?_ l hl
  rw [packed]
  simp only [boxShiftedColumns,boxColumnPack,Int.shiftLeft_eq]
  congr 1; funext z t; ring

end RefinedBMV.AllNCubic.Interior
