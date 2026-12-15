import BoxRowAtData
import BoxNumericRows
import BoxNormRows
import BoxMajorRows

namespace RefinedBMV.AllNCubic.Interior

theorem box_at_rounded {s S c k} (A : @BoxRowAxes s S c k) :
    c.makeRow s k = c.roundedWord (A.packed false) k false := by
  rw [←box_row_at_signed A]; rfl

theorem box_at_norm {s S c k} (A : @BoxRowAxes s S c k) (w : ℕ) (δ : BoxScalarTable) :
    c.normRow s k w δ = c.normWord (A.packed false) k w δ := by
  rw [←box_row_at_signed A]; rfl

theorem box_at_major_rounded {s S c k} (A : @BoxRowAxes s S c k) (w : ℕ) :
    ({c with jetWidth := w}:BoxSeedLayout).makeMajorRow s k =
      ({c with jetWidth := w}:BoxSeedLayout).roundedWord (A.packed true) k true := by
  rw [←box_row_at_major_width A w]; rfl

end RefinedBMV.AllNCubic.Interior
