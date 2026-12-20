import BoxAxisCache

namespace RefinedBMV.AllNCubic.Interior
open Finset

/-- Group the scaled absolute weights by their q axis before evaluating at a
q index. The same beta-side sums apply to every q column in this row. -/
def boxMassFromAxes (s : List BoxAtom) (prec : ℕ) (b q : BoxQLabel → ℤ) : ℤ :=
  boxCeilDiv (boxGroupedSum s BoxAtom.qLabel (fun a => b a.bLabel*boxWeightUpper a prec) q)
    (((2^prec:ℕ):ℤ)^2)

theorem box_mass_from_axes (s : List BoxAtom) (kb lb prec k l : ℕ) (b q : BoxQLabel → ℤ)
    (hb : ∀ a ∈ s, b a.bLabel = boxAxisMassUpper a.betaThirds kb 63 prec k a.betaDegree a.betaStep)
    (hq : ∀ a ∈ s, q a.qLabel = boxAxisMassUpper a.qThirds lb 12 prec l a.qDegree a.qStep) :
    boxMassFromAxes s prec b q = boxMassUpper s kb lb prec k l := by
  rw [boxMassFromAxes,box_grouped_sum_eq,boxMassUpper]
  congr 1
  exact congrArg List.sum (List.map_congr_left fun a ha => by rw [hb a ha,hq a ha])

end RefinedBMV.AllNCubic.Interior
