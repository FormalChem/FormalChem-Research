import BoxFactors

namespace RefinedBMV.AllNCubic.Interior
open Finset
noncomputable section

/-- The two triple Cauchy products use ordinary Taylor coefficients. -/
def boxCauchy (g h p v : ℕ → ℕ → ℝ) (k l : ℕ) : ℝ :=
  cauchy (cauchy g g) h k l - cauchy (cauchy p p) v k l

theorem box_cauchy_represents (e : ℝ) (he : 0 < e)
    {g h p v : ℕ → ℕ → ℝ}
    (hg : Represents g (fun β q => Real.exp (9*β+q) * boxG e he β q))
    (hh : Represents h (fun β q => Real.exp (2*β+2*q) * boxH e he β q))
    (hp : Represents p (fun β q => Real.exp (10*β+2*q) * boxP e he β q))
    (hv : Represents v (fun _ q => boxQ e q)) :
    Represents (boxCauchy g h p v) (fun β q => Real.exp (20*β+4*q) *
      (boxG e he β q ^ 2 * boxH e he β q - boxP e he β q ^ 2 * boxQ e q)) := by
  have hpos := cauchy_represents (cauchy_represents hg hg) hh
  have hneg := cauchy_represents (cauchy_represents hp hp) hv
  convert represents_sub hpos hneg using 1 <;> first | rfl | skip
  funext β q
  have hgexp : Real.exp (9*β+q)^2 * Real.exp (2*β+2*q) = Real.exp (20*β+4*q) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hpexp : Real.exp (10*β+2*q)^2 = Real.exp (20*β+4*q) := by
    rw [sq, ← Real.exp_add]
    congr 1; ring
  linear_combination -(boxG e he β q ^ 2 * boxH e he β q) * hgexp +
    (boxP e he β q ^ 2 * boxQ e q) * hpexp

theorem box_cauchy_coeff {count : ℕ} (term : Fin count → Term)
    (hrep : ∀ e (he : InRange 22 e), ∀ β q, 0 < β → 0 < q →
      (5184 : ℝ)*uniformInteriorSquare e he.1 β q = ∑ i, (term i).value e β q)
    {e : ℝ} (he : InRange 22 e) {g h p v : ℕ → ℕ → ℝ}
    (hg : Represents g (fun β q => Real.exp (9*β+q) * boxG e he.1 β q))
    (hh : Represents h (fun β q => Real.exp (2*β+2*q) * boxH e he.1 β q))
    (hp : Represents p (fun β q => Real.exp (10*β+2*q) * boxP e he.1 β q))
    (hv : Represents v (fun _ q => boxQ e q)) (K L : ℕ) :
    coeff univ term 20 4 K L e = (K.factorial:ℝ)*L.factorial*boxCauchy g h p v K L :=
  box_coeff_of_represents term hrep he (box_cauchy_represents e he.1 hg hh hp hv) K L

end
end RefinedBMV.AllNCubic.Interior
