import BoxExactPhysical
import BoxJetSound

namespace RefinedBMV.AllNCubic.Interior
open Finset Polynomial
noncomputable section

/-- A completely retained epsilon polynomial has zero truncation and rounding
error. Its integer jet can therefore be checked in Bernstein or power form. -/
theorem box_complete_poly_nonneg {count : ℕ} (term : Fin count → Term)
    (hrep : ∀ e (he : InRange 22 e), ∀ β q, 0 < β → 0 < q →
      (5184 : ℝ)*uniformInteriorSquare e he.1 β q = ∑ i, (term i).value e β q)
    (kb lb d k l D : ℕ) (hk : k≤kb) (hl : l≤lb) (hkd : kb≤d) (hld : lb≤d)
    (r : BoxIntegerJet) (he0 : r.err=0) (hc : r.signCheck D = true)
    (hdeg : ((boxFullOuter kb lb d k).coeff l).natDegree < D+1)
    (hcoeff : ∀ j ≤ D, r.atDegree j = ((boxFullOuter kb lb d k).coeff l).coeff j*22^(D-j))
    (e : ℝ) (he : InRange 22 e) : 0 ≤ coeff univ term 20 4 k l e := by
  let f := (boxFullOuter kb lb d k).coeff l
  have E : (∑ j ∈ range (D+1), (r.atDegree j:ℝ)*(22*e)^j) =
      (22:ℝ)^D * boxReadOuter e (boxFullOuter kb lb d k) l := by
    change _ = 22^D*f.eval₂ (Int.castRingHom ℝ) e
    rw [eval₂_eq_sum_range' _ hdeg,mul_sum]
    apply sum_congr rfl; intro j hj
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [hcoeff j hj']
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.coe_castRingHom,mul_pow,f]
    rw [show (22:ℝ)^D=22^(D-j)*22^j by rw [←pow_add,Nat.sub_add_cancel hj']]
    ring
  have H : 0 < (22:ℝ)^D*boxReadOuter e (boxFullOuter kb lb d k) l := by
    apply box_integer_sign_pos r D hc he
    simp only [E,he0,Int.cast_zero,sub_zero,le_refl]
  have H' := pos_of_mul_pos_right H (by positivity)
  rw [box_full_exact_physical kb lb d k l hk hl hkd hld e he.1] at H'
  rw [box_physical_coeff term hrep e he k l]
  exact mul_nonneg (by positivity) (pos_of_mul_pos_right H' (by positivity)).le

end
end RefinedBMV.AllNCubic.Interior
