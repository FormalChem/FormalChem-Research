module

public import FormalChemResearch.RefinedBMV.Charts.Expression
public import FormalChemResearch.RefinedBMV.Tail.Axes

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Newton
open MvPolynomial Clearing
noncomputable section

abbrev Exponent := Fin 8 →₀ ℕ
abbrev Source := MvPolynomial (Fin 8) ℤ

def source (q : Fin 7) (i : Fin 6) : Source :=
  expression q i (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) (X 6) (X 7)

def rateX (e : Exponent) := (e 3,5*e 1+51*e 3)
def rateY (e : Exponent) := (e 4,5*e 2+51*e 4)

def amplitude (p : Source) (s v w M : ℝ) (e : Exponent) :=
  (p.coeff e : ℝ) * (51+M)^e 0 * s^e 5 * v^e 6 * w^e 7

def point (s v w M t u : ℝ) : Fin 8 → ℝ :=
  ![51+M, Real.exp (5*t), Real.exp (5*u), Real.exp ((51+M)*t), Real.exp ((51+M)*u),s,v,w]

theorem source_expansion (q : Fin 7) (i : Fin 6) (s v w M t u : ℝ) :
    expression q i (51+M) (Real.exp (5*t)) (Real.exp (5*u)) (Real.exp ((51+M)*t))
      (Real.exp ((51+M)*u)) s v w =
      ∑ e ∈ (source q i).support, amplitude (source q i) s v w M e *
        Real.exp (value M (rateX e)*t) * Real.exp (value M (rateY e)*u) := by
  let f := eval₂Hom (Int.castRingHom ℝ) (point s v w M t u)
  have he : f (source q i) =
      expression q i (51+M) (Real.exp (5*t)) (Real.exp (5*u)) (Real.exp ((51+M)*t))
        (Real.exp ((51+M)*u)) s v w := by
    rw [source,map_expression]
    simp [f,point]
  rw [← he]
  change eval₂ (Int.castRingHom ℝ) (point s v w M t u) (source q i) = _
  rw [eval₂_eq']
  apply Finset.sum_congr rfl
  intro e _
  simp [Fin.prod_univ_succ,point,amplitude,value,rateX,rateY,← Real.exp_nat_mul]
  simp only [← mul_assoc]
  ring_nf
  simp only [Real.exp_add]
  ring

end
end FormalChemResearch.RefinedBMV.Newton
