"""Elementary identities and the interfaces that still need continuous analysis."""
from spec_kernel import bench,save,Path,TemporaryDirectory

SOURCE = """
import W4Ionization.Unconditional.RealSlaterCondon
import W4Ionization.Unconditional.RealHPSSphere
open W4Ionization.Universal W4Ionization.Unconditional MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace CoulombSpec
set_option maxHeartbeats 2500000

theorem laplace {r : ℝ} (hr : 0 < r) :
    (∫ t : ℝ in Set.Ioi 0, t ^ (1/2-1 : ℝ) * Real.exp (-(r^2*t))) /
      Real.sqrt Real.pi = 1/r := by
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (by positivity),
      Real.Gamma_one_half_eq, mul_div_cancel_right₀ _ (by positivity),
      ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_sq hr.le]

theorem gaussian (x y : Position) {s : ℝ} (hs : 0 < s) :
    Real.exp (-s * ‖x-y‖^2) =
      (4*s/Real.pi)^((3:ℝ)/2) * ∫ z : Position,
        Real.exp (-(2*s) * ‖x-z‖^2) * Real.exp (-(2*s) * ‖y-z‖^2) := by
  let c := (1/2:ℝ) • (x+y)
  have point (z : Position) :
      Real.exp (-(2*s) * ‖x-z‖^2) * Real.exp (-(2*s) * ‖y-z‖^2) =
      Real.exp (-s * ‖x-y‖^2) * Real.exp (-(4*s)*‖z-c‖^2) := by
    have hh := parallelogram_law_with_norm ℝ (x-z) (y-z)
    rw [show x-z+(y-z) = (-2:ℝ) • (z-c) by unfold c; module,
        show x-z-(y-z) = x-y by abel, norm_smul, Real.norm_eq_abs,abs_neg,abs_of_pos (by norm_num)] at hh
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    linear_combination s * hh
  simp_rw [point]
  rw [integral_const_mul,
      integral_sub_right_eq_self (μ := volume) (fun z : Position => Real.exp (-(4*s)*‖z‖^2)) c,
      GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
  simp only [Position,finrank_euclideanSpace, Fintype.card_fin,Nat.cast_ofNat]
  rw [mul_left_comm, ← Real.mul_rpow (by positivity) (by positivity),
    show 4*s/Real.pi*(Real.pi/(4*s)) = 1 by field_simp, Real.one_rpow, mul_one]

theorem hfDiagonal (u : Slater.Orbital) : Slater.direct u u - Slater.exchange u u = 0 :=
  sub_self _
theorem antisymmetric (a b c d r : ℝ) (hr : 0 ≤ r) :
    0 ≤ ((a*a)*(d*d)+(b*b)*(c*c)-2*(a*b)*(c*d))/(2*r) := by
  rw [show (a*a)*(d*d)+(b*b)*(c*c)-2*(a*b)*(c*d) = (a*d-b*c)^2 by ring]
  exact div_nonneg (sq_nonneg _) (by positivity)
theorem endpoint {a b C H Q : ℝ} (ha : a < 0) (hb : 0 < b) (hC : 0 ≤ C) :
    Q + H*a - C*a^2 ≤ Q ∨ Q + H*b - C*b^2 ≤ Q := by
  rcases le_total 0 H with h|h
  · left
    linarith only [mul_nonpos_of_nonneg_of_nonpos h ha.le, mul_nonneg hC (sq_nonneg a)]
  · right
    linarith only [mul_nonpos_of_nonpos_of_nonneg h hb.le, mul_nonneg hC (sq_nonneg b)]

def cross (μ ν : Measure Position) := ∫ p : Position × Position, 1/‖p.1-p.2‖ ∂μ.prod ν
def D (μ ν : Measure Position) := (cross μ μ + cross ν ν - 2*cross μ ν)/2
def finite (μ ν : Measure Position) : Prop :=
  let ρ := μ + ν
  (∀ᵐ p : Position × Position ∂ρ.prod ρ, p.1 ≠ p.2) ∧
    Integrable (fun p : Position × Position => 1/‖p.1-p.2‖) (ρ.prod ρ)
def Positive : Prop := ∀ (μ ν : Measure Position) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
  finite μ ν → 0 ≤ D μ ν
def Dual : Prop := ∀ (μ ν : Measure Position) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
  finite μ ν → ∀ F : Position → ℝ, HasCompactSupport F → (∃ L, LipschitzWith L F) →
    |(∫ y, F y ∂μ) - ∫ y, F y ∂ν| ≤ Real.sqrt (D μ ν/(2*Real.pi)) *
        Real.sqrt (∫ y, ‖fderiv ℝ F y‖^2)
theorem heatConstant (v a b D G : ℝ)
    (hv : v^2 ≤ 4*a*b) (ha : 4*Real.pi*a = D) (hb : 2*b ≤ G) (hp : 0 ≤ a) :
    v^2 ≤ D/(2*Real.pi)*G := by
  rw [← ha,show 4*Real.pi*a/(2*Real.pi) = 2*a by field_simp; ring]
  linarith only [hv,mul_le_mul_of_nonneg_left hb hp]

def OccupationRounding : Prop :=
  ∀ M N : ℕ, ∀ u : Fin M → Slater.Orbital, ∀ σ : OAI.CoulombAtom.Spins M,
    (∀ i, Slater.Regular (u i)) → Slater.Orthonormal u σ →
    ∀ w : Fin M → ℝ, (∀ i, w i ∈ Set.Icc (0:ℝ) 1) → (∑ i, w i) ≤ N →
    ∀ Z : ℕ, W4Ionization.RealHamiltonian.E Z N ≤
      (∑ i, w i * Slater.oneEnergy Z (u i)) +
        Slater.pairSum (fun i j => w i * w j * Slater.interaction u σ i j)

#print axioms laplace
#print axioms gaussian
#print axioms hfDiagonal
#print axioms antisymmetric
#print axioms endpoint
#print axioms heatConstant
#check Positive
#check Dual
#check OccupationRounding
end CoulombSpec
end
"""
if __name__=='__main__':
    with TemporaryDirectory(dir='/tmp') as d:
        row=bench(Path(d),'Continuous',SOURCE,stdin=True)
    save('continuous',row)
