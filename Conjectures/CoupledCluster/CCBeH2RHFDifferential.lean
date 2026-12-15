import Conjectures.CoupledCluster.CCBeH2RHFReference

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace W4_CoupledCluster.CCBeH2RHFBranch

open CCBeH2Integrals CCBeH2Integrals.Packed CCIntervalNorm CCLocalTopologyAndBranches
open Function Set Metric Matrix
open scoped Matrix.Norms.Elementwise

noncomputable section

namespace Precise

abbrev G4 := AO → AO → AO → AO → ℝ

def transform (M : Mat) (g : G4) (p q r s : AO) : ℝ :=
  ∑ i, M i p * ∑ j, M j q * ∑ k, M k r * ∑ l, M l s * g i j k l

def kernel (z : ℝ) (i j k l : AO) :=
  beh2SAOERI z i j k l - beh2SAOERI z i k l j / 2

def fock (h : Mat) (g : G4) (M : Mat) : Mat := fun i j =>
  h i j + ∑ k, ∑ l, density M k l * g i j k l

private theorem dens_mul (A Y : Mat) (i j : AO) :
    density (A*Y) i j = ∑ k, ∑ l, A i k * A j l * density Y k l := by
  simp only [density, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring

private theorem permute (u : AO → AO → AO → AO → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, u i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, u i j k l := by
  have step (v : AO → AO → AO → ℝ) :
      (∑ i, ∑ k, ∑ l, v i k l) = ∑ k, ∑ l, ∑ i, v i k l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp_rw [step (u _)]
  rw [step (fun i k l => ∑ j, u i j k l)]

theorem fock_mul (h : Mat) (g : G4) (A Y : Mat) :
    Aᵀ * fock h g (A*Y) * A = fock (Aᵀ*h*A) (transform A g) Y := by
  ext p q
  simp only [fock, Matrix.mul_apply, transpose_apply, mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  simp only [dens_mul, transform, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hperm := permute (fun i j k l => ∑ a, ∑ b,
    A i p * (A a k * A b l * density Y k l * g i j a b) * A j q)
  conv_lhs =>
    arg 2; ext i; arg 2; ext j
    rw [permute (fun a b k l =>
      A i p * (A a k * A b l * density Y k l * g i j a b) * A j q)]
  rw [hperm]
  iterate 6 (apply Finset.sum_congr rfl; intro _ _)
  ring

def hBase (z : ℝ) := (C z 0)ᵀ * beh2SAOCoreH z * C z 0
def gBase (z : ℝ) := transform (C z 0) (kernel z)

theorem fock_at (z : ℝ) (κ : V) :
    fockMO z (C z κ) = (cayley κ)ᵀ * fock (hBase z) (gBase z) (cayley κ) * cayley κ := by
  have hc : C z κ = C z 0 * cayley κ := by rw [C,C,cayley_zero,Matrix.mul_one]
  rw [hBase,gBase,← fock_mul, fockMO,hc,transpose_mul]
  change _ * fock (beh2SAOCoreH z) (kernel z) _ * _ = _
  simp only [Matrix.mul_assoc]

def line (κ v : V) (t : ℝ) := κ + t • v
theorem line_zero (κ v : V) : line κ v 0 = κ := by simp [line]

theorem line_deriv (κ v : V) : HasDerivAt (line κ v) v 0 := by
  simpa only [line,one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add κ

def direction (b : AO) : V := EuclideanSpace.single b 1

def tangent (κ v : V) : Mat :=
  (-1/2:ℝ) • ((1+cayley κ) * skew v * (1+cayley κ))

private theorem deriv_prod {A B : ℝ → Mat} {a b : Mat}
    (ha : HasDerivAt A a 0) (hb : HasDerivAt B b 0) :
    HasDerivAt (fun t => A t * B t) (a * B 0 + A 0 * b) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ =>
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp ha i) k).fun_mul
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hb k) j)

theorem cayley_deriv (κ v : V) :
    HasDerivAt (fun t => cayley (line κ v t)) (tangent κ v) 0 := by
  let Y := cayley κ
  let K := skew κ
  let S := skew v
  let L := line κ v
  let T := fderiv ℝ cayley κ v
  have hL := line_deriv κ v
  have hY : HasDerivAt (fun t => cayley (L t)) T 0 := by
    have h := (cayley_smooth.differentiable one_ne_zero (L 0)).hasFDerivAt.comp_hasDerivAt 0 hL
    change HasDerivAt (fun t => cayley (L t)) (fderiv ℝ cayley (line κ v 0) v) 0 at h
    rwa [line_zero] at h
  have hK : HasDerivAt (fun t => skew (L t)) S 0 := by
    have he : (fun t => skew (L t)) = fun t => K + t • S := by
      funext t
      ext i j
      fin_cases i <;> fin_cases j <;> simp [K,S,L,line,skew,PiLp.add_apply, PiLp.smul_apply] <;> ring
    rw [he]
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const S).const_add K
  have ident (w : V) : cayley w * (1 + skew w) = 1 - skew w := by
    rw [cayley,Matrix.mul_assoc,nonsing_inv_mul _ (skew_unit w), Matrix.mul_one]
  have h := deriv_prod hY (hK.const_add 1)
  simp only [ident, L, line_zero] at h
  have he : T * (1 + K) + Y * S = -S := h.unique (hK.const_sub 1)
  have hi : (1+Y)*(1+K) = (2:ℝ) • (1 : Mat) := by
    rw [Matrix.add_mul,Matrix.one_mul,show Y*(1+K) = 1-K from ident κ,two_smul]
    abel
  have ht : T = tangent κ v := by
    apply ((isUnit_iff_isUnit_det (1+K)).mpr (skew_unit κ)).mul_right_cancel
    rw [tangent,Matrix.smul_mul]
    change T*(1+K) = (-1/2:ℝ) • ((1+Y)*S*(1+Y)*(1+K))
    rw [Matrix.mul_assoc _ (1+Y),hi,Matrix.mul_smul,Matrix.mul_one,smul_smul]
    norm_num
    rw [Matrix.add_mul,Matrix.one_mul]
    rw [eq_sub_of_add_eq he]
    abel
  rwa [← ht]

end Precise

end
end W4_CoupledCluster.CCBeH2RHFBranch
