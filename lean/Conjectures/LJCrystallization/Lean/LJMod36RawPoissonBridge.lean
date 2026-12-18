import Batteries.Tactic.OpenPrivate
import Conjectures.LJCrystallization.Lean.LJBochnerKernel
import Conjectures.LJCrystallization.Lean.LJMod36AtomicCert
import Conjectures.LJCrystallization.Lean.LJ2DAnalyticBridgeAndUniqueness
import Conjectures.LJCrystallization.Lean.LJA2ThetaPoisson
import Conjectures.LJCrystallization.Lean.LJMod36Spectral
import Conjectures.LJCrystallization.Lean.LJMod36Operators
import Conjectures.LJCrystallization.Lean.LJMod36PoissonDeriv
import Conjectures.LJCrystallization.Lean.LJEwaldConstants

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open LJBochnerKernel LJMod36AtomicCert LJ2DAnalyticBridgeAndUniqueness LJA2ThetaPoisson
open LJMod36Spectral hiding bGeom bGeom_pos bGeom_sq
open LJMod36Operators LJMod36PoissonDeriv LJEwaldConstants
open Filter Set
open scoped Topology

namespace LJMod36RawPoissonBridge

/- The raw origin column differs from the unit-jet origin column. Apply the
   general wave and lattice estimates to the operator spectra directly. -/
open private PoissonPair PoissonPair.add wave_poisson split_origin
  Decay Decay.add wave_decay v_decay w_decay scaled_tsum direct_scale inverse_scale
  v_derivative w_derivative shell_scaled shellNode ljProfile_derivative ljProfile_sum
  ljProfile_slope_sum from Conjectures.LJCrystallization.Lean.LJMod36PoissonDeriv

/-! ## Poisson summation for the two damping parameters -/

/-- Each use of `wave_poisson` applies `spectral_scaled_poisson` in both
directions and retains the absolute convergence of the two real series. -/
private theorem rawPair_poisson (a b : InputCoeff) (c d : ℝ) :
    PoissonPair (rawPair a b c d) (rawPair b a d c) :=
  PoissonPair.add
    (wave_poisson (fSpec a.1) (fSpec b.1) HDamp_pos (Or.inl rfl))
    (wave_poisson (tSpec a.2 + (c : ℂ) • spectralPCLM)
      (tSpec b.2 + (d : ℂ) • spectralPCLM) hDamp_pos (Or.inr rfl))

theorem rawPair_scaled_summable (a b : InputCoeff) (c d l : ℝ) (hl : 0 < l) :
    Summable (fun p : ℤ × ℤ => rawPair a b c d (l • unitA2Vec p)) ∧
    Summable (fun p : ℤ × ℤ => rawPair b a d c (l⁻¹ • unitA2Vec p)) := by
  obtain ⟨ha, hb, _⟩ := rawPair_poisson a b c d l hl
  exact ⟨ha, hb⟩

theorem rawPair_scaled_poisson (a b : InputCoeff) (c d l : ℝ) (hl : 0 < l) :
    (∑' p : ℤ × ℤ, rawPair a b c d (l • unitA2Vec p)) =
      l⁻¹ ^ 2 * ∑' p : ℤ × ℤ, rawPair b a d c (l⁻¹ • unitA2Vec p) :=
  (rawPair_poisson a b c d l hl).2.2

def E_lat_raw (z : Blocks) : ℝ → ℝ := E_lat_fn (f_LJ CposVal CnegVal z)

def R_dual_raw (z : Blocks) : ℝ → ℝ := R_dual_fn (fhat_LJ CposVal CnegVal z)

theorem lj_raw_scaled_poisson (z : Blocks) (l : ℝ) (hl : 0 < l) :
    f_LJ CposVal CnegVal z 0 + 2 * E_lat_raw z l =
      l⁻¹ ^ 2 * fhat_LJ CposVal CnegVal z 0 + R_dual_raw z l := by
  obtain ⟨ha, hb⟩ := rawPair_scaled_summable (left z) (right z) (-C_abs) C_abs l hl
  have hv := V_long_lattice_summable CposVal CnegVal l hl
  have hw := W_short_lattice_summable CposVal CnegVal l⁻¹ (inv_pos.mpr hl)
  have hp : (∑' p, f_LJ CposVal CnegVal z (l • unitA2Vec p)) =
      l⁻¹ ^ 2 * ∑' p, fhat_LJ CposVal CnegVal z (l⁻¹ • unitA2Vec p) := by
    unfold f_LJ fhat_LJ
    rw [hv.tsum_add ha, hw.tsum_add hb, V_long_W_short_scaled_poisson _ _ _ hl,
      rawPair_scaled_poisson _ _ _ _ _ hl, mul_add]
  rw [split_origin (f_LJ _ _ z) l (hv.add ha),
    split_origin (fhat_LJ _ _ z) l⁻¹ (hw.add hb), mul_add] at hp
  unfold E_lat_raw R_dual_raw E_lat_fn R_dual_fn
  rw [← mul_assoc, show 2 * (1 / 2 : ℝ) = 1 by norm_num, one_mul]
  exact hp

/-! ## Ewald constants and the physical slacks -/

private theorem ell2_eq : ell2Val = ℓ ^ 2 := by
  change bGeom * aStar ^ 2 = (Real.sqrt bGeom * aStar) ^ 2
  rw [mul_pow, Real.sq_sqrt bGeom_pos.le]

private theorem cpos_eq : CposVal = Cpos := by
  rw [CposVal, ell2_eq, ← pow_mul, Cpos]

private theorem cneg_eq : CnegVal = Cneg := by
  rw [CnegVal, ell2_eq, ← pow_mul, Cneg]

theorem lj_raw_primal_slack (z : Blocks) {u : Point2} (hu : u ≠ 0) :
    JR_exact CposVal CnegVal z (shellParameter u) =
      shellWeight (shellParameter u) * (ljPotential (ℓ * ‖u‖) - f_LJ CposVal CnegVal z u) := by
  rw [cpos_eq, cneg_eq]
  exact primal_slack LJEwaldConstants.ell_pos z hu

theorem lj_raw_dual_slack (z : Blocks) (u : Point2) :
    JH_exact CposVal CnegVal z (shellParameter u) =
      shellWeight (shellParameter u) * fhat_LJ CposVal CnegVal z u :=
  dual_slack _ _ z u

/-! ## Differentiation at the equilibrium scale -/

/-- The exponential estimates for each damped wave give a uniform inverse
fourth power bound for the derivative in the shell variable. -/
private theorem rawPairProfile_decay (a b : InputCoeff) (c d : ℝ) :
    Decay (rawPairProfile a b c d) :=
  Decay.add
    (wave_decay (fSpec a.1) (fSpec b.1) HDamp_pos (Or.inl rfl))
    (wave_decay (tSpec a.2 + (c : ℂ) • spectralPCLM)
      (tSpec b.2 + (d : ℂ) • spectralPCLM) hDamp_pos (Or.inr rfl))

private def primalProfile (z : Blocks) : ℝ → ℝ :=
  VProfile CposVal CnegVal + rawPairProfile (left z) (right z) (-C_abs) C_abs

private def dualProfile (z : Blocks) : ℝ → ℝ :=
  WProfile CposVal CnegVal + rawPairProfile (right z) (left z) C_abs (-C_abs)

private theorem primal_jet {z : Blocks} (h : Solves CposVal CnegVal z) (n : Node) :
    primalProfile z (radius n) = ljProfile (radius n) ∧
    deriv (primalProfile z) (radius n) = deriv ljProfile (radius n) := by
  have hs := radius_pos n
  have hv := (v_derivative CposVal CnegVal hs).2.differentiableAt
  have hf := (rawPairProfile_smooth (left z) (right z) (-C_abs) C_abs
    (n := 1)).differentiable (by decide) (radius n)
  have he : V_short_profile CposVal CnegVal =ᶠ[𝓝 (radius n)]
      ljProfile - VProfile CposVal CnegVal := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    rw [Pi.sub_apply, cpos_eq, cneg_eq, ← ljProfile_split ht, add_sub_cancel_left]
    rfl
  have hj := (raw_hermite_nodes h n).1
  constructor
  · rw [primalProfile, Pi.add_apply, hj.1, he.eq_of_nhds, Pi.sub_apply, add_sub_cancel]
  · rw [primalProfile, deriv_add hv hf, hj.2, he.deriv_eq,
      deriv_sub (ljProfile_derivative hs).1 hv, add_sub_cancel]

private theorem dual_jet {z : Blocks} (h : Solves CposVal CnegVal z) (n : Node) :
    dualProfile z (radius n) = 0 ∧ deriv (dualProfile z) (radius n) = 0 := by
  have hw := (w_derivative CposVal CnegVal (radius_pos n)).differentiableAt
  have hg := (rawPairProfile_smooth (right z) (left z) C_abs (-C_abs)
    (n := 1)).differentiable (by decide) (radius n)
  have hj := (raw_hermite_nodes h n).2
  have he : W_short_profile CposVal CnegVal = WProfile CposVal CnegVal := rfl
  constructor
  · rw [dualProfile, Pi.add_apply, hj.1, he, add_neg_cancel]
  · rw [dualProfile, deriv_add hw hg, hj.2, he, add_neg_cancel]

/-- On `Ioo (1/2) 2`, differentiation of the scaled summand costs one
power of the shell parameter, leaving the summable majorant from `Z_A2_6`. -/
theorem hasDerivAt_E_lat_raw_at_one {z : Blocks} (h : Solves CposVal CnegVal z) :
    E_lat_raw z 1 = e_tri Z_A2_6 Z_A2_12 ∧ HasDerivAt (E_lat_raw z) 0 1 := by
  have h0 : HasSum (fun v : A2Index => primalProfile z (shellQ v))
      (2 * e_tri Z_A2_6 Z_A2_12) :=
    ljProfile_sum.congr_fun (fun v => (primal_jet h (shellNode v)).1)
  have hj (v : A2Index) : deriv (primalProfile z) (shellQ v) = deriv ljProfile (shellQ v) :=
    (primal_jet h (shellNode v)).2
  have hd : Decay (primalProfile z) := Decay.add (v_decay CposVal CnegVal)
    (rawPairProfile_decay (left z) (right z) (-C_abs) C_abs)
  have hsum := scaled_tsum hd direct_scale h0.summable
  have he : E_lat_raw z = fun l =>
      (1 / 2 : ℝ) * ∑' v : A2Index, primalProfile z (l ^ 2 * shellQ v) := by
    funext l
    simp only [E_lat_raw, E_lat_fn, f_LJ, V_long_eq_profile, rawPair_eq_profile,
      shell_scaled, primalProfile, Pi.add_apply]
  rw [he]
  constructor
  · simp only [one_pow, one_mul, h0.tsum_eq]
    ring
  · refine (hsum.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    simp only [hj, mul_one, ljProfile_slope_sum, mul_zero]

theorem hasDerivAt_R_dual_raw_at_one {z : Blocks} (h : Solves CposVal CnegVal z) :
    R_dual_raw z 1 = 0 ∧ HasDerivAt (R_dual_raw z) 0 1 := by
  have hj (v : A2Index) : dualProfile z (shellQ v) = 0 ∧ deriv (dualProfile z) (shellQ v) = 0 :=
    dual_jet h (shellNode v)
  let S := fun l : ℝ => ∑' v : A2Index, dualProfile z (l⁻¹ ^ 2 * shellQ v)
  have hz : S 1 = 0 := by
    simp only [S, inv_one, one_pow, one_mul, fun v => (hj v).1, tsum_zero]
  have h0 : Summable (fun v : A2Index => dualProfile z (shellQ v)) := by
    simp only [fun v => (hj v).1, summable_zero]
  have hsum : HasDerivAt S 0 1 := by
    have hd : Decay (dualProfile z) := Decay.add (w_decay CposVal CnegVal)
      (rawPairProfile_decay (right z) (left z) C_abs (-C_abs))
    refine (scaled_tsum hd inverse_scale h0).congr_deriv ?_
    simp only [fun v => (hj v).2, zero_mul, tsum_zero]
  have he : R_dual_raw z = fun l => l⁻¹ ^ 2 * S l := by
    funext l
    simp only [R_dual_raw, R_dual_fn, fhat_LJ, LJMod36PoissonDeriv.W_short_eq_profile,
      rawPair_eq_profile, shell_scaled, S, dualProfile, Pi.add_apply]
  rw [he]
  refine ⟨by simp only [hz, mul_zero], ?_⟩
  exact (((hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).pow 2).mul hsum).congr_deriv
    (by rw [hz, mul_zero, mul_zero, add_zero])

theorem lj_raw_zero_gap_equilibrium {z : LJMod36Operators.Blocks}
    (h : LJMod36Operators.Solves CposVal CnegVal z) :
    fhat_LJ CposVal CnegVal z 0 = 0 ∧
    -(1 / 2 : ℝ) * f_LJ CposVal CnegVal z 0 = e_tri Z_A2_6 Z_A2_12 := by
  obtain ⟨he, hE⟩ := hasDerivAt_E_lat_raw_at_one h
  obtain ⟨hz, hd⟩ := hasDerivAt_R_dual_raw_at_one h
  exact poisson_equilibrium_zero_gap _ _ _ _ hE he (lj_raw_scaled_poisson z) hz hd

end LJMod36RawPoissonBridge

end
