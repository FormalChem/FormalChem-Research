module

public import Batteries.Tactic.OpenPrivate
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJFiniteExcessAndPacking
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJMod36RawPoissonBridge
public import FormalChemResearch.LJ2DCrystallization.SurfaceEnergy.LatticeCut
public import FormalChemResearch.LJ2DCrystallization.SurfaceEnergy.RotatedProjections

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open LJBochnerKernel LJ2DAnalyticBridgeAndUniqueness LJStage4
open LJMod36AtomicCert LJMod36Operators LJMod36RawPoissonBridge
open LJMod36Spectral (Node)
open LJMod36PoissonDeriv (aStar ℓ)
open LJEwaldConstants (CposVal CnegVal a_star_pos ell_pos)

namespace LJStage5

attribute [local irreducible] JR_exact JH_exact f_LJ fhat_LJ Solves

variable (cert : StrictCertificate)

theorem primal_node (n : Node) (x : Point2) (hx : ‖x‖ ^ 2 = (n.val : ℝ) * aStar ^ 2) :
    f_LJ CposVal CnegVal cert.z (ℓ⁻¹ • x) = ljPotential ‖x‖ := by
  have ha : 0 < aStar := a_star_pos
  have hl : 0 < ℓ := ell_pos
  have hs : shellParameter (ℓ⁻¹ • x) = (n.val : ℝ) := by
    rw [LJPeriodicUniquenessBridge.shellParameter_rescaled (ℓ := ℓ) ha rfl, hx,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 ha.ne')]
  have hu : ℓ⁻¹ • x ≠ 0 := by
    intro he
    rw [he, shellParameter, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at hs
    exact (radius_pos n).ne hs
  have h := lj_raw_primal_slack cert.z hu
  rw [hs, (exact_primal_hermite_nodes cert.hSolves n).1, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hl).le, ← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul] at h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (Real.exp_pos _).ne')).symm

/-- Fourier variables in the unit-covolume coordinates of the certificate. -/
theorem dual_node (n : Node) (ξ : Point2) (hξ : shellParameter ξ = (n.val : ℝ)) :
    fhat_LJ CposVal CnegVal cert.z ξ = 0 := by
  have h := lj_raw_dual_slack cert.z ξ
  rw [hξ, (exact_dual_hermite_nodes cert.hSolves n).1] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (Real.exp_pos _).ne'

/-- Physical reciprocal radius squared is 4n/(3a²). The Fourier argument
    scales by ℓ, in the opposite direction to the spatial argument. -/
theorem physical_dual_node (n : Node) (ξ : Point2)
    (hξ : ‖ξ‖ ^ 2 = 4 * (n.val : ℝ) / (3 * aStar ^ 2)) :
    fhat_LJ CposVal CnegVal cert.z (ℓ • ξ) = 0 := by
  apply dual_node cert n
  have ha : 0 < aStar := a_star_pos
  have he : ℓ ^ 2 = (Real.sqrt 3 / 2) * aStar ^ 2 := by
    rw [ℓ, LJA2ThetaPoisson.bGeom, mul_pow, Real.sq_sqrt (by positivity)]
  rw [shellParameter, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he, hξ]
  field_simp
  ring_nf
  norm_num
  ring

def siteNode (d : Site) (hd : d ≠ 0) : Node :=
  ⟨a2QuadForm d.1 d.2, a2Q_pos hd, a2QuadForm_mod_36 _ _⟩

theorem primal_lattice (d : Site) (hd : d ≠ 0) (x : Point2) (hx : ‖x‖ = ‖a2Pt d‖) :
    f_LJ CposVal CnegVal cert.z (ℓ⁻¹ • x) = ljPotential ‖x‖ := by
  apply primal_node cert (siteNode d hd)
  rw [hx]
  exact a2Pt_norm_sq d.1 d.2

theorem dual_lattice (d : Site) (ξ : Point2) (hξ : ‖ξ‖ = ‖LJA2ThetaPoisson.unitA2Vec d‖) :
    fhat_LJ CposVal CnegVal cert.z ξ = 0 := by
  by_cases hd : d = 0
  · subst d
    have hz : LJA2ThetaPoisson.unitA2Vec (0 : Site) = 0 := by
      ext k
      fin_cases k <;> simp [LJA2ThetaPoisson.unitA2Vec, a2Vec]
    rw [hz, norm_zero, norm_eq_zero] at hξ
    rw [hξ]
    exact (lj_raw_zero_gap_equilibrium cert.hSolves).1
  apply dual_node cert (siteNode d hd)
  rw [shellParameter, hξ]
  exact LJA2ThetaPoisson.shellParameter_unitA2Vec d

theorem patch_pair_exact (T : Finset Site) (i j : Fin T.card) (hij : j ≠ i) :
    f_LJ CposVal CnegVal cert.z (ℓ⁻¹ • (patch T i - patch T j)) =
      ljPotential ‖patch T i - patch T j‖ := by
  have hn : (T.equivFin.symm i).val ≠ (T.equivFin.symm j).val :=
    fun e => hij (T.equivFin.symm.injective (Subtype.ext e.symm))
  apply primal_lattice cert _ (sub_ne_zero.mpr hn)
  rw [a2Pt_sub]
  rfl

open LJBochnerKernel

/-- The entire excess is the Fourier term in the Bochner identity. -/
theorem spectral_cut (T : Finset Site) :
    cut T = 1 / 2 * ∫ ξ : Point2, fhat_LJ CposVal CnegVal cert.z ξ *
      ∑ i, ∑ j, Real.cos (2 * Real.pi * inner ℝ
        (ℓ⁻¹ • patch T i - ℓ⁻¹ • patch T j) ξ) := by
  let Y (i : Fin T.card) := ℓ⁻¹ • patch T i
  have he :
      (∑ i, ∑ j with j ≠ i, f_LJ CposVal CnegVal cert.z (Y i - Y j)) =
      ∑ i, ∑ j with j ≠ i, ljPotential ‖patch T i - patch T j‖ := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j hj
    rw [show Y i - Y j = ℓ⁻¹ • (patch T i - patch T j) from (smul_sub _ _ _).symm]
    exact patch_pair_exact cert T i j (Finset.mem_filter.mp hj).2
  rw [← bochner_double_sum_eq_integral Y _ _ cert.hInt cert.hInv,
    split_diagonal, he, ← lj2d_exact_a2_patch_cut, ljEnergy_eq_half_offDiag_sum, ← cert.hZeroGap]
  ring

end LJStage5
