module

public import Mathlib.Analysis.Complex.Isometry
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBochnerKernel
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJ2DAnalyticBridgeAndUniqueness
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJMod36Spectral
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJMod36PoissonDeriv
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJEwaldConstants

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open LJBochnerKernel LJ2DAnalyticBridgeAndUniqueness
open LJMod36PoissonDeriv (aStar)

noncomputable section

namespace LJStage4

def a2Pt (p : ℤ × ℤ) : Point2 := aStar • a2Vec p.1 p.2

@[simp] theorem a2Pt_zero : a2Pt (0, 0) = 0 := by
  ext k
  fin_cases k <;> simp [a2Pt, a2Vec]

theorem a2Pt_norm_sq (m n : ℤ) :
    ‖a2Pt (m, n)‖ ^ 2 = ((m ^ 2 + m * n + n ^ 2 : ℤ) : ℝ) * aStar ^ 2 := by
  rw [a2Pt, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, a2Vec_norm_sq, mul_comm]
  rfl

theorem scale_pos : 0 < aStar :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 98 / 100) LJEwaldConstants.a_star_ge_98_100

theorem a2Pt_injective : Function.Injective a2Pt := by
  intro p q h
  have he := smul_right_injective _ scale_pos.ne' h
  have h₁ := congrArg (fun x : Point2 => x 1) he
  have h₀ := congrArg (fun x : Point2 => x 0) he
  simp [a2Vec] at h₁ h₀
  rw [h₁] at h₀
  exact Prod.ext (by exact_mod_cast add_right_cancel h₀) h₁

theorem finite_a2Ball (R : ℝ) : {p : ℤ × ℤ | ‖a2Pt p‖ ≤ R}.Finite := by
  obtain ⟨k, hk⟩ := exists_int_gt (2 * (R / aStar) ^ 2 + 1)
  have hbox := Set.finite_Icc (-k) k
  refine (hbox.prod hbox).subset ?_
  rintro ⟨m, n⟩ (h : ‖aStar • a2Vec m n‖ ≤ R)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos scale_pos] at h
  have hq := pow_le_pow_left₀ (norm_nonneg _) ((le_div_iff₀' scale_pos).mpr h) 2
  rw [a2Vec_norm_sq] at hq
  have hsum := (a2QuadForm_ge_half_sum_sq m n).trans hq
  have bound (z : ℤ) (hz : (z : ℝ) ^ 2 ≤ 2 * (R / aStar) ^ 2) : z ∈ Set.Icc (-k) k := by
    rw [Set.mem_Icc]
    constructor
    · exact_mod_cast (show -(k : ℝ) ≤ z by nlinarith [sq_nonneg ((z : ℝ) + 1)])
    · exact_mod_cast (show (z : ℝ) ≤ k by nlinarith [sq_nonneg ((z : ℝ) - 1)])
  exact ⟨bound m (by linarith [sq_nonneg (n : ℝ)]), bound n (by linarith [sq_nonneg (m : ℝ)])⟩

def a2BallFinset (R : ℝ) : Finset (ℤ × ℤ) := (finite_a2Ball R).toFinset

@[simp] theorem mem_a2BallFinset {R : ℝ} {p : ℤ × ℤ} :
    p ∈ a2BallFinset R ↔ ‖a2Pt p‖ ≤ R :=
  Set.Finite.mem_toFinset _

def a2BallNonzero (R : ℝ) : Finset (ℤ × ℤ) := (a2BallFinset R).erase (0, 0)

@[simp] theorem mem_a2BallNonzero {R : ℝ} {p : ℤ × ℤ} :
    p ∈ a2BallNonzero R ↔ p ≠ (0, 0) ∧ ‖a2Pt p‖ ≤ R := by
  rw [a2BallNonzero, Finset.mem_erase, mem_a2BallFinset]

def rot2D (θ : ℝ) : Point2 ≃ₗᵢ[ℝ] Point2 :=
  (Complex.orthonormalBasisOneI.repr.symm.trans (rotation (Circle.exp θ))).trans
    Complex.orthonormalBasisOneI.repr

@[simp] theorem rot2D_apply_zero (θ : ℝ) (x : Point2) :
    rot2D θ x 0 = x 0 * Real.cos θ - x 1 * Real.sin θ := by
  simp [rot2D, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

@[simp] theorem rot2D_apply_one (θ : ℝ) (x : Point2) :
    rot2D θ x 1 = x 0 * Real.sin θ + x 1 * Real.cos θ := by
  simp [rot2D, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

@[simp] theorem rot2D_zero : rot2D 0 = LinearIsometryEquiv.refl ℝ Point2 := by
  ext x k
  fin_cases k <;> simp

theorem rot2D_add (α β : ℝ) : (rot2D α).trans (rot2D β) = rot2D (α + β) := by
  ext x k
  fin_cases k <;> simp [Real.cos_add, Real.sin_add] <;> ring

theorem rot2D_periodic (θ : ℝ) : rot2D (θ + 2 * Real.pi) = rot2D θ := by
  unfold rot2D
  rw [Circle.exp_add_two_pi]

theorem continuous_rot2D_apply (x : Point2) : Continuous (fun θ : ℝ => rot2D θ x) := by
  have h : Continuous (fun θ : ℝ => fun k : Fin 2 => rot2D θ x k) := by
    apply continuous_pi
    intro k
    fin_cases k <;> simp <;> fun_prop
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp h

def reflX : Point2 ≃ₗᵢ[ℝ] Point2 :=
  (Complex.orthonormalBasisOneI.repr.symm.trans Complex.conjLIE).trans
    Complex.orthonormalBasisOneI.repr

@[simp] theorem reflX_apply_zero (x : Point2) : reflX x 0 = x 0 := by
  simp [reflX]

@[simp] theorem reflX_apply_one (x : Point2) : reflX x 1 = -x 1 := by
  simp [reflX]

@[simp] theorem reflX_trans_reflX : reflX.trans reflX = LinearIsometryEquiv.refl ℝ Point2 := by
  ext x k
  fin_cases k <;> simp

theorem reflX_a2Vec (m n : ℤ) : reflX (a2Vec m n) = a2Vec (m + n) (-n) := by
  ext k
  fin_cases k <;> simp [a2Vec] <;> ring

theorem reflX_a2Pt (m n : ℤ) : reflX (a2Pt (m, n)) = a2Pt (m + n, -n) := by
  simp only [a2Pt, map_smul, reflX_a2Vec]

theorem reflX_a2BallFinset (R : ℝ) (p : ℤ × ℤ) :
    (p.1 + p.2, -p.2) ∈ a2BallFinset R ↔ p ∈ a2BallFinset R := by
  rw [mem_a2BallFinset, mem_a2BallFinset, ← reflX_a2Pt, reflX.norm_map]

def K_pack (r : ℝ) : ℕ := Nat.ceil ((4 * r / aStar + 1) ^ 2)

def IsBadPair {N : ℕ} (X : Fin N → Point2) (R₀ δ : ℝ) (i j : Fin N) : Prop :=
  i ≠ j ∧ ‖X i - X j‖ ≤ R₀ ∧
    ∀ m : LJMod36Spectral.Node, δ ≤ |‖X i - X j‖ - aStar * Real.sqrt (m.val : ℝ)|

def HasCollarBijection {N : ℕ} (X : Fin N → Point2) (R ε : ℝ) (i : Fin N) : Prop :=
  ∃ (Q : Point2 ≃ₗᵢ[ℝ] Point2) (S : Finset (Fin N))
    (φ : {p : ℤ × ℤ // p ∈ a2BallFinset R} ≃ {j : Fin N // j ∈ S}),
    (∀ j : Fin N, ‖X j - X i‖ ≤ R - ε → j ∈ S) ∧
    (∀ j ∈ S, ‖X j - X i‖ ≤ R + ε) ∧
    (∀ h0 : (0, 0) ∈ a2BallFinset R, (φ ⟨(0, 0), h0⟩).1 = i) ∧
    (∀ p, ‖(X (φ p).1 - X i) - Q (a2Pt p.1)‖ < ε)

def HasNonShellBijection {N : ℕ} (X : Fin N → Point2) (R ε : ℝ) (i : Fin N) : Prop :=
  ∃ (Q : Point2 ≃ₗᵢ[ℝ] Point2)
    (φ : {p : ℤ × ℤ // p ∈ a2BallFinset R} ≃ {j : Fin N // ‖X j - X i‖ ≤ R}),
    (∀ h0 : (0, 0) ∈ a2BallFinset R, (φ ⟨(0, 0), h0⟩).1 = i) ∧
    (∀ p, ‖(X (φ p).1 - X i) - Q (a2Pt p.1)‖ < ε)

structure CleanEnergyFamily (X : ∀ N : ℕ, Fin N → Point2) where
  C_far : ℝ
  hC_far_pos : 0 < C_far
  -- For every R₁ ≥ 2 * aStar and every 0 < δ ≤ min (aStar / 100) (1 / 100),
  -- produce clean-1 C(N), clean-2 G(N) ⊆ C(N) and vanishing error seq err(N) → 0:
  C (R₁ δ : ℝ) (N : ℕ) : Finset (Fin N)
  G (R₁ δ : ℝ) (N : ℕ) : Finset (Fin N)
  G_subset_C : ∀ R₁ δ N, G R₁ δ N ⊆ C R₁ δ N
  -- Exact full-configuration neighborhood equality for i ∈ G:
  G_ball_eq_C_ball : ∀ R₁ δ, 2 * aStar ≤ R₁ → 0 < δ → δ ≤ min (aStar / 100) (1 / 100) →
    ∀ N (i : Fin N), i ∈ G R₁ δ N →
      ∀ j : Fin N, ‖X N j - X N i‖ ≤ R₁ → j ∈ C R₁ δ N
  -- Global separation of C from ALL other particles (including B₁):
  C_sep : ∀ R₁ δ, 2 * aStar ≤ R₁ → 0 < δ → δ ≤ min (aStar / 100) (1 / 100) →
    ∀ N (i : Fin N), i ∈ C R₁ δ N → ∀ j : Fin N, j ≠ i → aStar - δ ≤ ‖X N i - X N j‖
  -- 2R₁ near-shell condition for all pairs in C:
  C_near_shell : ∀ R₁ δ, 2 * aStar ≤ R₁ → 0 < δ → δ ≤ min (aStar / 100) (1 / 100) →
    ∀ N (i j : Fin N), i ∈ C R₁ δ N → j ∈ C R₁ δ N → i ≠ j → ‖X N i - X N j‖ ≤ 2 * R₁ →
      ∃ m : LJMod36Spectral.Node, |‖X N i - X N j‖ - aStar * Real.sqrt (m.val : ℝ)| < δ
  -- δ-independent ball cardinality bound on C:
  C_card_le : ∀ R₁ δ, 2 * aStar ≤ R₁ → 0 < δ → δ ≤ min (aStar / 100) (1 / 100) →
    ∀ N (x : Point2) (r : ℝ), 0 ≤ r →
      ((C R₁ δ N).filter (fun i => ‖X N i - x‖ ≤ r)).card ≤ K_pack r
  -- Uniform R₁⁻⁴ far-field tail bound on C (independent of δ and N):
  C_far_tail : ∀ R₁ δ, 2 * aStar ≤ R₁ → 0 < δ → δ ≤ min (aStar / 100) (1 / 100) →
    ∀ N (i : Fin N), i ∈ C R₁ δ N →
      ∑ j ∈ (C R₁ δ N).filter (fun j => R₁ < ‖X N j - X N i‖), |ljPotential ‖X N i - X N j‖| ≤
        C_far * R₁ ^ (-4 : ℝ)
  -- Clean-1 average energy bound (with vanishing RHS as N → ∞) and |Gᶜ|/N → 0:
  avg_excess_tendsto : ∀ R₁ δ, 2 * aStar ≤ R₁ → 0 < δ → δ ≤ min (aStar / 100) (1 / 100) →
    ∃ rhs : ℕ → ℝ, Filter.Tendsto rhs Filter.atTop (nhds 0) ∧
      ∀ N : ℕ, 1 ≤ N →
        (∑ i ∈ C R₁ δ N, ((∑ j ∈ (C R₁ δ N).erase i, ljPotential ‖X N i - X N j‖) - 2 * e_tri Z_A2_6 Z_A2_12)) / (N : ℝ) ≤ rhs N
  G_compl_tendsto : ∀ R₁ δ, 2 * aStar ≤ R₁ → 0 < δ → δ ≤ min (aStar / 100) (1 / 100) →
    Filter.Tendsto (fun N => (((G R₁ δ N)ᶜ : Finset (Fin N)).card : ℝ) / (N : ℝ)) Filter.atTop (nhds 0)

end LJStage4
