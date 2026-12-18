import Mathlib

/-! # Quartic majorants for preconditioned coupled-cluster equations -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Function Metric

namespace W4_CoupledCluster.CCMajorant

structure QuarticMajorant where
  β₀ : ℝ
  M₂ : ℝ
  M₃ : ℝ
  M₄ : ℝ
  hβ₀ : 0 ≤ β₀
  hM₂ : 0 ≤ M₂
  hM₃ : 0 ≤ M₃
  hM₄ : 0 ≤ M₄
  hM_pos : 0 < M₂ + M₃ + M₄

namespace QuarticMajorant

variable (m : QuarticMajorant)

def psi (r : ℝ) : ℝ :=
  m.β₀ + (m.M₂ / 2) * r ^ 2 + (m.M₃ / 6) * r ^ 3 + (m.M₄ / 24) * r ^ 4

def psiDeriv (r : ℝ) : ℝ :=
  m.M₂ * r + (m.M₃ / 2) * r ^ 2 + (m.M₄ / 6) * r ^ 3

def phi (r : ℝ) : ℝ := m.psi r - r

def phiDeriv (r : ℝ) : ℝ := m.psiDeriv r - 1

theorem hasDerivAt_psi (r : ℝ) : HasDerivAt m.psi (m.psiDeriv r) r := by
  unfold psi psiDeriv
  convert! ((((hasDerivAt_const r m.β₀).add (((hasDerivAt_id' r).pow 2).const_mul _)).add
    (((hasDerivAt_id' r).pow 3).const_mul _)).add (((hasDerivAt_id' r).pow 4).const_mul _)) using 1
  ring

theorem hasDerivAt_phi (r : ℝ) : HasDerivAt m.phi (m.phiDeriv r) r :=
  (m.hasDerivAt_psi r).sub (hasDerivAt_id' r)

private theorem weighted_pos {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 < m.M₂ * x + m.M₃ * y + m.M₄ * z := by
  have h₂ := m.hM₂
  have h₃ := m.hM₃
  have h₄ := m.hM₄
  have h : 0 < m.M₂ ∨ 0 < m.M₃ ∨ 0 < m.M₄ := by
    by_contra! h
    linarith [m.hM_pos, h.1, h.2.1, h.2.2]
  rcases h with h | h | h <;> positivity

theorem psiDeriv_strictMonoOn : StrictMonoOn m.psiDeriv (Ici 0) := by
  intro x hx y _ hxy
  have h₂ := pow_lt_pow_left₀ hxy hx (by decide : 2 ≠ 0)
  have h₃ := pow_lt_pow_left₀ hxy hx (by decide : 3 ≠ 0)
  have h := m.weighted_pos (sub_pos.mpr hxy)
    (show 0 < (y ^ 2 - x ^ 2) / 2 by linarith)
    (show 0 < (y ^ 3 - x ^ 3) / 6 by linarith)
  unfold psiDeriv
  linarith only [h]

theorem psi_strictMonoOn : StrictMonoOn m.psi (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun r _ => (m.hasDerivAt_psi r).continuousAt.continuousWithinAt)
  intro r hr
  rw [interior_Ici, mem_Ioi] at hr
  rw [(m.hasDerivAt_psi r).deriv]
  simpa [psiDeriv] using m.psiDeriv_strictMonoOn (show (0 : ℝ) ∈ Ici 0 by simp) hr.le hr

theorem phi_strictConvexOn : StrictConvexOn ℝ (Ici 0) m.phi := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ici _) (fun r _ => (m.hasDerivAt_phi r).continuousAt.continuousWithinAt)
  intro x hx y hy hxy
  rw [(m.hasDerivAt_phi x).deriv, (m.hasDerivAt_phi y).deriv]
  exact sub_lt_sub_right (m.psiDeriv_strictMonoOn (interior_subset hx) (interior_subset hy) hxy) _

/-- A single large radius suffices for both intermediate value arguments. -/
private theorem exists_far (a : ℝ) : ∃ R > a, 0 < R ∧ 1 < m.psiDeriv R ∧ 0 < m.phi R := by
  obtain ⟨R, hR⟩ := exists_gt (max (max a 1) (24 / (m.M₂ + m.M₃ + m.M₄)))
  have ha := (le_max_left a 1).trans (le_max_left _ _) |>.trans_lt hR
  have h1 := (le_max_right a 1).trans (le_max_left _ _) |>.trans_lt hR
  have hc := (div_lt_iff₀ m.hM_pos).mp ((le_max_right _ _).trans_lt hR)
  have h0 : 0 < R := by linarith
  have hp (k : ℕ) : R ^ k ≤ R ^ (k + 1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (pow_nonneg h0.le _) h1.le
  have h21 : R ≤ R ^ 2 := by simpa using hp 1
  have h32 : R ^ 2 ≤ R ^ 3 := hp 2
  have h42 : R ^ 2 ≤ R ^ 4 := h32.trans (hp 3)
  have hc' := mul_lt_mul_of_pos_right hc h0
  refine ⟨R, ha, h0, ?_, ?_⟩
  · unfold psiDeriv
    linarith only [hc, mul_nonneg m.hM₂ h0.le, mul_nonneg m.hM₃ h0.le,
      mul_le_mul_of_nonneg_left h21 m.hM₃,
      mul_le_mul_of_nonneg_left (h21.trans h32) m.hM₄, mul_nonneg m.hM₄ h0.le]
  · unfold phi psi
    linarith only [hc', m.hβ₀, mul_nonneg m.hM₂ (sq_nonneg R), mul_nonneg m.hM₃ (sq_nonneg R),
      mul_le_mul_of_nonneg_left h32 m.hM₃,
      mul_le_mul_of_nonneg_left h42 m.hM₄]

theorem existsUnique_rStar : ∃! r : ℝ, 0 < r ∧ m.psiDeriv r = 1 := by
  obtain ⟨R, hR, _, hd, _⟩ := m.exists_far 0
  have hzero : m.psiDeriv 0 = 0 := by simp [psiDeriv]
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc hR.le
    (show ContinuousOn m.psiDeriv (Icc 0 R) by unfold psiDeriv; fun_prop)
    (show (1 : ℝ) ∈ Icc (m.psiDeriv 0) (m.psiDeriv R) from ⟨by linarith, hd.le⟩)
  have hpos : 0 < r := lt_of_le_of_ne hr.1 (by rintro rfl; linarith)
  exact ⟨r, ⟨hpos, he⟩, fun y hy => m.psiDeriv_strictMonoOn.injOn hy.1.le hr.1 (hy.2.trans he.symm)⟩

def rStar : ℝ := m.existsUnique_rStar.exists.choose

theorem rStar_pos : 0 < m.rStar := m.existsUnique_rStar.exists.choose_spec.1

theorem psiDeriv_rStar : m.psiDeriv m.rStar = 1 := m.existsUnique_rStar.exists.choose_spec.2

theorem phiDeriv_rStar : m.phiDeriv m.rStar = 0 := by simp [phiDeriv, m.psiDeriv_rStar]

private theorem decreasing : StrictAntiOn m.phi (Icc 0 m.rStar) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun x _ => (m.hasDerivAt_phi x).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Icc] at hx
  rw [(m.hasDerivAt_phi x).deriv, phiDeriv, sub_neg, ← m.psiDeriv_rStar]
  exact m.psiDeriv_strictMonoOn hx.1.le m.rStar_pos.le hx.2

private theorem increasing : StrictMonoOn m.phi (Ici m.rStar) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun x _ => (m.hasDerivAt_phi x).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Ici, mem_Ioi] at hx
  rw [(m.hasDerivAt_phi x).deriv, phiDeriv, sub_pos, ← m.psiDeriv_rStar]
  exact m.psiDeriv_strictMonoOn m.rStar_pos.le (m.rStar_pos.trans hx).le hx

private theorem min_strict {r : ℝ} (hr : 0 ≤ r) (hne : r ≠ m.rStar) : m.phi m.rStar < m.phi r := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact m.decreasing ⟨hr, h.le⟩ ⟨m.rStar_pos.le, le_rfl⟩ h
  · exact m.increasing (by simp) h.le h

private theorem min_le {r : ℝ} (hr : 0 ≤ r) : m.phi m.rStar ≤ m.phi r := by
  rcases eq_or_ne r m.rStar with rfl | h
  · rfl
  · exact (m.min_strict hr h).le

/-- The pair of roots and all sign regions of the scalar majorant. -/
def AnnulusRoots (a b : ℝ) : Prop :=
  0 ≤ a ∧ a < m.rStar ∧ m.rStar < b ∧ m.phi a = 0 ∧ m.phi b = 0 ∧ m.psiDeriv a < 1 ∧
    (∀ r, a < r → r < b → m.phi r < 0) ∧ (∀ r, 0 ≤ r → r < a → 0 < m.phi r) ∧
    (∀ r, b < r → 0 < m.phi r)

private theorem roots_of_eq {a b : ℝ} (ha : 0 ≤ a) (hal : a < m.rStar) (hbr : m.rStar < b)
    (hea : m.phi a = 0) (heb : m.phi b = 0) : m.AnnulusRoots a b := by
  refine ⟨ha, hal, hbr, hea, heb, ?_, ?_, ?_, ?_⟩
  · rw [← m.psiDeriv_rStar]
    exact m.psiDeriv_strictMonoOn ha m.rStar_pos.le hal
  · intro r har hrb
    rcases le_total r m.rStar with hr | hr
    · exact (m.decreasing ⟨ha, hal.le⟩ ⟨ha.trans har.le, hr⟩ har).trans_eq hea
    · exact (m.increasing hr hbr.le hrb).trans_eq heb
  · intro r hr hra
    exact hea ▸ m.decreasing ⟨hr, (hra.trans hal).le⟩ ⟨ha, hal.le⟩ hra
  · intro r h
    exact heb ▸ m.increasing hbr.le (hbr.trans h).le h

theorem exists_annulus_roots (hcrit : m.phi m.rStar < 0) : ∃ a b, m.AnnulusRoots a b := by
  obtain ⟨R, hR, _, _, hpos⟩ := m.exists_far m.rStar
  have hc : Continuous m.phi := continuous_iff_continuousAt.mpr fun r => (m.hasDerivAt_phi r).continuousAt
  have hzero : 0 ≤ m.phi 0 := by simpa [phi, psi] using m.hβ₀
  obtain ⟨a, ha, hea⟩ := intermediate_value_Icc' m.rStar_pos.le hc.continuousOn
    (show (0 : ℝ) ∈ Icc (m.phi m.rStar) (m.phi 0) from ⟨hcrit.le, hzero⟩)
  obtain ⟨b, hb, heb⟩ := intermediate_value_Icc hR.le hc.continuousOn
    (show (0 : ℝ) ∈ Icc (m.phi m.rStar) (m.phi R) from ⟨hcrit.le, hpos.le⟩)
  exact ⟨a, b, m.roots_of_eq ha.1 (lt_of_le_of_ne ha.2 (by rintro rfl; linarith))
    (lt_of_le_of_ne hb.1 (by rintro rfl; linarith)) hea heb⟩

theorem annulus_roots_unique {a b a' b' : ℝ} (H : m.AnnulusRoots a b)
    (H' : m.AnnulusRoots a' b') : a = a' ∧ b = b' := by
  obtain ⟨ha, hal, hbr, hfa, hfb, _⟩ := H
  obtain ⟨ha', hal', hbr', hfa', hfb', _⟩ := H'
  exact ⟨m.decreasing.injOn ⟨ha, hal.le⟩ ⟨ha', hal'.le⟩ (hfa.trans hfa'.symm),
    m.increasing.injOn hbr.le hbr'.le (hfb.trans hfb'.symm)⟩

theorem phi_rStar_lt_zero_of_witness (h : ∃ R > 0, m.phi R < 0) : m.phi m.rStar < 0 := by
  obtain ⟨R, hR, hneg⟩ := h
  exact (m.min_le hR.le).trans_lt hneg

theorem annulus_bounds_of_witnesses {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₁₂ : r₁ < r₂)
    (hp₁ : m.phi r₁ < 0) (hd₁ : m.psiDeriv r₁ < 1) (hp₂ : m.phi r₂ < 0) :
    m.phi m.rStar < 0 ∧ ∃ a b, m.AnnulusRoots a b ∧ a < r₁ ∧ r₂ < b := by
  have hc := m.phi_rStar_lt_zero_of_witness ⟨r₂, h₁.trans_lt h₁₂, hp₂⟩
  obtain ⟨a, b, H⟩ := m.exists_annulus_roots hc
  refine ⟨hc, a, b, H, ?_⟩
  obtain ⟨ha, hal, _, hfa, hfb, _, _, _, habove⟩ := H
  constructor
  · have hleft : r₁ < m.rStar := by
      by_contra! h
      have hd := m.psiDeriv_strictMonoOn.monotoneOn m.rStar_pos.le h₁ h
      linarith [m.psiDeriv_rStar]
    by_contra! h
    have hle := m.decreasing.antitoneOn ⟨h₁, hleft.le⟩ ⟨ha, hal.le⟩ h
    linarith
  · rcases lt_trichotomy r₂ b with h | rfl | h
    · exact h
    · linarith
    · exact False.elim ((habove _ h).asymm hp₂)

def betaCritKant : ℝ := m.rStar - (m.psi m.rStar - m.β₀)

def rsMargin (R : ℝ) : ℝ := (1 - m.psiDeriv R) * R

theorem subcritical_iff : m.phi m.rStar < 0 ↔ m.β₀ < m.betaCritKant := by
  unfold phi betaCritKant
  constructor <;> intro h <;> linarith

theorem kant_strictly_dominates_rs {R : ℝ} (hR : 0 < R) : m.rsMargin R < m.betaCritKant := by
  have hmin := m.min_le hR.le
  have hgap := m.weighted_pos (show 0 < R ^ 2 / 2 by positivity)
    (show 0 < R ^ 3 / 3 by positivity) (show 0 < R ^ 4 / 8 by positivity)
  unfold phi at hmin
  unfold betaCritKant rsMargin
  unfold psi at hmin ⊢
  unfold psiDeriv
  linarith only [hmin, hgap]

private theorem quadratic_rStar (h₃ : m.M₃ = 0) (h₄ : m.M₄ = 0) :
    m.rStar = 1 / m.M₂ := by
  have h := m.psiDeriv_rStar
  simp [psiDeriv, h₃, h₄] at h
  have h₂ : 0 < m.M₂ := by linarith [m.hM_pos]
  exact (eq_div_iff h₂.ne').2 (by linarith)

theorem quadratic_betaCritKant (h₃ : m.M₃ = 0) (h₄ : m.M₄ = 0) :
    m.betaCritKant = 1 / (2 * m.M₂) := by
  have h₂ : 0 < m.M₂ := by linarith [m.hM_pos]
  simp [betaCritKant, m.quadratic_rStar h₃ h₄, psi, h₃, h₄]
  field_simp
  ring

theorem quadratic_rs_upper (h₃ : m.M₃ = 0) (h₄ : m.M₄ = 0) (R : ℝ) :
    m.rsMargin R ≤ 1 / (4 * m.M₂) := by
  have h₂ : 0 < m.M₂ := by linarith [m.hM_pos]
  rw [le_div_iff₀ (by positivity)]
  simp [rsMargin, psiDeriv, h₃, h₄]
  nlinarith only [sq_nonneg (2 * m.M₂ * R - 1)]

theorem quadratic_rs_attained (h₃ : m.M₃ = 0) (h₄ : m.M₄ = 0) :
    m.rsMargin (1 / (2 * m.M₂)) = 1 / (4 * m.M₂) := by
  have h₂ : 0 < m.M₂ := by linarith [m.hM_pos]
  simp [rsMargin, psiDeriv, h₃, h₄]
  field_simp
  ring

theorem quadratic_two_times_domination (h₃ : m.M₃ = 0) (h₄ : m.M₄ = 0) :
    m.betaCritKant = 2 * (1 / (4 * m.M₂)) := by
  rw [m.quadratic_betaCritKant h₃ h₄]
  ring

theorem quadratic_annulus_exact (h₃ : m.M₃ = 0) (h₄ : m.M₄ = 0)
    (hdisc : 2 * m.M₂ * m.β₀ < 1) :
    let a := (1 - Real.sqrt (1 - 2 * m.M₂ * m.β₀)) / m.M₂
    let b := (1 + Real.sqrt (1 - 2 * m.M₂ * m.β₀)) / m.M₂
    m.AnnulusRoots a b ∧ 1 / m.M₂ < b ∧ b ≤ 2 / m.M₂ := by
  dsimp only
  have h₂ : 0 < m.M₂ := by linarith [m.hM_pos]
  have hd : 0 < 1 - 2 * m.M₂ * m.β₀ := by linarith
  have hs := Real.sqrt_pos.2 hd
  have hsq := Real.sq_sqrt hd.le
  have hle : Real.sqrt (1 - 2 * m.M₂ * m.β₀) ≤ 1 := by
    nlinarith [mul_nonneg h₂.le m.hβ₀]
  have hr := m.quadratic_rStar h₃ h₄
  have hb := (div_lt_div_iff_of_pos_right h₂).2 (lt_add_of_pos_right 1 hs)
  refine ⟨m.roots_of_eq (div_nonneg (sub_nonneg.mpr hle) h₂.le) ?_ (hr ▸ hb) ?_ ?_,
    hb, (div_le_div_iff_of_pos_right h₂).2 (by linarith)⟩
  · rw [hr, div_lt_div_iff_of_pos_right h₂]
    linarith
  all_goals
    simp [phi, psi, h₃, h₄]
    generalize Real.sqrt (1 - 2 * m.M₂ * m.β₀) = s at hsq ⊢
    field_simp
    nlinarith only [hsq]

/-- The exact outer radius tends to four times the optimal quadratic RS radius. -/
theorem quadratic_outer_radius_limit (M : ℝ) (hM : 0 < M) :
    Filter.Tendsto (fun β : ℝ => (1 + Real.sqrt (1 - 2 * M * β)) / M)
      (nhdsWithin 0 (Ioi 0)) (nhds (4 * (1 / (2 * M)))) := by
  have hc : Continuous (fun β : ℝ => (1 + Real.sqrt (1 - 2 * M * β)) / M) := by fun_prop
  convert! (hc.continuousAt (x := 0)).continuousWithinAt.tendsto (s := Ioi 0) using 1
  simp
  field_simp
  ring

theorem critical_fold_collapse (hc : m.phi m.rStar = 0) :
    (∀ r ≥ 0, m.phi r = 0 ↔ r = m.rStar) ∧ m.phiDeriv m.rStar = 0 ∧
      1 - m.psiDeriv m.rStar = 0 := by
  refine ⟨?_, m.phiDeriv_rStar, by rw [m.psiDeriv_rStar, sub_self]⟩
  intro r hr
  refine ⟨fun h => by_contra (fun hn => ?_), fun h => h ▸ hc⟩
  linarith [m.min_strict hr hn]

theorem supercritical_no_nonneg_root (hc : 0 < m.phi m.rStar) (r : ℝ) (hr : 0 ≤ r) :
    0 < m.phi r := hc.trans_le (m.min_le hr)

end QuarticMajorant

/-- The Jacobian used to precondition the residual and a majorant for the remaining derivative. -/
structure PreconditionedCCMap (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] [CompleteSpace V] where
  m : QuarticMajorant
  b : V
  A : V ≃L[𝕜] V
  Q : V → V
  DQ : V → V →L[𝕜] V
  hQ0 : Q 0 = 0
  hDQ : ∀ t, HasFDerivAt Q (DQ t) t
  hb : ‖A.symm b‖ ≤ m.β₀
  hBound : ∀ t, ‖A.symm.toContinuousLinearMap.comp (DQ t)‖ ≤ m.psiDeriv ‖t‖

namespace PreconditionedCCMap

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

private def diagonalDerivative {n : ℕ} (B : ContinuousMultilinearMap 𝕜 (fun _ : Fin n => V) V)
    (t : V) : V →L[𝕜] V :=
  (B.linearDeriv (fun _ => t)).comp (ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id 𝕜 V))

private theorem hasFDerivAt_diagonal {n : ℕ}
    (B : ContinuousMultilinearMap 𝕜 (fun _ : Fin n => V) V) (t : V) :
    HasFDerivAt (fun x => B (fun _ => x)) (diagonalDerivative B t) t :=
  (B.hasFDerivAt (fun _ => t)).comp t
    ((ContinuousLinearMap.pi (fun _ : Fin n => ContinuousLinearMap.id 𝕜 V)).hasFDerivAt)

private theorem norm_diagonalDerivative {n : ℕ}
    (B : ContinuousMultilinearMap 𝕜 (fun _ : Fin n => V) V) (t : V) :
    ‖diagonalDerivative B t‖ ≤ n * ‖B‖ * ‖t‖ ^ (n - 1) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖B.linearDeriv (fun _ => t) (fun _ => v)‖ ≤ _
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin n, ‖B‖ * (‖v‖ * ‖t‖ ^ (n - 1)) := by
      apply Finset.sum_le_sum
      intro i _
      apply (B.le_opNorm _).trans
      have he (j : Fin n) : ‖Function.update (fun _ => t) i v j‖ =
          Function.update (fun _ => ‖t‖) i ‖v‖ j := by
        by_cases h : j = i <;> simp [Function.update, h]
      simp only [he, Finset.prod_update_of_mem (Finset.mem_univ _)]
      simp [Finset.sdiff_singleton_eq_erase]
    _ = _ := by simp; ring

variable [CompleteSpace V]
variable (S : PreconditionedCCMap 𝕜 V)

/-- Build a quartic map from the three multilinear coefficients of the *preconditioned*
remainder. For raw coefficients, compose each coefficient on the output with `A.symm`.
No symmetry assumption or derivative bound is required of the input coefficients. -/
def ofMultilinear (m : QuarticMajorant) (b : V) (A : V ≃L[𝕜] V)
    (B₂ : ContinuousMultilinearMap 𝕜 (fun _ : Fin 2 => V) V)
    (B₃ : ContinuousMultilinearMap 𝕜 (fun _ : Fin 3 => V) V)
    (B₄ : ContinuousMultilinearMap 𝕜 (fun _ : Fin 4 => V) V)
    (hb : ‖A.symm b‖ ≤ m.β₀) (h₂ : ‖B₂‖ ≤ m.M₂) (h₃ : ‖B₃‖ ≤ m.M₃) (h₄ : ‖B₄‖ ≤ m.M₄) :
    PreconditionedCCMap 𝕜 V := by
  let P (t : V) := (2 : 𝕜)⁻¹ • B₂ (fun _ => t) + (6 : 𝕜)⁻¹ • B₃ (fun _ => t) +
    (24 : 𝕜)⁻¹ • B₄ (fun _ => t)
  let D (t : V) := (2 : 𝕜)⁻¹ • diagonalDerivative B₂ t + (6 : 𝕜)⁻¹ • diagonalDerivative B₃ t +
    (24 : 𝕜)⁻¹ • diagonalDerivative B₄ t
  refine ⟨m, b, A, fun t => A (P t), fun t => A.toContinuousLinearMap.comp (D t), ?_, ?_, hb, ?_⟩
  · change A ((2 : 𝕜)⁻¹ • B₂ 0 + (6 : 𝕜)⁻¹ • B₃ 0 + (24 : 𝕜)⁻¹ • B₄ 0) = 0
    simp
  · intro t
    exact A.toContinuousLinearMap.hasFDerivAt.comp t
      ((((hasFDerivAt_diagonal B₂ t).const_smul (2 : 𝕜)⁻¹).add
        ((hasFDerivAt_diagonal B₃ t).const_smul (6 : 𝕜)⁻¹)).add
        ((hasFDerivAt_diagonal B₄ t).const_smul (24 : 𝕜)⁻¹))
  · intro t
    have he : A.symm.toContinuousLinearMap.comp (A.toContinuousLinearMap.comp (D t)) = D t := by
      ext v
      simp
    rw [he]
    calc
      ‖D t‖ ≤ ‖(2 : 𝕜)⁻¹ • diagonalDerivative B₂ t‖ + ‖(6 : 𝕜)⁻¹ • diagonalDerivative B₃ t‖ +
          ‖(24 : 𝕜)⁻¹ • diagonalDerivative B₄ t‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ m.psiDeriv ‖t‖ := by
        simp only [norm_smul, norm_inv, RCLike.norm_ofNat]
        have d₂ := norm_diagonalDerivative B₂ t
        have d₃ := norm_diagonalDerivative B₃ t
        have d₄ := norm_diagonalDerivative B₄ t
        norm_num at d₂ d₃ d₄
        unfold QuarticMajorant.psiDeriv
        linarith only [d₂, d₃, d₄, mul_le_mul_of_nonneg_right h₂ (norm_nonneg t),
          mul_le_mul_of_nonneg_right h₃ (sq_nonneg ‖t‖),
          mul_le_mul_of_nonneg_right h₄ (pow_nonneg (norm_nonneg t) 3)]

def residual (t : V) : V := S.b + S.A t + S.Q t

def picardMap (t : V) : V := -S.A.symm (S.b + S.Q t)

theorem picardMap_fixed_iff (t : V) : S.picardMap t = t ↔ S.residual t = 0 := by
  rw [← S.A.injective.eq_iff]
  simp only [picardMap, map_neg, ContinuousLinearEquiv.apply_symm_apply, residual]
  rw [neg_eq_iff_add_eq_zero]
  abel_nf

theorem hasFDerivAt_residual (t : V) :
    HasFDerivAt S.residual (S.A.toContinuousLinearMap + S.DQ t) t :=
  (S.A.toContinuousLinearMap.hasFDerivAt.const_add S.b).add (S.hDQ t)

private theorem picard_derivative (t : V) : HasFDerivAt S.picardMap
    (-(S.A.symm.toContinuousLinearMap.comp (S.DQ t))) t :=
  (S.A.symm.toContinuousLinearMap.hasFDerivAt.comp t ((S.hDQ t).const_add S.b)).neg

/-- Compare a Picard increment along a real line segment with the scalar majorant increment. -/
private theorem picard_increment_le (x v : V) {r d : ℝ} (hr : ‖x‖ ≤ r) (hd : ‖v‖ ≤ d) :
    ‖S.picardMap (x + v) - S.picardMap x‖ ≤ S.m.psi (r + d) - S.m.psi r := by
  let : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
  let path (s : ℝ) := x + s • v
  let f (s : ℝ) := S.picardMap (path s) - S.picardMap x
  let df (s : ℝ) := (-(S.A.symm.toContinuousLinearMap.comp (S.DQ (path s)))) v
  have hf (s : ℝ) : HasDerivAt f (df s) s := by
    have hp : HasDerivAt path v s := by
      simpa [path] using (((hasDerivAt_id' s).smul_const v).const_add x)
    exact (((S.picard_derivative (path s)).restrictScalars ℝ).comp_hasDerivAt s hp).sub_const _
  have hB (s : ℝ) : HasDerivAt (fun u : ℝ => S.m.psi (r + u * d) - S.m.psi r)
      (S.m.psiDeriv (r + s * d) * d) s := by
    simpa [Function.comp_def] using ((S.m.hasDerivAt_psi (r + s * d)).comp s
      (((hasDerivAt_id' s).mul_const d).const_add r)).sub_const (S.m.psi r)
  have hzero : ‖f 0‖ ≤ S.m.psi (r + 0 * d) - S.m.psi r := by simp [f, path]
  have he := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (b := 1) (fun s _ => (hf s).continuousAt.continuousWithinAt)
    (fun s _ => (hf s).hasDerivWithinAt) hzero hB (fun s hs => by
      have hpath : ‖path s‖ ≤ r + s * d := by
        apply (norm_add_le _ _).trans (add_le_add hr ?_)
        simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1] using mul_le_mul_of_nonneg_left hd hs.1
      have hderiv := (S.hBound (path s)).trans <|
        S.m.psiDeriv_strictMonoOn.monotoneOn (norm_nonneg _) ((norm_nonneg _).trans hpath) hpath
      have hv := (S.A.symm.toContinuousLinearMap.comp (S.DQ (path s))).le_of_opNorm_le hderiv v
      exact (by simpa [df] using hv : ‖df s‖ ≤ S.m.psiDeriv (r + s * d) * ‖v‖).trans
        (mul_le_mul_of_nonneg_left hd ((norm_nonneg _).trans hderiv)))
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  simpa [f, path] using he

theorem norm_picardMap_le (t : V) : ‖S.picardMap t‖ ≤ S.m.psi ‖t‖ := by
  have h := S.picard_increment_le 0 t (r := 0) (d := ‖t‖) (by simp) le_rfl
  have hzero : ‖S.picardMap 0‖ ≤ S.m.β₀ := by simpa [picardMap, S.hQ0] using S.hb
  rw [zero_add, zero_add, show S.m.psi 0 = S.m.β₀ by simp [QuarticMajorant.psi]] at h
  have htri := norm_add_le (S.picardMap t - S.picardMap 0) (S.picardMap 0)
  rw [sub_add_cancel] at htri
  linarith

private theorem picard_lipschitz {a : ℝ} {x y : V}
    (hx : x ∈ closedBall (0 : V) a) (hy : y ∈ closedBall (0 : V) a) :
    ‖S.picardMap x - S.picardMap y‖ ≤ S.m.psiDeriv a * ‖x - y‖ := by
  let : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
  apply (convex_closedBall (0 : V) a).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun t _ => (S.picard_derivative t).hasFDerivWithinAt) _ hy hx
  intro t ht
  have hta : ‖t‖ ≤ a := by simpa using ht
  rw [norm_neg]
  exact (S.hBound t).trans (S.m.psiDeriv_strictMonoOn.monotoneOn (norm_nonneg t)
    ((norm_nonneg t).trans hta) hta)

private theorem unique_small {a : ℝ} (hcon : S.m.psiDeriv a < 1) {x y : V}
    (hx : x ∈ closedBall (0 : V) a) (hy : y ∈ closedBall (0 : V) a)
    (hfx : S.residual x = 0) (hfy : S.residual y = 0) : x = y := by
  have h := S.picard_lipschitz hx hy
  rw [(S.picardMap_fixed_iff x).2 hfx, (S.picardMap_fixed_iff y).2 hfy] at h
  by_contra hne
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  linarith only [h, mul_lt_mul_of_pos_right hcon hp]

/-- Existence and uniqueness on the inner ball, with an error estimate for every Picard iterate. -/
theorem existsUnique_solution_closedBall {a b : ℝ} (H : S.m.AnnulusRoots a b) :
    ∃ tStar ∈ closedBall (0 : V) a, S.residual tStar = 0 ∧
      (∀ t ∈ closedBall (0 : V) a, S.residual t = 0 → t = tStar) ∧
      ∀ k : ℕ, ‖S.picardMap^[k] 0 - tStar‖ ≤ (S.m.psiDeriv a) ^ k * a := by
  obtain ⟨ha₀, _, _, hroot, _, hsmall, _⟩ := H
  have hzero : (0 : V) ∈ closedBall (0 : V) a := by simpa using ha₀
  have hmap : MapsTo S.picardMap (closedBall (0 : V) a) (closedBall 0 a) := by
    intro t ht
    have hta : ‖t‖ ≤ a := by simpa using ht
    have hp := S.m.psi_strictMonoOn.monotoneOn (norm_nonneg t) ha₀ hta
    have ha : S.m.psi a = a := sub_eq_zero.mp hroot
    simpa [ha] using (S.norm_picardMap_le t).trans hp
  have hnon : 0 ≤ S.m.psiDeriv a := by
    simpa [QuarticMajorant.psiDeriv] using
      S.m.psiDeriv_strictMonoOn.monotoneOn (show (0 : ℝ) ∈ Ici 0 by simp) ha₀ ha₀
  let K : NNReal := ⟨S.m.psiDeriv a, hnon⟩
  have hlip : LipschitzOnWith K S.picardMap (closedBall (0 : V) a) :=
    lipschitzOnWith_iff_norm_sub_le.mpr fun _ hx _ hy => S.picard_lipschitz hx hy
  have hcon : ContractingWith K (hmap.restrict _ _ _) := ⟨hsmall, hlip.mapsToRestrict hmap⟩
  obtain ⟨z, hz, hf, _, _⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hmap hcon hzero (edist_ne_top _ _)
  have hres := (S.picardMap_fixed_iff z).1 hf
  refine ⟨z, hz, hres, fun _ ht h => S.unique_small hsmall ht hz h hres, ?_⟩
  intro k
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    have step := S.picard_lipschitz (hmap.iterate k hzero) hz
    rw [hf.eq] at step
    rw [iterate_succ_apply', pow_succ']
    exact step.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ih hnon)

/-- The scalar Picard sequence gives a second error bound for the same iterates. -/
theorem picard_iterate_majorant_error {a b : ℝ} (H : S.m.AnnulusRoots a b)
    {z : V} (hz : z ∈ closedBall (0 : V) a) (hf : S.residual z = 0) (k : ℕ) :
    ‖S.picardMap^[k] 0 - z‖ ≤ a - S.m.psi^[k] 0 := by
  obtain ⟨_, _, _, hroot, _⟩ := H
  have hfix := (S.picardMap_fixed_iff z).2 hf
  have ha : S.m.psi a = a := sub_eq_zero.mp hroot
  suffices h : ‖S.picardMap^[k] 0‖ ≤ S.m.psi^[k] 0 ∧
      ‖S.picardMap^[k] 0 - z‖ ≤ a - S.m.psi^[k] 0 from h.2
  induction k with
  | zero => simpa using (show 0 ≤ (0 : ℝ) ∧ ‖z‖ ≤ a from ⟨le_rfl, by simpa using hz⟩)
  | succ k ih =>
    let x := S.picardMap^[k] 0
    let r := S.m.psi^[k] 0
    have hx : ‖x‖ ≤ r := ih.1
    have hd : ‖z - x‖ ≤ a - r := by simpa [norm_sub_rev z x, x, r] using ih.2
    rw [iterate_succ_apply', iterate_succ_apply']
    refine ⟨(S.norm_picardMap_le x).trans (S.m.psi_strictMonoOn.monotoneOn (norm_nonneg _)
      ((norm_nonneg _).trans hx) hx), ?_⟩
    have h := S.picard_increment_le x (z - x) hx hd
    rw [add_sub_cancel, add_sub_cancel, hfix, ha, norm_sub_rev] at h
    exact h

/-- Every other zero of the real or complex residual lies on or outside the outer sphere. -/
theorem spurious_free_annulus {a b : ℝ} (H : S.m.AnnulusRoots a b)
    {tStar : V} (hz : tStar ∈ closedBall (0 : V) a) (hf : S.residual tStar = 0)
    {t : V} (ht : S.residual t = 0) (hne : t ≠ tStar) : b ≤ ‖t‖ := by
  obtain ⟨_, _, _, _, _, hsmall, hmiddle, _⟩ := H
  have ha : a < ‖t‖ := by
    by_contra! h
    exact hne (S.unique_small hsmall (by simpa using h) hz ht hf)
  by_contra! h
  have hneg := hmiddle _ ha h
  have hr := S.norm_picardMap_le t
  rw [(S.picardMap_fixed_iff t).2 ht] at hr
  exact (not_lt_of_ge (sub_nonneg.mpr hr)) hneg

/-- Inverting the preconditioned perturbation gives the actual residual Jacobian and its bound. -/
theorem jacobian_invertible_at_solution {a b : ℝ} (H : S.m.AnnulusRoots a b)
    {tStar : V} (ht : tStar ∈ closedBall (0 : V) a) :
    ∃ Df : V ≃L[𝕜] V, Df.toContinuousLinearMap = S.A.toContinuousLinearMap + S.DQ tStar ∧
      ∀ v : V, ‖Df.symm (S.A v)‖ ≤ (1 - S.m.psiDeriv a)⁻¹ * ‖v‖ := by
  obtain ⟨ha₀, _, _, _, _, hcon, _⟩ := H
  let L := S.A.symm.toContinuousLinearMap.comp (S.DQ tStar)
  have hta : ‖tStar‖ ≤ a := by simpa using ht
  have hL : ‖L‖ ≤ S.m.psiDeriv a := (S.hBound tStar).trans
    (S.m.psiDeriv_strictMonoOn.monotoneOn (norm_nonneg _) ha₀ hta)
  have hu : IsUnit (1 + L) := by
    simpa using isUnit_one_sub_of_norm_lt_one (show ‖-L‖ < 1 by simpa using hL.trans_lt hcon)
  obtain ⟨u, hu⟩ := hu
  let E : V ≃L[𝕜] V := ContinuousLinearEquiv.ofUnit u
  have hE (x : V) : E x = x + L x := by
    change (u : V →L[𝕜] V) x = _
    rw [hu]
    rfl
  refine ⟨E.trans S.A, ?_, ?_⟩
  · ext x
    change S.A (E x) = S.A x + S.DQ tStar x
    simp [hE, L]
  · intro v
    change ‖E.symm (S.A.symm (S.A v))‖ ≤ _
    rw [S.A.symm_apply_apply]
    let x := E.symm v
    have he : x + L x = v := (hE x).symm.trans (E.apply_symm_apply v)
    have hn : ‖x‖ ≤ ‖v‖ + ‖L x‖ := by
      simpa [← he] using norm_sub_le (x + L x) (L x)
    have hl := L.le_of_opNorm_le hL x
    rw [← div_eq_inv_mul, le_div_iff₀ (sub_pos.mpr hcon)]
    change ‖x‖ * (1 - S.m.psiDeriv a) ≤ ‖v‖
    linarith

/-- Operator norm of the inverse of the residual Jacobian throughout the small ball. -/
theorem residual_jacobian_inverse_norm_le {a b : ℝ} (H : S.m.AnnulusRoots a b)
    {t : V} (ht : t ∈ closedBall (0 : V) a) :
    ∃ J : V ≃L[𝕜] V, J.toContinuousLinearMap = S.A.toContinuousLinearMap + S.DQ t ∧
      ‖J.symm.toContinuousLinearMap‖ ≤ ‖S.A.symm.toContinuousLinearMap‖ / (1 - S.m.psiDeriv a) := by
  obtain ⟨J, hJ, hbound⟩ := S.jacobian_invertible_at_solution H ht
  have hpos := sub_pos.mpr H.2.2.2.2.2.1
  refine ⟨J, hJ, J.symm.toContinuousLinearMap.opNorm_le_bound (by positivity) (fun w => ?_)⟩
  have hw := hbound (S.A.symm w)
  rw [S.A.apply_symm_apply] at hw
  rw [div_eq_inv_mul, mul_assoc]
  exact hw.trans (mul_le_mul_of_nonneg_left (S.A.symm.toContinuousLinearMap.le_opNorm w)
    (inv_nonneg.mpr hpos.le))

end PreconditionedCCMap

export QuarticMajorant (psi psiDeriv phi phiDeriv rStar AnnulusRoots betaCritKant rsMargin
  hasDerivAt_psi hasDerivAt_phi psiDeriv_strictMonoOn psi_strictMonoOn phi_strictConvexOn
  existsUnique_rStar rStar_pos psiDeriv_rStar phiDeriv_rStar exists_annulus_roots annulus_roots_unique
  phi_rStar_lt_zero_of_witness annulus_bounds_of_witnesses subcritical_iff kant_strictly_dominates_rs
  quadratic_betaCritKant quadratic_rs_upper quadratic_rs_attained quadratic_two_times_domination
  quadratic_annulus_exact quadratic_outer_radius_limit critical_fold_collapse supercritical_no_nonneg_root)

export PreconditionedCCMap (residual picardMap picardMap_fixed_iff hasFDerivAt_residual
  norm_picardMap_le existsUnique_solution_closedBall picard_iterate_majorant_error
  spurious_free_annulus jacobian_invertible_at_solution residual_jacobian_inverse_norm_le)

end W4_CoupledCluster.CCMajorant
