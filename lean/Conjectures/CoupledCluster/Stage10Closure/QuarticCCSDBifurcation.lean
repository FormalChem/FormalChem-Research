import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace W4_CoupledCluster.QuarticCCSDBifurcation

noncomputable section

/-- The nonlinear bounds are fixed while the residual varies. -/
structure Bounds where
  M₂ : ℝ
  M₃ : ℝ
  M₄ : ℝ
  hM₂ : 0 ≤ M₂
  hM₃ : 0 ≤ M₃
  hM₄ : 0 ≤ M₄
  hM_pos : 0 < M₂ + M₃ + M₄

namespace Bounds

variable (m : Bounds)

def phi (β₀ r : ℝ) : ℝ :=
  β₀ + m.M₂ / 2 * r ^ 2 + m.M₃ / 6 * r ^ 3 + m.M₄ / 24 * r ^ 4 - r

def psiDeriv (r : ℝ) : ℝ :=
  m.M₂ * r + m.M₃ / 2 * r ^ 2 + m.M₄ / 6 * r ^ 3

theorem hasDerivAt_phi (β₀ r : ℝ) : HasDerivAt (m.phi β₀) (m.psiDeriv r - 1) r := by
  unfold phi psiDeriv
  convert! (((((hasDerivAt_const r β₀).add (((hasDerivAt_id' r).pow 2).const_mul _)).add
    (((hasDerivAt_id' r).pow 3).const_mul _)).add
    (((hasDerivAt_id' r).pow 4).const_mul _)).sub (hasDerivAt_id' r)) using 1
  ring

theorem psiDeriv_strictMonoOn : StrictMonoOn m.psiDeriv (Ici 0) := by
  intro x hx y _ hxy
  have hx' : 0 ≤ x := hx
  have h₂ := pow_lt_pow_left₀ hxy hx' (by decide : 2 ≠ 0)
  have h₃ := pow_lt_pow_left₀ hxy hx' (by decide : 3 ≠ 0)
  have h : 0 < m.M₂ ∨ 0 < m.M₃ ∨ 0 < m.M₄ := by
    by_contra! hn
    linarith [m.hM_pos, hn.1, hn.2.1, hn.2.2]
  have h₀ := m.hM₂
  have h₁ := m.hM₃
  have h₄ := m.hM₄
  have hpos : 0 < m.M₂ * (y - x) + m.M₃ / 2 * (y ^ 2 - x ^ 2) +
      m.M₄ / 6 * (y ^ 3 - x ^ 3) := by
    have := sub_pos.mpr hxy
    have := sub_pos.mpr h₂
    have := sub_pos.mpr h₃
    rcases h with h | h | h <;> positivity
  unfold psiDeriv
  linarith only [hpos]

theorem phi_strictConvexOn (β₀ : ℝ) : StrictConvexOn ℝ (Ici 0) (m.phi β₀) := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ici _)
    (fun r _ => (m.hasDerivAt_phi β₀ r).continuousAt.continuousWithinAt)
  intro x hx y hy hxy
  rw [(m.hasDerivAt_phi β₀ x).deriv, (m.hasDerivAt_phi β₀ y).deriv]
  exact sub_lt_sub_right (m.psiDeriv_strictMonoOn (interior_subset hx) (interior_subset hy) hxy) _

theorem existsUnique_rStar : ∃! r : ℝ, 0 < r ∧ m.psiDeriv r = 1 := by
  obtain ⟨R, hR⟩ := exists_gt (max 1 (6 / (m.M₂ + m.M₃ + m.M₄)))
  have h1 := (le_max_left _ _).trans_lt hR
  have hc := (div_lt_iff₀ m.hM_pos).mp ((le_max_right _ _).trans_lt hR)
  have h0 : 0 < R := by linarith
  have hp (k : ℕ) : R ^ k ≤ R ^ (k + 1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (pow_nonneg h0.le _) h1.le
  have h21 : R ≤ R ^ 2 := by simpa using hp 1
  have htop : 1 ≤ m.psiDeriv R := by
    unfold psiDeriv
    linarith only [hc.le, mul_nonneg m.hM₂ h0.le, mul_nonneg m.hM₃ h0.le,
      mul_le_mul_of_nonneg_left h21 m.hM₃,
      mul_le_mul_of_nonneg_left (show R ≤ R ^ 3 from h21.trans (hp 2)) m.hM₄]
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc h0.le
    (show ContinuousOn m.psiDeriv (Icc 0 R) by unfold psiDeriv; fun_prop)
    (show (1 : ℝ) ∈ Icc (m.psiDeriv 0) (m.psiDeriv R) from ⟨by simp [psiDeriv], htop⟩)
  have hpos : 0 < r := lt_of_le_of_ne hr.1 (by rintro rfl; simp [psiDeriv] at he)
  exact ⟨r, ⟨hpos, he⟩, fun _ hy =>
    m.psiDeriv_strictMonoOn.injOn hy.1.le hr.1 (hy.2.trans he.symm)⟩

def rStar : ℝ := m.existsUnique_rStar.exists.choose

theorem rStar_pos : 0 < m.rStar := m.existsUnique_rStar.exists.choose_spec.1

theorem psiDeriv_rStar : m.psiDeriv m.rStar = 1 := m.existsUnique_rStar.exists.choose_spec.2

def betaCrit : ℝ :=
  m.rStar - m.M₂ / 2 * m.rStar ^ 2 - m.M₃ / 6 * m.rStar ^ 3 - m.M₄ / 24 * m.rStar ^ 4

theorem phi_rStar (β₀ : ℝ) : m.phi β₀ m.rStar = β₀ - m.betaCrit := by
  unfold phi betaCrit
  ring

theorem min_le (β₀ r : ℝ) (hr : 0 ≤ r) : β₀ - m.betaCrit ≤ m.phi β₀ r := by
  have hs := m.rStar_pos
  have he := m.psiDeriv_rStar
  rw [← m.phi_rStar]
  have h : m.phi β₀ r - m.phi β₀ m.rStar =
      (r - m.rStar) ^ 2 * (m.M₂ / 2 + m.M₃ / 6 * (r + 2 * m.rStar) +
        m.M₄ / 24 * (r ^ 2 + 2 * r * m.rStar + 3 * m.rStar ^ 2)) := by
    unfold phi
    unfold psiDeriv at he
    linear_combination (r - m.rStar) * he
  have h₂ := m.hM₂
  have h₃ := m.hM₃
  have h₄ := m.hM₄
  rw [← sub_nonneg, h]
  positivity

theorem exists_phi_neg_iff (β₀ : ℝ) : (∃ r ≥ 0, m.phi β₀ r < 0) ↔ β₀ < m.betaCrit := by
  constructor
  · rintro ⟨r, hr, h⟩
    exact sub_neg.mp ((m.min_le β₀ r hr).trans_lt h)
  · exact fun h => ⟨_, m.rStar_pos.le, (m.phi_rStar β₀).trans_lt (sub_neg.mpr h)⟩

theorem exists_phi_nonpos_iff (β₀ : ℝ) : (∃ r ≥ 0, m.phi β₀ r ≤ 0) ↔ β₀ ≤ m.betaCrit := by
  constructor
  · rintro ⟨r, hr, h⟩
    exact sub_nonpos.mp ((m.min_le β₀ r hr).trans h)
  · exact fun h => ⟨_, m.rStar_pos.le, (m.phi_rStar β₀).trans_le (sub_nonpos.mpr h)⟩

theorem quadratic (h₃ : m.M₃ = 0) (h₄ : m.M₄ = 0) :
    m.rStar = 1 / m.M₂ ∧ m.betaCrit = 1 / (2 * m.M₂) := by
  have hp : 0 < m.M₂ := by simpa [h₃, h₄] using m.hM_pos
  have hr : m.rStar = 1 / m.M₂ := by
    rw [eq_div_iff hp.ne', mul_comm]
    simpa [psiDeriv, h₃, h₄] using m.psiDeriv_rStar
  refine ⟨hr, ?_⟩
  rw [betaCrit, hr, h₃, h₄]
  field_simp
  ring

theorem quadratic_boundary (β₀ : ℝ) (h₃ : m.M₃ = 0) (h₄ : m.M₄ = 0) :
    β₀ = m.betaCrit ↔ 2 * m.M₂ * β₀ = 1 := by
  have hp : 0 < m.M₂ := by simpa [h₃, h₄] using m.hM_pos
  rw [(m.quadratic h₃ h₄).2, eq_div_iff (by positivity), mul_comm]

theorem cubic (h₃ : 0 < m.M₃) (h₄ : m.M₄ = 0) :
    let s := (-m.M₂ + Real.sqrt (m.M₂ ^ 2 + 2 * m.M₃)) / m.M₃
    m.rStar = s ∧ m.betaCrit = s - m.M₂ / 2 * s ^ 2 - m.M₃ / 6 * s ^ 3 := by
  let s := (-m.M₂ + Real.sqrt (m.M₂ ^ 2 + 2 * m.M₃)) / m.M₃
  have hs : m.M₂ < Real.sqrt (m.M₂ ^ 2 + 2 * m.M₃) := by
    rw [Real.lt_sqrt m.hM₂]
    linarith
  have h : 0 < s := div_pos (by linarith) h₃
  have hd : m.psiDeriv s = 1 := by
    rw [psiDeriv, h₄]
    dsimp [s]
    field_simp
    nlinarith [Real.sq_sqrt (show 0 ≤ m.M₂ ^ 2 + 2 * m.M₃ by positivity)]
  have hr := m.existsUnique_rStar.unique ⟨m.rStar_pos, m.psiDeriv_rStar⟩ ⟨h, hd⟩
  exact ⟨hr, by simp [betaCrit, hr, h₄, s]⟩

end Bounds

/-- Classical binary quartic invariants, specialized to the coefficients of φ. -/
def quarticDiscriminant (m : Bounds) (β₀ : ℝ) : ℝ :=
  let a := m.M₄ / 24
  let b := m.M₃ / 6
  let c := m.M₂ / 2
  let d : ℝ := -1
  let e := β₀
  let I := 12 * a * e - 3 * b * d + c ^ 2
  let J := 72 * a * c * e + 9 * b * c * d - 27 * a * d ^ 2 - 27 * b ^ 2 * e - 2 * c ^ 3
  (4 * I ^ 3 - J ^ 2) / 27

theorem quarticDiscriminant_expansion (m : Bounds) (β₀ : ℝ) :
    let x := m.M₂
    let y := m.M₃
    let z := m.M₄
    quarticDiscriminant m β₀ =
      x^4*z*β₀/24 - x^3*y^2*β₀/72 - x^3*z/48 + x^2*y^2/144 +
      5*x^2*y*z*β₀/36 - x^2*z^2*β₀^2/18 - x*y^3*β₀/24 + x*y^2*z*β₀^2/12 -
      x*y*z/16 + x*z^2*β₀/8 - y^4*β₀^2/48 + y^3/54 - y^2*z*β₀/144 +
      y*z^2*β₀^2/18 + z^3*β₀^3/54 - 3*z^2/64 := by
  dsimp [quarticDiscriminant]
  ring

/-- Third certificate sample, with the printed decimals interpreted exactly. -/
def sample : Bounds :=
  ⟨0.11658694775896608, 0.544771242379142, 0.16802193980494995,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem naive_quartic_discriminant_disagrees :
    let β₀ : ℝ := 0.1326373615839753
    0 < quarticDiscriminant sample β₀ ∧ sample.phi β₀ 1 < 0 ∧ β₀ < sample.betaCrit := by
  intro β₀
  have h : sample.phi β₀ 1 < 0 := by norm_num [Bounds.phi, sample, β₀]
  exact ⟨by norm_num [quarticDiscriminant, sample, β₀], h,
    (sample.exists_phi_neg_iff β₀).mp ⟨1, by norm_num, h⟩⟩

end

end W4_CoupledCluster.QuarticCCSDBifurcation
