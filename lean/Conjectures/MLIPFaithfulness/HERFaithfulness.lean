import Conjectures.MLIPFaithfulness.LinearRanking
import Papers.ElectrocatalysisHER_OER.HER
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace Conjectures.MLIPFaithfulness.HER
open Real Papers.ElectrocatalysisHER_OER Chemlib.Electrochemistry
noncomputable section

/-- Time units normalize the Heyrovsky prefactor to one. The relative Volmer
    prefactor is a, the Tafel prefactor is τ, and w is half the cathodic drive. -/
structure Model where
  a : ℝ
  τ : ℝ
  w : ℝ
  ha : 0 < a
  ht : 0 < τ
  hw : 0 < w

namespace Model
variable (M : Model)
def u := exp M.w
def v := exp (-M.w)
def p := M.a*M.u + M.v
def q := M.a*M.v + M.u
def r := M.a*M.u - M.v
def s := M.u - M.a*M.v

/-- t = log x = βg/2. The three zero-drive equilibrium constants are
    exp(-2t), exp(2t) and exp(4t), respectively. -/
def bv (t : ℝ) : VHTBVParams where
  kV0 := M.a / exp t
  kmV0 := M.a * exp t
  kH0 := exp t
  kmH0 := 1 / exp t
  kT := M.τ * (exp t)^2
  kmT := M.τ / (exp t)^2
  αV := 1/2
  αH := 1/2
  f := 1
  kV0_pos := div_pos M.ha (exp_pos _)
  kmV0_pos := mul_pos M.ha (exp_pos _)
  kH0_pos := exp_pos _
  kmH0_pos := by positivity
  kT_pos := mul_pos M.ht (by positivity)
  kmT_pos := div_pos M.ht (by positivity)
  αV_mem := by constructor <;> norm_num
  αH_mem := by constructor <;> norm_num
  f_pos := by norm_num

theorem consistent (t : ℝ) : (M.bv t).ThermodynamicallyConsistent := by
  have := M.ha
  have := M.ht
  simp only [VHTBVParams.ThermodynamicallyConsistent, bv]
  constructor <;> field_simp

def rates (t : ℝ) : VHTRates where
  kV := M.a*M.u / exp t
  kmV := M.a*M.v * exp t
  kH := M.u * exp t
  kmH := M.v / exp t
  kT := M.τ * (exp t)^2
  kmT := M.τ / (exp t)^2

theorem rates_eq (t : ℝ) : (M.bv t).ratesAtDrive (2*M.w) = M.rates t := by
  simp only [bv, VHTBVParams.ratesAtDrive, rates, bvForward, bvReverse, u, v,
    show (1/2:ℝ)*1*(2*M.w) = M.w by ring,
    show -(1-(1/2:ℝ))*1*(2*M.w) = -M.w by ring]
  congr 1 <;> ring

theorem rates_pos (t : ℝ) : (M.rates t).Pos := by
  rw [← rates_eq]; exact VHTBVParams.ratesAtDrive_pos _ _

def θ (t : ℝ) := vhtSteady (M.rates t)
def y (t : ℝ) := (exp t)^2 * M.θ t / (1-M.θ t)
def J (t : ℝ) := vhtSteadyCurrent (M.bv t) (2*M.w)

theorem steady (t : ℝ) : M.θ t ∈ Set.Ioo (0:ℝ) 1 ∧ vhtRHS1D (M.rates t) (M.θ t) = 0 := by
  have h := Papers.ElectrocatalysisHER_OER.HER.vht_existsUnique_ness_and_exp_convergence
    (M.rates t) (M.rates_pos t).inward
  exact ⟨h.2.1,h.2.2.1⟩

theorem y_pos (t : ℝ) : 0 < M.y t :=
  div_pos (mul_pos (by positivity) (M.steady t).1.1) (sub_pos.mpr (M.steady t).1.2)

private theorem odds (t : ℝ) :
    M.θ t = M.y t / ((exp t)^2+M.y t) ∧
    1-M.θ t = (exp t)^2 / ((exp t)^2+M.y t) := by
  have hy := M.y_pos t
  have hh := sub_pos.mpr (M.steady t).1.2
  constructor <;> apply (eq_div_iff (by positivity)).mpr <;> unfold y <;> field_simp <;> ring

theorem balance (t : ℝ) :
    (M.p-M.q*M.y t)*((exp t)^2+M.y t) = 2*M.τ*exp t*((M.y t)^2-1) := by
  have hy := M.y_pos t
  have h := (M.steady t).2
  unfold vhtRHS1D at h
  rw [(M.odds t).2, (M.odds t).1] at h
  simp only [rates] at h
  field_simp at h
  rw [mul_zero, mul_eq_zero] at h
  replace h := h.resolve_left (exp_pos t).ne'
  unfold p q
  linarith only [h]

theorem current (t : ℝ) :
    M.J t = exp t * (M.r+M.s*M.y t) / ((exp t)^2+M.y t) := by
  have hy := M.y_pos t
  unfold J vhtSteadyCurrent
  rw [rates_eq]
  change vhtCurrent (M.rates t) (M.θ t) = _
  simp [vhtCurrent, vhtFlux, vhtForward, vhtReverse, vhtLift, rates, r, s]
  rw [(M.odds t).2, (M.odds t).1]
  field_simp
  ring

theorem q_pos : 0 < M.q := add_pos (mul_pos M.ha (exp_pos _)) (exp_pos _)
theorem vu : M.v < M.u := exp_lt_exp.mpr (by linarith [M.hw])

theorem asymmetric_range (ha : 1 < M.a) (t : ℝ) :
    1 < M.y t ∧ M.y t < M.p/M.q := by
  have hp : M.q < M.p := by unfold q p; nlinarith [M.vu]
  have hy := M.y_pos t
  have ht := M.ht
  have eq := M.balance t
  have h : 1 < M.y t := by
    by_contra! hh
    have h1 : 0 < M.p-M.q*M.y t := by nlinarith [M.q_pos]
    have h2 : (M.y t)^2-1 ≤ 0 := by nlinarith
    exact (mul_pos h1 (by positivity)).not_ge
      (eq.trans_le (mul_nonpos_of_nonneg_of_nonpos (by positivity) h2))
  refine ⟨h, (lt_div_iff₀ M.q_pos).mpr ?_⟩
  have h1 : 0 < (M.y t)^2 - 1 := by nlinarith
  have h2 : 0 < M.p-M.q*M.y t :=
    pos_of_mul_pos_left (eq.symm ▸ (show 0 < 2*M.τ*exp t*((M.y t)^2-1) by positivity))
      (by positivity : 0 ≤ (exp t)^2+M.y t)
  linarith

theorem y_diff (t : ℝ) : DifferentiableAt ℝ M.y t := by
  let A := fun z => (M.rates z).kV + (M.rates z).kmH
  let B := fun z => (M.rates z).kmV + (M.rates z).kH
  let C := fun z => A z + 2*(M.rates z).kmT
  let D := fun z => B z + 2*(M.rates z).kT
  let Δ := fun z => (B z - A z)^2 + 4*C z*D z
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := M.rates_pos t
  have hA : 0 < A t := add_pos h₁ h₄
  have hB : 0 < B t := add_pos h₂ h₃
  have hC : 0 < C t := by unfold C; positivity
  have hD : 0 < D t := by unfold D; positivity
  have hΔ : 0 < Δ t := by unfold Δ; positivity
  have den : 0 < 2*C t + (B t-A t) + sqrt (Δ t) := by
    unfold C; linarith [Real.sqrt_nonneg (Δ t)]
  have dA : DifferentiableAt ℝ A t := by unfold A rates; dsimp; fun_prop (disch := positivity)
  have dB : DifferentiableAt ℝ B t := by unfold B rates; dsimp; fun_prop
  have dC : DifferentiableAt ℝ C t := by unfold C rates; dsimp; fun_prop (disch := positivity)
  have dD : DifferentiableAt ℝ D t := by unfold D rates; dsimp; fun_prop
  have dΔ : DifferentiableAt ℝ Δ t := by unfold Δ; fun_prop
  have dθ : DifferentiableAt ℝ M.θ t :=
    (dC.const_mul 2).div (((dC.const_mul 2).add (dB.sub dA)).add
      (dΔ.sqrt hΔ.ne')) den.ne'
  exact (((Real.differentiableAt_exp).pow 2).mul dθ).div (dθ.const_sub 1)
    (sub_pos.mpr (M.steady t).1.2).ne'

private theorem balance_deriv (t : ℝ) {d : ℝ} (hd : HasDerivAt M.y d t) :
    d*(M.q*((exp t)^2+M.y t) + 2*(2*M.τ*exp t)*M.y t - (M.p-M.q*M.y t)) =
      (M.p-M.q*M.y t)*((exp t)^2-M.y t) := by
  have dx := Real.hasDerivAt_exp t
  have dl := ((hd.const_mul M.q).const_sub M.p).mul ((dx.pow 2).add hd)
  have dr := (dx.const_mul (2*M.τ)).mul ((hd.pow 2).sub_const 1)
  have e : (fun z => (M.p - M.q*M.y z)*((exp z)^2+M.y z)) =
      (fun z => 2*M.τ*exp z*((M.y z)^2-1)) := funext M.balance
  have eq := (dl.congr_of_eventuallyEq (Filter.Eventually.of_forall
    (fun z => congrFun e.symm z))).unique dr
  norm_num at eq
  linarith only [eq, M.balance t]

private theorem sensitivity {X Y C Q T d : ℝ} (hx : 0 < X) (hy : 0 < Y)
    (hc : 0 < C) (hq : 0 < Q) (ht : 0 < T)
    (hb : C*(X+Y) = T*(Y^2-1))
    (hd : d*(Q*(X+Y)+2*T*Y-C) = C*(X-Y)) :
    |d| < Y ∧ |d| *(Q*(X+Y)+C) < C*(X+Y) := by
  have hcy : C < T*Y := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ X+Y by positivity)
    nlinarith [mul_pos (mul_pos ht hy) hx]
  have hq' : 0 < Q*(X+Y) := by positivity
  have hk : 0 < Q*(X+Y)+2*T*Y-C := by linarith
  have hs : |d| *(Q*(X+Y)+2*T*Y-C) < C*(X+Y) := by
    rw [← abs_of_pos hk, ← abs_mul, hd, abs_mul, abs_of_pos hc]
    exact mul_lt_mul_of_pos_left (abs_lt.mpr ⟨by linarith, by linarith⟩) hc
  constructor
  · apply lt_of_mul_lt_mul_right _ hk.le
    apply hs.trans
    rw [hb]
    nlinarith [mul_pos hy (show 0 < Q*(X+Y)+T*Y-C by linarith)]
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg d)) hs

private theorem bounds (ha : 1 < M.a) (t : ℝ) :
    |deriv M.y t| < M.y t ∧
    |deriv M.y t| * (M.q*((exp t)^2+M.y t)+(M.p-M.q*M.y t)) <
      (M.p-M.q*M.y t)*((exp t)^2+M.y t) := by
  have hc := (lt_div_iff₀ M.q_pos).mp (M.asymmetric_range ha t).2
  have := M.ht
  exact sensitivity (by positivity) (M.y_pos t) (by linarith) M.q_pos
    (by positivity) (M.balance t) (M.balance_deriv t (M.y_diff t).hasDerivAt)

theorem log_odds_derivative (ha : 1 < M.a) (t : ℝ) :
    |deriv (fun z => log (M.y z)) t| < 1 := by
  have hy := M.y_pos t
  rw [((M.y_diff t).hasDerivAt.log hy.ne').deriv, abs_div, abs_of_pos hy,
    div_lt_iff₀ hy, one_mul]
  exact (M.bounds ha t).1

private theorem numerator (ha : 1 < M.a) (t : ℝ) :
    0 < M.p-M.q*M.y t ∧ M.p-M.q*M.y t < M.r+M.s*M.y t := by
  obtain ⟨hy,hq⟩ := M.asymmetric_range ha t
  constructor
  · linarith [(lt_div_iff₀ M.q_pos).mp hq]
  · unfold p q r s
    nlinarith [M.vu, mul_lt_mul_of_pos_left hy (show 0 < M.u from exp_pos _)]

theorem current_pos (ha : 1 < M.a) (t : ℝ) : 0 < M.J t := by
  rw [current]
  have h := M.numerator ha t
  have hn := h.1.trans h.2
  have hy := M.y_pos t
  positivity

private theorem log_estimate {X Y C Q N S d : ℝ} (hx : 0 < X) (hy : 0 < Y)
    (hc : 0 < C) (hn : C < N) (hs : |S| ≤ Q)
    (hb : |d| * (Q*(X+Y)+C) < C*(X+Y)) :
    |1 + S*d/N - (2*X+d)/(X+Y)| ≤ 2 := by
  have hD : 0 < X+Y := by positivity
  have hN := hc.trans hn
  have h₁ : |(Y-X)/(X+Y)| ≤ 1 := by
    rw [abs_div, abs_of_pos hD, div_le_iff₀ hD, one_mul]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h₂ : |S*d/N| + |d/(X+Y)| ≤ 1 := by
    rw [abs_div, abs_mul, abs_div, abs_of_pos hD, abs_of_pos hN]
    have h : |S| * |d| / N ≤ Q * |d| / C :=
      div_le_div₀ (mul_nonneg ((abs_nonneg _).trans hs) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hs (abs_nonneg _)) hc hn.le
    apply le_trans (add_le_add_left h _)
    field_simp
    linarith
  rw [show 1 + S*d/N - (2*X+d)/(X+Y) =
    (Y-X)/(X+Y) + (S*d/N - d/(X+Y)) by field_simp; ring]
  exact (abs_add_le _ _).trans (by linarith [abs_sub (S*d/N) (d/(X+Y))])

theorem log_current_t (ha : 1 < M.a) (t : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun z => log (M.J z)) d t ∧ |d| ≤ 2 := by
  have hn (z : ℝ) := (M.numerator ha z).1.trans (M.numerator ha z).2
  have hD (z : ℝ) : 0 < (exp z)^2+M.y z := add_pos (by positivity) (M.y_pos z)
  have h (z : ℝ) : log (M.J z) =
      z + log (M.r+M.s*M.y z) - log ((exp z)^2+M.y z) := by
    rw [current, log_div (mul_pos (exp_pos _) (hn z)).ne' (hD z).ne',
      log_mul (exp_pos _).ne' (hn z).ne', log_exp]
  simp_rw [h]
  have dy := (M.y_diff t).hasDerivAt
  have dN := ((dy.const_mul M.s).const_add M.r).log (hn t).ne'
  have dD := (((Real.hasDerivAt_exp t).pow 2).add dy).log (hD t).ne'
  refine ⟨_, ((hasDerivAt_id' t).add dN).sub dD, ?_⟩
  have hs : |M.s| ≤ M.q := by
    unfold s q
    rw [abs_le]
    constructor <;> linarith [show 0 < M.u from exp_pos _,
      mul_pos M.ha (show 0 < M.v from exp_pos _)]
  have hb := log_estimate (by positivity : 0 < (exp t)^2) (M.y_pos t)
    (M.numerator ha t).1 (M.numerator ha t).2 hs (M.bounds ha t).2
  norm_num
  convert hb using 2; ring

/-- The true steady reduction current at adsorption free energy g. -/
def activity (β g : ℝ) := M.J (β*g/2)

theorem symmetric_odds (ha : M.a = 1) (t : ℝ) : M.y t = 1 := by
  have hp : M.p = M.q := by unfold p q; rw [ha]; ring
  have he := M.balance t
  rw [hp] at he
  have h : (M.y t-1)*(M.q*((exp t)^2+M.y t)+2*M.τ*exp t*(M.y t+1)) = 0 := by
    linarith only [he]
  have := M.y_pos t
  have := M.q_pos
  have := M.ht
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by positivity))

theorem symmetric_closed (ha : M.a = 1) (β g : ℝ) :
    M.activity β g = 2*sinh M.w / cosh (β*g/2) := by
  unfold activity
  rw [current, symmetric_odds M ha]
  unfold r s u v
  rw [ha, sinh_eq, cosh_eq, exp_neg (β*g/2)]
  field_simp
  ring

theorem activity_iff (ha : M.a = 1) {β : ℝ} (hb : 0 < β) (A B : ℝ) :
    M.activity β B < M.activity β A ↔ |A| < |B| := by
  rw [symmetric_closed M ha, symmetric_closed M ha,
    div_lt_div_iff₀ (cosh_pos _) (cosh_pos _),
    mul_lt_mul_iff_right₀ (mul_pos (by norm_num) (sinh_pos_iff.mpr M.hw)),
    cosh_lt_cosh, abs_div, abs_div, abs_mul, abs_mul, abs_of_pos hb,
    div_lt_div_iff_of_pos_right (by positivity), mul_lt_mul_iff_right₀ hb]

theorem symmetric_product (ha : M.a = 1) {β : ℝ} (hb : 0 < β)
    (A B : ℝ) {e f : ℝ} (he : 0 ≤ e) (hf : 0 ≤ f) :
    (∀ a : ℝ, |a| ≤ e → ∀ b : ℝ, |b| ≤ f →
      M.activity β (B+b) < M.activity β (A+a)) ↔ |A| + e < |B| - f := by
  simp_rw [activity_iff M ha hb]
  constructor
  · intro h
    have hB : f < |B| := by
      by_contra! h'
      have hh := h 0 (by simpa) (-B) (by simpa using h')
      simp at hh
      exact (abs_nonneg A).not_gt hh
    obtain ⟨a,ha',hA⟩ : ∃ a : ℝ, |a| ≤ e ∧ |A+a| = |A| + e := by
      rcases le_total 0 A with h | h
      · exact ⟨e, (abs_of_nonneg he).le, by rw [abs_of_nonneg h, abs_of_nonneg (by linarith : 0 ≤ A+e)]⟩
      · exact ⟨-e, by simp [abs_of_nonneg he], by
          rw [abs_of_nonpos h, abs_of_nonpos (by linarith : A + -e ≤ 0)]; ring⟩
    rw [← hA]
    rcases le_total 0 B with h' | h'
    · rw [abs_of_nonneg h'] at hB ⊢
      have hh := h a ha' (-f) (by simp [abs_of_nonneg hf])
      rw [abs_of_nonneg (by linarith : 0 ≤ B + -f)] at hh
      linarith
    · rw [abs_of_nonpos h'] at hB ⊢
      have hh := h a ha' f (abs_of_nonneg hf).le
      rw [abs_of_nonpos (by linarith : B+f ≤ 0)] at hh
      linarith
  · intro h a ha' b hb'
    have h₁ := abs_sub (B+b) b
    rw [add_sub_cancel_right] at h₁
    linarith [abs_add_le A a]

theorem symmetric_shared (ha : M.a = 1) {β : ℝ} (hb : 0 < β)
    (A B : ℝ) {e : ℝ} (he : 0 ≤ e) :
    (∀ d : ℝ, |d| ≤ e → M.activity β (B+d) < M.activity β (A+d)) ↔
    2*|B-A| * e < B^2-A^2 := by
  simp_rw [activity_iff M ha hb, ← sq_lt_sq]
  constructor
  · intro h
    rcases le_total A B with h' | h'
    · rw [abs_of_nonneg (sub_nonneg.mpr h')]
      linarith [h (-e) (by simp [abs_of_nonneg he])]
    · rw [abs_of_nonpos (sub_nonpos.mpr h')]
      linarith [h e (abs_of_nonneg he).le]
  · intro h d hd
    have hh := neg_le_abs ((B-A)*d)
    rw [abs_mul] at hh
    linarith [mul_le_mul_of_nonneg_left hd (abs_nonneg (B-A))]

/-- Exchange the Volmer and Heyrovsky roles, reflecting the adsorption descriptor
    and measuring time in units of the new Heyrovsky prefactor. -/
def flip : Model :=
  ⟨1/M.a, M.τ/M.a, M.w, by have := M.ha; positivity, div_pos M.ht M.ha, M.hw⟩

private theorem flip_gt (ha : M.a < 1) : 1 < M.flip.a :=
  (lt_div_iff₀ M.ha).mpr (by simpa)

theorem flip_cover (t : ℝ) : M.flip.θ (-t) = 1-M.θ t := by
  have h := Papers.ElectrocatalysisHER_OER.HER.vht_existsUnique_ness_and_exp_convergence
    (M.flip.rates (-t)) (M.flip.rates_pos (-t)).inward
  obtain ⟨⟨l,r'⟩,hz⟩ := M.steady t
  symm
  apply h.2.2.2.1
  · exact ⟨by linarith, by linarith⟩
  · rw [show vhtRHS1D (M.flip.rates (-t)) (1-M.θ t) =
        -vhtRHS1D (M.rates t) (M.θ t) / M.a by
          have := M.ha
          simp only [vhtRHS1D, rates, flip, u, v, exp_neg t]
          field_simp
          ring, hz]
    simp

theorem flip_odds (t : ℝ) : M.flip.y (-t) = (M.y t)⁻¹ := by
  unfold y
  rw [flip_cover, exp_neg, sub_sub_cancel, inv_div]
  ring

theorem flip_current (t : ℝ) : M.J t = M.a * M.flip.J (-t) := by
  have eq (N : Model) (z : ℝ) : N.J z = vhtCurrent (N.rates z) (N.θ z) := by
    unfold J vhtSteadyCurrent
    rw [rates_eq]; rfl
  rw [eq, eq, flip_cover]
  have := M.ha
  simp [vhtCurrent, vhtFlux, vhtForward, vhtReverse, vhtLift, rates, flip, u, v, exp_neg t]
  field_simp
  ring

theorem reverse_range (ha : M.a < 1) (t : ℝ) :
    M.p/M.q < M.y t ∧ M.y t < 1 := by
  obtain ⟨h₁,h₂⟩ := M.flip.asymmetric_range (M.flip_gt ha) (-t)
  rw [flip_odds] at h₁ h₂
  have hy := M.y_pos t
  rw [← one_div, lt_div_iff₀ hy, one_mul] at h₁
  rw [← one_div, div_lt_div_iff₀ hy M.flip.q_pos] at h₂
  refine ⟨(div_lt_iff₀ M.q_pos).mpr ?_,h₁⟩
  have hh := mul_lt_mul_of_pos_left h₂ M.ha
  have := M.ha
  unfold p q
  simp only [flip, p, q, u, v] at hh
  field_simp at hh
  unfold u v
  linarith only [hh]

theorem log_odds_all (t : ℝ) : |deriv (fun z => log (M.y z)) t| < 1 := by
  rcases lt_trichotomy M.a 1 with ha | ha | ha
  · have h := M.flip.log_odds_derivative (M.flip_gt ha) (-t)
    have hd := ((M.flip.y_diff (-t)).hasDerivAt.log (M.flip.y_pos (-t)).ne')
    rw [hd.deriv] at h
    have eq (z : ℝ) : log (M.y z) = -log (M.flip.y (-z)) := by rw [flip_odds, log_inv, neg_neg]
    simp_rw [eq]
    have he := (hd.comp t (hasDerivAt_id' t).neg).neg
    simp only [Function.comp_def, mul_neg, mul_one, neg_neg] at he
    erw [he.deriv]
    exact h
  · simp [M.symmetric_odds ha]
  · exact M.log_odds_derivative ha t

theorem log_current_all (t : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun z => log (M.J z)) d t ∧ |d| ≤ 2 := by
  rcases lt_trichotomy M.a 1 with ha | ha | ha
  · have he (z : ℝ) : log (M.J z) = log M.a + log (M.flip.J (-z)) := by
      rw [flip_current, log_mul M.ha.ne' (M.flip.current_pos (M.flip_gt ha) (-z)).ne']
    obtain ⟨d,hd,h⟩ := M.flip.log_current_t (M.flip_gt ha) (-t)
    simp_rw [he]
    refine ⟨_, (hd.comp t (hasDerivAt_id' t).neg).const_add (log M.a), ?_⟩
    simpa using h
  · have hs := sinh_pos_iff.mpr M.hw
    have eq (z : ℝ) : log (M.J z) = log (2*sinh M.w) - log (cosh z) := by
      have hh := M.symmetric_closed ha 2 z
      rw [activity, show 2*z/2 = z by ring] at hh
      rw [hh, log_div (by positivity) (cosh_pos _).ne']
    simp_rw [eq]
    refine ⟨_, ((Real.hasDerivAt_cosh t).log (cosh_pos t).ne').const_sub _, ?_⟩
    rw [abs_neg, abs_div, abs_of_pos (cosh_pos t), div_le_iff₀ (cosh_pos t)]
    rw [abs_le, sinh_eq, cosh_eq]
    constructor <;> linarith [exp_pos t, exp_pos (-t)]
  · exact M.log_current_t ha t

theorem log_current_global {β : ℝ} (hb : 0 < β) (g : ℝ) :
    DifferentiableAt ℝ (fun z => log (M.activity β z)/β) g ∧
    |deriv (fun z => log (M.activity β z)/β) g| ≤ 1 := by
  obtain ⟨d,hd,h⟩ := M.log_current_all (β*g/2)
  have dx := ((hasDerivAt_id' g).const_mul β).div_const 2
  have hj : HasDerivAt (fun z => log (M.activity β z)/β) (d/2) g := by
    convert (hd.comp g dx).div_const β using 1
    · rfl
    field_simp
  rw [hj.deriv, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact ⟨hj.differentiableAt, by linarith⟩

/-- Relative activation energies referred to the Heyrovsky barrier. Equal
    attempt frequencies set the time unit, and η is positive cathodic drive. -/
def arrhenius {β η : ℝ} (hb : 0 < β) (he : 0 < η) (EV ET : ℝ) : Model where
  a := exp (-β*EV)
  τ := exp (-β*ET)
  w := β*η/2
  ha := exp_pos _
  ht := exp_pos _
  hw := by positivity

theorem symmetric_arrhenius {β η : ℝ} (hb : 0 < β) (he : 0 < η) (ET g : ℝ) :
    (arrhenius hb he 0 ET).activity β g = 2*sinh (β*η/2) / cosh (β*g/2) :=
  (arrhenius hb he 0 ET).symmetric_closed (by simp [arrhenius]) β g

end Model
end
end Conjectures.MLIPFaithfulness.HER
