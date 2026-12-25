module

public import FormalChemResearch.MullerQ2Atomic.Endpoints
public import FormalChemResearch.MullerQ2Atomic.Localization

@[expose] public section
noncomputable section
namespace FormalChemResearch.MullerQ2Atomic

def common (Z : ℝ) := -2 * Z^2 + 2455271/279936 * Z

/-- Scalar form data in units of Ha. r = Z √δ. The forms are tested
against arbitrary multiples of their resolvent vectors. -/
structure Localized (Z E : ℝ) (m : Modes) where
  r : ℝ
  rpos : 0 ≤ r
  defect : Defect Z r
  hf : ℝ
  virtualCost : ℝ
  exchange : ℝ
  singlesCost : ℝ
  coupling : ℝ
  virtualForm : ∀ s : ℝ, 0 ≤ virtualCost - 2*s*exchange - s^2*m.virtual
  singlesForm : ∀ s : ℝ, 0 ≤ 2*singlesCost + 4*s*coupling - s^2*m.singles
  projection : ℝ
  direct : ℝ
  mixed : ℝ
  pureLoss : ℝ
  diagonal : ℝ
  exchangeLoss : ℝ
  projection_le : projection ≤ 400 * (r^2/Z)^2
  direct_le : direct ≤ 4*14*15*r^2
  mixed_le : mixed ≤ (2*19*4 + 3*43)*r^2
  pure_le : pureLoss ≤ 2*4*8*r^2
  diagonal_le : diagonal ≤ 17*60*r^2
  exchange_le : exchangeLoss ≤ 2*8*19*r^2
  rounding : hf + virtualCost - 2*exchange - projection -
    (direct + 2*mixed + pureLoss)/Z ≤ E
  expansion : common Z + 2*singlesCost + 4*coupling -
    (2*diagonal + exchangeLoss)/Z ≤ hf

variable {Z E : ℝ} {m : Modes}

theorem Localized.small (l : Localized Z E m) (hz : 1000000 ≤ Z) :
    l.r^2 ≤ 1100^2 ∧ l.r^2/Z ≤ 2 := by
  have z : 0 < Z := by linarith
  have a := mul_le_mul_of_nonneg_right (show 192/Z ≤ 1 by
    rw [div_le_iff₀ z]; linarith) (sq_nonneg l.r)
  have r : l.r ≤ 1100 := by nlinarith [l.defect.pre l.rpos z]
  have b := pow_le_pow_left₀ l.rpos r 2
  exact ⟨b, (div_le_iff₀ z).2 (by linarith)⟩

theorem Localized.virtual_bound (l : Localized Z E m) (hz : 1000000 ≤ Z) :
    l.hf + m.virtual - 2266*l.r^2/Z ≤ E := by
  have z : 0 < Z := by linarith
  have p : l.projection ≤ 800*l.r^2/Z := by
    refine l.projection_le.trans ?_
    have a := mul_le_mul_of_nonneg_right (l.small hz).2
      (show 0 ≤ l.r^2/Z by positivity)
    rw [mul_div_assoc]
    nlinarith
  have d := div_le_div_of_nonneg_right
    (show l.direct + 2*l.mixed + l.pureLoss ≤ 1466*l.r^2 by
      linarith [l.direct_le,l.mixed_le,l.pure_le]) z.le
  simp only [div_eq_mul_inv] at d p ⊢
  have b := l.rounding
  simp only [div_eq_mul_inv] at b
  linarith [l.virtualForm 1]

theorem Localized.singles_bound (l : Localized Z E m) (hz : 1000000 ≤ Z) :
    common Z + m.singles - 2344*l.r^2/Z ≤ l.hf := by
  have d := div_le_div_of_nonneg_right
    (show 2*l.diagonal + l.exchangeLoss ≤ 2344*l.r^2 by
      linarith [l.diagonal_le,l.exchange_le]) (by linarith : 0 ≤ Z)
  linarith [l.expansion,l.singlesForm 1]

theorem Localized.lower (l : Localized Z E m) (h : Regions m) (hz : 1000000 ≤ Z) :
    common Z + lowerOffset - 6050000000/Z ≤ E := by
  have d := div_le_div_of_nonneg_right
    (show 4610*l.r^2 ≤ 6050000000 by linarith [(l.small hz).1]) (by linarith : 0 ≤ Z)
  have a := l.virtual_bound hz
  have b := l.singles_bound hz
  simp only [div_eq_mul_inv] at a b d ⊢
  linarith [h.offset]

/-- Exact Rayleigh correction after subtraction of the common polynomial. -/
def quotient (Z W : ℝ) (x : Excitations) :=
  (x.a₁ + x.a₂ + (W - 2455271/279936*x.normSq)/Z) / (1 + x.normSq/Z^2)

theorem exact_remainder {x : Excitations} (h : Hylleraas x) (hn : 0 ≤ x.normSq)
    {W : ℝ} (hw : W ≤ 189*x.normSq + 18*x.cost) (hz : 1000000 ≤ Z) :
    quotient Z W x ≤ upperOffset + 37002/Z := by
  have z : 0 < Z := by linarith
  obtain ⟨ha,hb,hc⟩ := h.bounds
  have a : W - 2455271/279936*x.normSq + 15.906*x.normSq ≤ 37002 := by
    linarith
  have b : x.normSq/Z^2 ≤ x.normSq/Z :=
    div_le_div_of_nonneg_left hn z (by nlinarith)
  have c : -15.906 ≤ upperOffset + 37002/Z := by
    have : -15.906 ≤ upperOffset := by norm_num [upperOffset]
    exact this.trans (le_add_of_nonneg_right (by positivity))
  unfold quotient
  rw [div_le_iff₀ (by positivity : 0 < 1 + x.normSq/Z^2), mul_add, mul_one]
  have e := mul_le_mul_of_nonneg_right c (show 0 ≤ x.normSq/Z^2 by positivity)
  have f := div_le_div_of_nonneg_right a z.le
  rw [add_div, mul_div_assoc] at f
  linarith

structure NeonContinuumModel (Z : ℝ) where
  density : Spectrum
  exactStates : Spectrum
  modes : Modes
  trialData : Excitations
  average : density.State → ℝ
  averaging : ∀ γ, average γ ≤ density.energy γ
  localize : ∀ γ, average γ ≤ common Z → Localized Z (average γ) modes
  norm_nonneg : 0 ≤ trialData.normSq
  W : ℝ
  kinetic : Fin 10 → ℝ
  interactions : Fin 10 → Fin 10 → ℝ
  shifted : (∑ i, kinetic i)/4 - 8*trialData.normSq ≤ trialData.cost
  diagonal : ∀ i, interactions i i = 0
  coulomb : ∀ i j, i ≠ j → interactions i j ≤ trialData.normSq + (kinetic i + kinetic j)/2
  pair : W = (∑ i, ∑ j, interactions i j)/2
  trial : exactStates.State
  rayleigh : exactStates.energy trial = common Z + quotient Z W trialData

theorem neon_envelope (M : NeonContinuumModel Z) (h : Regions M.modes)
    (k : Hylleraas M.trialData) (hz : 1000000 ≤ Z) :
    lowerOffset - upperOffset - 6050037002/Z ≤ M.density.bottom - M.exactStates.bottom := by
  have a : common Z + lowerOffset - 6050000000/Z ≤ M.density.bottom := by
    apply M.density.lower
    intro γ
    refine le_trans ?_ (M.averaging γ)
    by_cases b : M.average γ ≤ common Z
    · exact (M.localize γ b).lower h hz
    · have : lowerOffset ≤ 0 := by norm_num [lowerOffset, upperOffset, certified]
      linarith [show 0 ≤ 6050000000/Z from div_nonneg (by norm_num) (by linarith)]
  have b := M.exactStates.trial M.trial
  rw [M.rayleigh] at b
  have c := exact_remainder k M.norm_nonneg
    (M.pair.trans_le (ten_electron_pair_bound _ _ M.shifted M.diagonal M.coulomb)) hz
  simp only [div_eq_mul_inv] at a b c ⊢
  linarith

theorem muller_q2_neon_continuum_asymptotic (M : NeonContinuumModel Z) (h : Regions M.modes)
    (k : Hylleraas M.trialData) (hz : 933035176847 ≤ Z) :
    certified ≤ M.density.bottom - M.exactStates.bottom ∧
    6484/1000000 < M.density.bottom - M.exactStates.bottom ∧
    M.exactStates.bottom < M.density.bottom := by
  have r : 6050037002/Z ≤ certified := (div_le_iff₀ (by linarith : 0 < Z)).2
    (threshold_minimal.1.trans (mul_le_mul_of_nonneg_left hz (by linarith [certified_positive])))
  have e := neon_envelope M h k (by linarith)
  unfold lowerOffset at e
  constructor
  · linarith
  constructor <;> linarith [certified_positive]

theorem muller_q2_neon_continuum_disproof_nat (n : ℕ) (hn : 933035176847 ≤ n)
    (M : NeonContinuumModel n) (h : Regions M.modes) (k : Hylleraas M.trialData) :
    certified ≤ M.density.bottom - M.exactStates.bottom ∧ M.exactStates.bottom < M.density.bottom :=
  let v := muller_q2_neon_continuum_asymptotic M h k (by exact_mod_cast hn)
  ⟨v.1,v.2.2⟩

end FormalChemResearch.MullerQ2Atomic
