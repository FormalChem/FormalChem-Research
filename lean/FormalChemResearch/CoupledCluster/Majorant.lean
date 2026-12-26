module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster

structure Bounds where
  a : ℝ
  b : ℝ
  c : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  active : 0 < a + b + c

namespace Bounds
variable (B : Bounds)

def slope (x : ℝ) := B.a*x + B.b/2*x^2 + B.c/6*x^3
def potential (x : ℝ) := B.a/2*x^2 + B.b/6*x^3 + B.c/24*x^4
def phi (β x : ℝ) := β + B.potential x - x

theorem increasing : StrictMonoOn B.slope (Set.Ici 0) := by
  intro x hx y _ h
  change 0 ≤ x at hx
  have h₂ := pow_lt_pow_left₀ h hx (by decide : 2 ≠ 0)
  have h₃ := pow_lt_pow_left₀ h hx (by decide : 3 ≠ 0)
  have ha := B.ha
  have hb := B.hb
  have hc := B.hc
  have pos : 0 < B.a ∨ 0 < B.b ∨ 0 < B.c := by
    by_contra! hn
    linarith [B.active]
  unfold slope
  rcases pos with ha' | hb' | hc'
  · linarith [mul_lt_mul_of_pos_left h ha', mul_le_mul_of_nonneg_left h₂.le hb,
      mul_le_mul_of_nonneg_left h₃.le hc]
  · linarith [mul_le_mul_of_nonneg_left h.le ha, mul_lt_mul_of_pos_left h₂ hb',
      mul_le_mul_of_nonneg_left h₃.le hc]
  · linarith [mul_le_mul_of_nonneg_left h.le ha, mul_le_mul_of_nonneg_left h₂.le hb,
      mul_lt_mul_of_pos_left h₃ hc']

theorem critical : ∃! x, 0 < x ∧ B.slope x = 1 := by
  let R := 1 + 6 / (B.a + B.b + B.c)
  have hs := B.active
  have hR : 1 ≤ R := by unfold R; exact le_add_of_nonneg_right (by positivity)
  have h0 : 0 ≤ R := by linarith
  have h₂ : R ≤ R^2 := by nlinarith
  have h₃ : R ≤ R^3 := by nlinarith [mul_le_mul_of_nonneg_left h₂ h0]
  have he : 6 ≤ (B.a + B.b + B.c)*R := by
    rw [show R = 1 + 6 / (B.a + B.b + B.c) from rfl, mul_add, mul_div_cancel₀ _ hs.ne']
    linarith
  have hi : 1 ≤ B.slope R := by
    unfold slope
    linarith [mul_nonneg B.ha h0, mul_nonneg B.hb h0,
      mul_le_mul_of_nonneg_left h₂ B.hb, mul_le_mul_of_nonneg_left h₃ B.hc]
  have hz : B.slope 0 = 0 := by simp [slope]
  have cont : Continuous B.slope := by unfold slope; fun_prop
  obtain ⟨x, hx, eq⟩ := intermediate_value_Icc h0 cont.continuousOn
    (show (1 : ℝ) ∈ Set.Icc (B.slope 0) (B.slope R) from ⟨by linarith, hi⟩)
  refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, eq⟩, fun y hy =>
    B.increasing.injOn hy.1.le hx.1 (hy.2.trans eq.symm)⟩
  rintro rfl
  linarith

def radius := B.critical.exists.choose
def threshold := B.radius - B.potential B.radius

theorem minimum (β x : ℝ) (hx : 0 ≤ x) :
    β - B.threshold ≤ B.phi β x := by
  have hr : 0 < B.radius := B.critical.exists.choose_spec.1
  have hs : B.slope B.radius = 1 := B.critical.exists.choose_spec.2
  have ha := B.ha
  have hb := B.hb
  have hc := B.hc
  let t := B.radius
  have ht : 0 < t := hr
  have eq : B.phi β x - (β - B.threshold) =
      (x-t)^2 * (B.a/2 + B.b/6*(x+2*t) + B.c/24*(x^2+2*x*t+3*t^2)) := by
    unfold phi threshold potential
    unfold slope at hs
    dsimp [t]
    linear_combination (x - B.radius) * hs
  exact sub_nonneg.mp (eq.symm ▸ (by positivity : 0 ≤
    (x-t)^2 * (B.a/2 + B.b/6*(x+2*t) + B.c/24*(x^2+2*x*t+3*t^2))))

theorem quartic_threshold (β : ℝ) :
    B.phi β B.radius = β - B.threshold ∧
    (∀ x ≥ 0, β - B.threshold ≤ B.phi β x) ∧
    ((∃ x ≥ 0, B.phi β x < 0) ↔ β < B.threshold) ∧
    ((∃ x ≥ 0, B.phi β x ≤ 0) ↔ β ≤ B.threshold) := by
  have eq : B.phi β B.radius = β - B.threshold := by unfold phi threshold; ring
  have hr : 0 ≤ B.radius := B.critical.exists.choose_spec.1.le
  refine ⟨eq, B.minimum β, ⟨?_, fun h => ⟨_, hr, by linarith⟩⟩,
    ⟨?_, fun h => ⟨_, hr, by linarith⟩⟩⟩
  · rintro ⟨x, hx, h⟩
    linarith [B.minimum β x hx]
  · rintro ⟨x, hx, h⟩
    linarith [B.minimum β x hx]

end Bounds
end FormalChemResearch.CoupledCluster
