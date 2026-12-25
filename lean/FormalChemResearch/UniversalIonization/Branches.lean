module

public import FormalChemResearch.UniversalIonization.Density
public import FormalChemResearch.UniversalIonization.Far
public import FormalChemResearch.UniversalIonization.Comparison
public import FormalChemResearch.UniversalIonization.Estimates

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace UniversalIonization

def radius (x : ℝ) := 2/x^5

/-- The analytic inequalities required from the radial distribution.
This predicate contains no spectral existence or critical-number assertion. -/
structure RadialEstimates (x N : ℝ) (m : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ N
  lieb : N ≤ 2*x^42
  cont : Continuous m
  mono : Monotone m
  zero : m 0 = 0
  attraction : ∀ a, 0 < a → m a ≤ 4*x^56*a
  exterior : ∀ a, 0 < a → N-x^42 ≤ m (5*a)-x^42 + 1 + 2*max (x^42-m a) 0 +
    6*N*(1/(4*x^35))/a + 14*Real.sqrt (a*(8*x^77)) + Real.sqrt (7*N/a)
  hollow : ∀ a, 0 < a → m a = x^42 → ∀ w, 0 < w → w ≤ a/2 →
    Nonempty (HollowTrial m N (x^42) (8*x^77) a w)
  fill : ∀ u, 0 < u → u ≤ radius x → m (2*u) ≤ x^42 → Nonempty (FilledTrial m N x u)

variable {x N : ℝ} {m : ℝ → ℝ}

theorem far_deficit (hx : 50 ≤ x^3) (h : RadialEstimates x N m)
    (hf : m (5*radius x) < x^42) : x^42 - m (radius x) ≤ 50*x^36 := by
  have h1 := (large_scale hx).1
  have hp : 0 < x := by linarith
  have hr : 0 < radius x := by unfold radius; positivity
  have hle' (u : ℝ) (hu : u ≤ 5*radius x) : m u ≤ x^42 := (h.mono hu).trans hf.le
  have start := prepend h.mono (hle' (radius x) (by linarith))
    (show 0 < 2*radius x/3 by positivity) (by linarith) (empty_test m _ _)
  rw [zero_add] at start
  have step (u s : ℝ) (hu : 0 < u) (hle : u ≤ radius x) (hs : LayerTest m (x^42) u s) :
      LayerTest m (x^42) (19/20*u) (s + (x^42-m u)^2*(20/(19*u)-1/u)) := by
    rw [show 20/(19*u) = 1/(19/20*u) by ring]
    exact prepend h.mono (hle' u (by linarith)) (by positivity) (by linarith) hs
  have cap (u : ℝ) (hu : 0 < u) (hle : u ≤ radius x) :
      0 ≤ x^42 - m u ∧ x^42 - m u ≤ x^42 := by
    have h0 := h.mono hu.le
    rw [h.zero] at h0
    exact ⟨sub_nonneg.mpr ((h.mono (by linarith : u ≤ 5*radius x)).trans hf.le),
      sub_le_self _ h0⟩
  apply far_tail hr (by positivity)
  rw [show radius x * x^36 = 2*x^31 by unfold radius; field_simp]
  refine tower cap ?_ step (by positivity) (by linarith) start
  intro u s hu hle hs
  exact (mul_le_mul_of_nonneg_right (filled_cost h.nonneg h.lieb hu
    (h.fill u hu hle (hle' _ (by linarith))).some hs) (by positivity)).trans
    (far_cost h1 hx hu hle (cap u hu hle).1)

theorem excess_of_radial_estimates (hx : 50 ≤ x^3) (h : RadialEstimates x N m) :
    N ≤ x^42 + 160*x^36 := by
  have h1 := (large_scale hx).1
  have hp : 0 < x := by linarith
  have hr : 0 < radius x := by unfold radius; positivity
  by_cases hnear : x^42 ≤ m (5*radius x)
  · obtain ⟨a, ⟨ha0, ha5⟩, he⟩ := intermediate_value_Icc
      (show (0 : ℝ) ≤ 5*radius x by positivity) h.cont.continuousOn
      (show x^42 ∈ Set.Icc (m 0) (m (5*radius x)) from
        ⟨by rw [h.zero]; positivity, hnear⟩)
    have ha : 0 < a := ha0.lt_of_ne fun e => by
      rw [← e, h.zero] at he
      exact (pow_pos hp 42).ne he
    have hal : 1 ≤ 4*x^14*a := by
      apply le_of_mul_le_mul_left _ (pow_pos hp 42)
      linarith only [h.attraction a ha, he]
    have hext := h.exterior a ha
    rw [he, sub_self, max_self] at hext
    have hv := near_cost hx h.nonneg h.lieb ha hal ha5 (fun w hw hwa =>
      near_estimate h.mono ha (by positivity) he hw hwa (h.hollow a ha he w hw hwa).some)
    have hb : N-x^42 ≤ m (5*a)-x^42 + 126*x^36 := by
      linarith only [hext, exterior_errors hx h.lieb ha hal, field_error hp ha5]
    linarith only [near_bound (by positivity) hv hb]
  · have hf := lt_of_not_ge hnear
    have hd := far_deficit hx h hf
    have hal : 1 ≤ 4*x^14*radius x := by
      rw [radius, ← mul_div_assoc, le_div_iff₀ (by positivity : 0 < x^5)]
      linarith only [pow_le_pow_right₀ h1 (by decide : 5 ≤ 14), pow_pos hp 14]
    have hext := h.exterior _ hr
    rw [max_eq_left (sub_nonneg.mpr ((h.mono (by linarith : radius x ≤ 5*radius x)).trans
      hf.le))] at hext
    have hs : Real.sqrt (radius x*(8*x^77)) ≤ 4*x^36 := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, le_of_eq ?_⟩
      unfold radius
      field_simp
      ring
    linarith only [hext, hf, hd, exterior_errors hx h.lieb hr hal, hs, pow_pos hp 36]

open MeasureTheory
open FormalChem.QuantumChemistry.VirialTheorem (Space) in
theorem estimates_of_density {ρ : Space → ℝ} (hi : Integrable ρ) (hρ : 0 ≤ᵐ[volume] ρ)
    (hv : Integrable (fun y => ρ y/‖y‖)) (hx : 0 < x)
    (hn : 0 ≤ N) (hN : N ≤ 2*x^42) {D : ℝ} (hd : 0 ≤ D)
    (shell : x^42/3*(∫ y, ρ y/‖y‖)+D ≤ 8/9*(11449/10000)*(x^42)^2*N^(1/3 : ℝ))
    (exterior : ∀ a, 0 < a → N-x^42 ≤ cumulative ρ (5*a)-x^42 + 1 +
      2*max (x^42-cumulative ρ a) 0 + 6*N*(1/(4*x^35))/a +
      14*Real.sqrt (a*(8*x^77)) + Real.sqrt (7*N/a))
    (hollow : ∀ a, 0 < a → cumulative ρ a = x^42 → ∀ w, 0 < w → w ≤ a/2 →
      Nonempty (HollowTrial (cumulative ρ) N (x^42) (8*x^77) a w))
    (fill : ∀ u, 0 < u → u ≤ radius x → cumulative ρ (2*u) ≤ x^42 →
      Nonempty (FilledTrial (cumulative ρ) N x u)) :
    RadialEstimates x N (cumulative ρ) := by
  refine ⟨hn, hN, cumulative_continuous hi, cumulative_mono hi hρ,
    cumulative_zero ρ, ?_, exterior, hollow, fill⟩
  intro a ha
  refine (cumulative_attraction hi hρ hv ha).trans ?_
  rw [mul_comm a]
  exact mul_le_mul_of_nonneg_right (nuclear_bound hx hn hN hd shell) ha.le

end UniversalIonization
