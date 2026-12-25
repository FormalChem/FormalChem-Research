module

public import FormalChemResearch.UniversalIonization.Near
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace UniversalIonization

open MeasureTheory Set

theorem tail_integral {a : ℝ} (ha : 0 < a) :
    Integrable (tail a) ∧ (∫ u, tail a u) = 1/a := by
  have ht : tail a = (Ici a).indicator (fun u : ℝ => u ^ (-2 : ℝ)) := by
    ext u
    by_cases hu : a ≤ u
    · simp only [tail, ite_eq_left hu, indicator_of_mem (mem_Ici.mpr hu)]
      rw [Real.rpow_neg (ha.le.trans hu), Real.rpow_two, one_div]
    · simp [tail, hu, Set.indicator]
  rw [ht, integrable_indicator_iff measurableSet_Ici, integral_indicator measurableSet_Ici,
    integral_Ici_eq_integral_Ioi, integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨integrableOn_Ioi_rpow_of_lt (by norm_num) ha, ?_⟩
  rw [integral_Ioi_rpow_of_lt (by norm_num) ha]
  norm_num [Real.rpow_neg ha.le, one_div]

def LayerTest (m : ℝ → ℝ) (z r v : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, Integrable g ∧ (∫ u, g u) = v ∧
    (∀ u, u < r → g u = 0) ∧ (∀ u, r ≤ u → g u ≤ (z-m u)^2/u^2)

theorem empty_test (m : ℝ → ℝ) (z r : ℝ) : LayerTest m z r 0 :=
  ⟨fun _ => 0, integrable_zero _ _ _, by simp, fun _ _ => rfl, fun _ _ => by positivity⟩

theorem prepend {m : ℝ → ℝ} {z r s v : ℝ} (hm : Monotone m) (hz : m r ≤ z)
    (hs : 0 < s) (hr : s ≤ r) (h : LayerTest m z r v) :
    LayerTest m z s (v + (z-m r)^2*(1/s-1/r)) := by
  obtain ⟨g, hg, hv, h0, hle⟩ := h
  obtain ⟨is, es⟩ := tail_integral hs
  obtain ⟨ir, er⟩ := tail_integral (hs.trans_le hr)
  have hi := (is.sub ir).const_mul ((z-m r)^2)
  refine ⟨fun u => g u + (z-m r)^2*(tail s u-tail r u), hg.add hi, ?_, ?_, ?_⟩
  · simp only [Pi.sub_apply] at hi
    rw [integral_add hg hi, integral_const_mul, integral_sub is ir, es, er, hv]
  · intro u hu
    simp [tail, h0 u (hu.trans_le hr), not_le.mpr hu, not_le.mpr (hu.trans_le hr)]
  · intro u hu
    by_cases k : r ≤ u
    · simpa [tail, k, hu] using hle u k
    · have hru := lt_of_not_ge k
      simp only [h0 u hru, tail, ite_eq_left hu, ite_eq_right k, sub_zero,
        zero_add, ← mul_div_assoc, mul_one]
      have hn := sub_nonneg.mpr hz
      gcongr
      exact hm hru.le

theorem integrated_loss {a b w z Δ v : ℝ} {L : ℝ → ℝ}
    (ha : 0 < a) (hw : 0 < w) (hwa : w ≤ a/2) (hb : a-w ≤ b)
    (hz : 0 ≤ z) (hd : 0 ≤ Δ) (hi : Integrable L)
    (hl : ∀ u, v^2*tail (5*a) u - 2*z*Δ*(tail b u - tail (b+w) u) ≤ L u) :
    v^2/(10*a) ≤ (∫ u, L u)/2 + 2*z*Δ*w/a^2 := by
  have hp : 0 < b := by linarith
  obtain ⟨it, et⟩ := tail_integral (by positivity : 0 < 5*a)
  obtain ⟨ib, eb⟩ := tail_integral hp
  obtain ⟨iw, ew⟩ := tail_integral (add_pos hp hw)
  have h1 := it.const_mul (v^2)
  have h2 := (ib.sub iw).const_mul (2*z*Δ)
  simp only [Pi.sub_apply] at h2
  have h := integral_mono (h1.sub h2) hi hl
  simp only [Pi.sub_apply] at h
  rw [integral_sub h1 h2, integral_const_mul, integral_const_mul, integral_sub ib iw, et, eb, ew] at h
  rw [show v^2/(10*a) = v^2*(1/(5*a))/2 by ring]
  linarith only [h, transition_cost ha hw hwa hb (show 0 ≤ 2*z*Δ by positivity)]

def loss (m M : ℝ → ℝ) (z u : ℝ) :=
  ((z-m u)^2 - (z-M u)^2)/u^2

/-- Comparison of a normalized trial density to the original state.
Both cumulative masses are extended by zero to negative radii. -/
structure HollowTrial (m : ℝ → ℝ) (N z K a w : ℝ) where
  M : ℝ → ℝ
  b : ℝ
  lower : a-w ≤ b
  upper : b ≤ a
  nonneg : ∀ u, 0 ≤ M u
  removed : ∀ u, 0 ≤ m u-M u ∧ m u-M u ≤ N-z
  inside : ∀ u, u < b → M u = m u
  outside : ∀ u, b+w ≤ u → M u = z
  integrable : Integrable (loss m M z)
  energy : (∫ u, loss m M z u)/2 ≤ K+Real.pi^2*N/(8*w^2)

theorem near_estimate {m : ℝ → ℝ} {N z K a w : ℝ} (hm : Monotone m)
    (ha : 0 < a) (hz : 0 ≤ z) (he : m a = z) (hw : 0 < w) (hwa : w ≤ a/2)
    (t : HollowTrial m N z K a w) :
    (m (5*a)-z)^2/(10*a) ≤ K+Real.pi^2*N/(8*w^2)+2*z*(N-z)*w/a^2 := by
  have hd := (t.removed a).1.trans (t.removed a).2
  refine le_trans (integrated_loss ha hw hwa t.lower hz hd t.integrable ?_)
    (add_le_add t.energy le_rfl)
  intro u
  exact layer_loss hw hwa t.upper hz hm he (t.nonneg u) (t.removed u).1
    (t.removed u).2 (t.inside u) (t.outside u)

end UniversalIonization
