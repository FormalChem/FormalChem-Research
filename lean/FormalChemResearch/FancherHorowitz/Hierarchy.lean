module

public import FormalChemResearch.FancherHorowitz.ConjectureC

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz
open Finset Matrix Chemlib.Foundations.MatrixTree
open scoped Classical

variable {V E : Type} (G : Graph V E) [Fintype E] [Fintype V]

def incidence (F : V → Finset E) (r : V) (e : E) : ℝ := if e ∈ F r then 1 else 0

def marginal (W : E → ℝ) (r : V) (e : E) :=
  (∑ T ∈ trees G r, massOf W T * (if e ∈ T then 1 else 0)) / treeSum G W r

def mixture (θ : Family G → ℝ) (r : V) (e : E) :=
  ∑ F, θ F * incidence F.val r e

def RatesA (W : E → ℝ) (θ : Family G → ℝ) :=
  ∀ r e, marginal G W r e = mixture G θ r e

def RatesB (W : E → ℝ) (θ : Family G → ℝ) (z : V) :=
  ∀ r e, marginal G W r e - marginal G W z e = mixture G θ r e - mixture G θ z e

theorem same_weights (hl : ∀ e, G.tail e ≠ G.head e) (W : E → ℝ)
    (θ : Family G → ℝ) (z : V) : RatesA G W θ ↔ RatesB G W θ z := by
  constructor
  · intro h r e
    rw [h, h]
  intro h r e
  have hn {T : Finset E} (ht : Tree G (G.tail e) T) : e ∉ T :=
    fun he => (tree_rows G hl ht _).1 e he rfl rfl
  have hp : marginal G W (G.tail e) e = 0 := by
    unfold marginal
    rw [sum_eq_zero, zero_div]
    intro T ht
    simp [hn (mem_filter.mp ht).2]
  have hm : mixture G θ (G.tail e) e = 0 :=
    sum_eq_zero fun F _ => by simp [incidence, hn (F.property.1 _)]
  linarith [h r e, h (G.tail e) e]

omit [Fintype V] in
theorem marginal_response (W d : E → ℝ) (r : V) :
    marginal G W r ⬝ᵥ d = response G W d r := by
  simp only [marginal, dotProduct, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro T _
  simp [cost, ite_mul, mul_ite, mul_sum]

theorem ratesA_response (W : E → ℝ) (θ : Family G → ℝ) (h : RatesA G W θ)
    (d : E → ℝ) (r : V) : response G W d r = ∑ F, θ F * factors F.val d r := by
  rw [← marginal_response]
  unfold RatesA at h
  simp only [dotProduct, h, mixture, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro F _
  simp [incidence, factors, cost, ite_mul, mul_ite, mul_sum]

theorem uncentered_to_C (π x : V → ℝ) (g : Family G → V → ℝ)
    (θ : Family G → ℝ) (hp : ∀ F, 0 ≤ θ F) (hn : ∑ F, θ F = 1)
    (hx : ∀ r, x r = ∑ F, θ F * g F r) : ConjectureC π x g := by
  refine mem_convexHull_of_exists_fintype θ (fun F => center π (g F)) hp hn
    (fun F => ⟨F, rfl⟩) ?_
  ext r
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, center, dotProduct, hx, mul_sub,
    sum_sub_distrib, mul_sum]
  congr 1
  rw [sum_comm]
  simp only [mul_left_comm]

theorem ratesA_to_C (W : E → ℝ) (θ : Family G → ℝ) (hp : ∀ F, 0 ≤ θ F)
    (hn : ∑ F, θ F = 1) (h : RatesA G W θ) (d : E → ℝ) : FixedC G W d :=
  uncentered_to_C G _ _ _ θ hp hn (ratesA_response G W θ h d)

def Dominant (F : V → Finset E) : Prop :=
  (∀ r, Tree G r (F r)) ∧ ∃ L : E → ℝ, ∀ r T, Tree G r T → T ≠ F r →
    cost L T < cost L (F r)

omit [Fintype E] in
theorem dominant_unique (F : V → Finset E) (h : Dominant G F) : UniqueFamily G F := by
  obtain ⟨ht, L, hL⟩ := h
  refine ⟨ht, fun H hh hm => ?_⟩
  have le (r : V) : cost L (H r) ≤ cost L (F r) := by
    by_cases he : H r = F r
    · rw [he]
    exact (hL r _ (hh r) he).le
  have eq := (sum_eq_sum_iff_of_le (fun r (_ : r ∈ univ) => le r)).mp (hm L)
  exact funext fun r => by_contra fun hn => (hL r _ (hh r) hn).ne (eq r (mem_univ _))

end FormalChemResearch.FancherHorowitz
