module

public import FormalChemResearch.FancherHorowitz.Hierarchy

@[expose] public section
namespace FormalChemResearch.FancherHorowitz
open Chemlib.Dynamics.DetailedBalance Chemlib.Foundations.MatrixTree Matrix Finset
open scoped Classical
noncomputable section
variable {V E : Type} [Fintype V] [Nonempty V] [Fintype E] (G : Graph V E)

theorem markov_tree (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e) (W : E → ℝ)
    (hw : ∀ e, 0 < W e) :
    IsGenerator (generator G W) ∧ StationaryDistribution (generator G W) (law G W) ∧
    ∀ p : V → ℝ, (∑ i, p i) = 1 → p ᵥ* generator G W = 0 → p = law G W := by
  refine ⟨generator_valid G W hw,stationary G hs hl W hw,?_⟩
  intro p hn hp
  let v := fun a => p a / treeSum G W a
  have ht := treeSum_pos G hs W hw
  have hv (i) : treeSum G W i * v i = p i := mul_div_cancel₀ _ (ht i).ne'
  have hz : obs G v (flux G W) v = 0 := by
    have h := congrArg (fun u => u ⬝ᵥ v) hp
    simp only [vecMul, generator, of_apply, dotProduct, Pi.zero_apply, zero_mul, sum_const_zero,
      sum_mul, mul_sum] at h
    rw [sum_comm] at h
    conv_lhs at h => arg 2; ext i; rw [sum_comm]
    simp only [mul_assoc, ← mul_sum, sub_mul, ite_mul, one_mul, zero_mul] at h
    simp only [obs,dotProduct,flux,dropAcross]
    have h' : (∑ i, p i * ∑ e, (if G.tail e = i then W e else 0) *
        (v (G.head e) - v (G.tail e))) = 0 := by
      simpa [← mul_sum,sum_sub_distrib] using h
    simp only [mul_sum] at h'
    rw [sum_comm] at h'
    simp [ite_mul,mul_ite] at h'
    rw [← neg_zero,← h',← sum_neg_distrib]
    apply sum_congr rfl
    intro e _
    rw [← hv (G.tail e)]
    ring
  have he := constant_of_zero_power G hs _ (tree_flux G hs hl W hw)
    (fun e => mul_pos (ht _) (hw e)) v hz
  obtain ⟨a⟩ := ‹Nonempty V›
  have eq (i) : p i = v a * treeSum G W i := by rw [← he i a,mul_comm,hv]
  simp_rw [eq,← mul_sum] at hn
  funext i
  rw [eq,(eq_div_iff (total_pos G hs W hw).ne').mpr hn,law]
  ring

variable {K : ℝ → E → ℝ} {x : ℝ}

theorem logResponse_hasDerivAt (ht : ∀ i, 0 < treeSum G (K x) i) (d : E → ℝ)
    (hd : ∀ e, HasDerivAt (fun t => K t e) (K x e * d e) x) (r : V) :
    HasDerivAt (fun t => Real.log (law G (K t) r))
      (center (law G (K x)) (response G (K x) d) r) x := by
  have hz : 0 < total G (K x) := sum_pos (fun i _ => ht i) univ_nonempty
  have h (i) : HasDerivAt (fun t => treeSum G (K t) i)
      (treeSum G (K x) i * response G (K x) d i) x := by
    rw [response,mul_div_cancel₀ _ (ht i).ne']
    exact HasDerivAt.fun_sum fun T _ => weight_deriv K d x hd T
  have hZ : HasDerivAt (fun t => total G (K t))
      (∑ i, treeSum G (K x) i * response G (K x) d i) x :=
    HasDerivAt.fun_sum fun i _ => h i
  convert ((h r).div hZ hz.ne').log (div_pos (ht r) hz).ne' using 1
  · rfl
  simp only [Pi.div_apply,center,law,dotProduct,div_mul_eq_mul_div,← sum_div]
  field_simp [(ht r).ne',hz.ne']

def rateSlope (W : ℝ → E → ℝ) (t : ℝ) := fun e => deriv (fun y => Real.log (W y e)) t

theorem ctmc_logResponse (hs : Strong G) (hp : ∀ e, 0 < K x e)
    (hk : ∀ e, DifferentiableAt ℝ (fun t => K t e) x) (r : V) :
    HasDerivAt (fun t => Real.log (law G (K t) r))
      (center (law G (K x)) (response G (K x) (rateSlope K x)) r) x := by
  apply logResponse_hasDerivAt G (treeSum_pos G hs _ hp)
  intro e
  have h := (hk e).hasDerivAt
  rw [rateSlope,(h.log (hp e).ne').deriv,mul_div_cancel₀ _ (hp e).ne']
  exact h

theorem stationary_logResponse (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e)
    (hp : ∀ t e, 0 < K t e) (hk : ∀ e, DifferentiableAt ℝ (fun t => K t e) x)
    (p : ℝ → V → ℝ) (hn : ∀ t, ∑ i, p t i = 1) (hz : ∀ t, p t ᵥ* generator G (K t) = 0)
    (r : V) : HasDerivAt (fun t => Real.log (p t r))
      (center (law G (K x)) (response G (K x) (rateSlope K x)) r) x := by
  have he (t) := (markov_tree G hs hl (K t) (hp t)).2.2 _ (hn t) (hz t)
  simp_rw [he]
  exact ctmc_logResponse G hs (hp x) hk r

def scaleEdge (W : E → ℝ) (e : E) (t : ℝ) :=
  fun a => if a = e then W a * Real.exp t else W a

theorem scaleEdge_logResponse (hs : Strong G) (W : E → ℝ) (hw : ∀ e, 0 < W e) (e : E) (r : V) :
    HasDerivAt (fun t => Real.log (law G (scaleEdge W e t) r))
      (marginal G W r e - ∑ i, law G W i * marginal G W i e) 0 := by
  let d := fun a => if a = e then (1 : ℝ) else 0
  have h0 : scaleEdge W e 0 = W := by ext; simp [scaleEdge]
  have hd (a) : HasDerivAt (fun t => scaleEdge W e t a) (scaleEdge W e 0 a * d a) 0 := by
    by_cases h : a = e
    · simpa [scaleEdge,d,h] using (Real.hasDerivAt_exp 0).const_mul (W a)
    simpa [scaleEdge,d,h] using hasDerivAt_const (0 : ℝ) (W a)
  have he (i) : response G W d i = marginal G W i e := by
    rw [← marginal_response]
    simp [dotProduct,d,mul_ite]
  simpa only [h0,center,dotProduct,he] using log_response G hs _ d 0 (h0.symm ▸ hw) hd r
end

end FormalChemResearch.FancherHorowitz
