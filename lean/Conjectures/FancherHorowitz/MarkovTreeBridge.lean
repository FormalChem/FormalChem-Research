import Conjectures.FancherHorowitz.AdjointDualityC
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Finite CTMCs with source-first rates. The tree/marked-cycle bijection is
provided by BinaryCutConjectureC; here we pass to the generator, uniqueness
and differentiation of the normalized law. -/

namespace FancherHorowitz
open Relation Finset
noncomputable section

variable {N : ℕ} (G : Fin N → Fin N → Prop) [DecidableRel G]
    (W : Fin N → Fin N → ℝ)

/-- Restrict the rate table to graph arcs. -/
def arcRate (i j : Fin N) : ℝ := if G i j then W i j else 0

/-- Row generator. A self-loop cancels from the diagonal. -/
def generator (i j : Fin N) : ℝ :=
  arcRate G W i j - if i = j then ∑ k, arcRate G W i k else 0

theorem generator_row_sum (i : Fin N) : ∑ j, generator G W i j = 0 := by
  simp [generator, sum_sub_distrib]

theorem generator_offDiag (hW : ∀ i j, G i j → 0 ≤ W i j)
    {i j : Fin N} (h : i ≠ j) :
    generator G W i j = arcRate G W i j ∧ 0 ≤ generator G W i j := by
  simp only [generator, ite_eq_right h, sub_zero, true_and]
  unfold arcRate
  split
  · exact hW _ _ ‹_›
  · exact le_rfl

theorem treeSum_balance (i : Fin N) :
    (∑ j, treeSum G W j * arcRate G W j i) =
      ∑ j, treeSum G W i * arcRate G W i j := by
  simpa [arcRate, balFlux, mul_ite] using balFlux_stationary G W i

private theorem master_iff (p : Fin N → ℝ) (i : Fin N) :
    (∑ j, p j * generator G W j i) = 0 ↔
    (∑ j, p j * arcRate G W j i) = ∑ j, p i * arcRate G W i j := by
  simp [generator, mul_sub, sum_sub_distrib, mul_ite, sub_eq_zero, mul_sum]

theorem steadyState_generator (i : Fin N) :
    ∑ j, steadyState G W j * generator G W j i = 0 := by
  rw [master_iff]
  simpa only [steadyState, div_mul_eq_mul_div, ← sum_div] using
    congrArg (fun x => x / ∑ r, treeSum G W r) (treeSum_balance G W i)

theorem partition_pos_of_tree (hW : ∀ i j, G i j → 0 ≤ W i j)
    {r : Fin N} (T : RootedTree G r) (ht : 0 < treeWeight W T) :
    0 < ∑ i, treeSum G W i := by
  have hn (i : Fin N) (U : RootedTree G i) : 0 ≤ treeWeight W U :=
    prod_nonneg fun j hj => hW _ _ (U.valid_edge j (mem_erase.mp hj).1)
  exact ht.trans_le ((single_le_sum (f := treeWeight W) (fun U _ => hn r U)
    (mem_univ T)).trans (single_le_sum (f := treeSum G W)
      (fun i _ => sum_nonneg fun U _ => hn i U) (mem_univ r)))

/-- A single positive tree gives normalization, even for a reducible chain. -/
theorem steadyState_probability (hW : ∀ i j, G i j → 0 ≤ W i j)
    {r : Fin N} (T : RootedTree G r) (ht : 0 < treeWeight W T) :
    (∀ i, 0 ≤ steadyState G W i) ∧ ∑ i, steadyState G W i = 1 := by
  have hz := partition_pos_of_tree G W hW T ht
  refine ⟨fun i => div_nonneg (sum_nonneg fun U _ => prod_nonneg fun j hj =>
    hW _ _ (U.valid_edge j (mem_erase.mp hj).1)) hz.le, ?_⟩
  simp only [steadyState, ← sum_div, div_self hz.ne']

/-- For a stationary vector, its density relative to the tree sums has
zero energy in the balanced Laplacian. -/
private theorem density_energy (p : Fin N → ℝ)
    (hp : ∀ i, ∑ j, p j * generator G W j i = 0)
    (ht : ∀ i, 0 < treeSum G W i) :
    let v := fun i => p i / treeSum G W i
    ∑ i, v i * adjObs G W v i = 0 := by
  intro v
  have hv (i j : Fin N) : v i * balFlux G W i j = p i * arcRate G W i j := by
    simp [v, balFlux, arcRate, mul_ite, ← mul_assoc, div_mul_cancel₀ _ (ht i).ne']
  simp only [adjObs, mul_sum, ← mul_assoc, hv, mul_sub, sum_sub_distrib, sub_eq_zero]
  conv_rhs => rw [sum_comm]
  simp only [← sum_mul, (master_iff G W p _).mp (hp _)]

/-- The unique normalized left null vector is strictly positive. -/
theorem markov_tree [NeZero N] (hc : ∀ i j, ReflTransGen G i j)
    (hw : ∀ i j, G i j → 0 < W i j) :
    (∀ i, 0 < steadyState G W i) ∧ (∑ i, steadyState G W i) = 1 ∧
    (∀ i, ∑ j, steadyState G W j * generator G W j i = 0) ∧
    ∀ p : Fin N → ℝ, (∑ i, p i) = 1 →
      (∀ i, ∑ j, p j * generator G W j i = 0) → p = steadyState G W := by
  have ht := treeSum_pos_of_connected G W hc hw
  have hz : 0 < ∑ i, treeSum G W i := sum_pos (fun i _ => ht i) univ_nonempty
  refine ⟨fun i => div_pos (ht i) hz, sum_steadyState_eq_one ht,
    steadyState_generator G W, ?_⟩
  intro p hn hp
  let v := fun i => p i / treeSum G W i
  have hv := (balLaplacian_strictly_accretive G W hc hw v).2.mp (density_energy G W p hp ht)
  have he (i) : p i = v 0 * treeSum G W i := by
    rw [← hv i 0]
    exact (div_mul_cancel₀ _ (ht i).ne').symm
  simp_rw [he, ← mul_sum] at hn
  funext i
  rw [he, (eq_div_iff hz.ne').mpr hn, steadyState]
  ring

variable {G} {x : ℝ} {K : ℝ → Fin N → Fin N → ℝ} {d : Fin N × Fin N → ℝ}

omit [DecidableRel G] in
private theorem weight_deriv {r : Fin N} (T : RootedTree G r)
    (hd : ∀ i j, G i j → HasDerivAt (fun t => K t i j) (K x i j * d (i,j)) x) :
    HasDerivAt (fun t => treeWeight (K t) T)
      (treeWeight (K x) T * ∑ e, (if T.usesEdge e then (1 : ℝ) else 0) * d e) x := by
  have hs : (∑ e, (if T.usesEdge e then (1 : ℝ) else 0) * d e) =
      ∑ i ∈ univ.erase r, d (i, T.parent i) := by
    rw [Fintype.sum_prod_type, ← filter_ne', sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : i = r
    · simp [hi]
    · simp [RootedTree.usesEdge, hi, ite_mul]
  rw [hs, mul_sum]
  unfold treeWeight
  convert! HasDerivAt.fun_finsetProd (u := univ.erase r)
    (f := fun i t => K t i (T.parent i)) (f' := fun i => K x i (T.parent i) * d (i,T.parent i))
    (fun i hi => hd i _ (T.valid_edge i (mem_erase.mp hi).1)) using 1
  apply sum_congr rfl
  intro i hi
  rw [smul_eq_mul, ← mul_assoc, prod_erase_mul _ _ hi]

/-- The local condition on K is W' = W d on arcs, allowing arbitrary
differentiable controls, including simultaneous changes of multiple rates. -/
theorem treeSum_hasDerivAt (ht : ∀ i, 0 < treeSum G (K x) i)
    (hd : ∀ i j, G i j → HasDerivAt (fun t => K t i j) (K x i j * d (i,j)) x)
    (r : Fin N) :
    HasDerivAt (fun t => treeSum G (K t) r)
      (treeSum G (K x) r * F_vec G (K x) d r) x := by
  rw [F_vec_eq_avg_G, mul_div_cancel₀ _ (ht r).ne']
  exact HasDerivAt.fun_sum fun T _ => weight_deriv T hd

theorem logResponse_hasDerivAt (ht : ∀ i, 0 < treeSum G (K x) i)
    (hd : ∀ i j, G i j → HasDerivAt (fun t => K t i j) (K x i j * d (i,j)) x)
    (r : Fin N) :
    HasDerivAt (fun t => Real.log (steadyState G (K t) r)) (logResponse G (K x) d r) x := by
  have hz : 0 < ∑ i, treeSum G (K x) i := sum_pos (fun i _ => ht i) ⟨r, mem_univ _⟩
  have hZ := HasDerivAt.fun_sum (u := univ) fun i _ => treeSum_hasDerivAt ht hd i
  have h := ((treeSum_hasDerivAt ht hd r).div hZ hz.ne').log (div_pos (ht r) hz).ne'
  unfold logResponse steadyState
  simp only [div_mul_eq_mul_div, ← sum_div]
  convert! h using 1
  simp only [Pi.div_apply]
  field_simp [(ht r).ne', hz.ne']

/-- Equation (5) with the actual logarithmic derivatives of the rates. -/
theorem ctmc_logResponse (hc : ∀ i j, ReflTransGen G i j)
    (hw : ∀ i j, G i j → 0 < K x i j)
    (hk : ∀ i j, G i j → DifferentiableAt ℝ (fun t => K t i j) x)
    (r : Fin N) :
    HasDerivAt (fun t => Real.log (steadyState G (K t) r))
      (logResponse G (K x) (fun e => deriv (fun t => Real.log (K t e.1 e.2)) x) r) x := by
  apply logResponse_hasDerivAt (treeSum_pos_of_connected G (K x) hc hw)
  intro i j hij
  have h := (hk i j hij).hasDerivAt
  rw [(h.log (hw i j hij).ne').deriv, mul_div_cancel₀ _ (hw i j hij).ne']
  exact h

/-- The same response for any normalized stationary solution of the
master equation along a positive rate curve, without a formula for p. -/
theorem stationary_logResponse [NeZero N] (hc : ∀ i j, ReflTransGen G i j)
    (hw : ∀ t i j, G i j → 0 < K t i j)
    (hk : ∀ i j, G i j → DifferentiableAt ℝ (fun t => K t i j) x)
    (p : ℝ → Fin N → ℝ) (hn : ∀ t, ∑ i, p t i = 1)
    (hp : ∀ t i, ∑ j, p t j * generator G (K t) j i = 0) (r : Fin N) :
    HasDerivAt (fun t => Real.log (p t r))
      (logResponse G (K x) (fun e => deriv (fun t => Real.log (K t e.1 e.2)) x) r) x := by
  have he : p = fun t => steadyState G (K t) :=
    funext fun t => (markov_tree G (K t) hc (hw t)).2.2.2 (p t) (hn t) (hp t)
  rw [he]
  exact ctmc_logResponse hc (hw x) hk r

/-- Multiply precisely one entry by exp t. -/
def scaleEdge (e : Fin N × Fin N) (t : ℝ) (i j : Fin N) : ℝ :=
  if (i,j) = e then W i j * Real.exp t else W i j

theorem scaleEdge_logResponse (hc : ∀ i j, ReflTransGen G i j)
    (hw : ∀ i j, G i j → 0 < W i j) (e : Fin N × Fin N) (r : Fin N) :
    HasDerivAt (fun t => Real.log (steadyState G (scaleEdge W e t) r))
      (P_mat G W r e - ∑ i, steadyState G W i * P_mat G W i e) 0 := by
  let D : Fin N × Fin N → ℝ := fun a => if a = e then 1 else 0
  have h0 : scaleEdge W e 0 = W := by ext i j; simp [scaleEdge]
  have hd (i j) (_ : G i j) : HasDerivAt (fun t => scaleEdge W e t i j)
      (scaleEdge W e 0 i j * D (i,j)) 0 := by
    by_cases h : (i,j) = e
    · simpa [scaleEdge, D, h] using (Real.hasDerivAt_exp 0).const_mul (W i j)
    · simpa [scaleEdge, D, h] using hasDerivAt_const (0 : ℝ) (W i j)
  have ht : ∀ i, 0 < treeSum G (scaleEdge W e 0) i := by
    rw [h0]
    exact treeSum_pos_of_connected G W hc hw
  simpa [h0, logResponse, F_vec, D] using logResponse_hasDerivAt ht hd r

end
end FancherHorowitz
