module
/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Part III: master-equation stationary response, tree response boxes and exclusion.
-/

public import FormalChemResearch.ElectrocatalysisLimits.Part3TreeResponse
public import FormalChemResearch.ElectrocatalysisLimits.TreeKernel.Markov
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import FormalChem.Composition.ExperimentalFalsification

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits

open FormalChemResearch.ElectrocatalysisLimits.TreeKernel Filter
open scoped Topology

noncomputable section

variable {N : ℕ} (G : Fin N → Fin N → Prop) [DecidableRel G]
    (W : Fin N → Fin N → ℝ)

/-- Entry at destination `i`, source `j`. -/
def columnGenerator (i j : Fin N) : ℝ := generator G W j i

theorem columnGenerator_sum (j : Fin N) : ∑ i, columnGenerator G W i j = 0 :=
  generator_row_sum G W j

theorem columnGenerator_offDiag (hw : ∀ i j, G i j → 0 ≤ W i j)
    {i j : Fin N} (h : i ≠ j) :
    columnGenerator G W i j = arcRate G W j i ∧ 0 ≤ columnGenerator G W i j :=
  generator_offDiag G W hw h.symm

/-- Probability and the source-first stationary master equation. -/
def IsStationary (p : Fin N → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ ∀ i, ∑ j, p j * generator G W j i = 0

theorem isStationary_iff_column (p : Fin N → ℝ) :
    IsStationary G W p ↔
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ ∀ i, ∑ j, columnGenerator G W i j * p j = 0 := by
  simp only [IsStationary, columnGenerator, mul_comm]

variable {G W} [NeZero N]

/-- Every tree sum is positive. Its normalization is the unique stationary law. -/
theorem markovChainTree (hc : ∀ i j, Relation.ReflTransGen G i j)
    (hw : ∀ i j, G i j → 0 < W i j) :
    (∀ i, 0 < treeSum G W i) ∧ (∀ i, 0 < steadyState G W i) ∧
    IsStationary G W (steadyState G W) ∧
    ∀ p, IsStationary G W p → p = steadyState G W := by
  obtain ⟨hp, hn, he, hu⟩ := markov_tree G W hc hw
  exact ⟨treeSum_pos_of_conn G W hc hw, hp, ⟨fun i => (hp i).le, hn, he⟩,
    fun p h => hu p h.2.1 h.2.2⟩

variable {K : ℝ → Fin N → Fin N → ℝ} {x : ℝ} {d : Fin N × Fin N → ℝ}
    {p : ℝ → Fin N → ℝ}

/-- The induced difference interval, weighted by the actual law at the control point. -/
def responseBox (hc : ∀ i j, Relation.ReflTransGen G i j)
    (q : Fin N → ℝ) (d : Fin N × Fin N → ℝ) (r : Fin N) : Set ℝ :=
  Set.Icc
    (treeDmin (trees_of_strongly_connected hc r) d -
      ∑ k, q k * treeDmax (trees_of_strongly_connected hc k) d)
    (treeDmax (trees_of_strongly_connected hc r) d -
      ∑ k, q k * treeDmin (trees_of_strongly_connected hc k) d)

/-- The local rate data determine the derivative of any stationary probability
curve and put it in the centered C3 box. Positivity at one point suffices. -/
theorem stationary_response (hc : ∀ i j, Relation.ReflTransGen G i j)
    (hw : ∀ i j, G i j → 0 < K x i j)
    (hd : ∀ i j, G i j → HasDerivAt (fun t => K t i j) (K x i j * d (i,j)) x)
    (hp : ∀ᶠ t in 𝓝 x, IsStationary G (K t) (p t)) (r : Fin N) :
    HasDerivAt (fun t => Real.log (p t r)) (logResponse G (K x) d r) x ∧
    deriv (fun t => Real.log (p t r)) x ∈ responseBox hc (p x) d r := by
  have hpos : ∀ᶠ t in 𝓝 x, ∀ i j, G i j → 0 < K t i j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : G i j
    · exact ((hd i j hij).continuousAt.eventually (lt_mem_nhds (hw i j hij))).mono
        fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hij h).elim
  have he : ∀ᶠ t in 𝓝 x, p t = steadyState G (K t) := by
    filter_upwards [hp, hpos] with t ht htpos
    exact (markovChainTree hc htpos).2.2.2 _ ht
  have hlog := logResponse_hasDerivAt (treeSum_pos_of_conn G (K x) hc hw) hd r
  have h : HasDerivAt (fun t => Real.log (p t r)) (logResponse G (K x) d r) x :=
    hlog.congr_of_eventuallyEq (he.mono fun _ ht => congrArg (fun q => Real.log (q r)) ht)
  refine ⟨h, ?_⟩
  rw [h.deriv, he.self_of_nhds]
  exact logResponse_mem_box G (K x) hw hc d r

/-- Compute the edge sensitivities directly from differentiable rates. -/
theorem differentiable_stationary_response (hc : ∀ i j, Relation.ReflTransGen G i j)
    (hw : ∀ i j, G i j → 0 < K x i j)
    (hk : ∀ i j, G i j → DifferentiableAt ℝ (fun t => K t i j) x)
    (hp : ∀ᶠ t in 𝓝 x, IsStationary G (K t) (p t)) (r : Fin N) :
    let D := fun e : Fin N × Fin N => deriv (fun t => Real.log (K t e.1 e.2)) x
    HasDerivAt (fun t => Real.log (p t r)) (logResponse G (K x) D r) x ∧
    deriv (fun t => Real.log (p t r)) x ∈ responseBox hc (p x) D r := by
  refine stationary_response hc hw (d := fun e => deriv (fun t => Real.log (K t e.1 e.2)) x)
    ?_ hp r
  intro i j hij
  have h := (hk i j hij).hasDerivAt
  rw [(h.log (hw i j hij).ne').deriv, mul_div_cancel₀ _ (hw i j hij).ne']
  exact h

omit [DecidableRel G] [NeZero N] in
theorem ray_pos (hw : ∀ i j, G i j → 0 < W i j)
    (d : Fin N × Fin N → ℝ) (t : ℝ) (i j : Fin N) (hij : G i j) :
    0 < rayWeights W d t i j :=
  mul_pos (hw i j hij) (Real.exp_pos _)

omit [NeZero N] in
theorem ray_zero (W : Fin N → Fin N → ℝ) (d : Fin N × Fin N → ℝ) :
    rayWeights W d 0 = W := by
  funext i j
  simp [rayWeights]

omit [NeZero N] in
theorem ray_deriv (W : Fin N → Fin N → ℝ) (d : Fin N × Fin N → ℝ)
    (t : ℝ) (i j : Fin N) :
    HasDerivAt (fun s => rayWeights W d s i j) (rayWeights W d t i j * d (i,j)) t := by
  simpa [rayWeights, mul_assoc] using
    (((hasDerivAt_id' t).mul_const (d (i,j))).exp.const_mul (W i j))

/-- Exact centered response and bounds at every point of a log-linear ray. -/
theorem ray_response (hc : ∀ i j, Relation.ReflTransGen G i j)
    (hw : ∀ i j, G i j → 0 < W i j)
    (hp : ∀ t, IsStationary G (rayWeights W d t) (p t)) (r : Fin N) (x : ℝ) :
    HasDerivAt (fun t => Real.log (p t r)) (logResponse G (rayWeights W d x) d r) x ∧
    deriv (fun t => Real.log (p t r)) x ∈ responseBox hc (p x) d r :=
  stationary_response hc (ray_pos hw d x) (fun i j _ => ray_deriv W d x i j)
    (Eventually.of_forall hp) r

omit [NeZero N] [DecidableRel G] in
theorem scaleEdge_pos (hw : ∀ i j, G i j → 0 < W i j)
    (e : Fin N × Fin N) (x : ℝ) (i j : Fin N) (hij : G i j) :
    0 < scaleEdge W e x i j := by
  unfold scaleEdge
  split
  · exact mul_pos (hw i j hij) (Real.exp_pos _)
  · exact hw i j hij

/-- Scaling a directed rate by `exp t` differentiates to a centered edge marginal. -/
theorem singleEdge_response (hc : ∀ i j, Relation.ReflTransGen G i j)
    (hw : ∀ i j, G i j → 0 < W i j) (e : Fin N × Fin N)
    (hp : ∀ t, IsStationary G (scaleEdge W e t) (p t)) (r : Fin N) (x : ℝ) :
    HasDerivAt (fun t => Real.log (p t r))
      (P_mat G (scaleEdge W e x) r e - ∑ i, p x i * P_mat G (scaleEdge W e x) i e) x := by
  let D := fun a : Fin N × Fin N => if a = e then (1 : ℝ) else 0
  have he : rayWeights W D = scaleEdge W e := by
    funext t i j
    by_cases h : (i,j) = e <;> simp [D, rayWeights, scaleEdge, h]
  have hp' : ∀ t, IsStationary G (rayWeights W D t) (p t) := he.symm ▸ hp
  have h := (ray_response hc hw hp' r x).1
  rw [he, logResponse, ← (markovChainTree hc (scaleEdge_pos hw e x)).2.2.2 _ (hp x)] at h
  simpa [F_vec, D] using h

/-- Increasing one rate can only decrease the log probability of its source. -/
theorem singleEdge_source_antitone (hc : ∀ i j, Relation.ReflTransGen G i j)
    (hw : ∀ i j, G i j → 0 < W i j) (e : Fin N × Fin N)
    (hp : ∀ t, IsStationary G (scaleEdge W e t) (p t)) :
    Antitone (fun t => Real.log (p t e.1)) := by
  apply antitone_of_hasDerivAt_nonpos (singleEdge_response hc hw e hp e.1)
  intro x
  have hzero : P_mat G (scaleEdge W e x) e.1 e = 0 := by
    simp [P_mat, RootedTree.usesEdge]
  simp only [hzero, zero_sub, Pi.zero_apply, neg_nonpos]
  apply Finset.sum_nonneg
  intro i _
  have hpos := scaleEdge_pos hw e x
  refine mul_nonneg ((hp x).1 i) (div_nonneg ?_ (treeSum_pos_of_conn G _ hc hpos i).le)
  exact Finset.sum_nonneg fun T _ => ite_nonneg (treeWeight_pos hpos T).le le_rfl

/-- Raising a shared dimensionless barrier multiplies both rates by `exp (-t)`. -/
def barrierDirection (e a : Fin N × Fin N) : ℝ :=
  if a = e ∨ a = e.swap then -1 else 0

theorem barrier_response (hc : ∀ i j, Relation.ReflTransGen G i j)
    (hw : ∀ i j, G i j → 0 < W i j) (e : Fin N × Fin N)
    (hp : ∀ t, IsStationary G (rayWeights W (barrierDirection e) t) (p t)) (r : Fin N) :
    HasDerivAt (fun t => Real.log (p t r)) (logResponse G W (barrierDirection e) r) 0 ∧
    deriv (fun t => Real.log (p t r)) 0 ∈ responseBox hc (p 0) (barrierDirection e) r := by
  simpa only [ray_zero] using ray_response hc hw hp r 0

/-- Undo normalization by the total tree weight before differentiating the
logarithm. This retains the common shift that cancels in log probabilities. -/
def rayScore (G : Fin N → Fin N → Prop) [DecidableRel G]
    (W : Fin N → Fin N → ℝ) (d : Fin N × Fin N → ℝ) (p : ℝ → Fin N → ℝ)
    (r : Fin N) : ℝ → ℝ :=
  deriv (fun t => Real.log (p t r * ∑ k, treeSum G (rayWeights W d t) k))

theorem rayScore_eq_F_vec (hc : ∀ i j, Relation.ReflTransGen G i j)
    (hw : ∀ i j, G i j → 0 < W i j)
    (hp : ∀ t, IsStationary G (rayWeights W d t) (p t)) (r : Fin N) (x : ℝ) :
    rayScore G W d p r x = F_vec G (rayWeights W d x) d r := by
  have ht (t : ℝ) := treeSum_pos_of_conn G _ hc (ray_pos hw d t)
  have he (t : ℝ) : p t r * ∑ k, treeSum G (rayWeights W d t) k =
      treeSum G (rayWeights W d t) r := by
    rw [(markovChainTree hc (ray_pos hw d t)).2.2.2 _ (hp t), steadyState]
    exact div_mul_cancel₀ _ (Finset.sum_pos (fun k _ => ht t k) Finset.univ_nonempty).ne'
  have h := treeSum_hasDerivAt (ht x) (d := d) (fun i j _ => ray_deriv W d x i j) r
  unfold rayScore
  simp_rw [he]
  rw [(h.log (ht x r).ne').deriv, mul_div_cancel_left₀ _ (ht x r).ne']

/-- Translate the ray to `x` to obtain the variance identity everywhere. -/
theorem rayScore_hasDerivAt (hc : ∀ i j, Relation.ReflTransGen G i j)
    (hw : ∀ i j, G i j → 0 < W i j)
    (hp : ∀ t, IsStationary G (rayWeights W d t) (p t)) (r : Fin N) (x : ℝ) :
    HasDerivAt (rayScore G W d p r) (treeVariance G (rayWeights W d x) d r) x := by
  have h := F_vec_ray_hasDerivAt_var G _ (ray_pos hw d x) hc d r
  have hs := h.comp_of_eq x ((hasDerivAt_id' x).sub_const x) (sub_self x).symm
  rw [mul_one] at hs
  refine hs.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  have he : rayWeights (rayWeights W d x) d (t - x) = rayWeights W d t := by
    funext i j
    simp only [rayWeights, mul_assoc, ← Real.exp_add, ← add_mul, add_sub_cancel]
  simp only [Function.comp_apply, he, rayScore_eq_F_vec hc hw hp]

/-- The uncentered score is monotone. Its value and derivative satisfy
the tree box and Popoviciu bounds simultaneously along the entire ray. -/
theorem rayScore_bounds (hc : ∀ i j, Relation.ReflTransGen G i j)
    (hw : ∀ i j, G i j → 0 < W i j)
    (hp : ∀ t, IsStationary G (rayWeights W d t) (p t)) (r : Fin N) :
    Monotone (rayScore G W d p r) ∧ ∀ x,
      rayScore G W d p r x ∈ Set.Icc (treeDmin (trees_of_strongly_connected hc r) d)
        (treeDmax (trees_of_strongly_connected hc r) d) ∧
      deriv (rayScore G W d p r) x ∈ Set.Icc 0
        (treeScoreSpread (trees_of_strongly_connected hc r) d ^ 2 / 4) := by
  have hn (x : ℝ) := treeVariance_nonneg G _ (ray_pos hw d x) hc d r
  refine ⟨monotone_of_hasDerivAt_nonneg (rayScore_hasDerivAt hc hw hp r) hn, fun x => ?_⟩
  rw [rayScore_eq_F_vec hc hw hp r x, (rayScore_hasDerivAt hc hw hp r x).deriv]
  exact ⟨F_vec_mem_Icc_of_ne G _ (ray_pos hw d x) (trees_of_strongly_connected hc r) d,
    hn x, treeVariance_le_popoviciu G _ (ray_pos hw d x) hc d r⟩

open FormalChemResearch.ElectrocatalysisLimits.TreeKernel in
/-- Expose a singleton family along `ℓ` and differentiate in the independent
direction `d`. The limit is the family score, with no endpoint assumption. -/
theorem rayScore_dominant_limit (hc : ∀ i j, Relation.ReflTransGen G i j)
    (σ : TreeFamily G) (ℓ d : Fin N × Fin N → ℝ) (hf : faceFamilies G ℓ = {σ})
    {q : ℝ → ℝ → Fin N → ℝ}
    (hq : ∀ t s, IsStationary G
      (rayWeights (fun i j => Real.exp (t * ℓ (i,j))) d s) (q t s)) :
    IsUniquelyConstructable G σ ∧ IsDominant G σ ∧
    Tendsto (fun t r => rayScore G (fun i j => Real.exp (t * ℓ (i,j))) d (q t) r 0)
      atTop (𝓝 (G_factor d σ)) := by
  obtain ⟨hu, hd, hl⟩ := dominant_family_limit_bridge G σ ℓ d hf
  refine ⟨hu, hd, hl.congr (fun t => ?_)⟩
  funext r
  rw [rayScore_eq_F_vec hc (fun _ _ _ => Real.exp_pos _) (hq t), ray_zero]

/-! ## Bridge to native experimental falsification windows -/

/-- A measured slope outside the `δ`-widened C3 response box excludes every local
stationary CTMC response (`ExperimentalFalsification.falsification_of_outside_bounds`). -/
theorem c3_excludes_noisy_response {N : ℕ} [NeZero N] {G : Fin N → Fin N → Prop}
    [DecidableRel G] (hc : ∀ i j, Relation.ReflTransGen G i j)
    {q : Fin N → ℝ} {d : Fin N × Fin N → ℝ} {r : Fin N} {slope δ : ℝ}
    (hout : slope ∉ Set.Icc
      ((treeDmin (trees_of_strongly_connected hc r) d -
          ∑ k, q k * treeDmax (trees_of_strongly_connected hc k) d) - δ)
      ((treeDmax (trees_of_strongly_connected hc r) d -
          ∑ k, q k * treeDmin (trees_of_strongly_connected hc k) d) + δ)) :
    ¬ ∃ (K : ℝ → Fin N → Fin N → ℝ) (p : ℝ → Fin N → ℝ) (x : ℝ),
      (∀ i j, G i j → 0 < K x i j) ∧
      (∀ i j, G i j → HasDerivAt (fun t => K t i j) (K x i j * d (i,j)) x) ∧
      (∀ᶠ t in 𝓝 x, IsStationary G (K t) (p t)) ∧
      p x = q ∧
      FormalChem.Composition.ExperimentalFalsification.DeviationBound δ slope
        (deriv (fun t => Real.log (p t r)) x) := by
  rintro ⟨K, p, x, hw, hd, hp, hq, hdev⟩
  have hmem : deriv (fun t => Real.log (p t r)) x ∈ responseBox hc q d r := by
    rw [← hq]
    exact (stationary_response hc hw hd hp r).2
  have hout' : slope <
      (treeDmin (trees_of_strongly_connected hc r) d -
          ∑ k, q k * treeDmax (trees_of_strongly_connected hc k) d) - δ ∨
      (treeDmax (trees_of_strongly_connected hc r) d -
          ∑ k, q k * treeDmin (trees_of_strongly_connected hc k) d) + δ < slope := by
    simpa only [Set.mem_Icc, not_and_or, not_le] using hout
  exact (FormalChem.Composition.ExperimentalFalsification.falsification_of_outside_bounds
    (f := id) (P := fun s => s ∈ responseBox hc q d r)
    (fun s _ hP => ⟨hP.1, hP.2⟩) hout')
    ⟨deriv (fun t => Real.log (p t r)) x, hmem, hmem, hdev⟩


/-- No positive rate family on the given graph can reproduce a law and a
logarithmic slope outside its C3 box at the prescribed edge sensitivities. -/
theorem c3_excludes_response {N : ℕ} [NeZero N] {G : Fin N → Fin N → Prop}
    [DecidableRel G] (hc : ∀ i j, Relation.ReflTransGen G i j)
    {q : Fin N → ℝ} {d : Fin N × Fin N → ℝ} {r : Fin N} {slope : ℝ}
    (hout : slope ∉ responseBox hc q d r) :
    ¬ ∃ (K : ℝ → Fin N → Fin N → ℝ) (p : ℝ → Fin N → ℝ) (x : ℝ),
      (∀ i j, G i j → 0 < K x i j) ∧
      (∀ i j, G i j → HasDerivAt (fun t => K t i j) (K x i j * d (i,j)) x) ∧
      (∀ᶠ t in 𝓝 x, IsStationary G (K t) (p t)) ∧
      p x = q ∧ HasDerivAt (fun t => Real.log (p t r)) slope x := by
  rintro ⟨K, p, x, hw, hd, hp, rfl, hs⟩
  exact hout (hs.deriv ▸ (stationary_response hc hw hd hp r).2)


end

end FormalChemResearch.ElectrocatalysisLimits
