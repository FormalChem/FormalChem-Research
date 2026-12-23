import Conjectures.FancherHorowitz.Defs
import Conjectures.FancherHorowitz.GeneralTheorems
import Conjectures.FancherHorowitz.FixedWDAndSI1.AllNSI1
import Conjectures.FancherHorowitz.FixedWDAndSI1.BoundaryLimits
import Conjectures.FancherHorowitz.FixedWDAndSI1.Exposure
import Conjectures.FancherHorowitz.AdjointDualityC
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# C3: Matrix-tree response box bounds and ray-variance identity

This file formalises Candidate Theorem C3 for an arbitrary strongly connected
finite directed graph `G` with positive edge weights `W` and edge log-sensitivities
`d : Fin N × Fin N → ℝ`.

* `treeD d T` is the path sum `∑ e, 1_{e ∈ T} * d e` of a rooted tree `T`.
* `F_vec G W d r` is the tree-weighted average of `treeD d` (via
  `F_vec_eq_avg_G`), hence lies between `treeDmin` and `treeDmax` (`F_vec_mem_tree_box`).
* The centered `logResponse` lies in the induced difference box (`logResponse_mem_box`).
* Along the log-linear ray `rayWeights W d t = W * exp (t * d)`, `F_vec` has
  derivative `treeVariance G W d r` at `t = 0` (`F_vec_ray_hasDerivAt_var`,
  `F_vec_ray_deriv_eq_variance`), with Popoviciu upper bound
  `treeScoreSpread^2 / 4` (`F_vec_ray_deriv_le_popoviciu`).
* `dominant_family_limit_bridge` connects `all_N_si1` and
  `tendsto_F_vec_singleton`: along an exposure ray of a singleton face the
  `F_vec` limit is the family score `G_factor d σ` (not asserted to be a box
  endpoint of `treeD d`).
-/

namespace Conjectures.MechanismFalsification.TreeResponse

open FancherHorowitz
open FancherHorowitz.FixedWDAndSI1
open scoped BigOperators

noncomputable section

/-! ### Tree path sums -/

/-- Path sum `treeD d T = ∑ e, 1_{e ∈ T} * d e` of a rooted tree. -/
def treeD {N : ℕ} {G : Fin N → Fin N → Prop} {r : Fin N}
    (d : Fin N × Fin N → ℝ) (T : RootedTree G r) : ℝ :=
  ∑ e : Fin N × Fin N, (if T.usesEdge e then (1 : ℝ) else 0) * d e

/-- The path sum is the sum over non-root vertices of `d (v, parent v)`. -/
theorem treeD_eq_sum_erase {N : ℕ} {G : Fin N → Fin N → Prop} {r : Fin N}
    (d : Fin N × Fin N → ℝ) (T : RootedTree G r) :
    treeD d T = ∑ v ∈ Finset.univ.erase r, d (v, T.parent v) := by
  unfold treeD
  rw [Fintype.sum_prod_type]
  have hrow (v : Fin N) :
      ∑ u : Fin N, (if T.usesEdge (v, u) then (1 : ℝ) else 0) * d (v, u)
        = if v = r then 0 else d (v, T.parent v) := by
    by_cases hv : v = r
    · subst hv
      simp [RootedTree.usesEdge_root]
    · rw [ite_eq_right hv]
      have hupper : ∀ u : Fin N, (if T.usesEdge (v, u) then (1 : ℝ) else 0) * d (v, u)
          = if T.parent v = u then d (v, u) else 0 := by
        intro u
        have hb : T.usesEdge (v, u) = decide (T.parent v = u) := by
          simp [RootedTree.usesEdge, hv]
        rw [hb]
        by_cases hpu : T.parent v = u <;> simp [hpu]
      simp_rw [hupper]
      rw [Finset.sum_eq_single (T.parent v)]
      · simp
      · intro u _ hne
        have hne' : T.parent v ≠ u := fun h => hne h.symm
        simp [hne']
      · intro h
        exact absurd (Finset.mem_univ (T.parent v)) h
  simp_rw [hrow]
  calc
    ∑ v : Fin N, (if v = r then (0 : ℝ) else d (v, T.parent v))
        = (if r = r then (0 : ℝ) else d (r, T.parent r)) +
            ∑ v ∈ Finset.univ.erase r, (if v = r then 0 else d (v, T.parent v)) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ r)).symm
    _ = ∑ v ∈ Finset.univ.erase r, d (v, T.parent v) := by
          rw [ite_eq_left rfl, zero_add]
          apply Finset.sum_congr rfl
          intro v hv
          rw [ite_eq_right (Finset.mem_erase.mp hv).1]

/-! ### Positivity of tree weights and tree sums -/

theorem treeWeight_pos {N : ℕ} {G : Fin N → Fin N → Prop} {r : Fin N}
    {W : Fin N → Fin N → ℝ} (hW : ∀ u v, G u v → 0 < W u v)
    (T : RootedTree G r) : 0 < treeWeight W T := by
  unfold treeWeight
  exact Finset.prod_pos fun v hv => hW _ _ (T.valid_edge v (Finset.mem_erase.mp hv).1)

/-- Strong connectivity gives a rooted arborescence at every root. -/
theorem nonempty_rootedTree_of_conn {N : ℕ} {G : Fin N → Fin N → Prop}
    (hConn : ∀ a b, Relation.ReflTransGen G a b) (r : Fin N) :
    Nonempty (RootedTree G r) :=
  trees_of_strongly_connected hConn r

/-- Strong connectivity plus positive rates makes the tree sum at every root positive. -/
theorem treeSum_pos_of_conn {N : ℕ} (G : Fin N → Fin N → Prop) [DecidableRel G]
    (W : Fin N → Fin N → ℝ) (hConn : ∀ a b, Relation.ReflTransGen G a b)
    (hW : ∀ u v, G u v → 0 < W u v) (r : Fin N) :
    0 < treeSum G W r :=
  treeSum_pos_of_connected G W hConn hW r

/-! ### Extreme tree scores and their spread -/

/-- Maximum of `treeD d` over rooted trees at `r`. -/
noncomputable def treeDmax {N : ℕ} {G : Fin N → Fin N → Prop} [DecidableRel G]
    {r : Fin N} (hT : Nonempty (RootedTree G r)) (d : Fin N × Fin N → ℝ) : ℝ :=
  letI := hT
  Finset.univ.sup' Finset.univ_nonempty (fun T : RootedTree G r => treeD d T)

/-- Minimum of `treeD d` over rooted trees at `r`. -/
noncomputable def treeDmin {N : ℕ} {G : Fin N → Fin N → Prop} [DecidableRel G]
    {r : Fin N} (hT : Nonempty (RootedTree G r)) (d : Fin N × Fin N → ℝ) : ℝ :=
  letI := hT
  Finset.univ.inf' Finset.univ_nonempty (fun T : RootedTree G r => treeD d T)

/-- Spread `max_T treeD d T - min_T treeD d T` at root `r`. -/
noncomputable def treeScoreSpread {N : ℕ} {G : Fin N → Fin N → Prop} [DecidableRel G]
    {r : Fin N} (hT : Nonempty (RootedTree G r)) (d : Fin N × Fin N → ℝ) : ℝ :=
  treeDmax hT d - treeDmin hT d

theorem treeD_le_treeDmax {N : ℕ} {G : Fin N → Fin N → Prop} [DecidableRel G]
    {r : Fin N} (hT : Nonempty (RootedTree G r)) (d : Fin N × Fin N → ℝ)
    (T : RootedTree G r) : treeD d T ≤ treeDmax hT d := by
  exact Finset.le_sup' (fun T : RootedTree G r => treeD d T) (Finset.mem_univ T)

theorem treeDmin_le_treeD {N : ℕ} {G : Fin N → Fin N → Prop} [DecidableRel G]
    {r : Fin N} (hT : Nonempty (RootedTree G r)) (d : Fin N × Fin N → ℝ)
    (T : RootedTree G r) : treeDmin hT d ≤ treeD d T := by
  exact Finset.inf'_le (fun T : RootedTree G r => treeD d T) (Finset.mem_univ T)

theorem treeDmin_le_treeDmax {N : ℕ} {G : Fin N → Fin N → Prop} [DecidableRel G]
    {r : Fin N} (hT : Nonempty (RootedTree G r)) (d : Fin N × Fin N → ℝ) :
    treeDmin hT d ≤ treeDmax hT d := by
  have hT' := hT
  obtain ⟨T⟩ := hT'
  exact (treeDmin_le_treeD hT d T).trans (treeD_le_treeDmax hT d T)

/-! ### `F_vec` as a tree-weighted average and the tree box -/

theorem F_vec_eq_tree_average {N : ℕ} (G : Fin N → Fin N → Prop) [DecidableRel G]
    {r : Fin N} (W : Fin N → Fin N → ℝ) (d : Fin N × Fin N → ℝ) :
    F_vec G W d r =
      (∑ T : RootedTree G r, treeWeight W T * treeD d T) / treeSum G W r := by
  rw [F_vec_eq_avg_G]
  rfl

theorem F_vec_mem_Icc_of_ne {N : ℕ} (G : Fin N → Fin N → Prop) [DecidableRel G]
    (W : Fin N → Fin N → ℝ) (hW : ∀ u v, G u v → 0 < W u v)
    {r : Fin N} (hT : Nonempty (RootedTree G r)) (d : Fin N × Fin N → ℝ) :
    treeDmin hT d ≤ F_vec G W d r ∧ F_vec G W d r ≤ treeDmax hT d := by
  have hden : 0 < treeSum G W r := by
    have hT' := hT
    obtain ⟨T⟩ := hT'
    exact Finset.sum_pos (fun T _ => treeWeight_pos hW T) ⟨T, Finset.mem_univ T⟩
  have hw : ∀ T : RootedTree G r, 0 ≤ treeWeight W T := fun T => (treeWeight_pos hW T).le
  have hLower : treeDmin hT d * treeSum G W r ≤
      ∑ T : RootedTree G r, treeWeight W T * treeD d T := by
    calc
      treeDmin hT d * treeSum G W r
          = (∑ T : RootedTree G r, treeWeight W T) * treeDmin hT d := by
            rw [mul_comm]
            unfold treeSum
            rfl
      _ = ∑ T : RootedTree G r, treeWeight W T * treeDmin hT d := by
            rw [Finset.sum_mul]
      _ ≤ ∑ T : RootedTree G r, treeWeight W T * treeD d T :=
            Finset.sum_le_sum fun T _ =>
              mul_le_mul_of_nonneg_left (treeDmin_le_treeD hT d T) (hw T)
  have hUpper : ∑ T : RootedTree G r, treeWeight W T * treeD d T ≤
      treeDmax hT d * treeSum G W r := by
    calc
      ∑ T : RootedTree G r, treeWeight W T * treeD d T
          ≤ ∑ T : RootedTree G r, treeWeight W T * treeDmax hT d :=
            Finset.sum_le_sum fun T _ =>
              mul_le_mul_of_nonneg_left (treeD_le_treeDmax hT d T) (hw T)
      _ = (∑ T : RootedTree G r, treeWeight W T) * treeDmax hT d := by
            rw [Finset.sum_mul]
      _ = treeDmax hT d * treeSum G W r := by
            rw [mul_comm]
            unfold treeSum
            rfl
  rw [F_vec_eq_tree_average G W d]
  exact ⟨(le_div_iff₀ hden).mpr hLower, (div_le_iff₀ hden).mpr hUpper⟩

/-- **C3, tree box bound.** For a strongly connected graph with positive weights,
there exist trees `Tmin`, `Tmax` minimizing and maximizing the path score
`treeD d`, and `F_vec` lies between their scores. -/
theorem F_vec_mem_tree_box {N : ℕ} (G : Fin N → Fin N → Prop) [DecidableRel G]
    (W : Fin N → Fin N → ℝ) (hW : ∀ u v, G u v → 0 < W u v)
    (hConn : ∀ a b, Relation.ReflTransGen G a b)
    (d : Fin N × Fin N → ℝ) (r : Fin N) :
    ∃ Tmin Tmax : RootedTree G r,
      (∀ T : RootedTree G r, treeD d Tmin ≤ treeD d T ∧ treeD d T ≤ treeD d Tmax) ∧
      treeD d Tmin ≤ F_vec G W d r ∧ F_vec G W d r ≤ treeD d Tmax := by
  classical
  have hT : Nonempty (RootedTree G r) := trees_of_strongly_connected hConn r
  have hne : (Finset.univ : Finset (RootedTree G r)).Nonempty :=
    ⟨Classical.choice hT, Finset.mem_univ _⟩
  obtain ⟨Tmin, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (RootedTree G r))
    (fun T => treeD d T) hne
  obtain ⟨Tmax, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (RootedTree G r))
    (fun T => treeD d T) hne
  have hminv : treeD d Tmin = treeDmin hT d := by
    apply le_antisymm
    · exact Finset.le_inf' hne
        (fun T : RootedTree G r => treeD d T)
        (fun T _ => hmin T (Finset.mem_univ T))
    · exact treeDmin_le_treeD hT d Tmin
  have hmaxv : treeD d Tmax = treeDmax hT d := by
    apply le_antisymm
    · exact treeD_le_treeDmax hT d Tmax
    · exact Finset.sup'_le hne
        (fun T : RootedTree G r => treeD d T)
        (fun T _ => hmax T (Finset.mem_univ T))
  have hb := F_vec_mem_Icc_of_ne G W hW hT d
  refine ⟨Tmin, Tmax, fun T => ⟨hmin T (Finset.mem_univ T), hmax T (Finset.mem_univ T)⟩, ?_⟩
  rw [hminv, hmaxv]
  exact hb

/-- **C3, centered log-response box.** The centered `logResponse` lies in the
induced difference box
`[min_T treeD_r - ∑_k π_k max_T treeD_k, max_T treeD_r - ∑_k π_k min_T treeD_k]`
with `π_k = steadyState G W k`. (This is the correctly induced box; a per-root
spread bound alone does not hold when different roots have different ranges.) -/
theorem logResponse_mem_box {N : ℕ} (G : Fin N → Fin N → Prop) [DecidableRel G]
    (W : Fin N → Fin N → ℝ) (hW : ∀ u v, G u v → 0 < W u v)
    (hConn : ∀ a b, Relation.ReflTransGen G a b)
    (d : Fin N × Fin N → ℝ) (r : Fin N) :
    treeDmin (trees_of_strongly_connected hConn r) d -
        ∑ k, steadyState G W k *
          treeDmax (trees_of_strongly_connected hConn k) d ≤
      logResponse G W d r ∧
    logResponse G W d r ≤
      treeDmax (trees_of_strongly_connected hConn r) d -
        ∑ k, steadyState G W k *
          treeDmin (trees_of_strongly_connected hConn k) d := by
  have hden (k : Fin N) : 0 < treeSum G W k := treeSum_pos_of_connected G W hConn hW k
  have hss (k : Fin N) : 0 ≤ steadyState G W k := by
    unfold steadyState
    exact div_nonneg (hden k).le
      (Finset.sum_nonneg fun j _ => (hden j).le)
  have hFr := F_vec_mem_Icc_of_ne G W hW (trees_of_strongly_connected hConn r) d
  have hFk (k : Fin N) :=
    F_vec_mem_Icc_of_ne G W hW (trees_of_strongly_connected hConn k) d
  unfold logResponse
  constructor
  · have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hFk k).2 (hss k)
    linarith [hFr.1]
  · have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hFk k).1 (hss k)
    linarith [hFr.2]

/-! ### Tree variance and its ray identity -/

/-- Variance of `treeD d` under the tree-weight distribution at root `r`. -/
noncomputable def treeVariance {N : ℕ} (G : Fin N → Fin N → Prop) [DecidableRel G]
    (W : Fin N → Fin N → ℝ) (d : Fin N × Fin N → ℝ) (r : Fin N) : ℝ :=
  (∑ T : RootedTree G r, (treeWeight W T / treeSum G W r) * (treeD d T) ^ 2)
    - (∑ T : RootedTree G r, (treeWeight W T / treeSum G W r) * treeD d T) ^ 2

/-- Log-linear ray of edge weights `W_t(a,b) = W(a,b) exp (t d(a,b))`. -/
def rayWeights {N : ℕ} (W : Fin N → Fin N → ℝ) (d : Fin N × Fin N → ℝ) (t : ℝ) :
    Fin N → Fin N → ℝ :=
  fun u v => W u v * Real.exp (t * d (u, v))

/-- Tree weights factor along the ray as `treeWeight W T * exp (t * treeD d T)`. -/
theorem treeWeight_ray {N : ℕ} {G : Fin N → Fin N → Prop} {r : Fin N}
    (W : Fin N → Fin N → ℝ) (d : Fin N × Fin N → ℝ) (t : ℝ) (T : RootedTree G r) :
    treeWeight (rayWeights W d t) T = treeWeight W T * Real.exp (t * treeD d T) := by
  unfold rayWeights treeWeight
  calc
    ∏ v ∈ Finset.univ.erase r, W v (T.parent v) * Real.exp (t * d (v, T.parent v))
        = (∏ v ∈ Finset.univ.erase r, W v (T.parent v)) *
            ∏ v ∈ Finset.univ.erase r, Real.exp (t * d (v, T.parent v)) :=
          Finset.prod_mul_distrib
    _ = (∏ v ∈ Finset.univ.erase r, W v (T.parent v)) *
            Real.exp (t * treeD d T) := by
          congr 1
          rw [← Real.exp_sum, treeD_eq_sum_erase d T, Finset.mul_sum]

private theorem hasDerivAt_sum_wexp_zero {ι : Type*} [Fintype ι] (w D : ι → ℝ) :
    HasDerivAt (fun t : ℝ => ∑ i, w i * Real.exp (t * D i)) (∑ i, w i * D i) 0 := by
  have hterm (i : ι) : HasDerivAt (fun t : ℝ => w i * Real.exp (t * D i))
      (w i * D i) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => t * D i) (D i) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (D i)
    have hcm := hlin.exp.const_mul (w i)
    simpa [mul_comm, mul_left_comm, mul_assoc] using hcm
  simpa using HasDerivAt.fun_sum fun i _ => hterm i

private theorem hasDerivAt_sum_wexp_mul_zero {ι : Type*} [Fintype ι] (w D : ι → ℝ) :
    HasDerivAt (fun t : ℝ => ∑ i, w i * Real.exp (t * D i) * D i)
      (∑ i, w i * D i ^ 2) 0 := by
  have hterm (i : ι) :
      HasDerivAt (fun t : ℝ => w i * Real.exp (t * D i) * D i) (w i * D i ^ 2) 0 := by
    have h0 : HasDerivAt (fun t : ℝ => w i * Real.exp (t * D i)) (w i * D i) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => t * D i) (D i) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (D i)
      have hcm := hlin.exp.const_mul (w i)
      simpa [mul_comm, mul_left_comm, mul_assoc] using hcm
    have h := h0.mul_const (D i)
    simpa [mul_assoc, pow_two] using h
  simpa using HasDerivAt.fun_sum fun i _ => hterm i

/-- **C3, ray variance identity (`HasDerivAt` form).** Along the log-linear ray
`W_t = W * exp (t d)`, `F_vec` has derivative `treeVariance` at `t = 0`. -/
theorem F_vec_ray_hasDerivAt_var {N : ℕ} (G : Fin N → Fin N → Prop) [DecidableRel G]
    (W : Fin N → Fin N → ℝ) (hW : ∀ u v, G u v → 0 < W u v)
    (hConn : ∀ a b, Relation.ReflTransGen G a b)
    (d : Fin N × Fin N → ℝ) (r : Fin N) :
    HasDerivAt (fun t : ℝ => F_vec G (rayWeights W d t) d r)
      (treeVariance G W d r) 0 := by
  classical
  let wb : RootedTree G r → ℝ := fun T => treeWeight W T
  let Db : RootedTree G r → ℝ := fun T => treeD d T
  let Nfun : ℝ → ℝ := fun t =>
    ∑ T : RootedTree G r, wb T * Real.exp (t * Db T) * Db T
  let Zfun : ℝ → ℝ := fun t =>
    ∑ T : RootedTree G r, wb T * Real.exp (t * Db T)
  have hZ : HasDerivAt Zfun (∑ T : RootedTree G r, wb T * Db T) 0 :=
    hasDerivAt_sum_wexp_zero wb Db
  have hN : HasDerivAt Nfun (∑ T : RootedTree G r, wb T * Db T ^ 2) 0 :=
    hasDerivAt_sum_wexp_mul_zero wb Db
  have hZval : Zfun 0 = treeSum G W r := by
    simp [Zfun, wb, treeSum]
  have hZ0 : Zfun 0 ≠ 0 := by
    rw [hZval]
    exact (treeSum_pos_of_connected G W hConn hW r).ne'
  have hratio := hN.div hZ hZ0
  have hF_eq : ∀ t : ℝ, F_vec G (rayWeights W d t) d r = Nfun t / Zfun t := by
    intro t
    rw [F_vec_eq_tree_average G (rayWeights W d t) d]
    congr 1
    · apply Finset.sum_congr rfl
      intro T _
      rw [treeWeight_ray]
    · unfold treeSum Zfun
      apply Finset.sum_congr rfl
      intro T _
      rw [treeWeight_ray]
  have hvar_rw : treeVariance G W d r =
      ((∑ T : RootedTree G r, wb T * Db T ^ 2) * treeSum G W r -
        (∑ T : RootedTree G r, wb T * Db T) ^ 2) / treeSum G W r ^ 2 := by
    unfold treeVariance
    dsimp only [wb, Db]
    have hden : treeSum G W r ≠ 0 :=
      (treeSum_pos_of_connected G W hConn hW r).ne'
    have hsq : ∑ T : RootedTree G r,
          (treeWeight W T / treeSum G W r) * treeD d T ^ 2 =
        (∑ T : RootedTree G r, treeWeight W T * treeD d T ^ 2) / treeSum G W r := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro T _
      ring
    have hlin : ∑ T : RootedTree G r,
          (treeWeight W T / treeSum G W r) * treeD d T =
        (∑ T : RootedTree G r, treeWeight W T * treeD d T) / treeSum G W r := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro T _
      ring
    rw [hsq, hlin]
    field_simp
  have hratio' : HasDerivAt (Nfun / Zfun) (treeVariance G W d r) 0 := by
    convert hratio using 1
    rw [hvar_rw]
    simp only [hZval]
    have hNval : Nfun 0 = ∑ T : RootedTree G r, wb T * Db T := by
      simp [Nfun]
    simp only [hNval]
    ring
  have heq : (fun t : ℝ => F_vec G (rayWeights W d t) d r) =ᶠ[nhds 0] (Nfun / Zfun) := by
    filter_upwards with t
    rw [Pi.div_apply]
    simpa [Nfun, Zfun] using hF_eq t
  exact hratio'.congr_of_eventuallyEq heq

/-- **C3, ray variance identity (`deriv` form).** -/
theorem F_vec_ray_deriv_eq_variance {N : ℕ} (G : Fin N → Fin N → Prop) [DecidableRel G]
    (W : Fin N → Fin N → ℝ) (hW : ∀ u v, G u v → 0 < W u v)
    (hConn : ∀ a b, Relation.ReflTransGen G a b)
    (d : Fin N × Fin N → ℝ) (r : Fin N) :
    deriv (fun t : ℝ => F_vec G (rayWeights W d t) d r) 0 =
      treeVariance G W d r :=
  (F_vec_ray_hasDerivAt_var G W hW hConn d r).deriv

/-! ### Finite variance and Popoviciu bounds -/

private lemma finite_variance_eq {ι : Type*} [Fintype ι] (p x : ι → ℝ)
    (hsum : ∑ i, p i = 1) :
    (∑ i, p i * x i ^ 2) - (∑ i, p i * x i) ^ 2 =
      ∑ i, p i * (x i - ∑ j, p j * x j) ^ 2 := by
  have hstep : (∑ i, p i * x i ^ 2) - (∑ i, p i * x i) ^ 2 =
      ∑ i, (p i * x i ^ 2 - 2 * (∑ j, p j * x j) * (p i * x i) +
        (∑ j, p j * x j) ^ 2 * p i) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hsum, mul_one]
    ring
  rw [hstep]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma finite_variance_nonneg {ι : Type*} [Fintype ι] (p x : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    0 ≤ (∑ i, p i * x i ^ 2) - (∑ i, p i * x i) ^ 2 := by
  rw [finite_variance_eq p x hsum]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)

private lemma finite_popoviciu {ι : Type*} [Fintype ι] (p x : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    {m M : ℝ} (hlo : ∀ i, m ≤ x i) (hhi : ∀ i, x i ≤ M) :
    (∑ i, p i * x i ^ 2) - (∑ i, p i * x i) ^ 2 ≤ (M - m) ^ 2 / 4 := by
  let a := (M + m) / 2
  have hVar_a : (∑ i, p i * x i ^ 2) - (∑ i, p i * x i) ^ 2 =
      (∑ i, p i * (x i - a) ^ 2) - (∑ i, p i * x i - a) ^ 2 := by
    have hexp : ∑ i, p i * (x i - a) ^ 2 =
        (∑ i, p i * x i ^ 2) - 2 * a * (∑ i, p i * x i) + a ^ 2 := by
      have : ∀ i, p i * (x i - a) ^ 2 =
          p i * x i ^ 2 - 2 * a * (p i * x i) + a ^ 2 * p i := by
        intro i
        ring
      simp_rw [this]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, ← Finset.mul_sum, hsum, mul_one]
    rw [hexp]
    ring
  have hb : ∀ i, (x i - a) ^ 2 ≤ (M - m) ^ 2 / 4 := by
    intro i
    have ha : a = (M + m) / 2 := rfl
    have hlow : -((M - m) / 2) ≤ x i - a := by
      have hxi : m ≤ x i := hlo i
      have h1 : a - x i ≤ (M + m) / 2 - m := by linarith [ha]
      have h2 : (M + m) / 2 - m = (M - m) / 2 := by ring
      linarith
    have hhigh : x i - a ≤ (M - m) / 2 := by
      have hxi : x i ≤ M := hhi i
      have h1 : x i - a ≤ M - (M + m) / 2 := by linarith [ha]
      have h2 : M - (M + m) / 2 = (M - m) / 2 := by ring
      linarith
    have h3 : |x i - a| ≤ (M - m) / 2 := abs_le.mpr ⟨hlow, hhigh⟩
    have h4 : |x i - a| ^ 2 ≤ ((M - m) / 2) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [sq_abs] at h4
    calc
      (x i - a) ^ 2 ≤ ((M - m) / 2) ^ 2 := h4
      _ = (M - m) ^ 2 / 4 := by ring
  have hle_sum : ∑ i, p i * (x i - a) ^ 2 ≤ (M - m) ^ 2 / 4 := by
    calc
      ∑ i, p i * (x i - a) ^ 2
          ≤ ∑ i, p i * ((M - m) ^ 2 / 4) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (hp i)
      _ = (M - m) ^ 2 / 4 := by
            rw [← Finset.sum_mul, hsum, one_mul]
  rw [hVar_a]
  have hnn : 0 ≤ (∑ i, p i * x i - a) ^ 2 := sq_nonneg _
  linarith

theorem treeVariance_nonneg {N : ℕ} (G : Fin N → Fin N → Prop) [DecidableRel G]
    (W : Fin N → Fin N → ℝ) (hW : ∀ u v, G u v → 0 < W u v)
    (hConn : ∀ a b, Relation.ReflTransGen G a b)
    (d : Fin N × Fin N → ℝ) (r : Fin N) :
    0 ≤ treeVariance G W d r := by
  have hden : 0 < treeSum G W r := treeSum_pos_of_connected G W hConn hW r
  unfold treeVariance
  apply finite_variance_nonneg
  · intro T
    exact div_nonneg (treeWeight_pos hW T).le hden.le
  · rw [← Finset.sum_div]
    exact div_self hden.ne'

theorem treeVariance_le_popoviciu {N : ℕ} (G : Fin N → Fin N → Prop) [DecidableRel G]
    (W : Fin N → Fin N → ℝ) (hW : ∀ u v, G u v → 0 < W u v)
    (hConn : ∀ a b, Relation.ReflTransGen G a b)
    (d : Fin N × Fin N → ℝ) (r : Fin N) :
    treeVariance G W d r ≤
      (treeScoreSpread (trees_of_strongly_connected hConn r) d) ^ 2 / 4 := by
  have hT : Nonempty (RootedTree G r) := trees_of_strongly_connected hConn r
  have hden : 0 < treeSum G W r := treeSum_pos_of_connected G W hConn hW r
  have hp : ∀ T : RootedTree G r, 0 ≤ treeWeight W T / treeSum G W r :=
    fun T => div_nonneg (treeWeight_pos hW T).le hden.le
  have hsum : ∑ T : RootedTree G r, treeWeight W T / treeSum G W r = 1 := by
    rw [← Finset.sum_div]
    exact div_self hden.ne'
  have h := finite_popoviciu
    (fun T : RootedTree G r => treeWeight W T / treeSum G W r)
    (fun T => treeD d T) hp hsum
    (m := treeDmin hT d) (M := treeDmax hT d)
    (fun T => treeDmin_le_treeD hT d T) (fun T => treeD_le_treeDmax hT d T)
  simpa [treeVariance, treeScoreSpread] using h

/-- **C3, Popoviciu bound for the ray derivative.**
`d/dt F_vec(W_t, d, r)|_{t=0} = Var(treeD) ≤ spread^2 / 4`, and in particular it
lies in `[0, spread^2 / 4]`. -/
theorem F_vec_ray_deriv_le_popoviciu {N : ℕ} (G : Fin N → Fin N → Prop) [DecidableRel G]
    (W : Fin N → Fin N → ℝ) (hW : ∀ u v, G u v → 0 < W u v)
    (hConn : ∀ a b, Relation.ReflTransGen G a b)
    (d : Fin N × Fin N → ℝ) (r : Fin N) :
    deriv (fun t : ℝ => F_vec G (rayWeights W d t) d r) 0 ≤
      (treeScoreSpread (trees_of_strongly_connected hConn r) d) ^ 2 / 4 := by
  rw [F_vec_ray_deriv_eq_variance G W hW hConn d r]
  exact treeVariance_le_popoviciu G W hW hConn d r

/-! ### Bridge to the dominant-family singleton-face limit -/

/-- **C3, dominant-family limit bridge.** A uniquely constructable family `σ`
is dominant (`all_N_si1`); if the exposed face in direction `ℓ` is the singleton
`{σ}`, then `F_vec` along the log-linear ray `W_t = exp(t ℓ)` converges to the
family score `G_factor d σ`. This states only the score limit of that family
and makes no claim that it is a box endpoint of `treeD d`. -/
theorem dominant_family_limit_bridge {N : ℕ} (G : Fin N → Fin N → Prop) [DecidableRel G]
    (σ : TreeFamily G) (ℓ d : Fin N × Fin N → ℝ)
    (h : faceFamilies G ℓ = {σ}) :
    IsUniquelyConstructable G σ ∧ IsDominant G σ ∧
      Filter.Tendsto (fun t : ℝ => F_vec G (fun a b => Real.exp (t * ℓ (a, b))) d)
        Filter.atTop (nhds (G_factor d σ)) := by
  obtain ⟨hu, ht⟩ := tendsto_F_vec_singleton G ℓ d h
  exact ⟨hu, (all_N_si1 G σ).mp hu, ht⟩

end

end Conjectures.MechanismFalsification.TreeResponse
