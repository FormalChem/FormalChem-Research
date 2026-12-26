module

public import FormalChemResearch.MoharMedians.General.Integrality
public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators
open Matrix FormalChemResearch.MoharMedians

namespace FormalChemResearch.MoharMedians.Extensions

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem quadratic_in_eigenbasis {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (z : V → ℝ) (s : ℝ) :
    let U : Matrix V V ℝ := hA.eigenvectorUnitary
    s * ((U *ᵥ z) ⬝ᵥ (A *ᵥ (U *ᵥ z))) =
      ∑ i, (s * hA.eigenvalues i) * z i ^ 2 := by
  dsimp only
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  let D := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues : V → ℝ)
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hAU : A * U = U * D := by
    calc
      A * U = (U * D * star U) * U := by
        congr 1
        exact hA.spectral_theorem
      _ = U * D := by rw [mul_assoc, hU, mul_one]
  have htranspose : Uᵀ = star U := by simp [Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [mulVec_mulVec, hAU, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose, htranspose, mulVec_mulVec, hU, one_mulVec]
  simp only [dotProduct, mulVec_diagonal, D, Function.comp_apply, RCLike.ofReal_real_eq_id,
    id_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem eigenbasis_preserves_squares {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (z : V → ℝ) :
    let U : Matrix V V ℝ := hA.eigenvectorUnitary
    ∑ i, (U *ᵥ z) i ^ 2 = ∑ i, z i ^ 2 := by
  dsimp only
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  have hU : Uᵀ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  change ∑ i, (U *ᵥ z) i ^ 2 = _
  simpa only [dotProduct, pow_two] using
    (show (U *ᵥ z) ⬝ᵥ (U *ᵥ z) = z ⬝ᵥ z by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hU, one_mulVec])

/-- A subspace on which the quadratic form is at most the threshold has
codimension at least the size of the strict spectral tail. -/
theorem card_eigenvalue_tail_add_finrank_le {A : Matrix V V ℝ} (hA : A.IsHermitian)
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (f : W →ₗ[ℝ] V → ℝ) (hf : Function.Injective f) (s t : ℝ)
    (hform : ∀ y : W, s * (f y ⬝ᵥ (A *ᵥ f y)) ≤ t * ∑ i, (f y i) ^ 2) :
    Fintype.card {i : V // t < s * hA.eigenvalues i} + Module.finrank ℝ W ≤
      Fintype.card V := by
  classical
  let T := {i : V // t < s * hA.eigenvalues i}
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  let E : (T → ℝ) →ₗ[ℝ] V → ℝ := LinearMap.pi fun i =>
    if hi : t < s * hA.eigenvalues i then LinearMap.proj (⟨i, hi⟩ : T) else 0
  have e_apply (z : T → ℝ) (i : V) :
      E z i = if hi : t < s * hA.eigenvalues i then z ⟨i, hi⟩ else 0 := by
    by_cases hi : t < s * hA.eigenvalues i <;> simp [E, hi]
  let g := U.mulVecLin.comp E
  have g_apply (z : T → ℝ) : g z = U *ᵥ E z := rfl
  have g_inj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have hU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    have hz' : E z = 0 := by
      have := congrArg (fun x => star U *ᵥ x) hz
      simpa [g_apply, mulVec_mulVec, hU] using this
    funext i
    simpa [e_apply, i.property] using congrFun hz' i
  have hstrict (z : T → ℝ) (hz : z ≠ 0) :
      t * ∑ i, (g z i) ^ 2 < s * (g z ⬝ᵥ (A *ᵥ g z)) := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
    rw [g_apply, quadratic_in_eigenbasis hA (E z) s,
      eigenbasis_preserves_squares hA (E z), Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro i _
      by_cases hi : t < s * hA.eigenvalues i
      · exact mul_le_mul_of_nonneg_right hi.le (sq_nonneg _)
      · simp [e_apply, hi]
    · refine ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_right j.property ?_⟩
      exact sq_pos_of_ne_zero (by simpa [e_apply, j.property] using hj)
  have hdisjoint : Disjoint (LinearMap.range g) (LinearMap.range f) := by
    rw [disjoint_iff_inf_le]
    rintro x ⟨⟨z, rfl⟩, ⟨y, hy⟩⟩
    by_cases hz : z = 0
    · simp [hz]
    · exact False.elim ((hstrict z hz).not_ge (hy ▸ hform y))
  have hdim := Submodule.finrank_add_finrank_le_of_disjoint hdisjoint
  simpa [LinearMap.finrank_range_of_inj g_inj, LinearMap.finrank_range_of_inj hf, T] using hdim

/-- A principal quadratic-form bound limits the strict spectral tail to the
number of omitted coordinates. -/
theorem card_eigenvalue_tail_le_compl {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (S : Finset V) (s t : ℝ)
    (hform : ∀ x : V → ℝ, (∀ i ∉ S, x i = 0) →
      s * (x ⬝ᵥ (A *ᵥ x)) ≤ t * ∑ i, x i ^ 2) :
    Fintype.card {i : V // t < s * hA.eigenvalues i} ≤ Fintype.card V - S.card := by
  classical
  let E : (S → ℝ) →ₗ[ℝ] V → ℝ := LinearMap.pi fun i =>
    if hi : i ∈ S then LinearMap.proj (⟨i, hi⟩ : S) else 0
  have e_apply (z : S → ℝ) (i : V) : E z i = if hi : i ∈ S then z ⟨i, hi⟩ else 0 := by
    by_cases hi : i ∈ S <;> simp [E, hi]
  have hinj : Function.Injective E := by
    intro x y hxy
    funext i
    simpa [e_apply, i.property] using congrFun hxy i
  have hdim := card_eigenvalue_tail_add_finrank_le hA E hinj s t fun y =>
    hform _ fun i hi => by simp [e_apply, hi]
  have hcard : Module.finrank ℝ (S → ℝ) = S.card := by simp
  omega

section GraphBounds

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem upper_median_of_tail [Nonempty V] (s : ℝ)
    (htail : 2 * Fintype.card {i : V // s < adjacencyEigenvalue G i} < Fintype.card V) :
    (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues₀
      ⟨(Fintype.card V - 1)/2, by have := Fintype.card_pos (α := V); omega⟩ ≤ s := by
  classical
  let n := Fintype.card V
  let hA := Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G
  let m : Fin n := ⟨(n-1)/2, by have := Fintype.card_pos (α := V); omega⟩
  let reorder : Fin n ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  change hA.eigenvalues₀ m ≤ s
  by_contra! h
  let f (j : Fin (m.val + 1)) : {i : V // s < adjacencyEigenvalue G i} :=
    ⟨reorder ⟨j.val, by have := m.isLt; omega⟩, by
      change s < hA.eigenvalues₀ (reorder.symm (reorder _))
      rw [Equiv.symm_apply_apply]
      exact h.trans_le (hA.eigenvalues₀_antitone (show _ ≤ m from Nat.lt_succ_iff.mp j.isLt))⟩
  have hf : Function.Injective f := by
    intro a b hab
    have he := reorder.injective (congrArg Subtype.val hab)
    exact Fin.ext (congrArg (fun i : Fin n => i.val) he)
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin, m] at hc
  omega

theorem median_abs_of_tails [Nonempty V] (s : ℝ)
    (hpos : 2 * Fintype.card {i : V // s < adjacencyEigenvalue G i} < Fintype.card V)
    (hneg : 2 * Fintype.card {i : V // adjacencyEigenvalue G i < -s} < Fintype.card V) :
    |(Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues₀
        ⟨(Fintype.card V - 1)/2, by have := Fintype.card_pos (α := V); omega⟩| ≤ s ∧
    |(Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues₀
        ⟨Fintype.card V/2, by have := Fintype.card_pos (α := V); omega⟩| ≤ s := by
  have hu := upper_median_of_tail G s hpos
  have hl := lower_median_of_neg_tail_lt G (-s) hneg
  have hm := (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues₀_antitone
    (show (⟨(Fintype.card V - 1)/2, by have := Fintype.card_pos (α := V); omega⟩ :
      Fin (Fintype.card V)) ≤ ⟨Fintype.card V/2, by have := Fintype.card_pos (α := V); omega⟩
      from Nat.div_le_div_right (Nat.sub_le _ _))
  exact ⟨abs_le.mpr ⟨hl.trans hm, hu⟩, abs_le.mpr ⟨hl, hm.trans hu⟩⟩

/-- Both central adjacency eigenvalues lie in the symmetric interval. -/
def MedianAbsLe [Nonempty V] (t : ℝ) : Prop :=
  |(Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues₀
      ⟨(Fintype.card V - 1)/2, by have := Fintype.card_pos (α := V); omega⟩| ≤ t ∧
  |(Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues₀
      ⟨Fintype.card V/2, by have := Fintype.card_pos (α := V); omega⟩| ≤ t

/-- A strict majority supporting a bounded principal form controls both medians. -/
theorem median_abs_le_of_principal_form [Nonempty V] (S : Finset V) (t : ℝ)
    (hsize : Fintype.card V < 2 * S.card)
    (hform : ∀ x : V → ℝ, (∀ i ∉ S, x i = 0) →
      |x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)| ≤ t * ∑ i, x i ^ 2) :
    MedianAbsLe G t := by
  have hp := card_eigenvalue_tail_le_compl (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G) S 1 t
    fun x hx => by simpa using (le_abs_self _).trans (hform x hx)
  have hn := card_eigenvalue_tail_le_compl (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G) S (-1) t
    fun x hx => by simpa using (neg_le_abs _).trans (hform x hx)
  change Fintype.card {i : V // t < 1 * adjacencyEigenvalue G i} ≤ _ at hp
  change Fintype.card {i : V // t < (-1) * adjacencyEigenvalue G i} ≤ _ at hn
  simp only [one_mul] at hp
  simp only [neg_mul, one_mul, lt_neg] at hn
  have := Finset.card_le_univ S
  exact median_abs_of_tails G t (by omega) (by omega)

/-- A lower quadratic bound on a majority principal submatrix bounds the
lower median, independently of the upper tail. -/
theorem lower_median_of_principal_form [Nonempty V] (S : Finset V) (t : ℝ)
    (hsize : Fintype.card V < 2 * S.card)
    (hform : ∀ x : V → ℝ, (∀ i ∉ S, x i = 0) →
      -t * (∑ i, x i ^ 2) ≤ x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)) :
    -t ≤ (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues₀
      ⟨Fintype.card V/2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩ := by
  have hn := card_eigenvalue_tail_le_compl (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G) S (-1) t
    fun x hx => by simpa [neg_mul] using neg_le_neg (hform x hx)
  change Fintype.card {i : V // t < (-1) * adjacencyEigenvalue G i} ≤ _ at hn
  simp only [neg_mul, one_mul, lt_neg] at hn
  have := Finset.card_le_univ S
  exact lower_median_of_neg_tail_lt G (-t) (by omega)

/-- When the majority induced subgraph is a disjoint union of cliques,
its adjacency plus the identity is a Gram matrix. -/
theorem lower_median_ge_neg_one_of_induced_cliques [Nonempty V] (S : Finset V)
    (hsize : Fintype.card V < 2 * S.card) (label : V → V)
    (hclique : ∀ i ∈ S, ∀ j ∈ S, G.Adj i j ↔ i ≠ j ∧ label i = label j) :
    -(1 : ℝ) ≤ (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues₀
      ⟨Fintype.card V/2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩ := by
  apply lower_median_of_principal_form G S 1 hsize
  intro x hx
  let B : Matrix V V ℝ := Matrix.of fun c i => if c = label i then 1 else 0
  have hB (i j : V) : (Bᵀ * B) i j = if label i = label j then 1 else 0 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, B, Matrix.of_apply]
    rw [Finset.sum_eq_single (label i)]
    · simp
    · intro l _ hl
      simp [hl]
    · simp
  have he (i j : V) (hi : i ∈ S) (hj : j ∈ S) :
      (G.adjMatrix ℝ + 1) i j = (Bᵀ * B) i j := by
    by_cases hij : i = j
    · subst j
      simp [SimpleGraph.adjMatrix_apply, hB]
    · simp [SimpleGraph.adjMatrix_apply, hclique i hi j hj, hij, hB]
  have hquad :
      x ⬝ᵥ ((G.adjMatrix ℝ + 1) *ᵥ x) = x ⬝ᵥ ((Bᵀ * B) *ᵥ x) := by
    simp only [Matrix.dot_mulVec_eq_sum_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · rw [he i j hi hj]
    · simp [hx j hj]
    · simp [hx i hi]
    · simp [hx i hi]
  have hnn : 0 ≤ x ⬝ᵥ ((Bᵀ * B) *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [← hquad, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add] at hnn
  have hsq : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, pow_two]
  linarith

omit [DecidableEq V] in
theorem quad_supported (S : Finset V) (x : V → ℝ) (hx : ∀ i ∉ S, x i = 0) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = ∑ i ∈ S, ∑ j ∈ S.filter (G.Adj i), x i * x j := by
  classical
  simp only [dotProduct, G.adjMatrix_mulVec_apply, Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [hx i hi])]
  apply Finset.sum_congr rfl
  intro i _
  apply (Finset.sum_subset (show S.filter (G.Adj i) ⊆ G.neighborFinset i from by
    intro j hj
    exact (G.mem_neighborFinset i j).mpr (Finset.mem_filter.mp hj).2) _).symm
  intro j hj hnot
  have hjs : j ∉ S :=
    fun h => hnot (Finset.mem_filter.mpr ⟨h, (G.mem_neighborFinset i j).mp hj⟩)
  simp [hx j hjs]

omit [Fintype V] [DecidableEq V] in
theorem sum_adj_swap (S : Finset V) (f : V → V → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S.filter (G.Adj i), f i j) =
      ∑ i ∈ S, ∑ j ∈ S.filter (G.Adj i), f j i := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : G.Adj i j <;> simp [h, G.adj_comm]

/-- Positive row weights certify a majority induced subgraph. -/
theorem median_abs_le_of_weighted_adjacency [Nonempty V] (S : Finset V) (t : ℝ)
    (hsize : Fintype.card V < 2 * S.card) (w : V → ℝ)
    (hw : ∀ i ∈ S, 0 < w i)
    (hrow : ∀ i ∈ S, ∑ j ∈ S.filter (G.Adj i), w j ≤ t * w i) :
    MedianAbsLe G t := by
  classical
  apply median_abs_le_of_principal_form G S t hsize
  intro x hx
  rw [quad_supported G S x hx]
  let f (i j : V) : ℝ := w j / w i * x i ^ 2
  have hAM (i j : V) (hi : i ∈ S) (hj : j ∈ S) :
      2 * |x i * x j| ≤ f i j + f j i := by
    apply le_of_mul_le_mul_right _ (mul_pos (hw i hi) (hw j hj))
    have h : (f i j + f j i) * (w i * w j) = (w j * x i)^2 + (w i * x j)^2 := by
      dsimp [f]
      field_simp [ne_of_gt (hw i hi), ne_of_gt (hw j hj)]
    rw [h, abs_mul, mul_pow, mul_pow, ← sq_abs (x i), ← sq_abs (x j)]
    nlinarith only [sq_nonneg (w j * |x i| - w i * |x j|)]
  have hsum : 2 * (∑ i ∈ S, ∑ j ∈ S.filter (G.Adj i), |x i * x j|) ≤
      2 * ∑ i ∈ S, ∑ j ∈ S.filter (G.Adj i), f i j := by
    simp only [Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ S, ∑ j ∈ S.filter (G.Adj i), (f i j + f j i) := by
        exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
          hAM i j hi (Finset.mem_filter.mp hj).1
      _ = _ := by
        simp only [Finset.sum_add_distrib, two_mul]
        rw [← sum_adj_swap G S f]
  have hsq : ∑ i ∈ S, x i ^ 2 = ∑ i, x i ^ 2 :=
    Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [hx i hi])
  calc
    _ ≤ ∑ i ∈ S, |∑ j ∈ S.filter (G.Adj i), x i * x j| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ i ∈ S, ∑ j ∈ S.filter (G.Adj i), |x i * x j| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ i ∈ S, ∑ j ∈ S.filter (G.Adj i), f i j := by linarith
    _ ≤ ∑ i ∈ S, t * x i ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have h := mul_le_mul_of_nonneg_right (hrow i hi) (sq_nonneg (x i))
      dsimp [f]
      simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← Finset.sum_mul]
      exact (div_le_iff₀ (hw i hi)).mpr (by convert h using 1; ring)
    _ = _ := by rw [← Finset.mul_sum, hsq]

/-- The local hypotheses describe precisely disjoint isolated vertices, edges and
three-vertex paths in the induced subgraph on the majority set. -/
theorem median_abs_le_sqrt_two_of_induced_paths [Nonempty V] (S : Finset V)
    (hsize : Fintype.card V < 2 * S.card)
    (hdeg : ∀ i ∈ S, (S.filter (G.Adj i)).card ≤ 2)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, G.Adj i j →
      (S.filter (G.Adj i)).card = 2 → (S.filter (G.Adj j)).card ≠ 2) :
    MedianAbsLe G (Real.sqrt 2) := by
  let t := Real.sqrt (2 : ℝ)
  have ht : t ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht0 : 0 < t := Real.sqrt_pos.2 (by norm_num)
  have ht1 : 1 ≤ t := by nlinarith
  let w (i : V) : ℝ := if (S.filter (G.Adj i)).card = 2 then t else 1
  apply median_abs_le_of_weighted_adjacency G S t hsize w
  · intro i _
    dsimp [w]
    split <;> positivity
  · intro i hi
    by_cases hw : (S.filter (G.Adj i)).card = 2
    · have hsum : (∑ j ∈ S.filter (G.Adj i), w j) = 2 := by
        rw [show (∑ j ∈ S.filter (G.Adj i), w j) =
            ∑ _j ∈ S.filter (G.Adj i), (1 : ℝ) from by
          apply Finset.sum_congr rfl
          intro j hj
          obtain ⟨hjs, ha⟩ := Finset.mem_filter.mp hj
          simp [w, hsep i hi j hjs ha hw]]
        simp [hw]
      simpa [w, hw, hsum, pow_two] using ht.ge
    · have hc : (S.filter (G.Adj i)).card ≤ 1 := by have := hdeg i hi; omega
      have hreal : ((S.filter (G.Adj i)).card : ℝ) ≤ 1 := by exact_mod_cast hc
      calc
        _ ≤ ∑ _j ∈ S.filter (G.Adj i), t := by
          exact Finset.sum_le_sum fun j _ => by by_cases hj : (S.filter (G.Adj j)).card = 2 <;>
            simp [w, hj, ht1]
        _ = ((S.filter (G.Adj i)).card : ℝ) * t := by simp
        _ ≤ t * w i := by simp only [w, hw, ite_false, mul_one]; nlinarith

end GraphBounds

section BlockInertia

variable {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- With one zero diagonal block, a single vector in the other block certifies
an additional direction on either side of the threshold. The absolute value
term accounts for edges within the other part. -/
theorem block_tail_le_of_one_vector (B : Matrix U W ℝ) (C : Matrix W W ℝ)
    (hC : C.IsHermitian) (z : W → ℝ) (hz : z ≠ 0) (t : ℝ) (ht : 0 < t)
    (hlocal : (∑ i, (B *ᵥ z) i ^ 2) + t * |z ⬝ᵥ (C *ᵥ z)| ≤
      t ^ 2 * ∑ i, z i ^ 2)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let A := Matrix.fromBlocks (0 : Matrix U U ℝ) B Bᵀ C
    let hA : A.IsHermitian :=
      Matrix.IsHermitian.fromBlocks Matrix.isHermitian_zero
        (Matrix.conjTranspose_eq_transpose_of_trivial B) hC
    Fintype.card {i // t < s * hA.eigenvalues i} + 1 ≤ Fintype.card W := by
  classical
  let A := Matrix.fromBlocks (0 : Matrix U U ℝ) B Bᵀ C
  let hA : A.IsHermitian :=
    Matrix.IsHermitian.fromBlocks Matrix.isHermitian_zero
      (Matrix.conjTranspose_eq_transpose_of_trivial B) hC
  let E : ((U → ℝ) × ℝ) →ₗ[ℝ] (U ⊕ W → ℝ) := LinearMap.pi fun i =>
    match i with
    | Sum.inl i => (LinearMap.proj i).comp (LinearMap.fst ℝ (U → ℝ) ℝ)
    | Sum.inr i => z i • LinearMap.snd ℝ (U → ℝ) ℝ
  have el (x : (U → ℝ) × ℝ) (i : U) : E x (.inl i) = x.1 i := rfl
  have er (x : (U → ℝ) × ℝ) (i : W) : E x (.inr i) = x.2 * z i := by
    change z i * x.2 = x.2 * z i
    ring
  have hinj : Function.Injective E := by
    intro x y he
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
    apply Prod.ext
    · funext i
      simpa only [el] using congrFun he (.inl i)
    · exact mul_right_cancel₀ (by simpa using hj) (by simpa only [er] using congrFun he (.inr j))
  have hfsq : s^2 = 1 := by rcases hs with h | h <;> norm_num [h]
  have hsgn : s * (z ⬝ᵥ (C *ᵥ z)) ≤ |z ⬝ᵥ (C *ᵥ z)| := by
    rcases hs with h | h
    · simpa [h] using le_abs_self (z ⬝ᵥ (C *ᵥ z))
    · simpa [h] using neg_le_abs (z ⬝ᵥ (C *ᵥ z))
  have hform (y : (U → ℝ) × ℝ) :
      s * (E y ⬝ᵥ (A *ᵥ E y)) ≤ t * ∑ i, E y i ^ 2 := by
    obtain ⟨x, a⟩ := y
    let b := B *ᵥ z
    have hx : E (x, a) = Sum.elim x (a • z) := by
      funext i
      cases i with
      | inl i => rfl
      | inr i => exact er (x, a) i
    have hquad : E (x, a) ⬝ᵥ (A *ᵥ E (x, a)) =
        2*a*(x ⬝ᵥ b) + a^2*(z ⬝ᵥ (C *ᵥ z)) := by
      have hcross : z ⬝ᵥ (Bᵀ *ᵥ x) = x ⬝ᵥ b := dotProduct_transpose_mulVec B z x
      have hl : (Sum.elim x (a • z)) ∘ Sum.inl = x := rfl
      have hr : (Sum.elim x (a • z)) ∘ Sum.inr = a • z := rfl
      rw [hx, fromBlocks_mulVec, hl, hr, sumElim_dotProduct_sumElim]
      simp only [zero_mulVec, zero_add, mulVec_smul, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hcross, b]
      ring
    have hnorm : ∑ i, E (x, a) i ^ 2 = (∑ i, x i ^ 2) + a^2*(∑ j, z j^2) := by
      rw [Fintype.sum_sum_type]
      simp only [el, er, mul_pow, ← Finset.mul_sum]
    have hsq : 0 ≤ ∑ i, (t * x i - s * a * b i)^2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hsq' : 0 ≤ t^2 * (∑ i, x i^2) - 2*t*s*a*(x ⬝ᵥ b) +
        a^2 * (∑ i, b i^2) := by
      refine hsq.trans_eq ?_
      calc
        _ = ∑ i, (t^2*x i^2 - (2*t*s*a)*(x i*b i) + a^2*b i^2) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [sub_sq, show (s*a*b i)^2 = a^2*b i^2 by simp [mul_pow, hfsq]]
          ring
        _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            dotProduct]
    have hbound : a^2 * ((∑ i, b i ^ 2) + t * (s * (z ⬝ᵥ (C *ᵥ z)))) ≤
        a^2 * (t ^ 2 * ∑ i, z i ^ 2) :=
      mul_le_mul_of_nonneg_left
        ((add_le_add_right (mul_le_mul_of_nonneg_left hsgn ht.le) _).trans hlocal) (sq_nonneg a)
    rw [hquad, hnorm]
    apply le_of_mul_le_mul_left _ ht
    nlinarith only [hsq', hbound]
  have hdim := card_eigenvalue_tail_add_finrank_le hA E hinj s t hform
  simp only [Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
    Fintype.card_sum] at hdim
  change Fintype.card {i // t < s * hA.eigenvalues i} + 1 ≤ Fintype.card W
  omega

/-- With an independent first part, any single vector satisfying the
one-vector bound certifies both medians even for a balanced partition. -/
theorem median_abs_le_of_independent_part_vector [Nonempty (U ⊕ W)]
    (G : SimpleGraph (U ⊕ W)) [DecidableRel G.Adj]
    (hind : ∀ i j : U, ¬ G.Adj (.inl i) (.inl j))
    (hsize : Fintype.card W ≤ Fintype.card U + 1)
    (z : W → ℝ) (hz : z ≠ 0) (t : ℝ) (ht : 0 < t)
    (hlocal :
      let B := (G.adjMatrix ℝ).submatrix Sum.inl Sum.inr
      let C := (G.adjMatrix ℝ).submatrix Sum.inr Sum.inr
      (∑ i, (B *ᵥ z) i ^ 2) + t * |z ⬝ᵥ (C *ᵥ z)| ≤ t ^ 2 * ∑ i, z i ^ 2) :
    MedianAbsLe G t := by
  classical
  let B := (G.adjMatrix ℝ).submatrix Sum.inl Sum.inr
  let C := (G.adjMatrix ℝ).submatrix Sum.inr Sum.inr
  have hG := Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G
  have hsym := G.isSymm_adjMatrix (α := ℝ)
  have hC : C.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    exact hsym.apply (Sum.inr i) (Sum.inr j)
  have hmat : Matrix.fromBlocks 0 B Bᵀ C = G.adjMatrix ℝ := by
    ext (i | i) (j | j)
    · simp [SimpleGraph.adjMatrix_apply, hind]
    · rfl
    · exact hsym.apply (Sum.inr i) (Sum.inl j)
    · rfl
  have htail (s : ℝ) (hs : s = 1 ∨ s = -1) :
      Fintype.card {i : U ⊕ W // t < s * adjacencyEigenvalue G i} + 1 ≤ Fintype.card W := by
    have hh := block_tail_le_of_one_vector B C hC z hz t ht hlocal s hs
    have he (i : U ⊕ W) : (show (Matrix.fromBlocks 0 B Bᵀ C).IsHermitian from
        Matrix.IsHermitian.fromBlocks Matrix.isHermitian_zero
          (Matrix.conjTranspose_eq_transpose_of_trivial B) hC).eigenvalues i =
          adjacencyEigenvalue G i := by
      let Q₁ : {A : Matrix (U ⊕ W) (U ⊕ W) ℝ // A.IsHermitian} :=
        ⟨_, Matrix.IsHermitian.fromBlocks Matrix.isHermitian_zero
          (Matrix.conjTranspose_eq_transpose_of_trivial B) hC⟩
      let Q₂ : {A : Matrix (U ⊕ W) (U ⊕ W) ℝ // A.IsHermitian} := ⟨_, hG⟩
      exact congrArg (fun Q => Q.property.eigenvalues i) (show Q₁ = Q₂ from Subtype.ext hmat)
    simpa only [he] using hh
  have hp := htail 1 (Or.inl rfl)
  have hn := htail (-1) (Or.inr rfl)
  simp only [one_mul] at hp
  simp only [neg_mul, one_mul, lt_neg] at hn
  apply median_abs_of_tails G t <;> rw [Fintype.card_sum] <;> omega

/-- A nonadjacent pair on the other side can supply the extra direction.
Each differing cross-neighbor contributes one to the squared difference. -/
theorem median_abs_le_sqrt_two_of_cross_neighbor_difference [Nonempty (U ⊕ W)]
    (G : SimpleGraph (U ⊕ W)) [DecidableRel G.Adj]
    (hind : ∀ i j : U, ¬ G.Adj (.inl i) (.inl j))
    (hsize : Fintype.card W ≤ Fintype.card U + 1)
    {u v : W} (huv : u ≠ v) (hno : ¬ G.Adj (.inr u) (.inr v))
    (hdiff : ∑ i : U, (G.adjMatrix ℝ (.inl i) (.inr u) -
      G.adjMatrix ℝ (.inl i) (.inr v)) ^ 2 ≤ 4) :
    MedianAbsLe G (Real.sqrt 2) := by
  let z : W → ℝ := Pi.single u 1 - Pi.single v 1
  have hz : z ≠ 0 := by
    intro h
    have hu := congrFun h u
    simp [z, Pi.single_eq_of_ne huv] at hu
  apply median_abs_le_of_independent_part_vector G hind hsize z hz _
    (Real.sqrt_pos.2 (by norm_num))
  dsimp only
  let B := (G.adjMatrix ℝ).submatrix Sum.inl Sum.inr
  let C := (G.adjMatrix ℝ).submatrix Sum.inr Sum.inr
  change (∑ i, (B *ᵥ z) i ^ 2) + Real.sqrt 2 * |z ⬝ᵥ (C *ᵥ z)| ≤
    (Real.sqrt 2)^2 * ∑ i, z i^2
  have hc : z ⬝ᵥ (C *ᵥ z) = 0 := by
    have huv' : ¬ G.Adj (Sum.inr v) (Sum.inr u) := fun h => hno h.symm
    simp [z, C, mulVec_sub, sub_dotProduct, dotProduct_sub,
      SimpleGraph.adjMatrix_apply, hno, huv']
  have hb (i : U) : (B *ᵥ z) i = G.adjMatrix ℝ (.inl i) (.inr u) -
      G.adjMatrix ℝ (.inl i) (.inr v) := by
    simp [z, B, Matrix.mulVec_sub]
  have hzi (i : W) : z i^2 = (if i = u then (1:ℝ) else 0) + if i = v then 1 else 0 := by
    by_cases hi : i = u
    · subst i
      simp [z, huv]
    · by_cases hj : i = v
      · subst i
        simp [z, huv.symm]
      · simp [z, hi, hj]
  have hznorm : ∑ i, z i ^ 2 = 2 := by
    simp_rw [hzi, Finset.sum_add_distrib]
    norm_num
  rw [hc, abs_zero, mul_zero, add_zero, Real.sq_sqrt (by norm_num), hznorm]
  simpa only [hb, show (2:ℝ)*2 = 4 by norm_num] using hdiff

end BlockInertia

end FormalChemResearch.MoharMedians.Extensions
