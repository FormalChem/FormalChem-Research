module

public import Chemlib.Structure.AdjacencySpectrum
public import Chemlib.Foundations.CourantFischer
public import FormalChem.Foundations.AlgebraicConnectivity
public import FormalChem.Foundations.SylvesterInertia
public import FormalChem.Foundations.WeylInequalities
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Positivity

@[expose] public section

open scoped BigOperators
open Matrix Unitary

namespace FormalChemResearch.MoharMedians

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def adjacencyEigenvalue (i : V) : ℝ := (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues i

theorem abs_eigenvalue_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d) (i : V) :
    |adjacencyEigenvalue G i| ≤ (d : ℝ) := by
  let hA := Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G
  let v : V → ℝ := ⇑(hA.eigenvectorBasis i)
  have hv : v ≠ 0 := by
    intro h
    apply hA.eigenvectorBasis.orthonormal.ne_zero i
    exact WithLp.ofLp_injective _ h
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => |v j|) ⟨i, by simp⟩
  have hjpos : 0 < |v j| := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
    exact (abs_pos.mpr hk).trans_le (hj k (by simp))
  have he := congrFun (hA.mulVec_eigenvectorBasis i) j
  change (G.adjMatrix ℝ *ᵥ v) j = adjacencyEigenvalue G i * v j at he
  rw [G.adjMatrix_mulVec_apply] at he
  apply le_of_mul_le_mul_right _ hjpos
  calc
    |adjacencyEigenvalue G i| * |v j| = |∑ k ∈ G.neighborFinset j, v k| := by rw [← abs_mul, he]
    _ ≤ ∑ k ∈ G.neighborFinset j, |v k| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _k ∈ G.neighborFinset j, |v j| :=
      Finset.sum_le_sum fun k _ => hj k (by simp)
    _ = (G.degree j : ℝ) * |v j| := by simp
    _ ≤ (d : ℝ) * |v j| := mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg j) (abs_nonneg _)

theorem trace_adj_pow_eq (k : ℕ) :
    (G.adjMatrix ℝ ^ k).trace = ∑ i, adjacencyEigenvalue G i ^ k := by
  let hA := Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G
  let U := hA.eigenvectorUnitary
  let D := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues : V → ℝ)
  have hd : G.adjMatrix ℝ = conjStarAlgAut ℝ _ U D := hA.spectral_theorem
  rw [hd, ← map_pow, conjStarAlgAut_apply, Matrix.trace_mul_comm, ← mul_assoc]
  simp [D, Matrix.diagonal_pow, Matrix.trace, adjacencyEigenvalue]

theorem sum_eigenvalue : ∑ i, adjacencyEigenvalue G i = 0 := by
  simpa [adjacencyEigenvalue] using
    Chemlib.Structure.AdjacencySpectrum.sum_eigenvalues_eq_zero G

theorem sum_eigenvalue_sq : ∑ i, adjacencyEigenvalue G i ^ 2 = ∑ v, (G.degree v : ℝ) := by
  have h := Chemlib.Structure.AdjacencySpectrum.sum_sq_eigenvalues_eq_trace_sq G
  rw [pow_two] at h
  simp only [Matrix.trace, Matrix.diag, G.adjMatrix_mul_self_apply_self] at h
  simpa [adjacencyEigenvalue] using h

theorem sum_eigenvalue_sq_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d) :
    ∑ i, adjacencyEigenvalue G i ^ 2 ≤ (d : ℝ) * Fintype.card V := by
  rw [sum_eigenvalue_sq]
  calc
    _ ≤ ∑ _v : V, (d : ℝ) := Finset.sum_le_sum fun v _ => by exact_mod_cast hdeg v
    _ = _ := by simp [mul_comm]

noncomputable def twoStepCount (v w : V) : ℝ := (G.adjMatrix ℝ * G.adjMatrix ℝ) v w

theorem twoStepCount_nat (v w : V) :
    ∃ n : ℕ, twoStepCount G v w = n :=
  ⟨_, by simpa only [twoStepCount, pow_two] using G.adjMatrix_pow_apply_eq_card_walk (α := ℝ) 2 v w⟩

omit [DecidableEq V] in
theorem twoStepCount_diag (v : V) : twoStepCount G v v = G.degree v :=
  G.adjMatrix_mul_self_apply_self v

omit [DecidableEq V] in
theorem twoStepCount_total :
    ∑ v, ∑ w, twoStepCount G v w = ∑ v, (G.degree v : ℝ) ^ 2 := by
  have hrow (v : V) : ∑ w, twoStepCount G v w = ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) := by
    simp only [twoStepCount, G.adjMatrix_mul_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    have h := G.adjMatrix_mulVec_const_apply (α := ℝ) (a := 1) (v := u)
    simpa only [Matrix.mulVec, dotProduct, Function.const_apply, mul_one] using h
  simp only [hrow, G.neighborFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  simp_rw [show ∀ v, G.Adj v u ↔ G.Adj u v from fun v => G.adj_comm v u]
  rw [← Finset.sum_filter, ← G.neighborFinset_eq_filter]
  simp [pow_two]

theorem sum_fourth_eq :
    ∑ i, adjacencyEigenvalue G i ^ 4 = ∑ v, ∑ w, twoStepCount G v w ^ 2 := by
  let A := G.adjMatrix ℝ
  let B := A * A
  have hsym : B.IsSymm := by
    simpa only [pow_two] using (G.isSymm_adjMatrix (α := ℝ)).pow 2
  rw [← trace_adj_pow_eq, show G.adjMatrix ℝ ^ 4 = B * B from by
    change A ^ 4 = (A * A) * (A * A)
    noncomm_ring]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  change B v w * B w v = B v w ^ 2
  rw [pow_two, hsym.apply v w]

theorem sum_cube_eq :
    ∑ i, adjacencyEigenvalue G i ^ 3 = ∑ v, ∑ w ∈ G.neighborFinset v, twoStepCount G v w := by
  rw [← trace_adj_pow_eq, show G.adjMatrix ℝ ^ 3 = G.adjMatrix ℝ * (G.adjMatrix ℝ * G.adjMatrix ℝ) from by
    noncomm_ring]
  simp only [Matrix.trace, Matrix.diag, G.adjMatrix_mul_apply]
  have hsym : (G.adjMatrix ℝ * G.adjMatrix ℝ).IsSymm := by
    simpa only [pow_two] using (G.isSymm_adjMatrix (α := ℝ)).pow 2
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  rw [← G.adjMatrix_mul_apply]
  exact hsym.apply v w

theorem sum_eigenvalue_cube_nonneg : 0 ≤ ∑ i, adjacencyEigenvalue G i ^ 3 := by
  rw [sum_cube_eq]
  exact Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => by
    obtain ⟨n, hn⟩ := twoStepCount_nat G v w
    rw [hn]
    positivity

theorem twoStepCount_excess_nonneg (v w : V) :
    0 ≤ twoStepCount G v w ^ 2 - twoStepCount G v w := by
  obtain ⟨n, hn⟩ := twoStepCount_nat G v w
  rw [hn, sub_nonneg]
  exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n

theorem sum_fourth_excess :
    (∑ i, adjacencyEigenvalue G i ^ 4) =
      (∑ v, (2 * (G.degree v : ℝ) ^ 2 - G.degree v)) +
      ∑ v, ∑ w ∈ Finset.univ.erase v, (twoStepCount G v w ^ 2 - twoStepCount G v w) := by
  rw [sum_fourth_eq]
  have h (v : V) : (∑ w, twoStepCount G v w ^ 2) =
      (G.degree v : ℝ) ^ 2 - G.degree v + (∑ w, twoStepCount G v w) +
        ∑ w ∈ Finset.univ.erase v, (twoStepCount G v w ^ 2 - twoStepCount G v w) := by
    rw [← Finset.sum_erase_add _ (fun w => twoStepCount G v w) (Finset.mem_univ v),
      ← Finset.sum_erase_add _ (fun w => twoStepCount G v w ^ 2) (Finset.mem_univ v),
      twoStepCount_diag, Finset.sum_sub_distrib]
    ring
  simp_rw [h]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, twoStepCount_total]
  ring

theorem sum_degree_sq_le_eigenvalue_fourth :
    ∑ v, (2 * (G.degree v : ℝ) ^ 2 - G.degree v) ≤ ∑ i, adjacencyEigenvalue G i ^ 4 := by
  rw [sum_fourth_excess]
  exact le_add_of_nonneg_right <| Finset.sum_nonneg fun v _ =>
    Finset.sum_nonneg fun w _ => twoStepCount_excess_nonneg G v w

omit [DecidableEq V] in
theorem degree_moment_bound (d : ℕ) :
    (∑ v, ((4 * (d : ℝ) - 1) * G.degree v - (2 * (G.degree v : ℝ) ^ 2 - G.degree v))) ≤
      2 * (d : ℝ) ^ 2 * Fintype.card V := by
  calc
    _ ≤ ∑ _v : V, 2 * (d : ℝ) ^ 2 :=
      Finset.sum_le_sum fun v _ => by nlinarith [sq_nonneg ((G.degree v : ℝ) - d)]
    _ = _ := by simp [mul_comm]

theorem sum_eigenvalue_moment_bound (d : ℕ) :
    ∑ i, ((4 * (d : ℝ) - 1) * adjacencyEigenvalue G i ^ 2 - adjacencyEigenvalue G i ^ 4) ≤
      2 * (d : ℝ) ^ 2 * Fintype.card V := by
  have hf := sum_degree_sq_le_eigenvalue_fourth G
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hf
  have hm := degree_moment_bound G d
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_eigenvalue_sq] at hm ⊢
  linarith

theorem twoStepCount_induced_degree (v : V) (w : G.neighborSet v) :
    twoStepCount G v w = ((G.induce (G.neighborSet v)).degree w : ℝ) := by
  rw [twoStepCount, G.adjMatrix_mul_apply]
  simp only [G.adjMatrix_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map (f := .subtype (· ∈ G.neighborSet v)),
    G.map_neighborFinset_induce]
  congr 2
  ext u
  simp [G.adj_comm u w.val, and_comm]

theorem neighborhood_loss (v : V) {d : ℕ} (hd : Odd d) (hle : G.degree v ≤ d) :
    -(d : ℝ) + 1 ≤ ∑ w ∈ G.neighborFinset v, (twoStepCount G v w ^ 2 - 2 * twoStepCount G v w) := by
  classical
  let s := (G.neighborFinset v).filter (fun w => twoStepCount G v w = 1)
  have hs : s ⊆ G.neighborFinset v := Finset.filter_subset _ _
  have hc : s.card < d := by
    by_contra! h
    have he : s = G.neighborFinset v := Finset.eq_of_subset_of_card_le hs (by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact hle.trans h)
    have he' : (G.neighborFinset v).card = d := by
      rw [he] at h
      exact le_antisymm (by simpa only [SimpleGraph.card_neighborFinset_eq_degree] using hle) h
    let H := G.induce (G.neighborSet v)
    have hdeg (w : G.neighborSet v) : H.degree w = 1 := by
      have hw : w.val ∈ s := he ▸ (G.mem_neighborFinset v w.val).mpr w.property
      have hz := (Finset.mem_filter.mp hw).2
      rw [twoStepCount_induced_degree G v w] at hz
      exact_mod_cast hz
    have hcount : Fintype.card (G.neighborSet v) = d := by
      simpa only [SimpleGraph.neighborFinset_def, Set.toFinset_card] using he'
    have hsum := H.sum_degrees_eq_twice_card_edges
    simp only [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcount] at hsum
    obtain ⟨k, hk⟩ := hd
    omega
  have hbound : ∑ w ∈ G.neighborFinset v, (if twoStepCount G v w = 1 then (-1 : ℝ) else 0) ≤
      ∑ w ∈ G.neighborFinset v, (twoStepCount G v w ^ 2 - 2 * twoStepCount G v w) := by
    apply Finset.sum_le_sum
    intro w _
    obtain ⟨n, hn⟩ := twoStepCount_nat G v w
    by_cases he : twoStepCount G v w = 1
    · rw [ite_eq_left he, he]
      norm_num
    · rw [ite_eq_right he, hn]
      rcases n with _ | _ | n
      · norm_num
      · norm_num [hn] at he
      · have hn' : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n + 2 by omega)
        have hpos : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by positivity
        nlinarith [mul_nonneg hpos (sub_nonneg.mpr hn')]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one] at hbound
  have hcast : (s.card : ℝ) + 1 ≤ d := by exact_mod_cast (show s.card + 1 ≤ d by omega)
  change -(s.card : ℝ) ≤ _ at hbound
  linarith

/-- The additional cubic moment is controlled by the excess two-step walks
inside the neighborhoods and the degree-sum formula for their induced graphs. -/
theorem sum_eigenvalue_odd_moment_bound {d : ℕ} (hd : Odd d) (hdeg : ∀ v, G.degree v ≤ d) :
    ∑ i, ((4 * (d : ℝ) - 1) * adjacencyEigenvalue G i ^ 2 - adjacencyEigenvalue G i ^ 4 + adjacencyEigenvalue G i ^ 3) ≤
      (2 * (d : ℝ) ^ 2 + d - 1) * Fintype.card V := by
  have hm := degree_moment_bound G d
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hm
  have hrow (v : V) : -(d : ℝ) + 1 ≤
      (∑ w ∈ Finset.univ.erase v, (twoStepCount G v w ^ 2 - twoStepCount G v w)) -
      ∑ w ∈ G.neighborFinset v, twoStepCount G v w := by
    have h := neighborhood_loss G v hd (hdeg v)
    have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
      intro w hw
      exact Finset.mem_erase.mpr ⟨(G.mem_neighborFinset _ _ |>.mp hw).ne.symm, Finset.mem_univ _⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun w _ _ => twoStepCount_excess_nonneg G v w)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h hle ⊢
    linarith
  have h := Finset.sum_le_sum (s := Finset.univ) fun v _ => hrow v
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_eigenvalue_sq,
    sum_fourth_excess, sum_cube_eq]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

theorem int_charpoly_map :
    (G.adjMatrix ℤ).charpoly.map (Int.castRingHom ℝ) = (G.adjMatrix ℝ).charpoly := by
  rw [← Matrix.charpoly_map]
  congr 1
  ext i j
  by_cases h : G.Adj i j <;> simp [Matrix.map_apply, h]

theorem adjacency_courant_fischer_min_max (k : Fin (Fintype.card V)) :
    IsLeast {r | ∃ W : Submodule ℝ (EuclideanSpace ℝ V),
      Module.finrank ℝ W = Fintype.card V - k.val ∧
        sSup (Chemlib.Foundations.CourantFischer.values (G.adjMatrix ℝ) W) = r}
      ((Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues₀ k) :=
  Chemlib.Foundations.CourantFischer.courant_fischer_min_max
    (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G) k

theorem matrix_weyl_upper {A B : Matrix V V ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i j : Fin (Fintype.card V)) (h : i.val + j.val < Fintype.card V) :
    (hA.add hB).eigenvalues₀ ⟨i.val + j.val, h⟩ ≤ hA.eigenvalues₀ i + hB.eigenvalues₀ j :=
  FormalChem.Foundations.WeylInequalities.weyl_upper hA hB i j h

theorem matrix_inertia_congruence (A P : Matrix V V ℝ) (hP : IsUnit P) :
    FormalChem.Foundations.SylvesterInertia.inertia (Pᵀ * A * P) =
      FormalChem.Foundations.SylvesterInertia.inertia A :=
  FormalChem.Foundations.SylvesterInertia.inertia_congruence A hP

theorem graph_laplacian_energy {E : Type*} [Fintype E]
    (H : Chemlib.Foundations.MatrixTree.Graph V E) (x : V → ℝ) :
    x ⬝ᵥ (H.laplacian *ᵥ x) = (∑ e, ((x (H.tail e) - x (H.head e)) ^ 2 +
      (x (H.head e) - x (H.tail e)) ^ 2)) / 2 :=
  FormalChem.Foundations.AlgebraicConnectivity.laplacian_energy H x

end FormalChemResearch.MoharMedians
