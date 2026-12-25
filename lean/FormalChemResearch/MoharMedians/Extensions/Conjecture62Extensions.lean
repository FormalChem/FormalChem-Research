module

public import FormalChemResearch.MoharMedians.Extensions.Conjecture62Core
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators
open Matrix FormalChemResearch.MoharMedians

namespace FormalChemResearch.MoharMedians.Extensions

variable {V : Type*} [Fintype V] [DecidableEq V]
section LineGraphs

open Polynomial
open scoped Sym2

variable (H : SimpleGraph V) [DecidableRel H.Adj]

theorem card_le_sum_of_indicator {ι : Type*} [Fintype ι]
    (test : ι → Prop) [DecidablePred test] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hone : ∀ i, test i → 1 ≤ p i) :
    (Fintype.card {i // test i} : ℝ) ≤ ∑ i, p i := by
  classical
  calc
    _ = ∑ i, if test i then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast Fintype.card_of_subtype (Finset.univ.filter test) (by simp)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with hi
      · exact hone i hi
      · exact hp i

theorem cubic_moment_two (hdeg : ∀ v, H.degree v = 3) :
    ∑ i, adjacencyEigenvalue H i ^ 2 = 3 * Fintype.card V := by
  rw [sum_eigenvalue_sq]
  simp [hdeg, mul_comm]

/-- The thresholds here are for root-graph eigenvalues. The upper certificate
uses the second and third moments. The lower certificate also uses the fourth. -/
theorem cubic_adjacency_tail_counts [Nonempty V] (hdeg : ∀ v, H.degree v = 3)
    (hfour : (H.adjMatrix ℝ ^ 4).trace ≤ (63/4 : ℝ) * Fintype.card V) :
    4 * Fintype.card {i : V // (2/5 : ℝ) < adjacencyEigenvalue H i} < 3 * Fintype.card V ∧
    4 * Fintype.card {i : V // adjacencyEigenvalue H i < (-12/5 : ℝ)} < Fintype.card V := by
  classical
  let x := adjacencyEigenvalue H
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast Fintype.card_pos (α := V)
  have h₂ : ∑ i, x i ^ 2 = 3*n := cubic_moment_two H hdeg
  have h₃ : 0 ≤ ∑ i, x i ^ 3 := sum_eigenvalue_cube_nonneg H
  have h₄ : ∑ i, x i ^ 4 ≤ (63/4)*n := by
    simpa only [trace_adj_pow_eq, x, n] using hfour
  have hb (i : V) : |x i| ≤ 3 := abs_eigenvalue_le H (by simp [hdeg]) i
  have hx : ∑ i, x i = 0 := sum_eigenvalue H
  constructor
  · let p (y : ℝ) := (5*y+12)^2 * (10543-2665*y)
    have hpos (i : V) : 0 ≤ p (x i) := by
      exact mul_nonneg (sq_nonneg _) (by linarith [(abs_le.mp (hb i)).2])
    have hmajor (i : V) (hi : (2/5 : ℝ) < x i) : 1857492 ≤ p (x i) := by
      have hf : p (x i) - 1857492 =
          (5*x i-2)*(3-x i)*(13325*x i+56550) := by dsimp [p]; ring
      have hf' : 0 ≤ (5*x i-2)*(3-x i)*(13325*x i+56550) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith [(abs_le.mp (hb i)).2])) (by linarith)
      linarith
    have hs : ∑ i, p (x i) ≤ 1349517*n := by
      simp_rw [show ∀ y : ℝ, p y = -66625*y^3 - 56225*y^2 + 881400*y + 1518192 from by
        intro y; dsimp [p]; ring, sub_eq_add_neg, ← neg_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx, h₂]
      simp only [mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [n] at *
      linarith
    have hc := card_le_sum_of_indicator (fun i => (2/5 : ℝ) < x i)
      (fun i => p (x i) / 1857492) (fun i => div_nonneg (hpos i) (by norm_num))
      (fun i hi => (le_div_iff₀ (by norm_num)).mpr (by linarith [hmajor i hi]))
    simp only [← Finset.sum_div] at hc
    have hh : (4:ℝ) * (Fintype.card {i : V // (2/5 : ℝ) < adjacencyEigenvalue H i} : ℝ) <
        3 * (Fintype.card V : ℝ) := by
      change (Fintype.card {i : V // (2/5 : ℝ) < x i} : ℝ) ≤ _ at hc
      change _ < 3*n
      linarith
    exact_mod_cast hh
  · let p (y : ℝ) := (3*y+1)^2*(y-2)^2
    have hmajor (i : V) (hi : x i < (-12/5 : ℝ)) : (744:ℝ) ≤ p (x i) := by
      have h1 : (961/25 : ℝ) ≤ (3*x i+1)^2 := by
        nlinarith [mul_nonneg (show 0 ≤ -3*x i-1-31/5 by linarith)
          (show 0 ≤ -3*x i-1+31/5 by linarith)]
      have h2 : (484/25 : ℝ) ≤ (x i-2)^2 := by
        nlinarith [mul_nonneg (show 0 ≤ 2-x i-22/5 by linarith)
          (show 0 ≤ 2-x i+22/5 by linarith)]
      calc
        _ ≤ (961/25 : ℝ) * (484/25) := by norm_num
        _ ≤ _ := mul_le_mul h1 h2 (by norm_num) (sq_nonneg _)
    have hs : ∑ i, p (x i) ≤ (739/4)*n := by
      simp_rw [show ∀ y : ℝ, p y = 9*y^4 - 30*y^3 + 13*y^2 + 20*y + 4 from by
        intro y; dsimp [p]; ring, sub_eq_add_neg, ← neg_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx, h₂]
      simp only [mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [n] at *
      linarith
    have hc := card_le_sum_of_indicator (fun i => x i < (-12/5 : ℝ))
      (fun i => p (x i) / (744 : ℝ)) (fun i => by dsimp [p]; positivity)
      (fun i hi => (le_div_iff₀ (by norm_num)).mpr (by linarith [hmajor i hi]))
    simp only [← Finset.sum_div] at hc
    have hh : (4:ℝ) * (Fintype.card {i : V // adjacencyEigenvalue H i < (-12/5 : ℝ)} : ℝ) <
        (Fintype.card V : ℝ) := by
      change (Fintype.card {i : V // x i < (-12/5 : ℝ)} : ℝ) ≤ _ at hc
      change _ < n
      linarith
    exact_mod_cast hh

/-- The unsigned incidence matrix restricted to actual edges. -/
def edgeIncidence : Matrix V H.edgeSet ℝ :=
  (H.incMatrix ℝ).submatrix id Subtype.val

/-- The vertex Gram matrix is the signless Laplacian. -/
theorem edgeIncidence_mul_transpose :
    edgeIncidence H * (edgeIncidence H)ᵀ =
      H.adjMatrix ℝ + Matrix.diagonal (fun v => (H.degree v : ℝ)) := by
  classical
  have hsum (i j : V) :
      (edgeIncidence H * (edgeIncidence H)ᵀ) i j =
        (H.incMatrix ℝ * (H.incMatrix ℝ)ᵀ) i j := by
    change (∑ e : H.edgeSet, H.incMatrix ℝ i e * H.incMatrix ℝ j e) =
      ∑ e : Sym2 V, H.incMatrix ℝ i e * H.incMatrix ℝ j e
    rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ H.edgeSet))
      (fun _ => by simp) (fun e => H.incMatrix ℝ i e * H.incMatrix ℝ j e)]
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro e _ he
    have hno : e ∉ H.edgeSet := fun h => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [H.incMatrix_of_notMem_incidenceSet (fun h => hno h.1), zero_mul]
  ext i j
  rw [hsum, H.incMatrix_mul_transpose]
  by_cases hij : i = j
  · subst j
    simp [SimpleGraph.adjMatrix_apply]
  · simp [SimpleGraph.adjMatrix_apply, hij]

/-- The edge Gram matrix is the line-graph adjacency matrix shifted by two. -/
theorem edgeIncidence_transpose_mul [DecidableRel H.lineGraph.Adj] :
    (edgeIncidence H)ᵀ * edgeIncidence H =
      H.lineGraph.adjMatrix ℝ + Matrix.scalar H.edgeSet 2 := by
  classical
  ext i j
  change (∑ v : V, H.incMatrix ℝ v i * H.incMatrix ℝ v j) = _
  simp only [Matrix.add_apply, SimpleGraph.adjMatrix_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst j
    simp only [SimpleGraph.irrefl, ite_false, ite_true, zero_add]
    simpa [Matrix.mul_apply, H.incMatrix_apply', Matrix.transpose_apply]
      using (H.incMatrix_transpose_mul_diag (R := ℝ) (e := (i : Sym2 V))).trans
        (ite_eq_left i.property)
  · have ha : H.lineGraph.Adj i j ↔ ∃ v : V, v ∈ (i : Sym2 V) ∧ v ∈ (j : Sym2 V) := by
      rw [H.lineGraph_adj_iff_exists]
      exact and_iff_right hij
    have hprod (v : V) : H.incMatrix ℝ v ↑i * H.incMatrix ℝ v ↑j =
        if v ∈ (i : Sym2 V) ∧ v ∈ (j : Sym2 V) then 1 else 0 := by
      by_cases hi : v ∈ (i : Sym2 V) <;> by_cases hj : v ∈ (j : Sym2 V) <;>
        simp [H.incMatrix_apply', SimpleGraph.incidenceSet, hi, hj, i.property, j.property]
    simp only [hij, ite_false, add_zero, ha, hprod]
    split_ifs with hex
    · obtain ⟨v, hv⟩ := hex
      rw [Finset.sum_eq_single v]
      · simp [hv]
      · intro w _ hw
        have hnot : ¬ (w ∈ (i : Sym2 V) ∧ w ∈ (j : Sym2 V)) := by
          intro h
          apply hij
          exact Subtype.ext (Sym2.eq_of_ne_mem hw h.1 hv.1 h.2 hv.2)
        exact ite_eq_right hnot
      · simp
    · exact Finset.sum_eq_zero fun v _ => ite_eq_right (fun h => hex ⟨v, h⟩)

theorem shifted_charpoly {A : Matrix V V ℝ} (hA : A.IsHermitian) (c : ℝ) :
    (A + Matrix.scalar V c).charpoly =
      ∏ i, (X - C (hA.eigenvalues i + c)) := by
  rw [show A + Matrix.scalar V c = A - Matrix.scalar V (-c) by
    rw [map_neg, sub_neg_eq_add], Matrix.charpoly_sub_scalar, hA.charpoly_eq,
    Polynomial.prod_comp]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
    RCLike.ofReal_real_eq_id, id_eq, map_add, map_neg]
  ring

theorem roots_shifted_charpoly {A : Matrix V V ℝ} (hA : A.IsHermitian) (c : ℝ) :
    (A + Matrix.scalar V c).charpoly.roots =
      Finset.univ.val.map (fun i => hA.eigenvalues i + c) := by
  rw [shifted_charpoly hA]
  classical
  induction (Finset.univ : Finset V) using Finset.induction_on with
  | empty => simp
  | @insert v S hv ih =>
    rw [Finset.prod_insert hv, Polynomial.roots_mul (by
      exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, ih, Finset.insert_val_of_notMem hv, Multiset.map_cons]
    rfl

theorem card_spectrum_filter {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (p : ℝ → Prop) [DecidablePred p] :
    ((Finset.univ.val.map f).filter p).card = Fintype.card {i // p (f i)} := by
  classical
  rw [Multiset.filter_map, Multiset.card_map]
  exact (Fintype.card_of_subtype (Finset.univ.filter (p ∘ f)) (by simp)).symm

/-- A cubic root graph with the stated fourth-trace budget has a line graph with
both median eigenvalues in the strict improvement interval `[-7/5, 7/5]`. -/
theorem lineGraph_median_abs_le_seven_fifths [Nonempty V] [Nonempty H.edgeSet]
    [DecidableRel H.lineGraph.Adj] (hdeg : ∀ v, H.degree v = 3)
    (hfour : (H.adjMatrix ℝ ^ 4).trace ≤ (63/4 : ℝ) * Fintype.card V) :
    MedianAbsLe H.lineGraph (7/5) := by
  classical
  let n := Fintype.card V
  let m := Fintype.card H.edgeSet
  have hmn : 2*m = 3*n := by
    have h := H.sum_degrees_eq_twice_card_edges
    simp only [hdeg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    have hm : H.edgeFinset.card = Fintype.card H.edgeSet := by
      simp [SimpleGraph.edgeFinset]
    change 2 * Fintype.card H.edgeSet = 3 * Fintype.card V
    rw [← hm]
    exact h.symm.trans (Nat.mul_comm _ _)
  let B := edgeIncidence H
  have hpoly := Matrix.charpoly_mul_comm_of_le Bᵀ B (show n ≤ m by omega)
  change (Bᵀ * B).charpoly = X ^ (m-n) * (B * Bᵀ).charpoly at hpoly
  have hdiag : (Matrix.diagonal fun v => (H.degree v : ℝ)) = Matrix.scalar V 3 := by
    ext i j
    simp [Matrix.diagonal_apply, Matrix.scalar_apply, hdeg]
  rw [edgeIncidence_transpose_mul H, edgeIncidence_mul_transpose H, hdiag] at hpoly
  have hr := congrArg Polynomial.roots hpoly
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (Matrix.charpoly_monic _).ne_zero), Polynomial.roots_pow, Polynomial.roots_X,
    roots_shifted_charpoly (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian H.lineGraph), roots_shifted_charpoly (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian H)] at hr
  obtain ⟨hup, hlo⟩ := cubic_adjacency_tail_counts H hdeg hfour
  apply median_abs_of_tails H.lineGraph (7/5)
  · have hc := congrArg (fun s : Multiset ℝ => (s.filter (fun x => (17/5 : ℝ) < x)).card) hr
    have hz : ¬ ((17/5 : ℝ) < 0) := by norm_num
    simp only [Multiset.filter_add, Multiset.card_add, Multiset.filter_nsmul,
      Multiset.filter_singleton, hz, ite_false, Multiset.card_nsmul, card_spectrum_filter] at hc
    have hzcard : (∅ : Multiset ℝ).card = 0 := rfl
    rw [hzcard, mul_zero, zero_add] at hc
    have he : Fintype.card {i : H.edgeSet // (17/5 : ℝ) < adjacencyEigenvalue H.lineGraph i + 2} =
        Fintype.card {i : H.edgeSet // (7/5 : ℝ) < adjacencyEigenvalue H.lineGraph i} := by
      apply Fintype.card_congr (Equiv.subtypeEquivRight (fun i => ?_))
      constructor <;> intro h <;> linarith
    have he' : Fintype.card {i : V // (17/5 : ℝ) < adjacencyEigenvalue H i + 3} =
        Fintype.card {i : V // (2/5 : ℝ) < adjacencyEigenvalue H i} := by
      apply Fintype.card_congr (Equiv.subtypeEquivRight (fun i => ?_))
      constructor <;> intro h <;> linarith
    change Fintype.card {i : H.edgeSet // (17/5 : ℝ) < adjacencyEigenvalue H.lineGraph i + 2} =
      Fintype.card {i : V // (17/5 : ℝ) < adjacencyEigenvalue H i + 3} at hc
    omega
  · have hc := congrArg (fun s : Multiset ℝ => (s.filter (fun x => x < (3/5 : ℝ))).card) hr
    have hz : (0 : ℝ) < 3/5 := by norm_num
    simp only [Multiset.filter_add, Multiset.card_add, Multiset.filter_nsmul,
      Multiset.filter_singleton, hz, ite_true, Multiset.card_nsmul, Multiset.card_singleton,
      mul_one, card_spectrum_filter] at hc
    have he : Fintype.card {i : H.edgeSet // adjacencyEigenvalue H.lineGraph i + 2 < (3/5 : ℝ)} =
        Fintype.card {i : H.edgeSet // adjacencyEigenvalue H.lineGraph i < -(7/5 : ℝ)} := by
      apply Fintype.card_congr (Equiv.subtypeEquivRight (fun i => ?_))
      constructor <;> intro h <;> linarith
    have he' : Fintype.card {i : V // adjacencyEigenvalue H i + 3 < (3/5 : ℝ)} =
        Fintype.card {i : V // adjacencyEigenvalue H i < (-12/5 : ℝ)} := by
      apply Fintype.card_congr (Equiv.subtypeEquivRight (fun i => ?_))
      constructor <;> intro h <;> linarith
    change Fintype.card {i : H.edgeSet // adjacencyEigenvalue H.lineGraph i + 2 < (3/5 : ℝ)} =
      m - n + Fintype.card {i : V // adjacencyEigenvalue H i + 3 < (3/5 : ℝ)} at hc
    omega

/-- Fourth closed-walk count at a vertex of a square-free regular graph. -/
theorem squareFree_regular_fourth_diag {d : ℕ} (hdeg : ∀ v, H.degree v = d)
    (huniq : ∀ {u v a b : V}, u ≠ v → H.Adj u a → H.Adj v a →
      H.Adj u b → H.Adj v b → a = b) :
    ∀ i : V, (H.adjMatrix ℝ ^ 4) i i = 2*(d : ℝ)^2-d := by
  classical
  let A := H.adjMatrix ℝ
  let B := A * A
  have hbdiag (i : V) : B i i = (d : ℝ) := by
    simpa [B, A, hdeg] using H.adjMatrix_mul_self_apply_self (α := ℝ) i
  have ha : A *ᵥ (fun _ => 1) = fun _ => (d : ℝ) := by
    ext i
    simp [A, H.adjMatrix_mulVec_apply, hdeg]
  have hbrow (i : V) : ∑ j, B i j = (d : ℝ)^2 := by
    calc
      _ = (B *ᵥ (fun _ => 1)) i := by simp [mulVec, dotProduct]
      _ = _ := by
        simp [B, ← mulVec_mulVec, ha, A, H.adjMatrix_mulVec_apply, hdeg, pow_two]
  have hboff (i j : V) (hij : i ≠ j) : B i j ^ 2 = B i j := by
    have hb : B i j = ∑ k : V, if H.Adj i k ∧ H.Adj j k then (1 : ℝ) else 0 := by
      change (∑ k : V, H.adjMatrix ℝ i k * H.adjMatrix ℝ k j) = _
      simp only [H.adjMatrix_apply]
      apply Finset.sum_congr rfl
      intro k _
      by_cases h1 : H.Adj i k <;> by_cases h2 : H.Adj j k <;>
        simp [h1, h2, H.adj_comm k j]
    rw [hb]
    by_cases hex : ∃ k : V, H.Adj i k ∧ H.Adj j k
    · obtain ⟨k, hk⟩ := hex
      rw [Finset.sum_eq_single k]
      · simp [hk]
      · intro l _ hl
        exact ite_eq_right (fun h => hl (huniq hij h.1 h.2 hk.1 hk.2))
      · simp
    · have hz : (∑ k : V, if H.Adj i k ∧ H.Adj j k then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => ite_eq_right (fun h => hex ⟨k, h⟩)
      simp [hz]
  have hsq (i j : V) : B i j ^ 2 = B i j + if i = j then (d : ℝ)^2-d else 0 := by
    rcases eq_or_ne i j with rfl | h
    · rw [hbdiag]; simp
    · simp [h, hboff i j h]
  have hsym : B.IsSymm := by
    simpa only [B, A, pow_two] using (H.isSymm_adjMatrix (α := ℝ)).pow 2
  intro i
  change (A ^ 4) i i = _
  rw [show A ^ 4 = B*B by dsimp [B]; noncomm_ring]
  change (∑ j, B i j * B j i) = _
  calc
    _ = ∑ j, B i j ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_two, hsym.apply i j]
    _ = _ := by
      simp_rw [hsq, Finset.sum_add_distrib, hbrow]
      simp
      ring

/-- The fourth trace in the cubic square-free case. -/
theorem cubic_squareFree_fourth_trace (hdeg : ∀ v, H.degree v = 3)
    (huniq : ∀ {u v a b : V}, u ≠ v → H.Adj u a → H.Adj v a →
      H.Adj u b → H.Adj v b → a = b) :
    (H.adjMatrix ℝ ^ 4).trace = 15 * Fintype.card V := by
  simp only [Matrix.trace, Matrix.diag, squareFree_regular_fourth_diag H hdeg huniq]
  norm_num [mul_comm]

/-- In particular, line graphs of square-free cubic graphs have both median
eigenvalues in `[-7/5, 7/5]`. -/
theorem lineGraph_squareFree_cubic_median_abs_le_seven_fifths [Nonempty V]
    [Nonempty H.edgeSet] [DecidableRel H.lineGraph.Adj] (hdeg : ∀ v, H.degree v = 3)
    (huniq : ∀ {u v a b : V}, u ≠ v → H.Adj u a → H.Adj v a →
      H.Adj u b → H.Adj v b → a = b) :
    MedianAbsLe H.lineGraph (7/5) := by
  apply lineGraph_median_abs_le_seven_fifths H hdeg
  rw [cubic_squareFree_fourth_trace H hdeg huniq]
  have hn : (0 : ℝ) ≤ Fintype.card V := by positivity
  linarith

end LineGraphs

section LocalPolynomial

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The expanded projective-plane polynomial `(A² - 3 I) (A² - 16 I)`. -/
noncomputable def projectivePlanePolynomial : Matrix V V ℝ :=
  G.adjMatrix ℝ ^ 4 - (19 : ℝ) • (G.adjMatrix ℝ ^ 2) + (48 : ℝ) • 1

/-- The diagonal vanishes for every square-free quartic graph. -/
theorem projectivePlanePolynomial_diagonal_zero (hdeg : ∀ v, G.degree v = 4)
    (huniq : ∀ {u v a b : V}, u ≠ v → G.Adj u a → G.Adj v a →
      G.Adj u b → G.Adj v b → a = b) (i : V) :
    projectivePlanePolynomial G i i = 0 := by
  have h2 : (G.adjMatrix ℝ ^ 2) i i = 4 := by
    simpa [pow_two, hdeg] using G.adjMatrix_mul_self_apply_self (α := ℝ) i
  rw [projectivePlanePolynomial, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    squareFree_regular_fourth_diag G hdeg huniq, h2]
  norm_num

/-- A nonzero projective-plane polynomial in a square-free quartic graph
has a positive and a negative quadratic direction. -/
theorem projectivePlanePolynomial_indefinite (hdeg : ∀ v, G.degree v = 4)
    (huniq : ∀ {u v a b : V}, u ≠ v → G.Adj u a → G.Adj v a →
      G.Adj u b → G.Adj v b → a = b)
    (hnz : projectivePlanePolynomial G ≠ 0) :
    (∃ x : V → ℝ, 0 < x ⬝ᵥ (projectivePlanePolynomial G *ᵥ x)) ∧
      (∃ x : V → ℝ, x ⬝ᵥ (projectivePlanePolynomial G *ᵥ x) < 0) := by
  let P := projectivePlanePolynomial G
  have hdiag (i : V) : P i i = 0 := projectivePlanePolynomial_diagonal_zero G hdeg huniq i
  have hsym : P.IsSymm := by
    change (projectivePlanePolynomial G)ᵀ = _
    simp [P, projectivePlanePolynomial, transpose_pow, G.transpose_adjMatrix]
  obtain ⟨i, j, hij⟩ : ∃ i j, P i j ≠ 0 := by
    by_contra! h
    apply hnz
    ext i j
    exact h i j
  have hq (a : ℝ) :
      let x : V → ℝ := Pi.single i 1 + Pi.single j a
      x ⬝ᵥ (P *ᵥ x) = 2*a*P i j := by
    dsimp only
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, single_dotProduct,
      Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, Matrix.col_apply, hdiag i, hdiag j,
      hsym.apply i j, mul_zero, zero_mul, zero_add, add_zero, one_mul]
    ring
  have hp : (Pi.single i 1 + Pi.single j 1) ⬝ᵥ
      (P *ᵥ (Pi.single i 1 + Pi.single j 1)) = 2 * P i j := by simpa using hq 1
  have hm : (Pi.single i 1 + Pi.single j (-1)) ⬝ᵥ
      (P *ᵥ (Pi.single i 1 + Pi.single j (-1))) = -(2 * P i j) := by
    simpa using hq (-1)
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨⟨_, by rw [hm]; linarith⟩, ⟨_, by rw [hp]; linarith⟩⟩
  · exact ⟨⟨_, by rw [hp]; linarith⟩, ⟨_, by rw [hm]; linarith⟩⟩

end LocalPolynomial

section ExactMomentObstruction

/-- The normalized traces of powers zero through eight in the 78-vertex example. -/
def degreeEightMoment (k : Fin 9) : ℚ :=
  (![78, 0, 312, 0, 2184, 0, 24624, 56, 343880] : Fin 9 → ℚ) k / 78

def degreeEightPoints (upper : Bool) : Fin 10 → ℚ :=
  if upper then
    ![(-3999 / 1000), (-3353 / 1000), (-3351 / 1000), (-853 / 500), (-341 / 200), (283 / 200), (59 / 25), (2361 / 1000), (3999 / 1000), 4]
  else
    ![(-3999 / 1000), (-593 / 250), (-2371 / 1000), (-283 / 200), (427 / 250), (1709 / 1000), (1683 / 500), (421 / 125), (3999 / 1000), 4]

def degreeEightWeights (upper : Bool) : Fin 10 → ℚ :=
  if upper then
    ![(97706358451884810256613225 / 3759717377586244404365612928),
      (123555043882672132166375 / 6520980337904138328428544),
      (1558530567083427130121 / 156389315126367435630336),
      (32584305017767568728310 / 475584693174132572396457),
      (130972843024427246053331 / 356925106897260845119488),
      (177754636569082057777745437 / 539643517522288734571720704),
      (18114550724711336498587 / 637360495176232994156298),
      (623524359664784179137775 / 5186050562433685864727808),
      (71427951755685487707119471 / 3805041258194224009401183744),
      (1 / 78)]
  else
    ![(185750576784924163943501377 / 5895976633334060277572977266),
      (9668199612259306897327 / 189431794909425370482180),
      (10544427110957970727271 / 110344336225933876286220),
      (288836674659722233502111219 / 870036278742359812101084066),
      (5289801816153132423851 / 455885787464428364435340),
      (255637792967581729623 / 602627509711334487380),
      (91022781952032995806552 / 3930811741884818883653379),
      (466015906767917182603 / 93650116537623236990490),
      (23614712057709267981524984 / 1795208721499827703477564065),
      (1 / 78)]

def degreeEightTail (upper : Bool) (x : ℚ) : Prop :=
  (if upper then x else -x) > 0 ∧ x ^ 2 > 2

instance (upper : Bool) (x : ℚ) : Decidable (degreeEightTail upper x) := by
  unfold degreeEightTail
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The moment tuple of the stored 78-vertex example admits positive rational
measures with more than half of their mass in either chosen strict tail.
Both measures keep a single normalized mass of `1/78` at `4`. -/
theorem degreeEight_moment_matching_tail_obstruction (upper : Bool) :
    ∃ x w : Fin 10 → ℚ,
      (∀ i, 0 < w i ∧ -4 < x i ∧ x i ≤ 4) ∧
      (∀ k : Fin 9, ∑ i, w i * (x i) ^ k.val = degreeEightMoment k) ∧
      (∀ i, x i = 4 ↔ i = 9) ∧ w 9 = 1/78 ∧
      (1/2 : ℚ) < ∑ i, if degreeEightTail upper (x i) then w i else 0 := by
  refine ⟨degreeEightPoints upper, degreeEightWeights upper, ?_⟩
  cases upper <;> decide +kernel

/-- Even with these exact moments, no real polynomial majorant of degree
at most eight can give a strict half-mass bound for the chosen tail. -/
theorem no_degreeEight_tail_majorant (upper : Bool) (a : Fin 9 → ℝ)
    (hnonneg : ∀ y : ℚ, -4 < y → y ≤ 4 → 0 ≤ ∑ k, a k * (y : ℝ)^k.val)
    (hmajor : ∀ y : ℚ, -4 < y → y ≤ 4 → degreeEightTail upper y →
      1 ≤ ∑ k, a k * (y : ℝ)^k.val) :
    (1/2 : ℝ) < ∑ k, a k * (degreeEightMoment k : ℝ) := by
  obtain ⟨x, w, hs, hm, _, _, ht⟩ := degreeEight_moment_matching_tail_obstruction upper
  let p (y : ℚ) := ∑ k : Fin 9, a k * (y : ℝ)^k.val
  have ht' : (1/2 : ℝ) < ∑ i, ((if degreeEightTail upper (x i) then w i else 0 : ℚ) : ℝ) := by
    have hh := (Rat.cast_lt (K := ℝ)).mpr ht
    push_cast at hh
    exact hh
  refine ht'.trans_le ?_
  calc
    _ ≤ ∑ i, (w i : ℝ) * p (x i) := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨hw, hlo, hhi⟩ := hs i
      have hw' : (0 : ℝ) ≤ (w i : ℝ) := by exact_mod_cast hw.le
      by_cases hi : degreeEightTail upper (x i)
      · simpa [hi] using mul_le_mul_of_nonneg_left (hmajor (x i) hlo hhi hi) hw'
      · simpa [hi] using mul_nonneg hw' (hnonneg (x i) hlo hhi)
    _ = ∑ k : Fin 9, a k * ∑ i, (w i : ℝ) * (x i : ℝ)^k.val := by
      simp only [p, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      exact_mod_cast hm k

end ExactMomentObstruction

end FormalChemResearch.MoharMedians.Extensions
