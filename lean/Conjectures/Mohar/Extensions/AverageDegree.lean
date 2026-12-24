import Mathlib.Combinatorics.SimpleGraph.Clique
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.Star.Real
import Conjectures.Mohar.Extensions.Conjecture62Extensions
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Combinatorics.SimpleGraph.Bipartite

namespace MoharExtensions
open Matrix MoharGeneral Finset
set_option maxHeartbeats 800000

def fourMomentSample (i : Fin 250) : ℚ :=
  if i.val = 0 then 10 else if i.val ≤ 125 then 9/5 else -235/124

def sampleMoment (k : ℕ) : ℚ := (∑ i, fourMomentSample i ^ k) / 250

set_option maxRecDepth 8192 in
theorem fourMoment_obstruction :
    Antitone fourMomentSample ∧ fourMomentSample 124 = 9/5 ∧
    Real.sqrt 3 < (fourMomentSample 124 : ℝ) ∧
    sampleMoment 1 = 0 ∧ sampleMoment 2 = 23569/6200 ∧
    2 ≤ sampleMoment 2 ∧ sampleMoment 2 ≤ 4 ∧
    sampleMoment 3 = 13607229/3844000 ∧ 0 < sampleMoment 3 ∧
    sampleMoment 4 = 123089563189/2383280000 ∧
    sampleMoment 2 * (2 * sampleMoment 2 - 1) < sampleMoment 4 := by
  refine ⟨?_, by decide +kernel, ?_, ?_⟩
  · intro i j hij
    simp only [fourMomentSample]
    split_ifs <;> first | omega | norm_num
  · rw [show fourMomentSample 124 = 9/5 by decide +kernel]
    norm_num
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  · have h (k : ℕ) : sampleMoment k = (List.ofFn fun i => fourMomentSample i ^ k).sum / 250 :=
      by rw [List.sum_ofFn]; rfl
    simp only [h]
    decide +kernel

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem shift_pos (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ i, Real.sqrt t < |eigenvalue G i|) :
    (G.adjMatrix ℝ ^ 2 - t • (1 : Matrix V V ℝ)).PosDef := by
  let U := (adjHermitian G).eigenvectorUnitary
  let D := Matrix.diagonal (RCLike.ofReal ∘ (adjHermitian G).eigenvalues : V → ℝ)
  have e : G.adjMatrix ℝ = Unitary.conjStarAlgAut ℝ _ U D := (adjHermitian G).spectral_theorem
  have hd : (D ^ 2 - t • (1 : Matrix V V ℝ)).PosDef := by
    have ed : (D ^ 2 - t • (1 : Matrix V V ℝ)) =
        diagonal (fun i => eigenvalue G i ^ 2 - t) := by
      ext i j
      by_cases hij : i = j <;> simp [D, diagonal_pow, eigenvalue, hij]
    rw [ed, posDef_diagonal_iff]
    intro i
    nlinarith [Real.sq_sqrt ht, Real.sqrt_nonneg t, h i, sq_abs (eigenvalue G i)]
  have hinj : Function.Injective (fun v : V → ℝ => v ᵥ* (U : Matrix V V ℝ)) := by
    intro x y he
    have := congrArg (fun z => z ᵥ* star (U : Matrix V V ℝ)) he
    simpa [vecMul_vecMul, Unitary.coe_mul_star_self] using this
  rw [e, ← map_pow, ← show Unitary.conjStarAlgAut ℝ _ U (t • (1 : Matrix V V ℝ)) =
      t • (1 : Matrix V V ℝ) by rw [map_smul, map_one], ← map_sub]
  exact hd.mul_mul_conjTranspose_same hinj

private theorem row_bound (C : Matrix V V ℝ) (hp : C.PosDef) (δ : ℝ) (hd : 0 < δ)
    (S : Finset V) (v : V) (hv : v ∉ S)
    (he : ∀ i ∈ S, 1 ≤ C i v)
    (hs : ∀ i ∈ S, ∀ j ∈ S, C i j = if i = j then δ else 0) :
    (S.card : ℝ) < δ * C v v := by
  let x : V → ℝ := fun j => if j = v then δ else if j ∈ S then -1 else 0
  have hx : x ≠ 0 := fun h => hd.ne' (by simpa [x] using congrFun h v)
  have hdot (y : V → ℝ) : x ⬝ᵥ y = δ * y v - ∑ j ∈ S, y j := by
    have ex (j : V) : x j * y j =
        (if j = v then δ * y j else 0) - (if j ∈ S then y j else 0) := by
      by_cases h : j = v <;> simp [x, h, hv, ite_mul]; split <;> simp
    simp only [dotProduct, ex, sum_sub_distrib]
    simp
  have hr (j : V) : (C *ᵥ x) j = δ * C j v - ∑ i ∈ S, C j i := by
    rw [mulVec, dotProduct_comm, hdot]
  have hp' := hp.dotProduct_mulVec_pos hx
  rw [star_trivial, hdot, hr] at hp'
  have hz : 0 ≤ ∑ j ∈ S, (C *ᵥ x) j := by
    apply sum_nonneg
    intro j hj
    rw [hr]
    have hsum : ∑ i ∈ S, C j i = δ := by
      rw [sum_congr rfl (fun i hi => hs j hj i hi)]
      simp [hj]
    rw [hsum]
    nlinarith [he j hj]
  have hl : (S.card : ℝ) ≤ ∑ i ∈ S, C v i := by
    simpa using sum_le_sum (s := S) (f := fun _ => (1:ℝ)) (g := fun i => C v i)
      (fun i hi => by rw [← hp.isHermitian.apply v i, star_trivial]; exact he i hi)
  have : 0 < δ * C v v - ∑ i ∈ S, C v i := pos_of_mul_pos_right (by linarith) hd.le
  linarith

/-- A real average-degree cap forces an adjacency eigenvalue in the central interval. -/
theorem exists_small_eigenvalue [Nonempty V] (d : ℝ) (hd : 2 ≤ d)
    (havg : ∑ v, (G.degree v : ℝ) ≤ d * Fintype.card V) :
    ∃ i, |eigenvalue G i| ≤ Real.sqrt (d - 1) := by
  classical
  by_contra! h
  let C := G.adjMatrix ℝ ^ 2 - (d - 1) • (1 : Matrix V V ℝ)
  have hp : C.PosDef := shift_pos G _ (by linarith) h
  let k := ⌊d⌋₊
  let δ := (k : ℝ) + 1 - d
  have hd0 : 0 < δ := by unfold δ k; linarith [Nat.lt_floor_add_one d]
  have hd1 : δ ≤ 1 := by unfold δ k; linarith [Nat.floor_le (show 0 ≤ d by linarith)]
  have hk : 2 ≤ k := Nat.le_floor (by norm_num; exact hd)
  have diag (i : V) : C i i = (G.degree i : ℝ) - (d - 1) := by
    simp only [C, pow_two, Matrix.sub_apply, SimpleGraph.adjMatrix_mul_self_apply_self, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have deg (i : V) : k ≤ G.degree i := by
    have hi : 0 < C i i := hp.diag_pos
    rw [diag] at hi
    have : (k : ℝ) < G.degree i + 1 := by unfold δ at hd1; linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast this)
  have off (i j : V) (hne : i ≠ j) : C i j = (G.adjMatrix ℝ ^ 2) i j := by
    simp [C, hne]
  let L := univ.filter fun i => G.degree i = k
  have low (i : V) (hi : i ∈ L) : C i i = δ := by
    rw [diag, (mem_filter.mp hi).2]; unfold δ; ring
  have small (i : V) (hi : i ∈ L) (j : V) (hj : j ∈ L) (hne : i ≠ j) : C i j < 1 := by
    by_contra! he
    have hh := row_bound C hp δ hd0 {i} j (by simpa using hne.symm)
      (by simpa) (by simp [low i hi])
    rw [low j hj, card_singleton, Nat.cast_one] at hh
    nlinarith
  have block (i : V) (hi : i ∈ L) (j : V) (hj : j ∈ L) :
      C i j = if i = j then δ else 0 := by
    by_cases hn : i = j
    · subst j; simp [low i hi]
    have hs := small i hi j hj hn
    rw [off i j hn, SimpleGraph.adjMatrix_pow_apply_eq_card_walk] at hs
    rw [ite_eq_right_iff.mpr (fun h => (hn h).elim), off i j hn, SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
    exact_mod_cast Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by exact_mod_cast hs))
  let S (v : V) := L.filter fun i => i ≠ v ∧ 1 ≤ C i v
  have hrow (v : V) : ((S v).card : ℝ) < δ * C v v := by
    by_cases hv : v ∈ L
    · have hz : S v = ∅ := by
        ext i
        simp only [S, mem_filter, notMem_empty, iff_false]
        rintro ⟨hi, hn, he⟩
        exact (small i hi v hv hn).not_ge he
      rw [hz, card_empty, Nat.cast_zero]
      exact mul_pos hd0 hp.diag_pos
    exact row_bound C hp δ hd0 (S v) v (fun he => hv (mem_filter.mp he).1)
      (fun _ hi => (mem_filter.mp hi).2.2)
      (fun i hi j hj => block i (mem_filter.mp hi).1 j (mem_filter.mp hj).1)
  have cover : L ⊆ univ.biUnion S := by
    intro i hi
    have hn (u : V) : 1 < (G.neighborFinset u).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hk.trans (deg u)
    obtain ⟨u, hu, _⟩ := Finset.one_lt_card.mp (hn i)
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (hn u)
    obtain ⟨v, hv, hne⟩ : ∃ v ∈ G.neighborFinset u, i ≠ v := by
      by_cases e : i = a
      · exact ⟨b, hb, e.symm ▸ hab⟩
      exact ⟨a, ha, e⟩
    refine mem_biUnion.mpr ⟨v, mem_univ _, mem_filter.mpr ⟨hi, hne, ?_⟩⟩
    rw [off i v hne, SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
    let hw : G.Walk i v := .cons ((G.mem_neighborFinset _ _).mp hu)
      (.cons ((G.mem_neighborFinset _ _).mp hv) .nil)
    have hl : hw.length = 2 := rfl
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨⟨hw, hl⟩⟩ :
      0 < Fintype.card {p : G.Walk i v | p.length = 2})
  have hcard : (L.card : ℝ) ≤ ∑ v, ((S v).card : ℝ) := by
    exact_mod_cast (card_le_card cover).trans (card_biUnion_le)
  have hmore : (L.card : ℝ) < δ * Fintype.card V := by
    refine (hcard.trans_lt (sum_lt_sum_of_nonempty univ_nonempty fun v _ => hrow v)).trans_le ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ hd0.le
    simp only [diag, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    linarith
  have hsum := sum_le_sum (s := univ) (f := fun i => (k:ℝ) + 1 - if i ∈ L then 1 else 0)
    (g := fun i => (G.degree i : ℝ)) (by
      intro i _
      by_cases hi : i ∈ L
      · simp [hi, (mem_filter.mp hi).2]
      · have hne : G.degree i ≠ k := fun e => hi (mem_filter.mpr ⟨mem_univ _, e⟩)
        simp only [hi, ite_false, sub_zero]
        exact_mod_cast (show k + 1 ≤ G.degree i by have := deg i; omega))
  simp [sum_sub_distrib] at hsum
  unfold δ at hmore
  linarith

theorem min_abs_le_average [Nonempty V] :
    ∃ i, |eigenvalue G i| ≤ Real.sqrt
      (max 2 ((∑ v, (G.degree v : ℝ)) / Fintype.card V) - 1) :=
  exists_small_eigenvalue G _ (le_max_left _ _)
    ((div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card V)).mp (le_max_right _ _))

open private median_abs_of_tails from Conjectures.Mohar.Extensions.Conjecture62Extensions

private theorem symmetric_spectrum (hb : G.IsBipartite) :
    univ.val.map (eigenvalue G) = univ.val.map (fun i => -eigenvalue G i) := by
  classical
  obtain ⟨s, t, hst⟩ := hb.exists_isBipartiteWith
  let σ (i : V) : ℝ := if i ∈ s then 1 else -1
  let B := diagonal σ
  have hB : B * B = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    simp only [σ]; split <;> norm_num
  have hab : B * G.adjMatrix ℝ * B = -G.adjMatrix ℝ := by
    ext i j
    rw [mul_diagonal, diagonal_mul, Matrix.neg_apply, SimpleGraph.adjMatrix_apply]
    by_cases ha : G.Adj i j
    · rcases hst.mem_of_adj ha with ⟨hi,hj⟩ | ⟨hi,hj⟩
      · simp [σ, ha, hi, Set.disjoint_left.mp hst.disjoint.symm hj]
      · simp [σ, ha, hj, Set.disjoint_left.mp hst.disjoint.symm hi]
    simp [ha]
  have he : (G.adjMatrix ℝ).charpoly = (-G.adjMatrix ℝ).charpoly := by
    rw [← hab, charpoly_mul_comm, ← Matrix.mul_assoc, hB, one_mul]
  have hn : (-G.adjMatrix ℝ).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (-eigenvalue G i)) := by
    rw [(adjHermitian G).spectral_theorem, ← map_neg, Unitary.conjStarAlgAut_apply,
      charpoly_mul_comm, ← Matrix.mul_assoc]
    simp [diagonal_neg, charpoly_diagonal, eigenvalue]
  have hroot := (adjHermitian G).roots_charpoly_eq_eigenvalues
  rw [he, hn, Polynomial.roots_prod] at hroot
  · simpa [eigenvalue] using! hroot.symm
  · exact Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _

theorem bipartite_average_medians [Nonempty V] (hb : G.IsBipartite) (d : ℝ) (hd : 2 ≤ d)
    (havg : ∑ v, (G.degree v : ℝ) ≤ d * Fintype.card V) :
    MedianAbsLe G (Real.sqrt (d - 1)) := by
  classical
  let t := Real.sqrt (d - 1)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  obtain ⟨i, hi⟩ := exists_small_eigenvalue G d hd havg
  let P := univ.filter fun j => t < eigenvalue G j
  let N := univ.filter fun j => eigenvalue G j < -t
  have hpn : P.card = N.card := by
    have he := congrArg (fun m : Multiset ℝ => (m.filter fun x => t < x).card)
      (symmetric_spectrum G hb)
    simpa [P, N, Multiset.filter_map, Function.comp_def, lt_neg] using! he
  have hdj : Disjoint P N := by
    rw [disjoint_left]
    intro j hj hn
    linarith [(mem_filter.mp hj).2, (mem_filter.mp hn).2]
  have hc : (P ∪ N).card < Fintype.card V := by
    rw [← card_univ]
    apply card_lt_card
    refine ⟨subset_univ _, fun h => ?_⟩
    rcases mem_union.mp (h (mem_univ i)) with h' | h'
    · exact (mem_filter.mp h').2.not_ge (abs_le.mp hi).2
    · exact (mem_filter.mp h').2.not_ge (abs_le.mp hi).1
  rw [card_union_of_disjoint hdj] at hc
  apply median_abs_of_tails G t
  · rw [Fintype.card_subtype]; change 2 * P.card < _; omega
  · rw [Fintype.card_subtype]; change 2 * N.card < _; omega

/-- A balanced independent set either extends to an induced star with at most
d-1 leaves, or degree counting forces the complementary set to be independent. -/
theorem independent_average_medians [Nonempty V] (d : ℕ) (hd : 2 ≤ d)
    (havg : ∑ v, G.degree v ≤ d * Fintype.card V)
    (hα : Fintype.card V ≤ 2 * G.indepNum) :
    MedianAbsLe G (Real.sqrt (d - 1 : ℝ)) := by
  classical
  obtain ⟨I, hi⟩ := G.exists_isNIndepSet_indepNum
  have hind (u : V) (hu : u ∈ I) (v : V) (hv : v ∈ I) : ¬ G.Adj u v :=
    fun e => hi.isIndepSet hu hv e.ne e
  rw [← hi.card_eq] at hα
  let t := Real.sqrt (d - 1 : ℝ)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ht : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have ht2 : t ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt (by linarith)
  by_cases hmaj : Fintype.card V < 2 * I.card
  · apply median_abs_le_of_weighted_adjacency G I t hmaj (fun _ => 1) (by simp)
    intro i hi'
    have hz : I.filter (G.Adj i) = ∅ := by
      ext j
      simpa using hind i hi' j
    simpa [hz] using ht.le
  let J := Iᶜ
  have hsize : J.card = I.card := by dsimp [J]; rw [card_compl]; omega
  let cross (i : V) := I.filter (G.Adj i)
  by_cases hlow : ∃ v ∈ J, (cross v).card < d
  · obtain ⟨v, hv, hc⟩ := hlow
    have hv' : v ∉ I := mem_compl.mp hv
    let w (j : V) := if j = v then t else 1
    apply median_abs_le_of_weighted_adjacency G (insert v I) t
      (by rw [card_insert_of_notMem hv']; omega) w
    · intro i _; unfold w; split <;> positivity
    intro i hi'
    rcases mem_insert.mp hi' with rfl | him
    · simp only [filter_insert, G.loopless.irrefl, ite_false]
      have he : ∑ j ∈ I.filter (G.Adj i), w j = ((cross i).card : ℝ) := by
        calc
          _ = ∑ _j ∈ cross i, (1 : ℝ) := by
            apply sum_congr rfl
            intro j hj
            have hne : j ≠ i := fun e => hv' (e ▸ (mem_filter.mp hj).1)
            simp [w, hne]
          _ = _ := by simp
      rw [he, show w i = t by simp [w], ← pow_two, ht2]
      have : (cross i).card + 1 ≤ d := hc
      have : ((cross i).card : ℝ) + 1 ≤ d := by exact_mod_cast this
      linarith
    · have hs : (insert v I).filter (G.Adj i) ⊆ {v} := by
        intro j hj
        obtain ⟨hm, he⟩ := mem_filter.mp hj
        rcases mem_insert.mp hm with e | h
        · exact mem_singleton.mpr e
        exact (hind i him j h he).elim
      have hne : i ≠ v := fun e => hv' (e ▸ him)
      refine (sum_le_sum_of_subset_of_nonneg hs (by
        intro j _ _; unfold w; split <;> positivity)).trans ?_
      simp [w, hne]
  push Not at hlow
  have sub (v : V) : cross v ⊆ G.neighborFinset v := fun j hj =>
    (G.mem_neighborFinset _ _).mpr (mem_filter.mp hj).2
  have cut : ∑ v ∈ J, (cross v).card = ∑ i ∈ I, G.degree i := by
    have hn (i : V) (him : i ∈ I) : G.neighborFinset i = J.filter (G.Adj i) := by
      ext v
      rw [SimpleGraph.mem_neighborFinset, mem_filter]
      exact ⟨fun h => ⟨mem_compl.mpr (fun hv => hind i him v hv h), h⟩, And.right⟩
    rw [sum_congr (s₁ := I) (s₂ := I) rfl (fun i him => show G.degree i =
      (J.filter (G.Adj i)).card by rw [← hn i him, SimpleGraph.card_neighborFinset_eq_degree])]
    simp only [cross, card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => by simp only [G.adj_comm v i]
  have hcut : J.card * d ≤ ∑ i ∈ I, G.degree i := by
    rw [← cut]; simpa using sum_le_sum hlow
  have hjdeg (v : V) (hv : v ∈ J) : d ≤ G.degree v :=
    (hlow v hv).trans (card_le_card (sub v))
  have heq (v : V) (hv : v ∈ J) : cross v = G.neighborFinset v := by
    apply eq_of_subset_of_card_le (sub v)
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    by_contra! hlt
    have hj : J.card * d < ∑ i ∈ J, G.degree i := by
      simpa using sum_lt_sum hjdeg ⟨v, hv, (hlow v hv).trans_lt hlt⟩
    have htot : ∑ i ∈ I, G.degree i + (∑ i ∈ J, G.degree i) = ∑ i, G.degree i :=
      sum_add_sum_compl I _
    have hnum : Fintype.card V = J.card + J.card := by omega
    rw [hnum, mul_add, mul_comm d] at havg
    omega
  have hb : G.IsBipartite := by
    refine SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mpr ⟨↑I, ↑J, ?_⟩
    refine ⟨Set.disjoint_left.mpr (fun _ hi hj => mem_compl.mp hj hi), ?_⟩
    intro u v e
    by_cases hu : u ∈ I
    · exact Or.inl ⟨hu, mem_compl.mpr (fun hv => hind u hu v hv e)⟩
    have hu' : u ∈ J := mem_compl.mpr hu
    have hv : v ∈ cross u := by rw [heq u hu']; exact (G.mem_neighborFinset _ _).mpr e
    exact Or.inr ⟨hu', (mem_filter.mp hv).1⟩
  exact bipartite_average_medians G hb d hd' (by exact_mod_cast havg)

end MoharExtensions
