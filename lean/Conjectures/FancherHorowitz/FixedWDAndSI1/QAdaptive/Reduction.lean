import Conjectures.FancherHorowitz.FixedWDAndSI1.QAdaptive.Sparse
import Conjectures.FancherHorowitz.FixedWDAndSI1.SupportLocalization
import Conjectures.FancherHorowitz.TreewidthTwoComplete

/-! A strict failure persists under a generic potential perturbation. Its
observable then rules out every disconnected support, even after sparsification. -/

open Relation Finset Filter Topology

namespace FancherHorowitz.FixedWDAndSI1

noncomputable section

variable {N : ℕ} {G : Fin N → Fin N → Prop}

private def NoZeroCut (u : Fin N → ℝ) : Prop :=
  ∀ S : Finset (Fin N), S.Nonempty → S ≠ univ → ∑ i ∈ S, u i ≠ 0

private theorem strong_of_noZeroCut {q : Fin N → Fin N → ℝ} (hq : Circulation G q)
    (v : Fin N → ℝ) (hu : NoZeroCut (flowObservable v q)) :
    ∀ a b, ReflTransGen (fun i j => 0 < q i j) a b := by
  classical
  intro a b
  let S := univ.filter (ReflTransGen (fun i j => 0 < q i j) a)
  have hs (i) : i ∈ S ↔ ReflTransGen (fun i j => 0 < q i j) a i := by simp [S]
  by_contra h
  have hn : S ≠ univ := fun he => h ((hs b).mp (he.symm ▸ mem_univ b))
  have hout (i) (hi : i ∈ S) (j) (hj : j ∉ S) : q i j = 0 :=
    le_antisymm (le_of_not_gt fun hp => hj ((hs j).mpr (((hs i).mp hi).tail hp))) (hq.nonneg i j)
  have hrow (i) (hi : i ∈ S) : (∑ j ∈ S, q i j) = ∑ j, q i j :=
    sum_subset (subset_univ _) fun j _ hj => hout i hi j hj
  have heq : ∑ i ∈ S, ((∑ j, q j i) - ∑ j ∈ S, q j i) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun i hi => (hq.balance i).symm.trans (hrow i hi).symm
  have hcol (i) (hi : i ∈ S) : (∑ j, q j i) = ∑ j ∈ S, q j i := by
    apply sub_eq_zero.mp
    exact (sum_eq_zero_iff_of_nonneg (fun x _ => sub_nonneg.mpr
      (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun j _ _ => hq.nonneg j x)))).mp heq i hi
  apply hu S ⟨a, (hs a).mpr .refl⟩ hn
  simp only [flowObservable, mul_sub, sum_sub_distrib, sub_eq_zero]
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, q j i * v i := by
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_mul, ← sum_mul, hq.balance, hcol i hi]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun i hi => sum_subset (subset_univ _) fun j _ hj =>
        by rw [hout i hi j hj, zero_mul]

private theorem generic_loser [DecidableRel G] (hN : 2 ≤ N)
    (hConn : ∀ a b, ReflTransGen G a b) (W : Fin N → Fin N → ℝ)
    (hw : ∀ a b, G a b → 0 < W a b) (d : Fin N × Fin N → ℝ)
    (hfail : ¬ ConjectureC G W d) :
    ∃ v, NoZeroCut (flowObservable v (balFlux G W)) ∧
      ∀ α : TreeFamily G, IsUniquelyConstructable G α →
        circulationEnergy (balFlux G W) v d α < 0 := by
  classical
  have : NeZero N := ⟨by omega⟩
  rw [conjectureC_iff_forall_adjObs_bound G W hConn hw] at hfail
  push Not at hfail
  obtain ⟨v, hv⟩ := hfail
  let q := balFlux G W
  have hl (α : TreeFamily G) (hα : IsUniquelyConstructable G α) :
      circulationEnergy q v d α < 0 := by
    have hneg : (∑ r, adjObs G W v r * (G_factor d α r - F_vec G W d r)) < 0 := by
      simpa only [mul_sub, sum_sub_distrib, sub_neg] using hv α hα
    rw [adjoint_trilinear_gap_all_N G _ (fun a b he => (hw a b he).le)] at hneg
    simpa only [circulationEnergy, q, mul_assoc] using hneg
  let u : Fin N → ℝ := Pi.single 0 (N : ℝ) - 1
  have hsum : ∑ i, u i = 0 := by simp [u, sum_sub_distrib]
  have hcut : NoZeroCut u := by
    intro S hs hn
    have hn' : S.card < N := by simpa using card_lt_card (ssubset_univ_iff.mpr hn)
    have hs' := card_pos.mpr hs
    by_cases h0 : (0 : Fin N) ∈ S
    · have hlt : (S.card : ℝ) < N := by exact_mod_cast hn'
      simpa [u, sum_sub_distrib, Pi.single_apply, h0] using sub_ne_zero.mpr hlt.ne'
    · have hp : (0 : ℝ) < S.card := by exact_mod_cast hs'
      simpa [u, sum_sub_distrib, Pi.single_apply, h0] using hp.ne'
  obtain ⟨w, hw'⟩ := adjObs_surjective_zeroSum G W hConn hw u hsum
  let V (t : ℝ) := v + t • w
  have hlin (t : ℝ) (a) : flowObservable (V t) q a = flowObservable v q a + t * u a := by
    rw [← hw']
    simp only [flowObservable, adjObs, V, q, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun b _ => by ring
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), NoZeroCut (flowObservable (V t) q) := by
    unfold NoZeroCut
    apply eventually_all.mpr
    intro S
    by_cases hs : S.Nonempty ∧ S ≠ univ
    · let A := ∑ a ∈ S, flowObservable v q a
      let B := ∑ a ∈ S, u a
      have hB : B ≠ 0 := hcut S hs.1 hs.2
      have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), A + t * B ≠ 0 := by
        by_cases ha : A = 0
        · filter_upwards [eventually_mem_nhdsWithin] with t ht
          rw [ha, zero_add]
          exact mul_ne_zero (ne_of_gt ht) hB
        have hc : Continuous (fun t : ℝ => A + t * B) := by fun_prop
        exact hc.continuousWithinAt.tendsto.eventually (eventually_ne_nhds (by simpa using ha))
      filter_upwards [ht] with t ht _ _
      simpa only [hlin, sum_add_distrib, ← mul_sum] using ht
    · exact Eventually.of_forall fun _ hne hn => (hs ⟨hne, hn⟩).elim
  have he' : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ α : {α // IsUniquelyConstructable G α},
      circulationEnergy q (V t) d α.val < 0 := by
    apply eventually_all.mpr
    intro α
    have hc : Continuous (fun t => circulationEnergy q (V t) d α.val) := by
      unfold circulationEnergy V
      fun_prop
    have h0 : circulationEnergy q (V 0) d α.val < 0 := by simpa [V] using hl α.val α.property
    exact hc.continuousWithinAt.tendsto.eventually (gt_mem_nhds h0)
  obtain ⟨t, ht, ht'⟩ := (he.and he').exists
  exact ⟨V t, ht, fun α hα => ht' ⟨α, hα⟩⟩

/-- Strict losses on the ambient graph restrict to the graph of a spanning
positive support. Uniqueness is preserved because edge multiplicities do not change. -/
private theorem restrict_failure (hN : 2 ≤ N) {p : Fin N → Fin N → ℝ}
    (hp : Circulation G p) (v : Fin N → ℝ) (d : Fin N × Fin N → ℝ)
    (hl : ∀ α : TreeFamily G, IsUniquelyConstructable G α → circulationEnergy p v d α < 0)
    (H : Fin N → Fin N → Prop) [DecidableRel H]
    (he : ∀ a b, H a b ↔ 0 < p a b) (hc : ∀ a b, ReflTransGen H a b) :
    ¬ ConjectureC H p d := by
  have : NeZero N := ⟨by omega⟩
  have hpos (a b) := (he a b).mp
  have hsub (a b) (hab : H a b) : G a b :=
    by_contra fun hn => (hpos a b hab).ne' (hp.support a b hn)
  have hpH : Circulation H p := ⟨hp.nonneg, fun a b hn =>
    le_antisymm (le_of_not_gt (mt (he a b).mpr hn)) (hp.nonneg a b), hp.balance⟩
  obtain ⟨c, hc', _, hflux⟩ := balFlux_eq_of_circulation H hN hc hpH hpos
  intro hC
  obtain ⟨α, hu, hle⟩ := (conjectureC_iff_forall_adjObs_bound H p hc hpos d).mp hC v
  let β : TreeFamily G := fun i =>
    ⟨(α i).parent, (α i).root_fixed, fun a ha => hsub _ _ ((α i).valid_edge a ha),
      (α i).reaches_root⟩
  have hβ : IsUniquelyConstructable G β :=
    (unique_iff_support β).mpr ((unique_iff_support α).mp hu)
  have hgap : 0 ≤ ∑ r, adjObs H p v r * (G_factor d α r - F_vec H p d r) := by
    simpa only [mul_sub, sum_sub_distrib, sub_nonneg] using hle
  rw [adjoint_trilinear_gap_all_N H _ (fun a b hab => (hpos a b hab).le), hflux] at hgap
  have hnonneg : 0 ≤ circulationEnergy (c • p) v d α := by
    simpa only [circulationEnergy, mul_assoc] using hgap
  rw [circulationEnergy_smul] at hnonneg
  exact (mul_neg_of_pos_of_neg hc' (hl β hβ)).not_ge hnonneg

/-- A failure at positive rates yields a strongly connected spanning subgraph
on at most `2*N-2` arcs, with a failure at strictly positive balanced rates
on that subgraph. The potential may change, while the data and vertices stay fixed. -/
theorem exists_sparse_strong_counterexample [DecidableRel G] (hN : 2 ≤ N)
    (hConn : ∀ a b, ReflTransGen G a b) (W : Fin N → Fin N → ℝ)
    (hw : ∀ a b, G a b → 0 < W a b) (d : Fin N × Fin N → ℝ)
    (hfail : ¬ ConjectureC G W d) :
    ∃ p : Fin N → Fin N → ℝ, Circulation G p ∧
      (flowSupport p).card ≤ 2 * N - 2 ∧
      (∀ a b, ReflTransGen (fun i j => 0 < p i j) a b) ∧
      (∃ v, IndependentFlowSupport v p ∧
        ∀ α : TreeFamily G, IsUniquelyConstructable G α → circulationEnergy p v d α < 0) ∧
      ¬ ConjectureC (fun i j => 0 < p i j) p d := by
  obtain ⟨v, hv, hlose⟩ := generic_loser hN hConn W hw d hfail
  have hq : Circulation G (balFlux G W) := by
    refine ⟨fun a b => ?_, fun a b he => by simp [balFlux, he],
      fun a => (balFlux_stationary G W a).symm⟩
    by_cases he : G a b
    · rw [balFlux, ite_eq_left he]
      exact (mul_pos (treeSum_pos_of_connected G W hConn hw a) (hw a b he)).le
    · simp [balFlux, he]
  obtain ⟨p, hp, _, hi, hc, hu, hle⟩ := exists_sparse_circulation hN v d hq
  have hstrong := strong_of_noZeroCut hp v (hu.symm ▸ hv)
  have hl (α : TreeFamily G) (hα : IsUniquelyConstructable G α) :=
    (hle α).trans_lt (hlose α hα)
  exact ⟨p, hp, hc, hstrong, ⟨v, hi, hl⟩,
    restrict_failure hN hp v d hl _ (fun _ _ => Iff.rfl) hstrong⟩

/-- A sufficient list of subgraph cases for a loopless host. Each remaining
subgraph is spanning, strongly connected, has a K4 minor, and admits a
potential for which its flow support is independent. -/
theorem conjectureC_of_sparse_strong_cases [DecidableRel G] (hN : 2 ≤ N)
    (hConn : ∀ a b, ReflTransGen G a b) (hloop : ∀ a, ¬ G a a)
    (d : Fin N × Fin N → ℝ)
    (cases : ∀ p, Circulation G p → (flowSupport p).card ≤ 2 * N - 2 →
      (∀ a b, ReflTransGen (fun i j => 0 < p i j) a b) →
      HasK4Minor (underlyingUndir (fun i j => 0 < p i j)) →
      (∃ v, IndependentFlowSupport v p) → ConjectureC (fun i j => 0 < p i j) p d)
    (W : Fin N → Fin N → ℝ) (hw : ∀ a b, G a b → 0 < W a b) :
    ConjectureC G W d := by
  by_contra h
  obtain ⟨p, hp, hc, hs, ⟨v, hi, _⟩, hf⟩ := exists_sparse_strong_counterexample hN hConn W hw d h
  have hl (i) : ¬ 0 < p i i := fun he => he.ne' (hp.support i i (hloop i))
  by_cases hm : HasK4Minor (underlyingUndir (fun i j => 0 < p i j))
  · exact hf (cases p hp hc hs hm ⟨v, hi⟩)
  · exact hf ((conjectures_noK4Minor (G := fun i j => 0 < p i j)
      hl hs hm p (fun _ _ he => he)).2.2 d)

end

end FancherHorowitz.FixedWDAndSI1
