module

public import FormalChemResearch.FancherHorowitz.ArcMixture
public import FormalChemResearch.FancherHorowitz.Interfaces
public import FormalChemResearch.FancherHorowitz.BoundedHead

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz
open Finset Matrix Chemlib.Foundations.MatrixTree Filter Topology Relation
open scoped Classical

variable {V E : Type} (G : Graph V E) [Fintype E] [Fintype V]

def DetectsCuts (q : E → ℝ) (v : V → ℝ) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ univ → obs G v q (binary S) ≠ 0

theorem strong_support (q : E → ℝ) (hq : Circulation G q) (v : V → ℝ)
    (h : DetectsCuts G q v) : Strong (G.restrict (support q)) := by
  let H := G.restrict (support q)
  apply (strong_iff_reachable H).mpr
  intro a b
  by_contra hn
  let S := univ.filter (ReflTransGen (Arc H) a)
  have mem (i : V) : i ∈ S ↔ ReflTransGen (Arc H) a i := by simp [S]
  have closed (e : E) (he : 0 < q e) (ht : G.tail e ∈ S) : G.head e ∈ S :=
    (mem _).mpr (((mem _).mp ht).tail ⟨⟨e, mem_filter.mpr ⟨mem_univ _, he⟩⟩, rfl, rfl⟩)
  have eq (e : E) (he : 0 < q e) : binary S (G.tail e) = binary S (G.head e) := by
    have nonpos (i : E) : q i * dropAcross G (binary S) i ≤ 0 := by
      rcases (hq.1 i).eq_or_lt with h0 | hp
      · rw [← h0, zero_mul]
      apply mul_nonpos_of_nonneg_of_nonpos hp.le
      by_cases ht : G.tail i ∈ S
      · simp [dropAcross, binary, ht, closed i hp ht]
      simp [dropAcross, binary, ht]
      split <;> norm_num
    have hz := (sum_eq_zero_iff_of_nonpos (fun i _ => nonpos i)).mp
      (hq.2 (binary S)) e (mem_univ _)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left he.ne')
  apply h S ⟨a, (mem a).mpr .refl⟩ (fun hu => hn ((mem b).mp (hu.symm ▸ mem_univ _)))
  refine Eq.trans ?_ (hq.2 (fun i => v i * binary S i))
  apply sum_congr rfl
  intro e _
  rcases (hq.1 e).eq_or_lt with h0 | hp
  · simp [← h0]
  simp [dropAcross, eq e hp, sub_mul]

variable [Nonempty V]

private theorem detecting_direction (hs : Strong G) (q : E → ℝ) (hq : Circulation G q)
    (hp : ∀ e, 0 < q e) : ∃ w, DetectsCuts G q w := by
  let a := Classical.arbitrary V
  let L : Module.Dual ℝ (V → ℝ) := {
    toFun := fun x => (Fintype.card V : ℝ) * x a - ∑ i, x i
    map_add' := by intros; simp [sum_add_distrib, mul_add]; ring
    map_smul' := by intros; simp [← mul_sum]; ring }
  obtain ⟨w, hw⟩ := adjoint_onto G hs q hq hp L (by simp [L])
  refine ⟨w, fun S hn hu => ?_⟩
  rw [hw]
  change (Fintype.card V : ℝ) * binary S a - ∑ i, binary S i ≠ 0
  have ht : (S.card : ℝ) < Fintype.card V := by
    exact_mod_cast (show S.card < Fintype.card V by simpa using card_lt_card (ssubset_univ_iff.mpr hu))
  have hp' : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hn
  by_cases ha : a ∈ S <;> simp [binary, ha, hn.ne_empty]; linarith

theorem sparse_strong_counterexample (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e)
    (W d : E → ℝ) (hp : ∀ e, 0 < W e) (h : ¬ FixedC G W d) :
    ∃ v p, Circulation G p ∧ Strong (G.restrict (support p)) ∧ Independent G v p ∧
      (support p).card ≤ 2 * Fintype.card V - 2 ∧
      ∀ F : Family G, energy G p v d F.val < 0 := by
  rw [fixed_iff_adjoint G hs hl W d hp] at h
  push Not at h
  obtain ⟨v, hv⟩ := h
  let q := flux G W
  have hq : Circulation G q := tree_flux G hs hl W hp
  obtain ⟨w, hw⟩ := detecting_direction G hs q hq
    (fun e => mul_pos (treeSum_pos G hs W hp _) (hp e))
  let path (t : ℝ) := v + t • w
  have det : ∀ᶠ t in 𝓝[>] (0 : ℝ), DetectsCuts G q (path t) := by
    unfold DetectsCuts
    apply eventually_all.mpr
    intro S
    by_cases hS : S.Nonempty ∧ S ≠ univ
    · let A := obs G v q (binary S)
      let B := obs G w q (binary S)
      have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), A + t * B ≠ 0 := by
        by_cases ha : A = 0
        · filter_upwards [eventually_mem_nhdsWithin] with t ht
          rw [ha, zero_add]
          exact mul_ne_zero (ne_of_gt ht) (hw S hS.1 hS.2)
        have hc : Continuous (fun t : ℝ => A + t * B) := by fun_prop
        exact hc.continuousWithinAt.tendsto.eventually (eventually_ne_nhds (by simpa using ha))
      filter_upwards [he] with t ht _ _
      have eq : obs G (path t) q (binary S) = A + t * B := by
        simp only [A, B, obs, dotProduct, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro e _
        simp only [path, dropAcross, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      exact eq ▸ ht
    exact Eventually.of_forall fun _ a b => (hS ⟨a,b⟩).elim
  have loss : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ F : Family G, energy G q (path t) d F.val < 0 := by
    apply eventually_all.mpr
    intro F
    have hc : Continuous (fun t => energy G q (path t) d F.val) := by
      unfold energy dotProduct gap dropAcross path
      fun_prop
    refine hc.continuousWithinAt.tendsto.eventually (gt_mem_nhds ?_)
    simp only [path, zero_smul, add_zero]
    exact lt_of_not_ge fun h' => (not_le.mpr (hv F))
      ((adjoint_gap G hs hl W d hp v _).mpr h')
  obtain ⟨t, ht, hb⟩ := (det.and loss).exists
  obtain ⟨p, hpc, _, hi, hn, ho, he⟩ := sparse_reduction G (path t) d q hq
  refine ⟨path t, p, hpc, strong_support G p hpc (path t) ?_, hi, hn,
    fun F => (he _).trans_lt (hb F)⟩
  intro S h1 h2
  rw [ho]
  exact ht _ h1 h2

end FormalChemResearch.FancherHorowitz
