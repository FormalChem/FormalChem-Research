import Phase4AAxisSound
import FactoredSeriesSound
namespace RefinedBMV.AllNCubic.Interior
open Finset
noncomputable section

/-- The coefficient is partitioned by the original monomial index. Positive
monomials outside the specified anchors can be discarded in a lower bound. -/
private theorem rectangle_partition {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (anchor : κ ↪ ι) (neg : Finset ι)
    (owner : ι → κ) (value : ι → ℝ)
    (ha : ∀ i, anchor i ∉ neg)
    (hp : ∀ j ∉ neg, j ∉ univ.map anchor → 0 ≤ value j) :
    (∑ i, (value (anchor i) - ∑ j ∈ neg.filter (fun j => owner j = i), -value j))
      ≤ ∑ j, value j := by
  have incl : univ.map anchor ⊆ univ \ neg := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_map.mp hj
    exact mem_sdiff.mpr ⟨mem_univ _,ha i⟩
  have low : (∑ i, value (anchor i)) ≤ ∑ j ∈ univ \ neg, value j := by
    rw [← sum_map univ anchor value]
    apply sum_le_sum_of_subset_of_nonneg incl
    intro j hj h
    exact hp j (mem_sdiff.mp hj).2 h
  simp only [sum_neg_distrib,sub_neg_eq_add,sum_add_distrib]
  rw [sum_fiberwise]
  exact (add_le_add low le_rfl).trans_eq (sum_sdiff (subset_univ neg))

def phase4aOpposite (t : Term) : Term := {t with weight := fun e => -(t.weight e)}

theorem phase4a_rectangle_from_receipts {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (t : ι → Term) (anchor : κ ↪ ι)
    (neg : Finset ι) (owner : ι → κ) (rb rq charge : ι → ℝ)
    (hAnchor : ∀ i, anchor i ∉ neg)
    (hCosts : ∀ j ∈ neg,
      AxisComparison 392 (t j).beta (t (anchor (owner j))).beta 20 (1/22) (rb j) ∧
      AxisComparison 53 (t j).gap (t (anchor (owner j))).gap 4 (1/22) (rq j) ∧
      0 ≤ rb j ∧ 0 ≤ rq j ∧ ∀ e, InRange 22 e →
        0 ≤ -(t j).weight e ∧ -(t j).weight e*rb j*rq j ≤ charge j*(t (anchor (owner j))).weight e)
    (hBudget : ∀ i, (∑ j ∈ neg.filter (fun j => owner j = i), charge j) < 1)
    (hPositive : ∀ j ∉ neg,
      0 ≤ (t j).beta.base 20-(1/22:ℝ)*(((t j).beta.step:ℝ)+(t j).beta.degree) ∧
      0 ≤ (t j).gap.base 4-(1/22:ℝ)*(((t j).gap.step:ℝ)+(t j).gap.degree) ∧
      ∀ e, InRange 22 e → 0 ≤ (t j).weight e) :
    ∀ e, InRange 22 e → ∀ K ≥ 392, ∀ L ≥ 53, 0 ≤ coeff univ t 20 4 K L e := by
  intro e he K hK L hL
  refine rectangle_tail (univ : Finset κ) (fun i => neg.filter (fun j => owner j = i))
    (fun i => t (anchor i)) (fun _ j => phase4aOpposite (t j))
    (fun _ => rb) (fun _ => rq) (fun _ => charge) 22 20 4 392 53
    (fun k l x => coeff univ t 20 4 k l x) ?_ ?_ ?_ ?_ ?_ ?_ ?_ K hK L hL e he.1 he.2
  · intro i _ j hj
    rcases mem_filter.mp hj with ⟨hmem,heq⟩
    subst i
    exact (hCosts j hmem).1
  · intro i _ j hj
    rcases mem_filter.mp hj with ⟨hmem,heq⟩
    subst i
    exact (hCosts j hmem).2.1
  · intro i _ j hj
    have hc := hCosts j (mem_filter.mp hj).1
    exact ⟨hc.2.2.1,hc.2.2.2.1⟩
  · exact fun i _ => hBudget i
  · intro x hx hN i _ j hj
    rcases mem_filter.mp hj with ⟨hmem,heq⟩
    subst i
    exact (hCosts j hmem).2.2.2.2 x ⟨hx,hN⟩
  · intro i _
    obtain ⟨hb,hq,hw⟩ := hPositive _ (hAnchor i)
    exact ⟨hb,hq,fun x hx hN => hw x ⟨hx,hN⟩⟩
  · intro k _ l _ x hx hN
    have opp (u : Term) : (phase4aOpposite u).moment 20 4 k l x = -u.moment 20 4 k l x := by
      simp [phase4aOpposite,Term.moment]
    simp only [opp]
    unfold coeff
    apply rectangle_partition anchor neg owner (fun j => (t j).moment 20 4 k l x) hAnchor
    intro j hj _
    obtain ⟨hb,hq,hw⟩ := hPositive j hj
    exact mul_nonneg (mul_nonneg (hw x ⟨hx,hN⟩) (axis_moment_nonneg _ _ _ hx.le hN hb))
      (axis_moment_nonneg _ _ _ hx.le hN hq)

end
end RefinedBMV.AllNCubic.Interior
