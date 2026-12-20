import Phase4AProjectionBound
import Phase4APlacement
import Phase4AQWordSound
import Phase4AZeroChecked
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip
open Finset
noncomputable section

def realAxis (v : Int × Nat × Nat) : Axis := ⟨v.1,v.2.1,v.2.2⟩
def oppositeAxis (rev : Bool) (w : Nat) := realAxis (fields rev w).2

def count (rev : Bool) := if rev then 149732 else 146747

def orientedCoeff (rev : Bool) (fixed remaining k l : Nat) (e : ℝ) :=
  ∑ i : Fin (count rev), fixedValue rev fixed k e (rawWord rev i.val) *
    (oppositeAxis rev (rawWord rev i.val)).moment remaining l e

private theorem betaWord (w k l : Nat) (e : ℝ) :
    (phase4aDecode w).moment 20 4 k l e =
      fixedValue false 20 k e w*(oppositeAxis false w).moment 4 l e := rfl

private theorem gapWord (w k l : Nat) (e : ℝ) :
    (phase4aDecode w).moment 20 4 k l e =
      fixedValue true 4 l e w*(oppositeAxis true w).moment 20 k e := by
  change (phase4aDecode w).weight e*(phase4aDecode w).beta.moment 20 k e*(phase4aDecode w).gap.moment 4 l e =
    (phase4aDecode w).weight e*(phase4aDecode w).gap.moment 4 l e*(phase4aDecode w).beta.moment 20 k e
  exact mul_right_comm .. 

set_option maxRecDepth 18000 in
theorem qchart_oriented (k l : Nat) (e : ℝ) :
    coeff univ phase4aQChartTerm 20 4 k l e = orientedCoeff false 20 4 k l e := by
  unfold coeff orientedCoeff
  apply sum_congr rfl
  intro i _
  exact (congrArg (fun t : Term => t.moment 20 4 k l e) (phase4a_q_term_word phase4a_q_words_match i)).trans
    (betaWord (phase4aQWord i.val) k l e)

set_option maxRecDepth 18000 in
theorem raw_oriented (k l : Nat) (e : ℝ) :
    coeff univ phase4aTerm 20 4 k l e = orientedCoeff true 4 20 l k e := by
  unfold coeff orientedCoeff
  apply sum_congr rfl
  intro i _
  exact (congrArg (fun t : Term => t.moment 20 4 k l e) (phase4a_term_word phase4a_raw_words_match i)).trans
    (gapWord (phase4aOrigWord i.val) k l e)

private theorem flat_map_sum {a b : Type*} (xs : List a) (f : a→List b) (v : b→ℝ) :
    ((xs.flatMap f).map v).sum = (xs.map fun a => ((f a).map v).sum).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [List.flatMap_cons,List.map_append,List.sum_append,ih]

private theorem range_value (n : Nat) (f : Nat→ℝ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  rw [← List.sum_toFinset _ (List.nodup_range (n:=n)),List.toFinset_range]
  exact (Fin.sum_univ_eq_sum_range f n).symm

theorem group_oriented (rev : Bool) (targets : List Target) (fixed remaining k l : Nat) (e : ℝ)
    (valid : ∀ g∈targets,∀ b∈g.blocks,b.Valid rev g.axis)
    (cover : (targets.flatMap Target.ids).mergeSort=List.range (count rev)) :
    orientedCoeff rev fixed remaining k l e =
      ∑ j : Fin targets.length, groupValue rev targets[j.val] fixed k e*
        (realAxis targets[j.val].axis).moment remaining l e := by
  let F (i : Nat) := fixedValue rev fixed k e (rawWord rev i)*(oppositeAxis rev (rawWord rev i)).moment remaining l e
  have perm : (targets.flatMap Target.ids).Perm (List.range (count rev)) := by
    rw [← cover]; exact (List.mergeSort_perm _ _).symm
  have eq (g : Target) (hg : g∈targets) :
      (g.ids.map F).sum=groupValue rev g fixed k e*(realAxis g.axis).moment remaining l e := by
    rw [Target.ids,flat_map_sum,groupValue,← List.sum_map_mul_right]
    apply congrArg List.sum; apply List.map_congr_left
    intro b hb
    rw [← List.sum_map_mul_right]
    apply congrArg List.sum; apply List.map_congr_left
    intro i hi
    have h := of_decide_eq_true (List.all_eq_true.mp (valid g hg b hb).atoms i hi)
    simp only [F,oppositeAxis,h.2.1]
  let measures (g : Target) := groupValue rev g fixed k e*(realAxis g.axis).moment remaining l e
  calc
    _ = ((List.range (count rev)).map F).sum := (range_value _ F).symm
    _ = ((targets.flatMap Target.ids).map F).sum := (perm.map F).sum_eq.symm
    _ = (targets.map measures).sum := by rw [flat_map_sum]; exact congrArg List.sum (List.map_congr_left eq)
    _ = _ := by rw [← List.sum_ofFn,List.ofFn_getElem_eq_map targets measures]

theorem group_moment_nonneg (g : Target) (s l : Nat) {e : ℝ} (he : InRange 22 e)
    (h : g.Positive s=true) : 0 ≤ (realAxis g.axis).moment s l e := by
  apply axis_moment_nonneg _ _ _ he.1.le he.2
  rcases g with ⟨⟨a,u,d⟩,bs⟩
  simp only [Target.Positive] at h
  change 0 ≤ (s:ℝ)+(a:ℝ)/3-(1/22:ℝ)*((u:ℝ)+d)
  have x : (3:ℝ)*(u+d) ≤ 22*(3*s+a) := by exact_mod_cast of_decide_eq_true h
  linarith

end
end RefinedBMV.AllNCubic.Interior.Phase4AStrip
