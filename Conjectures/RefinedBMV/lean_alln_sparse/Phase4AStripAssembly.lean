import Phase4AProjectionLayout
import Phase4APlacementSound
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip
open Finset Phase4ARatio
noncomputable section
attribute [local irreducible] scale

def rowBasis (r : Phase4AChargeRow) (k peak : Nat) (j : Fin r.controls) (e : ℝ) :=
  basis (r.controls-1) j.val (22*e)/scale k peak

private theorem model_controls (r : Phase4AChargeRow) (k peak code : Nat) (e : ℝ) (n : 0<r.controls) :
    ∑ j : Fin r.controls, rowBasis r k peak j e * (tagControl r code j.val:ℝ) =
      modelValue (tagControl r code) (r.controls-1) (22*e)/scale k peak := by
  let f (j : Nat) := (tagControl r code j:ℝ)*basis (r.controls-1) j (22*e)
  have each (j : Fin r.controls) : rowBasis r k peak j e*(tagControl r code j.val:ℝ)= f j.val/scale k peak := by
    unfold rowBasis f; ring
  simp only [each,← sum_div]
  rw [Fin.sum_univ_eq_sum_range f]
  unfold modelValue
  rw [show r.controls-1+1=r.controls by omega]

structure Family (reverse : Bool) (remaining : Nat) (targets : List Target) where
  valid : ∀ g∈targets,∀ b∈g.blocks,b.Valid reverse g.axis
  cover : (targets.flatMap Target.ids).mergeSort = List.range (count reverse)
  positive : targets.all (fun g => g.Positive remaining)=true

theorem family_lower_groups (rev : Bool) (ts : List Target) (fixed remaining k l peak : Nat)
    (family : Family rev remaining ts) (r : Phase4AChargeRow) (place : Placement)
    (anchor : Int × Nat × Nat) (axes : AxisTable) (eq : (ts.map Target.axis).toArray=axes.asArray)
    (pos : place.valid r anchor axes=true) (hp : 0<peak)
    (cert : ∀ i : Fin ts.length, ∀ x, InRange 22 x →
      modelValue (tagControl r (place.tag i.val)) (r.controls-1) (22*x) ≤
        scale k peak*groupValue rev ts[i.val] fixed k x)
    (e : ℝ) (he : InRange 22 e) :
    (r.fromControls (toAxis (tupleAxis anchor)) (coverAxis r) (rowBasis r k peak)).lower remaining l e ≤
      orientedCoeff rev fixed remaining k l e := by
  classical
  have hs : axes.size=ts.length := by simpa [AxisTable.asArray] using (congrArg Array.size eq).symm
  let loc : Locations ts.length r place := hs ▸ locations pos
  obtain ⟨pair,_⟩ := Bool.and_eq_true_iff.mp pos
  obtain ⟨head,costs⟩ := Bool.and_eq_true_iff.mp pair
  obtain ⟨_,_,_,anchorAxis,_,cn⟩ := of_decide_eq_true head
  let realAxes (i : Fin ts.length) := realAxis ts[i.val].axis
  have atId (i : Fin ts.length) : axes.get i.val=ts[i.val].axis := by
    have hi : i.val<axes.size := by simpa only [hs] using i.isLt
    have h := congrArg (fun a : Array AxisLabel => a[i.val]?) eq
    simpa [AxisTable.asArray,hi] using h.symm
  have lead : realAxes loc.lead=toAxis (tupleAxis anchor) := by
    change realAxis ts[loc.lead.val].axis=realAxis anchor
    apply congrArg realAxis
    rw [← atId,loc.lead_eq]; exact anchorAxis
  have neg (i : Fin r.costs.length) : realAxes (loc.negative i)=coverAxis r i := by
    have h := (of_decide_eq_true (List.all_eq_true.mp costs i.val (List.mem_range.mpr i.isLt))).2.1
    change realAxis ts[(loc.negative i).val].axis=realAxis (r.axes[i.val]?.getD (0,0,0))
    apply congrArg realAxis
    rw [← atId,loc.neg_eq]; exact h
  rw [← lead,← funext neg,distribute_controls loc,group_oriented rev ts fixed remaining k l e family.valid family.cover]
  apply sum_le_sum
  intro i _
  have mem := List.getElem_mem (l:=ts) i.isLt
  apply mul_le_mul_of_nonneg_right _ (group_moment_nonneg ts[i.val] remaining l he
    (List.all_eq_true.mp family.positive ts[i.val] mem))
  rw [model_controls r k peak (place.tag i.val) e cn,div_le_iff₀ (scale_pos k peak hp)]
  simpa only [mul_comm] using cert i e he

theorem family_lower (rev : Bool) (ts : List Target) (fixed remaining k l peak : Nat)
    (family : Family rev remaining ts) (r : Phase4AChargeRow) (place : Placement)
    (anchor : Int × Nat × Nat) (axes : AxisTable) (eq : (ts.map Target.axis).toArray=axes.asArray)
    (pos : place.valid r anchor axes=true) (hp : 0<peak)
    (cert : ∀ g : Fin ts.length, lowerCheck r place g.val k fixed peak ts[g.val]=true)
    (e : ℝ) (he : InRange 22 e) :
    (r.fromControls (toAxis (tupleAxis anchor)) (coverAxis r) (rowBasis r k peak)).lower remaining l e ≤
      orientedCoeff rev fixed remaining k l e := by
  apply family_lower_groups rev ts fixed remaining k l peak family r place anchor axes eq pos hp _ e he
  intro i x hx
  exact projection_bound rev ts[i.val] k fixed peak (r.controls-1) (tagControl r (place.tag i.val))
    (family.valid _ (List.getElem_mem i.isLt)) hp (cert i) x hx

private theorem basis_pos (r : Phase4AChargeRow) (k peak : Nat) (hp : 0<peak)
    (j : Fin r.controls) (e : ℝ) (he : 0<e) (hE : e≤1/22) : 0≤rowBasis r k peak j e := by
  unfold rowBasis
  exact div_nonneg (basis_nonneg _ _ _ ⟨by positivity,by linarith⟩) (scale_pos _ _ hp).le

theorem verified_beta_groups (ts : List Target) (family : Family false 4 ts) (axes : AxisTable)
    (eq : (ts.map Target.axis).toArray=axes.asArray) (K : Nat) (r : Phase4AChargeRow) (place : Placement)
    (ids : Array Nat) (atlas : VerifiedBank) (cut : r.cutoff=phase4aLcut K) (hc : r.check=true)
    (hax : coversRow atlas r ids 4 ⟨0,0,6⟩=true) (location : place.valid r (0,0,6) axes=true)
    (cert : ∀ i : Fin ts.length, ∀ x, InRange 22 x →
      modelValue (tagControl r (place.tag i.val)) (r.controls-1) (22*x) ≤
        scale K 58*groupValue false ts[i.val] 20 K x)
    (e : ℝ) (he : InRange 22 e) (L : Nat) (hL : phase4aLcut K≤L) :
    0 ≤ coeff univ phase4aTerm 20 4 K L e := by
  let p : NumericAxis := ⟨0,0,6⟩
  let psi := rowBasis r K 58
  have checks := r.checks_of_controls hc 22 4 (toAxis p) (coverAxis r) psi
    (basis_pos r K 58 (by decide +kernel)) (by norm_num [p,toAxis,Axis.base])
    (checked_ratios atlas r ids 4 p hax)
  apply beta_row K r cut psi (coverAxis r) (toAxis p) checks _ e he L hL
  intro l _ x hx
  simp only [qChartAtom_term,qchart_oriented]
  exact family_lower_groups false ts 20 4 K l 58 family r place (0,0,6) axes eq location (by decide +kernel) cert x hx

theorem verified_beta (ts : List Target) (family : Family false 4 ts) (axes : AxisTable)
    (eq : (ts.map Target.axis).toArray=axes.asArray) (K : Nat) (r : Phase4AChargeRow) (place : Placement)
    (ids : Array Nat) (atlas : VerifiedBank) (cut : r.cutoff=phase4aLcut K) (hc : r.check=true)
    (hax : coversRow atlas r ids 4 ⟨0,0,6⟩=true) (location : place.valid r (0,0,6) axes=true)
    (cert : ∀ g : Fin ts.length,lowerCheck r place g.val K 20 58 ts[g.val]=true)
    (e : ℝ) (he : InRange 22 e) (L : Nat) (hL : phase4aLcut K≤L) :
    0 ≤ coeff univ phase4aTerm 20 4 K L e := by
  apply verified_beta_groups ts family axes eq K r place ids atlas cut hc hax location _ e he L hL
  intro i x hx
  exact projection_bound false ts[i.val] K 20 58 (r.controls-1) (tagControl r (place.tag i.val))
    (family.valid _ (List.getElem_mem i.isLt)) (by decide +kernel) (cert i) x hx

theorem verified_gap_groups (ts : List Target) (family : Family true 20 ts) (axes : AxisTable)
    (eq : (ts.map Target.axis).toArray=axes.asArray) (L : Nat) (r : Phase4AChargeRow) (place : Placement)
    (ids : Array Nat) (atlas : VerifiedBank) (cut : r.cutoff=phase4aKcut L) (hc : r.check=true)
    (hax : coversRow atlas r ids 20 ⟨-2,0,8⟩=true) (location : place.valid r (-2,0,8) axes=true)
    (cert : ∀ i : Fin ts.length, ∀ x, InRange 22 x →
      modelValue (tagControl r (place.tag i.val)) (r.controls-1) (22*x) ≤
        scale L 12*groupValue true ts[i.val] 4 L x)
    (e : ℝ) (he : InRange 22 e) (K : Nat) (hK : phase4aKcut L≤K) :
    0 ≤ coeff univ phase4aTerm 20 4 K L e := by
  let p : NumericAxis := ⟨-2,0,8⟩
  let psi := rowBasis r L 12
  have checks := r.checks_of_controls hc 22 20 (toAxis p) (coverAxis r) psi
    (basis_pos r L 12 (by decide +kernel)) (by norm_num [p,toAxis,Axis.base])
    (checked_ratios atlas r ids 20 p hax)
  apply gap_row L r cut psi (coverAxis r) (toAxis p) phase4a_raw_words_match checks _ e he K hK
  intro k _ x hx
  simp only [sourceAtom_term phase4a_raw_words_match,raw_oriented]
  exact family_lower_groups true ts 4 20 L k 12 family r place (-2,0,8) axes eq location (by decide +kernel) cert x hx


theorem verified_gap (ts : List Target) (family : Family true 20 ts) (axes : AxisTable)
    (eq : (ts.map Target.axis).toArray=axes.asArray) (L : Nat) (r : Phase4AChargeRow) (place : Placement)
    (ids : Array Nat) (atlas : VerifiedBank) (cut : r.cutoff=phase4aKcut L) (hc : r.check=true)
    (hax : coversRow atlas r ids 20 ⟨-2,0,8⟩=true) (location : place.valid r (-2,0,8) axes=true)
    (cert : ∀ g : Fin ts.length,lowerCheck r place g.val L 4 12 ts[g.val]=true)
    (e : ℝ) (he : InRange 22 e) (K : Nat) (hK : phase4aKcut L≤K) :
    0 ≤ coeff univ phase4aTerm 20 4 K L e := by
  apply verified_gap_groups ts family axes eq L r place ids atlas cut hc hax location _ e he K hK
  intro i x hx
  exact projection_bound true ts[i.val] L 4 12 (r.controls-1) (tagControl r (place.tag i.val))
    (family.valid _ (List.getElem_mem i.isLt)) (by decide +kernel) (cert i) x hx

end
end RefinedBMV.AllNCubic.Interior.Phase4AStrip
