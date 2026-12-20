import Phase4APlacement
import Phase4ATailRows
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip
open Finset Phase4ARatio
noncomputable section

structure Locations (n : Nat) (r : Phase4AChargeRow) (p : Placement) where
  lead : Fin n
  negative : Fin r.costs.length → Fin n
  lead_eq : lead.val=p.leader
  neg_eq : ∀ i,(negative i).val=p.neg i.val
  leaderTag : p.tag lead.val=1
  costTag : ∀ i, p.tag (negative i).val=i.val+2
  onlyLeader : ∀ g : Fin n, p.tag g.val=1 → g=lead
  onlyCost : ∀ (g : Fin n) (j : Nat), p.tag g.val=j+2 → ∃ i : Fin r.costs.length, i.val=j ∧ negative i=g

def locations {r : Phase4AChargeRow} {p : Placement} {anchor : Int × Nat × Nat}
    {axes : AxisTable} (h : p.valid r anchor axes=true) : Locations axes.size r p := by
  obtain ⟨first,cover⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨sizes,costs⟩ := Bool.and_eq_true_iff.mp first
  obtain ⟨_,size,inRange,_,tag,_⟩ := of_decide_eq_true sizes
  have each (i : Fin r.costs.length) := of_decide_eq_true (List.all_eq_true.mp costs i.val (List.mem_range.mpr i.isLt))
  refine ⟨⟨p.leader,inRange⟩,fun i => ⟨p.neg i.val,(each i).1⟩,rfl,fun _ => rfl,tag,fun i => (each i).2.2,?_,?_⟩
  · intro g hg
    have hc := List.all_eq_true.mp cover g.val (List.mem_range.mpr g.isLt)
    simpa [Placement.tagOK,hg,Fin.ext_iff] using hc
  · intro g j hj
    have hc := List.all_eq_true.mp cover g.val (List.mem_range.mpr g.isLt)
    simp only [Placement.tagOK,hj,decide_eq_true_eq] at hc
    exact ⟨⟨j,by simpa only [size] using hc.1⟩,rfl,Fin.ext hc.2⟩

theorem total_controls {n : Nat} {r : Phase4AChargeRow} {p : Placement} (pos : Locations n r p)
    (g : Fin n) (j : Nat) :
    (tagControl r (p.tag g.val) j:ℝ) =
      (if g=pos.lead then (r.digit r.leader j:ℝ) else 0) -
      ∑ i : Fin r.costs.length, if pos.negative i=g then (r.digit r.costs[i.val].1 j:ℝ) else 0 := by
  have inj : Function.Injective pos.negative := by
    intro a b eq
    have e := congrArg (fun x : Fin n => p.tag x.val) eq
    rw [pos.costTag,pos.costTag] at e
    exact Fin.ext (by omega)
  have avoid (i : Fin r.costs.length) : pos.negative i ≠ pos.lead := by
    intro eq
    have e := congrArg (fun x : Fin n => p.tag x.val) eq
    rw [pos.costTag,pos.leaderTag] at e; omega
  cases ht : p.tag g.val with
  | zero =>
    have nonlead : g≠pos.lead := fun e => by subst g; rw [pos.leaderTag] at ht; omega
    have noneg (i : Fin r.costs.length) : pos.negative i≠g := by
      intro eq; rw [←eq,pos.costTag] at ht; omega
    simp [tagControl,nonlead,noneg]
  | succ t =>
    cases t with
    | zero =>
      have eq := pos.onlyLeader g ht
      subst g; simp [tagControl,avoid]
    | succ t =>
      obtain ⟨i,hi,eq⟩ := pos.onlyCost g t ht
      subst g
      have iff (a : Fin r.costs.length) : pos.negative a=pos.negative i ↔ a=i := inj.eq_iff
      simp [tagControl,avoid,iff,←hi,List.getElem?_eq_getElem i.isLt]

theorem distribute_controls {n : Nat} {r : Phase4AChargeRow} {place : Placement}
    (pos : Locations n r place) (psi : Fin r.controls → ℝ → ℝ)
    (axes : Fin n → Axis) (s l : Nat) (e : ℝ) :
    (r.fromControls (axes pos.lead) (fun i => axes (pos.negative i)) psi).lower s l e =
      ∑ g : Fin n, (∑ j : Fin r.controls, psi j e * (tagControl r (place.tag g.val) j.val:ℝ)) *
        (axes g).moment s l e := by
  unfold StripData.lower Phase4AChargeRow.fromControls
  simp only [sum_mul,total_controls pos,mul_sub,mul_sum,sub_mul,sum_sub_distrib]
  rw [sum_comm (s := univ (α:=Fin n)) (t := univ (α:=Fin r.controls)),
      sum_comm (s := univ (α:=Fin n)) (t := univ (α:=Fin r.controls))]
  apply congrArg₂ (·-·)
  · apply sum_congr rfl; intro j _
    simp [mul_ite,ite_mul]
  · apply sum_congr rfl; intro j _
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    simp [mul_ite,ite_mul]
    exact Or.inl (Or.inl rfl)

end
end RefinedBMV.AllNCubic.Interior.Phase4AStrip
