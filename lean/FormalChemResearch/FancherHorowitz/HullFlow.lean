module

public import FormalChemResearch.FancherHorowitz.MatrixFlow
public import FormalChemResearch.FancherHorowitz.MinorThreshold
public import FormalChemResearch.FancherHorowitz.Hierarchy

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
open Finset Relation Matrix
open scoped Classical
variable {n : ℕ} {H : Fin n → Fin n → Prop} [DecidableRel H]

theorem network_strong (hc : ∀ i j, ReflTransGen H i j) : Strong (network H) := by
  apply (strong_iff_reachable _).mpr
  intro i j
  induction hc i j with
  | refl => exact .refl
  | @tail x y _ h ih =>
    by_cases he : x = y
    · exact he ▸ ih
    exact ih.tail ⟨⟨(x,y),h,he⟩,rfl,rfl⟩

theorem cost_row (d : Fin n × Fin n → ℝ) (A : Profile H) (i : Fin n) :
    cost (fun e : Label H => d e.val) (A i).edges = totalData d A i := by
  rw [totalData_parent]
  apply sum_bij (fun e _ => e.val.1)
  · exact fun e he => mem_erase.mpr ⟨((A i).describe.edge e he).1,mem_univ _⟩
  · exact fun e he f hf heq => ((A i).describe.out _ ((A i).describe.edge f hf).1).unique
      ⟨he,heq⟩ ⟨hf,rfl⟩
  · intro j hj
    obtain ⟨e,⟨he,hj'⟩,_⟩ := (A i).describe.out _ (mem_erase.mp hj).1
    exact ⟨e,he,hj'⟩
  intro e he
  exact congrArg d (Prod.ext rfl (((A i).mem e).mp he).2.symm)

theorem hull_response {p : Fin n → Fin n → ℝ} {θ : Profile H → ℝ}
    (h : ∀ i a, prob H p i a = ∑ A, θ A * entry A i a)
    (d : Fin n × Fin n → ℝ) (i : Fin n) :
    response (network H) (onLabel H p) (fun e => d e.val) i =
      ∑ A, θ A * totalData d A i := by
  unfold response
  rw [← sum_rows,partition_bridge]
  have row (t : Row H i) : cost (fun e : Label H => d e.val) t.edges =
      ∑ a, (if t.usesEdge a then 1 else 0 : ℝ) * d a := by
    let f (a : Fin n × Fin n) := (if t.usesEdge a then 1 else 0 : ℝ) * d a
    have hh : cost (fun e : Label H => d e.val) t.edges = ∑ e : Label H, f e.val := by
      simp [cost,Row.edges,sum_filter,f,ite_mul]
    rw [hh,← sum_subtype (univ.filter (fun a : Fin n × Fin n => H a.1 a.2 ∧ a.1 ≠ a.2))
      (by simp) f,sum_filter]
    apply sum_congr rfl
    intro a _
    by_cases he : a.1 ≠ i ∧ t.parent a.1 = a.2
    · have ht : H a.1 a.2 := he.2 ▸ t.valid_edge _ he.1
      have hn : a.1 ≠ a.2 := fun h' => he.1 (t.legal.1.only (he.2.trans h'.symm))
      exact ite_eq_left ⟨ht,hn⟩
    simp [f,Row.usesEdge,he]
  simp only [mass_bridge,row,totalData,mul_sum]
  rw [sum_comm,sum_comm (s := univ) (t := univ) (f := fun A a => θ A * (entry A i a * d a)),
    sum_div]
  refine sum_congr rfl fun a _ => ?_
  have eq := congrArg (· * d a) (h i a)
  simp only [prob,div_mul_eq_mul_div,sum_mul,ite_mul,zero_mul,mul_assoc] at eq
  simpa only [entry,mul_ite,one_mul,mul_zero,zero_mul,ite_mul,mul_assoc] using eq

theorem hull_wins [NeZero n] (hl : ∀ i, ¬ H i i) (hc : ∀ i j, ReflTransGen H i j)
    {p : Fin n → Fin n → ℝ} (hb : Balanced H p) (hp : ∀ i j, H i j → 0 < p i j)
    (h : Hull H p) (v : Fin n → ℝ) (d : Fin n × Fin n → ℝ) : Wins H p v d := by
  obtain ⟨θ,⟨hn,hu,ht⟩,he⟩ := h
  let R := response (network H) (onLabel H p) (fun e => d e.val)
  have hR : ∀ i, R i = ∑ A, θ A * totalData d A i := hull_response he d
  have hzero := tree_adjoint (network H) (network_strong hc) (loopless H) (onLabel H p)
    (fun e => d e.val) (fun e => hp _ _ e.property.1) v
  let f (a : Fin n × Fin n) := p a.1 a.2 * ((v a.1 - v a.2) * (R a.1 + d a))
  have ht0 := treeSum_pos_of_connected hc hp 0
  have hm := balanced_treeSum_eq hb.nonneg hb.support hb.balance ht0
  have hz : (∑ e : Label H, f e.val) = 0 := by
    apply (mul_eq_zero.mp (show partition H p 0 * ∑ e : Label H, f e.val = 0 from ?_)).resolve_left ht0.ne'
    rw [mul_sum]
    refine Eq.trans ?_ hzero
    apply sum_congr rfl
    intro e _
    rw [flux,partition_bridge,hm ((network H).tail e)]
    change partition H p 0 * (p e.val.1 e.val.2 * ((v e.val.1 - v e.val.2) * (R e.val.1 + d e.val))) =
      partition H p 0 * p e.val.1 e.val.2 * ((v e.val.1 - v e.val.2) * (R e.val.1 + d e.val))
    rw [mul_assoc]
  rw [← sum_subtype (univ.filter (fun a : Fin n × Fin n => H a.1 a.2 ∧ a.1 ≠ a.2))
    (by simp) f, sum_filter, Fintype.sum_prod_type] at hz
  have eq (i j : Fin n) : (if H i j ∧ i ≠ j then f (i,j) else 0) = f (i,j) := by
    by_cases hij : H i j
    · exact ite_eq_left ⟨hij,fun e => hl i (e.symm ▸ hij)⟩
    simp [hij,f,hb.support i j hij]
  simp only [eq] at hz
  have hav : (∑ A, θ A * payoff p v d A) = 0 := by
    refine Eq.trans ?_ hz
    simp only [payoff,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    have step (A : Profile H) : θ A * (p i j * ((v i - v j) * (totalData d A i + d (i,j)))) =
        p i j * ((v i - v j) * (θ A * totalData d A i + θ A * d (i,j))) := by ring
    simp only [step,← mul_sum,sum_add_distrib,← sum_mul,ht,one_mul,f,hR]
  by_contra hnw
  have hex : ∃ A, θ A ≠ 0 := by
    by_contra! hz'
    simp [hz'] at ht
  obtain ⟨A,hA⟩ := hex
  have neg (B : Profile H) (hB : θ B ≠ 0) : θ B * payoff p v d B < 0 :=
    mul_neg_of_pos_of_neg (lt_of_le_of_ne (hn B) (Ne.symm hB))
      (lt_of_not_ge fun h' => hnw ⟨B,by_contra fun h'' => hB (hu B h''),h'⟩)
  exact hav.not_lt (sum_neg' (fun B _ => by
    by_cases hB : θ B = 0
    · simp [hB]
    exact (neg B hB).le) ⟨A,mem_univ _,neg A hA⟩)

end FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
