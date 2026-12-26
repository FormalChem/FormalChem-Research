module

public import FormalChemResearch.EnzymeCRNT.BlockEnergy

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Triple
open Matrix
open scoped Fin.CommRing

variable {m r : ℕ} [NeZero m] {σ : Assignment m r} (d : Triple σ)

def choice (M ε : ℝ) : KineticChoice m r where
  association i := if d.site (d.slot i) = i then ![120,201/200,11/2] (d.slot i) else M
  ratio i := if d.site (d.slot i) = i then ![1/5,1/200,1/10] (d.slot i) else ε
  turnover i := if d.site (d.slot i) = i then ![5/2,100,5] (d.slot i) else M
  feedback a := if a = d.label then 1000 else ε

theorem choice_positive {M ε : ℝ} (hM : 0 < M) (he : 0 < ε) :
    (d.choice M ε).Positive := by
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_,fun a => ?_⟩
  all_goals simp only [choice]; split
  all_goals first | assumption | norm_num
  all_goals generalize d.slot i = j; fin_cases j <;> norm_num

-- Energy production along the fast chain. Slow sites are zero boundary data.
def penalty (z : Concentration m r) : ℝ :=
  ∑ i, ((d.fastX z i - d.fastC z i)^2 + (d.fastX z i - d.fastC z (i-1))^2)

theorem penalty_nonneg (z : Concentration m r) : 0 ≤ d.penalty z :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem penalty_zero {z : Concentration m r} (h : d.penalty z = 0) :
    d.fastX z = 0 ∧ d.fastC z = 0 := by
  have eq (i) := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    add_nonneg (sq_nonneg (d.fastX z j-d.fastC z j))
      (sq_nonneg (d.fastX z j-d.fastC z (j-1))))).mp h i (Finset.mem_univ i)
  have h₁ (i) : d.fastX z i = d.fastC z i := by nlinarith [eq i,sq_nonneg (d.fastX z i-d.fastC z (i-1))]
  have h₂ (i) : d.fastC z i = d.fastC z (i-1) := by nlinarith [eq i,h₁ i]
  have aux (n : ℕ) : d.fastC z (d.site 0 + (n : Fin m)) = 0 := by
    induction n with
    | zero => simp [fastC,d.retract]
    | succ n ih => rw [Nat.cast_succ,← add_assoc,h₂,add_sub_cancel_right]; exact ih
  have hc (i : Fin m) : d.fastC z i = 0 := by simpa using aux (i-d.site 0).val
  exact ⟨funext fun i => (h₁ i).trans (hc i),funext hc⟩

theorem penalty_eq (z : Concentration m r) :
    d.penalty z = -2 * ∑ i, (d.fastX z i * (d.fastC z (i-1) - d.fastX z i) +
      d.fastC z i * (d.fastX z i - d.fastC z i)) := by
  have shift : ∑ i, (d.fastC z (i-1))^2 = ∑ i, (d.fastC z i)^2 :=
    Equiv.sum_comp (Equiv.subRight (1 : Fin m)) (fun i => (d.fastC z i)^2)
  unfold penalty
  rw [← sub_eq_zero,Finset.mul_sum,← Finset.sum_sub_distrib]
  convert sub_eq_zero.mpr shift using 1
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem split_rate (z : Concentration m r) (M : ℝ) :
    d.rate (d.choice M 0) z = d.rate (d.choice 0 0) z + M * d.penalty z := by
  have hb (i) : (d.choice M 0).db σ z i = (d.choice 0 0).db σ z i + M*d.fastX z i := by
    simp only [KineticChoice.db,choice,fastX]
    split <;> ring
  have hc (i) : (d.choice M 0).dc z i = (d.choice 0 0).dc z i + M*d.fastC z i := by
    simp only [KineticChoice.dc,choice,fastC]
    split <;> ring
  have sloweq : d.slowRate (d.choice M 0) z = d.slowRate (d.choice 0 0) z := by
    simp [slowRate,hb,hc,fastX,fastC,d.retract]
  rw [rate,rate,sloweq,penalty_eq]
  simp only [hb,hc,Finset.mul_sum]
  have iden (x y z : ℝ) : x-y+z = x-(y-z) := by ring
  rw [iden,sub_right_inj,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem slow_limit {z : Concentration m r} (hz : z ∈ (cycleNetwork σ).stoichSubspace)
    (hx : d.fastX z = 0) (hc : d.fastC z = 0) :
    d.slowRate (d.choice 0 0) z = baseJ *ᵥ d.slow z := by
  obtain ⟨h₁,h₂,h₃,he⟩ := d.slow_values hz hx hc
  have hv (a : Fin r) (ha : a ≠ d.label) : (d.choice 0 0).feedback a = 0 := by
    simp [choice,ha]
  have h₀ : (σ (d.site 2)).elim 0
      (fun a => (d.choice 0 0).feedback a * z (.inr (.inr a))) = 0 := by
    cases e : σ (d.site 2) with
    | none => rfl
    | some a =>
      have ha : a ≠ d.label := by rintro rfl; exact d.third e
      simp [hv a ha]
  have e₂ : z (.inr (.inl (d.site 0))) = d.slow z 2 := rfl
  have e₃ : z (.inr (.inl (d.site 1))) = d.slow z 3 := rfl
  have e₄ : z (.inr (.inl (d.site 2))) = d.slow z 4 := rfl
  simp only [slowRate,KineticChoice.db,KineticChoice.dc,h₀,d.first,d.second]
  funext i
  fin_cases i <;> norm_num [choice,d.retract,h₁,h₂,h₃,he,e₂,e₃,e₄,
    baseJ,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

theorem kernel_positive {z : Concentration m r} (hz : z ∈ (cycleNetwork σ).stoichSubspace)
    (hn : z ≠ 0) (hp : d.penalty z = 0) : 0 < d.rate (d.choice 0 0) z := by
  obtain ⟨hx,hc⟩ := d.penalty_zero hp
  have hne : d.slow z ≠ 0 := fun e => hn (d.slow_injective hz hx hc e)
  have he : pairing baseP (d.slow z) (baseJ *ᵥ d.slow z) = d.slow z ⬝ᵥ d.slow z := by
    have eq := congrArg (fun A : Square 5 => d.slow z ⬝ᵥ (A *ᵥ d.slow z)) base_identity
    simp only [Matrix.add_mulVec,dotProduct_add,← Matrix.mulVec_mulVec,
      dotProduct_mulVec _ baseJᵀ,vecMul_transpose,one_mulVec] at eq
    exact eq
  simp only [rate,d.slow_limit hz hx hc,he,hx,hc,Pi.zero_apply,zero_mul,add_zero,
    Finset.sum_const_zero,mul_zero,sub_zero]
  simpa using dotProduct_star_self_pos_iff.mpr hne
