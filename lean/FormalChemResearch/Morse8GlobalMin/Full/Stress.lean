module

public import FormalChemResearch.Morse8GlobalMin.Full.Curve

@[expose] public section


/-! A rank-one PSD multiplier with signed integral entries. The checker
combines the physical distance inequality and the pairwise curve bounds
directly. No lifted feasibility premise is required at a graph root. -/

namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness MorseSeparationAndTransition

variable {N : ℕ}

private theorem scalar_identity (v x : Fin N → ℝ) (hv : ∑ i, v i = 0) :
    (∑ i, ∑ j, v i * v j * (x i - x j)^2) = -2*(∑ i, v i*x i)^2 := by
  have he (i j : Fin N) : v i*v j*(x i-x j)^2 =
      v i*x i^2*v j + v i*(v j*x j^2) - 2*(v i*x i)*(v j*x j) := by ring
  simp only [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,hv,mul_zero,zero_mul,Finset.sum_const_zero]
  ring

theorem stress_identity (X : Config 3 N) (v : Fin N → ℝ) (hv : ∑ i, v i = 0) :
    (∑ p ∈ unorderedPairs N, v p.1*v p.2*sqDist X p.1 p.2) =
      -∑ a, (∑ i, v i*X i a)^2 := by
  let f := fun i j => v i*v j*sqDist X i j
  let g := fun i j => if i < j then f i j else 0
  have hs (i j) : f i j = g i j + g j i := by
    have h : sqDist X j i = sqDist X i j := Finset.sum_congr rfl fun _ _ => sub_sq_comm _ _
    rcases lt_trichotomy i j with h1|h1|h1
    · simp [g,h1,not_lt_of_gt h1]
    · simp [g,f,h1,sqDist]
    · simp [g,f,h1,not_lt_of_gt h1,h,mul_comm (v j)]
  have he : (∑ i, ∑ j, f i j) = (∑ i, ∑ j, g i j) + (∑ i, ∑ j, g i j) := by
    simp only [hs,Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => g j i)]
  have hz : (∑ i, ∑ j, f i j) = ∑ a, -2*(∑ i, v i*X i a)^2 := by
    unfold f sqDist
    simp only [Finset.mul_sum]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => scalar_identity v (fun i => X i a) hv
  rw [he,← Finset.mul_sum] at hz
  rw [unorderedPairs,Finset.sum_filter,Fintype.sum_prod_type]
  change (∑ i, ∑ j, g i j) = _
  linarith only [hz]

structure Stress where
  mask : ℕ
  v : Fin 8 → ℤ

def Stress.coeff (s : Stress) (p : Pair) : ℤ := s.v p.1 * s.v p.2

def Stress.score (s : Stress) (p : Pair) : ℤ :=
  if s.coeff p = 1 then (if p ∈ graph s.mask then 1766 else -1126)
  else if s.coeff p = -1 then -2991
  else if p ∈ graph s.mask then -600 else -2000

def Stress.check (s : Stress) : Bool :=
  decide (∑ i, s.v i = 0) &&
  decide (∀ p ∈ unorderedPairs 8, s.coeff p = 0 ∨ s.coeff p = 1 ∨
    (s.coeff p = -1 ∧ p ∉ graph s.mask)) &&
  decide (-2204290079*2000 < (∑ p ∈ unorderedPairs 8, s.score p)*100000000)

private theorem edge_score (s : Stress) (X : Shape) (hx : Separated X) (hg : weak X = graph s.mask)
    (p : Pair) (hp : p ∈ unorderedPairs 8)
    (hk : s.coeff p = 0 ∨ s.coeff p = 1 ∨ (s.coeff p = -1 ∧ p ∉ graph s.mask)) :
    (s.score p:ℝ)/2000 ≤ morsePair 3 (morseDistance X p.1 p.2) +
      (23/50)*((s.v p.1:ℝ)*(s.v p.2:ℝ)*sqDist X p.1 p.2) := by
  have hw : p ∈ graph s.mask ↔ -(3/10) ≤ morsePair 3 (morseDistance X p.1 p.2) := by
    rw [← hg,weak,weakPairs,Finset.mem_filter,and_iff_right hp]
    rfl
  have hq : (morseDistance X p.1 p.2)^2 = sqDist X p.1 p.2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hc : (s.v p.1:ℝ)*(s.v p.2:ℝ) = (s.coeff p:ℝ) := by simp [Stress.coeff]
  rw [hc,← hq]
  rcases hk with h|h|⟨h,hn⟩
  · by_cases hm : p ∈ graph s.mask
    · norm_num [Stress.score,h,hm]
      linarith only [hw.mp hm]
    · norm_num [Stress.score,h,hm]
      linarith only [morsePair_ge_neg_one 3 (morseDistance X p.1 p.2)]
  · by_cases hm : p ∈ graph s.mask
    · norm_num [Stress.score,h,hm]
      linarith only [weak_curve (hx _ _ (ne_of_lt (Finset.mem_filter.mp hp).2)) (hw.mp hm)]
    · norm_num [Stress.score,h,hm]
      linarith only [positive_curve (morseDistance X p.1 p.2)]
  · norm_num [Stress.score,h]
    linarith only [strong_curve (r := morseDistance X p.1 p.2) (Real.sqrt_nonneg _) (lt_of_not_ge (mt hw.mpr hn))]

theorem stress_sound (s : Stress) (h : s.check = true) (X : Shape)
    (hx : Separated X) (hg : weak X = graph s.mask) : (target:ℝ) < E X := by
  simp only [Stress.check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hk⟩,hlo⟩ := h
  have he := Finset.sum_le_sum fun p hp => edge_score s X hx hg p hp (hk p hp)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div,← Int.cast_sum,
    stress_identity X (fun i => (s.v i:ℝ)) (by exact_mod_cast hv)] at he
  have hn : 0 ≤ ∑ a, (∑ i, (s.v i:ℝ)*X i a)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hl := (Int.cast_lt (R := ℝ)).mpr hlo
  push_cast at hl he
  unfold E morseEnergy energy GeneralSoundnessKernel.pairEnergy target
  unfold morseDistance at he
  push_cast
  linarith only [hl,he,hn]

private theorem back (p : Equiv.Perm (Fin 8)) (e : Pair) (h : e ∈ unorderedPairs 8) :
    rename p.symm (rename p e) = e := by
  have ho := (Finset.mem_filter.mp h).2.le
  rcases le_total (p e.1) (p e.2) with ha|ha
  · simp [rename,min_eq_left ha,max_eq_right ha,min_eq_left ho,max_eq_right ho]
  · simp [rename,min_eq_right ha,max_eq_left ha,min_eq_right ho,max_eq_left ho]

theorem relabel_weak (p : Equiv.Perm (Fin 8)) (X : Shape) :
    weak (relabel p.symm X) = (weak X).image (rename p) := by
  have move (q : Equiv.Perm (Fin 8)) (e : Pair) (he : e ∈ unorderedPairs 8) :
      rename q e ∈ unorderedPairs 8 := by
    have h := q.injective.ne (ne_of_lt (Finset.mem_filter.mp he).2)
    rcases lt_or_gt_of_ne h with ht|ht <;> simp [rename,unorderedPairs,ht,ht.le]
  have hr (e : Pair) : sqDist X (rename p.symm e).1 (rename p.symm e).2 =
      sqDist (relabel p.symm X) e.1 e.2 := by
    rcases le_total (p.symm e.1) (p.symm e.2) with ht|ht
    · simp [rename,min_eq_left ht,max_eq_right ht,sqDist,relabel]
    · simp only [rename,min_eq_right ht,max_eq_left ht,sqDist,relabel,Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ => sub_sq_comm _ _
  ext e
  constructor
  · intro h
    obtain ⟨he,hv⟩ := Finset.mem_filter.mp h
    refine Finset.mem_image.mpr ⟨rename p.symm e,Finset.mem_filter.mpr ⟨move _ _ he,?_⟩,
      back p.symm e he⟩
    unfold GeneralSoundnessKernel.pairEnergy
    rw [hr]
    exact hv
  · intro h
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨he,hv⟩ := Finset.mem_filter.mp hf
    refine Finset.mem_filter.mpr ⟨move _ _ he,?_⟩
    unfold GeneralSoundnessKernel.pairEnergy
    rw [← hr,back p f he]
    exact hv

theorem graph_excluded (s : Stress) (h : s.check = true) (X : Shape) (hx : Separated X)
    (p : Equiv.Perm (Fin 8)) (he : (weak X).image (rename p) = graph s.mask) :
    (target:ℝ) < E X := by
  have hc : congruent X (relabel p.symm X) := by
    refine ⟨p.symm,⟨1,0⟩,?_⟩
    ext i j
    simp [RigidMotion.act,GeneralRigidityUniqueness.translate]
  rw [invariant _ _ hc]
  exact stress_sound s h _ (fun _ _ hn => hx _ _ (p.symm.injective.ne hn))
    ((relabel_weak p X).trans he)

end Morse8
