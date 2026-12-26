module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ6.Ordering
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ6.Weights

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel Pure3DSubclusters Finset
namespace Pure3DLJ6
noncomputable section

theorem five_moment {Y : Config 5} {v : Weights} (h : Stress Y v) :
    (∑ p ∈ unorderedPairs 5, (Pure3DSubclusters.q Y p - 1)*w v p) = 1/2 ∧
    (∑ p ∈ unorderedPairs 5, w v p ^ 2) ≤ 2/5 ∧
    (∀ p ∈ unorderedPairs 5, w v p ≤ 3/10) := by
  have ht := twice (fun i j => v i * v j) (fun _ _ => mul_comm _ _)
  simp only [← mul_sum,h.zero,mul_zero,sum_const_zero,← sq,h.unit] at ht
  refine ⟨?_,?_,?_⟩
  · simp only [sub_mul,one_mul,sum_sub_distrib,h.null]
    unfold w
    linarith only [ht]
  · have hh := twice (fun i j => (v i * v j)^2) (fun i j => by rw [mul_comm])
    have he : (∑ i, ∑ j, (v i * v j)^2) = 1 := by
      simp only [mul_pow,← mul_sum,h.unit,mul_one]
    have hn := sum_nonneg (s := univ) (fun i _ => sq_nonneg (v i ^ 2 - 1/5))
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,h.unit] at hn
    norm_num at hn
    rw [he] at hh
    simp only [← sq] at hh
    unfold w
    linarith only [hh,hn]
  · rintro ⟨i,j⟩ hp
    let a := v i + v j
    have hz : ∑ k, a * v k = 0 := by rw [← mul_sum,h.zero,mul_zero]
    have hh := pair_norm hz (show i ≠ j from (mem_filter.mp hp).2.ne) (2/5)
    simp only [mul_pow,← mul_sum,h.unit] at hh
    norm_num [a] at hh
    change v i * v j ≤ _
    linarith only [hh,sq_nonneg (v i-v j)]

variable {X : Config 6}

theorem first_axis (h : Low X) (o : Ordered X) : 19/10 ≤ q X (0,1) := by
  obtain ⟨w,hw,hw2,hw1⟩ := projection X
  by_contra! ha
  have hh := sum_le_sum (s := unorderedPairs 6)
    (fun p hp => support_diameter (h.pos hp) ((o.first p hp).trans ha.le) (hw p hp))
  simp only [sum_add_distrib,← mul_sum,hw1] at hh
  linarith only [hh,hw2,h.budget]

theorem first_incident {p : Pair} (hp : p ∈ unorderedPairs 6)
    (hi : p.1 < 2) (hn : p ≠ (0,1)) (h : Low X) :
    loss (q X (0,1)) + loss (q X p) ≤ 174/125 := by
  rcases (show p.1 = 0 ∨ p.1 = 1 by omega) with he|he
  · exact h.adjacent 0 (by decide) (mem_filter.mpr ⟨hp,Or.inl he⟩) hn.symm
  · exact h.adjacent 1 (by decide) (mem_filter.mpr ⟨hp,Or.inl he⟩) hn.symm

theorem side_bound (h : Low X) (o : Ordered X) (p : Pair) (hp : p ∈ sides) :
    q X p ≤ 183/100 := by
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hp
  by_contra! hx
  have hl := loss_mono (by norm_num) hx.le
  have hv : (696:ℝ)/1000 < loss (183/100) := by norm_num [loss]
  by_cases hi : p.1 < 2
  · have he := first_incident hm hi (fun he => hn (he.symm ▸ (by decide : (0,1) ∈ axes))) h
    linarith only [hl,hv,he,loss_mono (by norm_num) (hx.le.trans (o.first p hm))]
  · have h23 : p.1 = 2 ∨ p.1 = 3 := by
      have hh : p.1 < p.2 := (mem_filter.mp hm).2
      have h45 : p ≠ (4,5) := by rintro rfl; exact hn (by decide)
      have hd : p.1 ≠ 4 ∨ p.2 ≠ 5 := by
        by_contra! hf
        exact h45 (Prod.ext hf.1 hf.2)
      omega
    have he : loss (q X (2,3)) + loss (q X p) ≤ 174/125 := by
      have ne : (2,3) ≠ p := by rintro rfl; exact hn (by decide)
      rcases h23 with he|he
      · exact h.adjacent 2 (by decide) (mem_filter.mpr ⟨hm,Or.inl he⟩) ne
      · exact h.adjacent 3 (by decide) (mem_filter.mpr ⟨hm,Or.inl he⟩) ne
    linarith only [hl,hv,he,loss_mono (by norm_num) (hx.le.trans (o.second p hm (le_of_not_gt hi)))]

theorem others {a b : ℝ} (h : Low X) (o : Ordered X) (ha : a ≤ q X (0,1))
    (hb : q X (2,3) ≤ b) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hl : 174/125 < loss a + loss b) (p : Pair) (hp : p ∈ unorderedPairs 6)
    (hn : p ≠ (0,1)) : q X p ≤ b := by
  rcases lt_or_ge p.1 2 with hi|hi
  · by_contra! hx
    linarith only [first_incident hp hi hn h,hl,loss_mono ha1 ha,loss_mono hb1 hx.le]
  · exact (o.second p hp hi).trans hb

theorem exclude_six {a b d C k : ℝ} (h : Low X) (o : Ordered X)
    (ha : a ≤ q X (0,1)) (hd : q X (0,1) ≤ d) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hc : 0 ≤ C) (hk : 0 ≤ k) (hl : 174/125 < loss a + loss b)
    (hs : Support b (1/3) C k)
    (ht : C*(286/125-loss a) + k*(2/3) + (d-1)/3 < 1) : b ≤ q X (2,3) := by
  by_contra! hb
  obtain ⟨w,hw,hw2,hw1⟩ := projection X
  let S := (unorderedPairs 6).erase (0,1)
  have hspl (f : Pair → ℝ) : ∑ p ∈ unorderedPairs 6, f p = ∑ p ∈ S, f p + f (0,1) :=
    (sum_erase_add _ _ (by decide : (0,1) ∈ unorderedPairs 6)).symm
  have hh := sum_le_sum (s := S) (fun p hp => hs (h.pos (mem_of_mem_erase hp))
    (others h o ha hb.le ha1 hb1 hl p (mem_of_mem_erase hp) (mem_erase.mp hp).1)
    (hw p (mem_of_mem_erase hp)))
  have he := h.budget
  rw [hspl] at he hw1 hw2
  simp only [sum_add_distrib,← mul_sum] at hh
  have he' : ∑ p ∈ S, loss (q X p) ≤ 286/125 - loss a := by linarith [loss_mono ha1 ha]
  have hw' : ∑ p ∈ S, w p ^ 2 ≤ 2/3 := by linarith [sq_nonneg (w (0,1))]
  have hd' := mul_le_mul_of_nonneg_left (hw (0,1) (by decide))
    (show 0 ≤ q X (0,1) - 1 by linarith)
  linarith only [ht,hh,hw1,mul_le_mul_of_nonneg_left he' hc,
    mul_le_mul_of_nonneg_left hw' hk,hd',hd]

theorem exclude_five {a b C k : ℝ} (h : Low X) (o : Ordered X)
    (ha : a ≤ q X (0,1)) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hc : 0 ≤ C) (hk : 0 ≤ k) (hl : 174/125 < loss a + loss b)
    (hs : Support b (3/10) C k)
    (ht : C*(286/125-loss a) + k*(2/5) < 1/2) : b ≤ q X (2,3) := by
  by_contra! hb
  let Y := omitPoint X 0
  have hu (p : Pure3DSubclusters.Pair) (hp : p ∈ unorderedPairs 5) :
      Pure3DSubclusters.q Y p ≤ b := by
    apply others h o ha hb.le ha1 hb1 hl ((0 : Fin 6).succAbove p.1,(0 : Fin 6).succAbove p.2)
    · exact mem_filter.mpr ⟨mem_univ _,Fin.strictMono_succAbove _ (mem_filter.mp hp).2⟩
    · exact fun e => Fin.succAbove_ne (0 : Fin 6) p.1 (congrArg Prod.fst e)
  obtain ⟨v,hv⟩ := stress_exists Y
  obtain ⟨h1,h2,hw⟩ := five_moment hv
  have hh := sum_le_sum (s := unorderedPairs 5) (fun p hp => hs
    (show 0 < Pure3DSubclusters.q Y p from h.omit 0 _ _ (mem_filter.mp hp).2.ne)
    (hu p hp) (hw p hp))
  simp only [sum_add_distrib,← mul_sum,h1] at hh
  have he : (∑ p ∈ unorderedPairs 5, loss (Pure3DSubclusters.q Y p)) ≤ 286/125-loss a := by
    have he' := single_le_sum (f := fun p => loss (q X p))
      (fun _ _ => sq_nonneg _) (by decide : (0,1) ∈ star 0)
    unfold Y
    linarith only [he',h.split 0,loss_mono ha1 ha]
  linarith only [ht,hh,mul_le_mul_of_nonneg_left he hc,mul_le_mul_of_nonneg_left h2 hk]

theorem second_axis (h : Low X) (o : Ordered X) : 33/20 ≤ q X (2,3) := by
  rcases le_total (221/100) (q X (0,1)) with h1|h1
  · exact exclude_five h o h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [loss]) support_five (by norm_num [loss])
  rcases le_total (208/100) (q X (0,1)) with h2|h2
  · exact exclude_six h o h2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [loss]) support_small (by norm_num [loss])
  · exact le_trans (by norm_num : (33:ℝ)/20 ≤ 44/25)
      (exclude_six h o (first_axis h o) h2 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num [loss]) support_middle (by norm_num [loss]))

theorem second_wide (h : Low X) (o : Ordered X) (ha : 27/10 ≤ q X (0,1)) :
    7/4 ≤ q X (2,3) :=
  exclude_five h o ha (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [loss]) support_five_wide (by norm_num [loss])

theorem side_wide (h : Low X) (ha : 27/10 ≤ q X (0,1))
    {p : Pair} (hp : p ∈ unorderedPairs 6) (hi : p.1 < 2) (hn : p ≠ (0,1)) :
    q X p - 1 ≤ loss (q X p) + 1/25 := by
  rcases le_total (q X p) 1 with he|he
  · linarith [show 0 ≤ loss (q X p) from sq_nonneg _]
  have hu : q X p ≤ 3/2 := by
    by_contra! hx
    have ht : 174/125 < loss (27/10) + loss (3/2) := by norm_num [loss]
    linarith only [ht,first_incident hp hi hn h,loss_mono (by norm_num) ha,
      loss_mono (by norm_num) hx.le]
  linarith [cross_mean he hu]

end
end Pure3DLJ6
