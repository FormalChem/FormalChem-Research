module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ6.TwoAxes

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel Pure3DSubclusters Finset
namespace Pure3DLJ6
noncomputable section

/-- Equal sums on the first two pairs force the opposite sum on the third. -/
theorem balanced (X : Config 6) : ∃ (v : Vec) (u x y z : ℝ), Null X v ∧
    v = ![u+x,u-x,u+y,u-y,-2*u+z,-2*u-z] ∧ 12*u^2 + 2*(x^2+y^2+z^2) = 1 := by
  obtain ⟨v,hv,hl⟩ := null_exists X ![1,1,-1,-1,0,0]
  have h0 := hv.zero
  have h1 := hv.unit
  simp [Fin.sum_univ_succ] at hl h0 h1
  let u := (v 0+v 1)/2
  let x := (v 0-v 1)/2
  let y := (v 2-v 3)/2
  let z := (v 4-v 5)/2
  have he : v = ![u+x,u-x,u+y,u-y,-2*u+z,-2*u-z] := by
    funext i
    fin_cases i <;> simp [u,x,y,z] <;> linarith only [h0,hl]
  refine ⟨v,u,x,y,z,hv,he,?_⟩
  rw [he] at h1
  simp at h1
  linarith only [h1]

def penalty (v : Vec) (p : Pair) :=
  3/20 * prod v p ^ 2 + if p.2 < 4 then (prod v p - 1/12)^2 else 1/4*(prod v p + 1/6)^2

set_option maxHeartbeats 1500000 in
theorem penalty_bound {v : Vec} {u x y z : ℝ}
    (he : v = ![u+x,u-x,u+y,u-y,-2*u+z,-2*u-z])
    (hu : 12*u^2 + 2*(x^2+y^2+z^2) = 1) :
    (∑ p ∈ sides, penalty v p) ≤
      3/80 + 13/20*(x^2+y^2) + 7/60*(x^2+y^2+z^2) := by
  let R := x^2+y^2+z^2
  let T := x^2+y^2
  have hi : ∑ p ∈ sides, penalty v p =
      3/20*(4*(u^2+T/2)^2 + 4*(2*u^2+T)*(4*u^2+z^2)) +
      (4*(u^2+T/2)^2 - 2/3*u^2 + 1/36) +
      1/4*(4*(2*u^2+T)*(4*u^2+z^2) - 16/3*u^2 + 2/9) -
      23/20*(x^2-y^2)^2 := by
    rw [sum_sides,he]
    norm_num [penalty,prod,Fin.lt_def,T]
    ring
  rw [hi,show u^2 = (1-2*R)/12 by unfold R; linarith only [hu]]
  unfold R T
  linarith only [sq_nonneg (x^2-y^2),sq_nonneg (x^2+y^2-(x^2+y^2+z^2)/3)]

theorem last_term {c u z : ℝ} (hc : 0 < c) (hz : z^2 ≤ 1/2)
    (hw : (-2*u+z)*(-2*u-z) ≤ 1/3) :
    (c-1)*((-2*u+z)*(-2*u-z)) ≤ (max 1 c - 1)/3 + 7/50*z^2 +
      57/200*(loss c - loss (max 1 c)) := by
  rcases le_total 1 c with h|h
  · rw [max_eq_right h]
    linarith only [sq_nonneg z,mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr h)]
  rw [max_eq_left h,show loss 1 = 0 by norm_num [loss]]
  have hl := loss_scale hc h (by norm_num : (9:ℝ) ≤ ((1:ℝ)⁻¹+1⁻¹^2+1⁻¹^3)^2)
  have ht := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg u)
  rcases le_total (1-c) (7/50) with he|he
  · linarith only [ht,mul_le_mul_of_nonneg_right he (sq_nonneg z),hl,sq_nonneg (c-1)]
  · linarith only [ht,mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr he),
      hl,sq_nonneg (c-1),sq_nonneg (c-1+1/10)]

variable {X : Config 6}

theorem balanced_bound (h : Low X) (o : Ordered X) :
    1/2 ≤ (q X (0,1)+q X (2,3)-2)/12 + (max 1 (q X (4,5))-1)/3 + 3/80 +
      57/200*((∑ p ∈ sides, loss (q X p)) + loss (q X (4,5)) - loss (max 1 (q X (4,5)))) := by
  obtain ⟨v,u,x,y,z,hv,he,hu⟩ := balanced X
  have hh (p : Pair) (hp : p ∈ sides) :
      (q X p-1)*prod v p ≤ 57/200*loss (q X p) + penalty v p := by
    have hm := (mem_sdiff.mp hp).1
    have hw : prod v p ≤ 1/3 := cap hv (mem_filter.mp hm).2.ne
    have ha := paired_support (h.pos hm) (side_bound h o p hp) hw
    unfold penalty
    split <;> [linarith only [ha.1]; linarith only [ha.2]]
  have hs := sum_le_sum hh
  rw [sum_add_distrib,← mul_sum] at hs
  have hm := moment hv
  rw [partition, sum_axes] at hm
  have hc : (-2*u+z)*(-2*u-z) ≤ 1/3 := by
    have ht := cap hv (by decide : (4 : Fin 6) ≠ 5)
    simpa [he] using ht
  have ht := last_term (h.pos (by decide : (4,5) ∈ unorderedPairs 6))
    (show z^2 ≤ 1/2 by linarith [sq_nonneg u,sq_nonneg x,sq_nonneg y]) hc
  have hpair : (q X (0,1)-1)*prod v (0,1) + (q X (2,3)-1)*prod v (2,3) ≤
      (q X (0,1)+q X (2,3)-2)/12 - 13/20*(x^2+y^2) - 31/120*(x^2+y^2+z^2) := by
    simp [prod,he]
    have ha := first_axis h o
    have hb := second_axis h o
    have hr : 0 ≤ x^2+y^2+z^2 := by positivity
    linarith only [congrArg (fun t => t*(q X (0,1)+q X (2,3)-2)) hu,
      mul_le_mul_of_nonneg_right ha (sq_nonneg x),mul_le_mul_of_nonneg_right hb (sq_nonneg y),
      mul_le_mul_of_nonneg_right ha hr,mul_le_mul_of_nonneg_right hb hr,sq_nonneg x]
  rw [show prod v (4,5) = (-2*u+z)*(-2*u-z) by simp [prod,he]] at hm
  linarith only [hm,hpair,ht,hs,penalty_bound he hu,sq_nonneg x,sq_nonneg y,sq_nonneg z]

theorem opposite_le (X : Config 6) (i j k l : Fin 6) :
    q X (i,j) + q X (k,l) ≤ q X (i,k) + q X (i,l) + q X (j,k) + q X (j,l) := by
  simp only [q,sqDist,← sum_add_distrib]
  apply sum_le_sum
  intro a _
  linarith only [sq_nonneg (X i a + X j a - X k a - X l a)]

theorem wide_sum (h : Low X) (ha : 27/10 ≤ q X (0,1)) :
    q X (0,1)+q X (2,3) ≤ 104/25 + ∑ p ∈ sides, loss (q X p) := by
  let S : Finset Pair := {(0,2),(0,3),(1,2),(1,3)}
  have he (p) (hp : p ∈ S) : q X p - 1 ≤ loss (q X p) + 1/25 := by
    have hi : ∀ p ∈ S, p ∈ unorderedPairs 6 ∧ p.1 < 2 ∧ p ≠ (0,1) := by decide
    exact side_wide h ha (hi p hp).1 (hi p hp).2.1 (hi p hp).2.2
  have hh := sum_le_sum he
  rw [sum_add_distrib,sum_sub_distrib] at hh
  have hl := sum_le_sum_of_subset_of_nonneg (f := fun p => loss (q X p))
    (by decide : S ⊆ sides) (fun _ _ _ => sq_nonneg _)
  have hn : ∑ p ∈ S, q X p = q X (0,2)+q X (0,3)+q X (1,2)+q X (1,3) := by
    simp [S,add_assoc]
  rw [hn,sum_const,sum_const,show S.card = 4 by decide] at hh
  norm_num at hh
  linarith only [hh,hl,opposite_le X 0 1 2 3]

theorem third_axis (h : Low X) (o : Ordered X) : 8/5 ≤ q X (4,5) := by
  by_contra! hc
  have he := h.budget
  rw [partition,sum_axes] at he
  have hm := balanced_bound h o
  have hu : max 1 (q X (4,5)) ≤ 8/5 := max_le (by norm_num) hc.le
  rcases le_total (q X (0,1)) (27/10) with ha|ha
  · have hb := (o.first (2,3) (by decide)).trans ha
    linarith only [hm,he,axis_minorant (by linarith [first_axis h o]) ha,
      axis_minorant (second_axis h o) hb,third_minorant (le_max_left _ _) hu]
  · have ht : 0 ≤ loss (q X (4,5)) := sq_nonneg _
    have hl : loss (max 1 (q X (4,5))) ≤ loss (q X (4,5)) := by
      rcases le_total 1 (q X (4,5)) with h'|h'
      · rw [max_eq_right h']
      · rw [max_eq_left h',show loss 1 = 0 by norm_num [loss]]; exact ht
    have hs : 78/50 ≤ loss (27/10) + loss (7/4) := by norm_num [loss]
    linarith only [hm,he,hl,hs,wide_sum h ha,loss_mono (by norm_num) ha,
      loss_mono (by norm_num) (second_wide h o ha),third_wide (le_max_left _ _) hu]

end
end Pure3DLJ6
