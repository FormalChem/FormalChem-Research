import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Rank4
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Rank5
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Rank6
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Rank7
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Rank8
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Rank9
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Rank10
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Rank11
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Rank12
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Rank13
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Quadratic

namespace ZZCatacondensedUnimod
open Polynomial ZZUnimodalityProof

namespace NoValley

private theorem small {k : ℕ} (hk : 4 ≤ k) (lt : k < 14) :
    ∃ rows, checked rankSegment (rankOK k) rows := by
  have choices : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨
      k = 11 ∨ k = 12 ∨ k = 13 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,checked4⟩
  · exact ⟨_,checked5⟩
  · exact ⟨_,checked6⟩
  · exact ⟨_,checked7⟩
  · exact ⟨_,checked8⟩
  · exact ⟨_,checked9⟩
  · exact ⟨_,checked10⟩
  · exact ⟨_,checked11⟩
  · exact ⟨_,checked12⟩
  · exact ⟨_,checked13⟩

private theorem choose_step (j i : ℕ) :
    (j.choose (i+1) : ℝ)*(i+1) = j.choose i*((j:ℝ)-i) := by
  by_cases h : i ≤ j
  · have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq j i)
    push_cast [Nat.cast_sub h] at e
    exact e
  · rw [Nat.choose_eq_zero_of_lt (by omega : j < i+1),Nat.choose_eq_zero_of_lt (by omega : j < i)]
    simp

private theorem gap_identity (j i : ℕ) (v : ℝ) :
    let k := (i:ℝ)+1
    j.choose i * gap k v j =
      k^2*v^2*((j.choose (i+1):ℝ)-j.choose i) +
      k*(k+1)*((j.choose (i+1):ℝ)-j.choose (i+2)) := by
  have r := choose_step j (i+1)
  push_cast at r
  dsimp only [gap]
  linear_combination ((j:ℝ)-i-2-(i+1)-((i:ℝ)+1)*v^2) * choose_step j i + ((i:ℝ)+1) * r

variable {P : ℕ[X]} {i : ℕ} {s : ℝ} {r : LVZRow}

private theorem above (hs : 0 < s) (hk : 14 ≤ i+1) (zp : 0 < Z (1+s) P)
    (eq : mean (1+s) P = ((i:ℝ)+1)*(1+1/s))
    (hr : r ∈ lvzRows) (lo : (r.lo:ℝ) ≤ s) (hi : s ≤ r.hi) (mom : RowMoments r P s) :
    let c := (P.comp (X+1)).coeff
    (c (i+1):ℝ) ≤ c i → (c (i+1):ℝ) ≤ c (i+2) → False := by
  let k := (i:ℝ)+1
  let v := 1/s
  let t := 1+s
  let μ := mean t P
  let c (n : ℕ) := ((P.comp (X+1)).coeff n : ℝ)
  have tp : 0 < t := by unfold t; positivity
  obtain ⟨b,ok,bl,bu,bv⟩ := select _ _ largeChecked hs (by rw [eq]; positivity) hr lo hi mom
  obtain ⟨l,u,x,lv,vu,test⟩ := real_box ok bl bu
  obtain ⟨G,gp,bound⟩ := quadratic_bound hs hk lv vu test
  rw [← eq] at bound
  let W := k*(b.A*(1+u))
  have var : variance t P ≤ W := by
    apply bv.trans
    change (b.A:ℝ)*mean (1+s) P ≤ W
    rw [eq]
    have ha := test.2.1
    dsimp [W,k]
    nlinarith only [mul_le_mul_of_nonneg_left vu (by positivity : 0 ≤ ((i:ℝ)+1)*b.A)]
  have pos (j : ℕ) (hj : j ∈ P.support) : 0 < mass P t j :=
    mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (mem_support_iff.mp hj)) (pow_pos tp _)
  have ne : P.support.Nonempty := by
    rw [partition_sum] at zp
    by_contra! h
    simp [h] at zp
  have strict : (∑ j ∈ P.support, mass P t j * (G*(W-((j:ℝ)-μ)^2))) <
      ∑ j ∈ P.support, mass P t j * (g i s j * gap k v j) :=
    Finset.sum_lt_sum_of_nonempty ne fun j hj => mul_lt_mul_of_pos_left (bound j) (pos j hj)
  have lower : 0 ≤ ∑ j ∈ P.support, mass P t j * (G*(W-((j:ℝ)-μ)^2)) := by
    simp only [mul_left_comm (mass P t _) G,← Finset.mul_sum,mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← partition_sum, μ, centered_sum P t zp.ne']
    rw [← mul_sub]
    exact mul_nonneg gp.le (sub_nonneg.mpr (mul_le_mul_of_nonneg_left var zp.le))
  have sumEq : (∑ j ∈ P.support, mass P t j * (g i s j * gap k v j)) =
      k^2*v^2*(c (i+1)-c i)+k*(k+1)*(c (i+1)-c (i+2)) := by
    simp only [c,ZZUnimodality.coeff_shift,Nat.cast_sum,Nat.cast_mul,← Finset.sum_sub_distrib,
      Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [show mass P t j*(g i s j*gap k v j) = (P.coeff j:ℝ)*(j.choose i*gap k v j) by
      unfold mass g t; field_simp]
    unfold k
    rw [gap_identity]
    ring
  rw [sumEq] at strict
  dsimp only
  intro left right
  change c (i+1) ≤ c i at left
  change c (i+1) ≤ c (i+2) at right
  have kp : 0 < k := by unfold k; positivity
  exact (lower.trans_lt strict).not_ge (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr left))
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr right)))

private theorem below (hs : 0 < s) (hk : 4 ≤ i+1) (lt : i+1 < 14) (zp : 0 < Z (1+s) P)
    (eq : mean (1+s) P = ((i:ℝ)+1)*(1+1/s))
    (hr : r ∈ lvzRows) (lo : (r.lo:ℝ) ≤ s) (hi : s ≤ r.hi) (mom : RowMoments r P s) :
    let c := (P.comp (X+1)).coeff
    (c (i+1):ℝ) ≤ c i → (c (i+1):ℝ) ≤ c (i+2) → False := by
  obtain ⟨rows,ck⟩ := small hk lt
  obtain ⟨b,⟨bk,ok⟩,bl,bu,bv⟩ := select _ _ ck hs (by rw [eq]; positivity) hr lo hi mom
  have ne : P ≠ 0 := by rintro rfl; simp at zp
  have strict := box_shift_gap b ok P.support (fun i => (P.coeff i:ℝ)) (fun _ _ => by positivity)
    (by obtain ⟨j,hj⟩ := support_nonempty.mpr ne
        exact ⟨j,hj,by exact_mod_cast Nat.pos_of_ne_zero (mem_support_iff.mp hj)⟩) bl bu
  dsimp only at strict
  have me : (b.k:ℝ)*(1+s)/(1+s-1) = mean (1+s) P := by
    rw [eq,bk,add_sub_cancel_left]; push_cast; field_simp; ring
  rw [me] at strict
  have fst : first (1+s) P = Z (1+s) P*mean (1+s) P := by unfold mean; field_simp
  specialize strict (by simpa only [first_sum,partition_sum,mass] using fst)
    (by have h := (centered_sum P (1+s) zp.ne').trans_le (mul_le_mul_of_nonneg_left bv zp.le)
        simpa only [partition_sum,mass,rankSegment] using h)
  rw [bk,Nat.add_sub_cancel] at strict
  dsimp only
  intro left right
  simp only [ZZUnimodality.coeff_shift,Nat.cast_sum,Nat.cast_mul] at left right
  have hw : (0:ℝ) ≤ b.w := by exact_mod_cast ok.2.2.2.2.1
  have hw' : (b.w:ℝ) ≤ 1 := by exact_mod_cast ok.2.2.2.2.2.1
  linarith only [strict,mul_le_mul_of_nonneg_left left hw,
    mul_le_mul_of_nonneg_left right (sub_nonneg.mpr hw')]

end NoValley

/-- This zero-offset case only needs the two variance bounds in each row. -/
theorem lvzGeneralTheorem56_holds : LVZGeneralTheorem56 := by
  intro P s i low _ hk zp tune r hr lo hi mom
  dsimp only
  intro valley
  have hs : 0 < s := by linarith
  have eq : mean (1+s) P = ((i:ℝ)+1)*(1+1/s) := by
    push_cast at tune
    field_simp at tune ⊢
    linarith
  obtain ⟨left,right⟩ := valley
  simp only [thinning_identity _ hs] at left right
  rw [show 1-s/(1+s) = 1/(1+s) by field_simp; ring] at left right
  rw [pow_succ s i] at left
  rw [pow_succ s (i+1)] at right
  field_simp at left right
  rcases lt_or_ge (i+1) 14 with lt|ge
  · exact NoValley.below hs hk lt zp eq hr lo hi mom left right
  · exact NoValley.above hs ge zp eq hr lo hi mom left right

end ZZCatacondensedUnimod
