module

public import FormalChemResearch.ZZUnimodality.Analysis.Window
public import FormalChemResearch.ZZUnimodality.Analysis.UpperRanks
public import FormalChemResearch.ZZUnimodality.Analysis.Ranks4To8
public import FormalChemResearch.ZZUnimodality.Analysis.Ranks9To13

@[expose] public section
namespace FormalChemResearch.ZZ.Analysis
open Polynomial FormalChemResearch.ZZ.Tilt

namespace Calibration

theorem box_counts : rank1Boxes.length + rank2Boxes.length + rank3Boxes.length = 42 ∧
    zones.length = 8 ∧ (largeTable.map (fun row => row.2.length)).sum = 34 := by
  decide +kernel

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

variable {P : ℕ[X]} {i : ℕ} {s : ℝ} {r : ActivityRow}

private theorem above (hs : 0 < s) (hk : 14 ≤ i+1) (zp : 0 < partition (1+s) P)
    (eq : expectation (1+s) P = ((i:ℝ)+1)*(1+1/s))
    (hr : r ∈ activityTable) (lo : (r.lo:ℝ) ≤ s) (hi : s ≤ r.hi) (mom : ActivityConditions r P s) :
    let c := (P.comp (X+1)).coeff
    (c (i+1):ℝ) ≤ c i → (c (i+1):ℝ) ≤ c (i+2) → False := by
  let k := (i:ℝ)+1
  let v := 1/s
  let t := 1+s
  have tp : 0 < t := by unfold t; positivity
  obtain ⟨b,ok,bl,bu,bv⟩ := select _ _ largeChecked hs (by rw [eq]; positivity) hr lo hi mom
  obtain ⟨l,u,x,lv,vu,test⟩ := real_box ok bl bu
  obtain ⟨G,gp,bound⟩ := quadratic_bound hs hk lv vu test
  rw [← eq] at bound
  let W := k*(b.A*(1+u))
  have var : dispersion t P ≤ W := by
    apply bv.trans
    change (b.A:ℝ)*expectation (1+s) P ≤ W
    rw [eq]
    have ha := test.2.1
    dsimp [W,k]
    nlinarith only [mul_le_mul_of_nonneg_left vu (by positivity : 0 ≤ ((i:ℝ)+1)*b.A)]
  have hp : P ≠ 0 := by rintro rfl; simp at zp
  have hv : (∑ j ∈ P.support, (P.coeff j:ℝ)*t^j*((j:ℝ)-(i+1)*(1+v))^2) ≤
      (∑ j ∈ P.support, (P.coeff j:ℝ)*t^j)*W := by
    rw [show ((i:ℝ)+1)*(1+v) = expectation t P from eq.symm]
    exact (centered_sum P t zp.ne').trans_le
      (by change partition t P * dispersion t P ≤ (∑ j ∈ P.support, tiltedMass P t j) * W
          rw [← partition_sum]; exact mul_le_mul_of_nonneg_left var zp.le)
  have h := noValley_of_gap P i v G W (fun j => t^j) hp gp.le hv (by
    intro j _
    have bnd := mul_lt_mul_of_pos_left (bound j) (pow_pos tp j)
    unfold g at bnd
    change t^j * (G * (W - ((j:ℝ)-expectation t P)^2)) < t^j * ((j.choose i:ℝ)/t^j * gap k v j) at bnd
    rw [show ((i:ℝ)+1)*(1+v) = expectation t P from eq.symm, mul_assoc]
    convert bnd using 1
    unfold k
    field_simp)
  dsimp only
  intro left right
  rcases h with h|h
  · exact (not_le_of_gt (Nat.cast_lt (α := ℝ) |>.mpr h)) left
  · exact (not_le_of_gt (Nat.cast_lt (α := ℝ) |>.mpr h)) right

private theorem below (hs : 0 < s) (hk : 4 ≤ i+1) (lt : i+1 < 14) (zp : 0 < partition (1+s) P)
    (eq : expectation (1+s) P = ((i:ℝ)+1)*(1+1/s))
    (hr : r ∈ activityTable) (lo : (r.lo:ℝ) ≤ s) (hi : s ≤ r.hi) (mom : ActivityConditions r P s) :
    let c := (P.comp (X+1)).coeff
    (c (i+1):ℝ) ≤ c i → (c (i+1):ℝ) ≤ c (i+2) → False := by
  obtain ⟨rows,ck⟩ := small hk lt
  obtain ⟨b,⟨bk,ok⟩,bl,bu,bv⟩ := select _ _ ck hs (by rw [eq]; positivity) hr lo hi mom
  have ne : P ≠ 0 := by rintro rfl; simp at zp
  have strict := box_shift_gap b ok P.support (fun i => (P.coeff i:ℝ)) (fun _ _ => by positivity)
    (by obtain ⟨j,hj⟩ := support_nonempty.mpr ne
        exact ⟨j,hj,by exact_mod_cast Nat.pos_of_ne_zero (mem_support_iff.mp hj)⟩) bl bu
  dsimp only at strict
  have me : (b.k:ℝ)*(1+s)/(1+s-1) = expectation (1+s) P := by
    rw [eq,bk,add_sub_cancel_left]; push_cast; field_simp; ring
  rw [me] at strict
  have fst : first (1+s) P = partition (1+s) P*expectation (1+s) P := by unfold expectation; field_simp
  specialize strict (by simpa only [first_sum,partition_sum,tiltedMass] using fst)
    (by have h := (centered_sum P (1+s) zp.ne').trans_le (mul_le_mul_of_nonneg_left bv zp.le)
        simpa only [partition_sum,tiltedMass,rankSegment] using h)
  rw [bk,Nat.add_sub_cancel] at strict
  dsimp only
  intro left right
  simp only [FormalChemResearch.ZZ.coeff_shift,Nat.cast_sum,Nat.cast_mul] at left right
  have hw : (0:ℝ) ≤ b.w := by exact_mod_cast ok.2.2.2.2.1
  have hw' : (b.w:ℝ) ≤ 1 := by exact_mod_cast ok.2.2.2.2.2.1
  linarith only [strict,mul_le_mul_of_nonneg_left left hw,
    mul_le_mul_of_nonneg_left right (sub_nonneg.mpr hw')]

end Calibration

/-- This zero-offset case only needs the two dispersion bounds in each row. -/
theorem lvzGeneralTheorem56_holds : LVZGeneralTheorem56 := by
  intro P s i low _ hk zp tune r hr lo hi mom
  dsimp only
  intro valley
  have hs : 0 < s := by linarith
  have eq : expectation (1+s) P = ((i:ℝ)+1)*(1+1/s) := by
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
  · exact Calibration.below hs hk lt zp eq hr lo hi mom left right
  · exact Calibration.above hs ge zp eq hr lo hi mom left right

end FormalChemResearch.ZZ.Analysis
