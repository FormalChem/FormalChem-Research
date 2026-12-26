module

public import FormalChemResearch.Morse8GlobalMin.Full.SliceMatrix

@[expose] public section


/-! Check a proposed integer square root against every entry of the
ambient interval matrix. An entrywise error of 1/1000 costs at most
24/1000 in the quadratic form on the unit sphere. -/

namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness
set_option maxHeartbeats 1400000

abbrev Factor := AxisIndex → AxisIndex → ℤ

def springBand (s : ℚ) (i j : Fin 8) (a b : Fin 3) :=
  let v := (lines (orbitOf i j)).atStep s
  let Y := modelBox rootWindow
  if i = j then exactBand 0 else (if a = b then exactBand v.1 else exactBand 0) +
    exactBand v.2*(Y i a-Y j a)*(Y i b-Y j b)

def stiffnessBand (s : ℚ) (u v : AxisIndex) :=
  (if u.1 = v.1 then bandSum fun j => springBand s u.1 j u.2 v.2 else exactBand 0) -
    springBand s u.1 v.1 u.2 v.2

def penaltyBand (u v : AxisIndex) :=
  let Y := modelBox rootWindow
  (if u.2 = v.2 then exactBand 1 + bandSum fun a => Y u.1 a*Y v.1 a else exactBand 0)
    - Y u.1 v.2*Y v.1 u.2

def entry (s l : ℚ) (u v : AxisIndex) :=
  stiffnessBand s u v + exactBand 10*penaltyBand u v - exactBand (if u = v then l else 0)

def gramEntry (F : Factor) (u v : AxisIndex) : ℚ :=
  (∑ k, F u k*F v k : ℤ)/ (100000:ℚ)^2

def factorCheck (s l : ℚ) (F : Factor) := decide (∀ u v,
  (entry s l u v - exactBand (gramEntry F u v)).mag ≤ 1/1000)

private theorem zero_band : (exactBand 0).holds 0 := by simpa using exact_holds 0

private theorem Y_band (i : Fin 8) (a : Fin 3) :
    (modelBox rootWindow i a).holds (criticalPoint i a) := model_bound critical_window i a

private theorem spring_hold (s : ℚ) (i j : Fin 8) (a b : Fin 3) :
    (springBand s i j a b).holds (spring s i j a b) := by
  unfold springBand spring
  dsimp only
  split
  · exact zero_band
  · apply Band.holds.add
    · split
      · exact exact_holds _
      · exact zero_band
    · exact ((exact_holds _).mul ((Y_band i a).sub (Y_band j a))).mul
        ((Y_band i b).sub (Y_band j b))

private theorem penalty_hold (u v : AxisIndex) : (penaltyBand u v).holds (penalty u v) := by
  apply Band.holds.sub _ ((Y_band _ _).mul (Y_band _ _))
  split
  · exact (show (exactBand 1).holds 1 by simpa using exact_holds 1).add
      (sum_holds fun a => (Y_band _ a).mul (Y_band _ a))
  · exact zero_band

noncomputable def augmented (s l : ℚ) (u v : AxisIndex) :=
  stiffness s u v + 10*penalty u v - if u = v then (l:ℝ) else 0

theorem entry_hold (s l : ℚ) (u v : AxisIndex) :
    (entry s l u v).holds (augmented s l u v) := by
  unfold entry augmented
  apply Band.holds.sub
  · apply Band.holds.add
    · unfold stiffnessBand stiffness
      apply Band.holds.sub _ (spring_hold _ _ _ _ _)
      split
      · exact sum_holds fun _ => spring_hold _ _ _ _ _
      · exact zero_band
    · simpa using (exact_holds 10).mul (penalty_hold u v)
  · split
    · exact exact_holds _
    · exact zero_band

private theorem factor_psd (F : Factor) (x : AxisIndex → ℝ) :
    0 ≤ ∑ u, x u * ∑ v, (gramEntry F u v:ℝ)*x v := by
  have he : (∑ u, x u * ∑ v, (gramEntry F u v:ℝ)*x v) =
      ∑ k, (∑ u, x u*(F u k:ℝ)/100000)^2 := by
    unfold gramEntry
    push_cast
    simp only [Finset.sum_div,Finset.sum_mul,Finset.mul_sum]
    conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    conv_rhs => rw [pow_two,Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [he]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem augment_eq (s l : ℚ) (D : Points 3 8) (h : rigidSlice criticalPoint D) :
    evaluate (augmented s l) D = energyForm s D - l*frobSq D := by
  rw [← stiffness_eq]
  have hv := penalty_zero D h
  have hd : (∑ u : AxisIndex, D u.1 u.2*(l*D u.1 u.2)) = l*frobSq D := by
    rw [Fintype.sum_prod_type]
    simp only [frobSq,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [evaluate,augmented,sub_mul,add_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,mul_sub,mul_add,hd]
  have he : (∑ u : AxisIndex, D u.1 u.2 * ∑ v, 10*penalty u v*D v.1 v.2) =
      10*evaluate penalty D := by
    simp only [evaluate,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [he,hv,mul_zero,add_zero]

theorem factor_sound {s l : ℚ} {F : Factor} (ok : factorCheck s l F = true)
    (D : Points 3 8) (h : rigidSlice criticalPoint D) :
    ((l:ℝ)-24/1000)*frobSq D ≤ energyForm s D := by
  let x := fun u : AxisIndex => D u.1 u.2
  have hb (u v : AxisIndex) : x u*((gramEntry F u v:ℝ)*x v) ≤
      x u*(augmented s l u v*x v) + |x u| * |x v|/1000 := by
    have hh := ((entry_hold s l u v).sub (exact_holds (gramEntry F u v))).bound.trans
      ((Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true ok u v))
    push_cast at hh
    have ht := mul_le_mul_of_nonneg_left hh (mul_nonneg (abs_nonneg (x u)) (abs_nonneg (x v)))
    have hl := neg_abs_le (x u*x v*(augmented s l u v-(gramEntry F u v:ℝ)))
    rw [abs_mul,abs_mul] at hl
    linarith only [ht,hl]
  have hp := factor_psd F x
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hb i j
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div,← Finset.sum_mul] at hs
  have hm := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset AxisIndex)
    (fun _ => (1:ℝ)) (fun u => |x u|)
  have hx : ∑ u, (x u)^2 = frobSq D := by rw [Fintype.sum_prod_type]; rfl
  norm_num [sq_abs,hx,AxisIndex] at hm
  have he : (∑ u, x u*∑ v, augmented s l u v*x v) = energyForm s D - l*frobSq D :=
    augment_eq _ _ _ h
  linarith only [hp,hs,hm,he]

end Morse8
