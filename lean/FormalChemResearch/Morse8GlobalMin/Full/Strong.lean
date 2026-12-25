module

public import FormalChemResearch.Morse8GlobalMin.Full.Virtual

@[expose] public section


/-! Strong separation from a single global seven-point floor. -/

namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness MorseSeparationAndTransition
set_option maxHeartbeats 1200000

private theorem virial_eq (X : Shape) (hf : CollisionFree X) (hs : Stationary E X) :
    (∑ p ∈ unorderedPairs 8, virialAt (morseDistance X p.1 p.2)) = E X := by
  have hz := morse_stationary_virial_zero (by norm_num : (0:ℝ) < 3) X hf hs
  have he (s : ℝ) : virialAt s = morsePair 3 s + 3/10*(s*(morseU 3 s^2-morseU 3 s)) := by
    unfold virialAt forceAt
    ring
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,hz,mul_zero,add_zero]
  rfl

private theorem axial_eq (X : Shape) (hf : CollisionFree X) (hs : Stationary E X)
    {i j : Vtx} (hij : i ≠ j) :
    forceAt (morseDistance X i j) + ∑ k ∈ others i j,
      axial (morseDistance X i j) (morseDistance X i k) (morseDistance X j k) = 0 := by
  have h := morse_stationary_axial_force_balance (by norm_num : (0:ℝ) < 3) X hf hs i j hij
  have hr : 0 < morseDistance X i j := Real.sqrt_pos_of_pos (hf _ _ hij)
  apply (mul_eq_zero.mp (show morseDistance X i j * (forceAt (morseDistance X i j) +
      ∑ k ∈ others i j, axial (morseDistance X i j) (morseDistance X i k)
        (morseDistance X j k)) = 0 from ?_)).resolve_left hr.ne'
  rw [← h,mul_add,Finset.mul_sum]
  refine congrArg₂ (·+·) ?_ (Finset.sum_congr rfl fun k hk => ?_)
  · unfold morseGamma forceAt
    field_simp
  · have hn := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    have hp : 0 < morseDistance X i k := Real.sqrt_pos_of_pos (hf _ _ hn.symm)
    have he : coordDot (fun a => X j a-X i a) (fun a => X k a-X i a) =
        (morseDistance X i j^2 + morseDistance X i k^2 - morseDistance X j k^2)/2 := by
      simp only [dist_sq,sqDist,coordDot,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [he]
    unfold axial morseGamma forceAt
    field_simp

private theorem split_bound (radialCovered : radialBox.covered radialCheck)
    (prior : SevenFloor) (X : Shape) (hf : CollisionFree X)
    (hs : Stationary E X) {i j : Vtx} (hij : i ≠ j) (hm : Nearest X i j)
    (hr : 1367/2000 ≤ morseDistance X i j) :
    background + bond (morseDistance X i j) + ∑ k ∈ others i j,
      (arm (morseDistance X i j) (morseDistance X i k) (morseDistance X j k) +
       arm (morseDistance X i j) (morseDistance X j k) (morseDistance X i k)) ≤ E X := by
  have hb := virtual_background prior radialCovered hf hij hm hr
  have ha := axial_eq X hf hs hij
  have hd := axial_eq X hf hs hij.symm
  rw [dist_eq X j i,show others j i = others i j from Finset.erase_right_comm] at hd
  have he := split_all (fun k l => virialAt (morseDistance X k l))
    (fun k l => congrArg virialAt (dist_eq X k l)) hij
  rw [virial_eq X hf hs] at he
  unfold insertedPair at hb
  rw [dist_eq X j i] at hb
  simp only [bond,arm,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at hb he ⊢
  linarith only [hb,ha,hd,he]

theorem separation_from_covers (radialCovered : radialBox.covered radialCheck)
    (triCovered : triBox.covered triCheck) (prior : SevenFloor) (X : Shape) (hf : CollisionFree X)
    (hs : Stationary E X) (hu : E X ≤ target) : Separated X := by
  obtain ⟨⟨i,j⟩,hp,hmin⟩ := Finset.exists_min_image (unorderedPairs 8)
    (fun e => morseDistance X e.1 e.2) (by decide)
  have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hp).2
  have hm : Nearest X i j := by
    intro a b hn
    rcases lt_or_gt_of_ne hn with h|h
    · exact hmin (a,b) (by simp [unorderedPairs,h])
    · rw [dist_eq X a b]
      exact hmin (b,a) (by simp [unorderedPairs,h])
  have hr := (initial_separation X hf hu (prior X hf) i j hij).le
  intro a b hn
  refine le_trans ?_ (hm a b hn)
  by_contra! ht
  have hc : (others i j).card = 6 := others_card hij
  have h₁ (k : Vtx) (hk : k ∈ others i j) :
      (target:ℝ) < background + bond (morseDistance X i j) +
        6*(arm (morseDistance X i j) (morseDistance X i k) (morseDistance X j k) +
           arm (morseDistance X i j) (morseDistance X j k) (morseDistance X i k)) := by
    obtain ⟨hj,hk'⟩ := Finset.mem_erase.mp hk
    have hi := Finset.ne_of_mem_erase hk'
    exact triangle_all triCovered hr ht.le (hm _ _ hi.symm) (hm _ _ hj.symm)
      (dist_triangle X i j k) (by rw [dist_eq X i j]; exact dist_triangle X j i k)
  have H := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (show 0 < (others i j).card by
    rw [hc]; decide)) h₁
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,hc,← Finset.mul_sum] at H
  simp only [nsmul_eq_mul,Nat.cast_ofNat] at H
  linarith only [H,hu,split_bound radialCovered prior X hf hs hij hm hr]

end Morse8
