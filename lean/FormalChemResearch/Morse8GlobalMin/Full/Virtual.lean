module

public import FormalChemResearch.Morse8GlobalMin.Full.SeparationTails
public import FormalChemResearch.Morse8GlobalMin.Full.Retained

@[expose] public section


namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness MorseSeparationAndTransition
set_option maxHeartbeats 400000

def Nearest (X : Shape) (i j : Vtx) : Prop :=
  ∀ a b, a ≠ b → morseDistance X i j ≤ morseDistance X a b

theorem Nearest.symm {X : Shape} {i j : Vtx} (h : Nearest X i j) : Nearest X j i :=
  fun a b hn => (dist_eq X j i).trans_le (h a b hn)

noncomputable def virtual (X : Shape) (i j : Vtx) : Shape :=
  fun k a => 23/24*(if k = i then 7/10*X i a + 3/10*X j a else X k a)

private theorem scaled (X : Shape) (i j k l : Vtx) (hk : k ≠ i) (hl : l ≠ i) :
    sqDist (virtual X i j) k l = (23/24)^2 * sqDist X k l := by
  simp only [sqDist,virtual,ite_eq_right hk,ite_eq_right hl,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem blended (X : Shape) (i j k : Vtx) (hk : k ≠ i) :
    sqDist (virtual X i j) i k =
      (23/24)^2*(7/10*morseDistance X i k^2+3/10*morseDistance X j k^2-
        21/100*morseDistance X i j^2) := by
  simp only [dist_sq,sqDist,virtual,ite_true,ite_eq_right hk,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem free_virtual {X : Shape} (hf : CollisionFree X) (i j : Vtx)
    (hm : Nearest X i j) : CollisionFree (virtual X i j) := by
  have h (k : Vtx) (hk : k ≠ i) : 0 < sqDist (virtual X i j) i k := by
    rw [blended _ _ _ _ hk]
    have he : morseDistance X i j ^ 2 ≤ morseDistance X i k ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (hm i k hk.symm) 2
    have hx : 0 < morseDistance X i k ^ 2 := pow_pos (Real.sqrt_pos_of_pos (hf _ _ hk.symm)) _
    apply mul_pos (by norm_num)
    nlinarith only [hx,he,sq_nonneg (morseDistance X j k)]
  intro k l hn
  by_cases hk : k = i
  · subst k; exact h l hn.symm
  by_cases hl : l = i
  · subst l
    rw [← dist_sq,dist_eq,dist_sq]
    exact h k hk
  rw [scaled _ _ _ _ _ hk hl]
  exact mul_pos (by norm_num) (hf _ _ hn)

noncomputable def scaledPair (X : Shape) (k l : Vtx) :=
  morsePair 3 (23/24*morseDistance X k l)

noncomputable def insertedPair (X : Shape) (i j k : Vtx) :=
  morsePair 3 (artificial (morseDistance X i j) (morseDistance X i k) (morseDistance X j k))

theorem virtual_seven (prior : SevenFloor) {X : Shape} (hf : CollisionFree X)
    {i j : Vtx} (hij : i ≠ j) (hm : Nearest X i j) :
    -4388240251/250000000 ≤ kept (scaledPair X) {i,j} +
      ∑ k ∈ others i j, insertedPair X i j k := by
  let Y := virtual X i j
  let f := fun k l => morsePair 3 (morseDistance Y k l)
  have hs (k l) : f k l = f l k := congrArg (morsePair 3) (dist_eq Y k l)
  have h : -4388240251/250000000 ≤ kept f {j} := prior Y (free_virtual hf i j hm) j
  rw [split_retained f hs hij] at h
  refine h.trans_eq (congrArg₂ (·+·) ?_ ?_)
  · refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp hp
    simp only [Finset.mem_insert,not_or] at ha hb
    unfold f scaledPair morseDistance Y
    rw [scaled _ _ _ _ _ ha.1 hb.1,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by norm_num)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hn := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    unfold f insertedPair artificial Y
    rw [morseDistance,blended _ _ _ _ hn,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by norm_num)]

theorem virtual_background (prior : SevenFloor) (cover : radialBox.covered radialCheck)
    {X : Shape} (hf : CollisionFree X) {i j : Vtx} (hij : i ≠ j) (hm : Nearest X i j)
    (hr : 1367/2000 ≤ morseDistance X i j) :
    background ≤ kept (fun k l => virialAt (morseDistance X k l)) {i,j} +
      51/100*∑ k ∈ others i j, (insertedPair X i j k + insertedPair X j i k) := by
  have h₁ := virtual_seven prior hf hij hm
  have h₂ := virtual_seven prior hf hij.symm hm.symm
  rw [Finset.pair_comm j i,show others j i = others i j from Finset.erase_right_comm] at h₂
  have hb : ∑ p ∈ retainedPairs {i,j}, (51/50*scaledPair X p.1 p.2-1/500) ≤
      kept (fun k l => virialAt (morseDistance X k l)) {i,j} := by
    refine Finset.sum_le_sum fun p hp => radial_all cover (hr.trans (hm _ _ ?_))
    exact ne_of_lt (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hc : (retainedPairs {i,j}).card = 15 := by
    rw [retained_pairs_card,Finset.card_pair hij]
    decide
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,hc,nsmul_eq_mul] at hb
  rw [Finset.sum_add_distrib]
  unfold background kept at *
  norm_num only [Nat.cast_ofNat] at hb
  linarith only [h₁,h₂,hb]

end Morse8
