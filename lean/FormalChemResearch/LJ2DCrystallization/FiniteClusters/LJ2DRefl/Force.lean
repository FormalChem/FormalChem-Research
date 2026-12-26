module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ2DRefl.Projection

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness
namespace MorseAnd2DLJ.Replay
noncomputable section
set_option maxHeartbeats 1200000
variable {n : ℕ}

def gamma (q : ℝ) := 2 * q⁻¹^4 * (q⁻¹^3 - 1)

theorem gammaTimes {q : ℝ} (hq : 0 < q) : gamma q * q = Pilot.tau q := by
  unfold gamma Pilot.tau
  field_simp

-- The ordered (i,k) equality in _force_geometry, including the diagonal lift.
theorem forceProjection (X : Config 2 n) (free : CollisionFree X)
    (stat : GeneralRigidityUniqueness.Stationary (ljEnergy 2 n) X)
    (i k : Fin n) (ne : i ≠ k) :
    2 * Pilot.tau (sqDist X i k) +
      ∑ j ∈ (Finset.univ.erase i).erase k,
        (Pilot.tau (sqDist X i j) + gamma (sqDist X i j) * sqDist X i k -
          gamma (sqDist X i j) * sqDist X j k) = 0 := by
  have h := lj2d_stationary_axial_force_balance X free stat i k ne
  have hs : (∑ j ∈ (Finset.univ.erase i).erase k,
        (12 * (sqDist X i j)⁻¹ ^ 4 - 12 * (sqDist X i j)⁻¹ ^ 7) *
          coordDot (fun a => X i a - X j a) (fun a => X i a - X k a)) =
      -3 * ∑ j ∈ (Finset.univ.erase i).erase k,
        (Pilot.tau (sqDist X i j) + gamma (sqDist X i j) * sqDist X i k -
          gamma (sqDist X i j) * sqDist X j k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have ji := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have dot : coordDot (fun a => X i a - X j a) (fun a => X i a - X k a) =
        (sqDist X i j + sqDist X i k - sqDist X j k)/2 := by
      simp only [coordDot,sqDist,Fin.sum_univ_two]; ring
    rw [dot, ← gammaTimes (free i j ji.symm)]
    unfold gamma
    ring
  rw [hs] at h
  rw [← gammaTimes (free i k ne)]
  unfold gamma at h ⊢
  linear_combination h/3

-- A rational Horner lower bound for a positive squared distance.
def horner (q : ℝ) : List ℚ → ℝ
  | [] => 0
  | x::xs => x + q * horner q xs

def floorPoly (a b : ℚ) : List ℚ → ℚ
  | [] => 0
  | x::xs =>
    let t := floorPoly a b xs
    x + min (a*t) (b*t)

theorem hornerLower {q : ℝ} {a b : ℚ} (lo : (a:ℝ) ≤ q) (hi : q ≤ (b:ℝ))
    (pos : 0 ≤ q) (xs : List ℚ) : (floorPoly a b xs : ℝ) ≤ horner q xs := by
  induction xs with
  | nil => simp [floorPoly,horner]
  | cons x xs ih =>
    simp only [floorPoly,horner,Rat.cast_add,Rat.cast_min,Rat.cast_mul]
    apply add_le_add le_rfl
    apply le_trans _ (mul_le_mul_of_nonneg_left ih pos)
    rcases le_total 0 (floorPoly a b xs : ℝ) with t|t
    · exact min_le_of_left_le (mul_le_mul_of_nonneg_right lo t)
    · exact min_le_of_right_le (mul_le_mul_of_nonpos_right hi t)

def forceCoeffs (c x y u v g : ℚ) : List ℚ :=
  [2*g,u+2*v,0,-2*g,-2*(u+v),0,0,c,x,y]

theorem forceEnvelope {q : ℝ} {a b c x y u v g : ℚ} (pos : 0 < q)
    (lo : (a:ℝ) ≤ q) (hi : q ≤ (b:ℝ))
    (check : 0 ≤ floorPoly a b (forceCoeffs c x y u v g)) :
    0 ≤ (c:ℝ)+x*q+y*q^2+u*ljPair q+v*Pilot.tau q+g*gamma q := by
  have h := (show (0:ℝ) ≤ floorPoly a b (forceCoeffs c x y u v g) by
    exact_mod_cast check).trans (hornerLower lo hi pos.le _)
  apply nonneg_of_mul_nonneg_left _ (pow_pos pos 7)
  simp only [forceCoeffs,horner] at h
  push_cast at h
  unfold ljPair Pilot.tau gamma
  convert h using 1
  field_simp
  ring

-- The same lifted objective applies to q entries and to the full centered Gram.
theorem deviation {ι : Type} (I : Finset ι) (x r : ι → ℝ) :
    (∑ i ∈ I, (2*r i*x i - x i^2)) - (∑ i ∈ I, r i^2) =
      -(∑ i ∈ I, (x i-r i)^2) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

def gramFromDistances (X : Config 2 n) :=
  (-1/2 : ℝ) • (centeringMatrix n * distanceMatrix X * centeringMatrix n)

theorem gramObjective (X R : Config 2 n) :
    (∑ i, ∑ j, (2*centeredGram R i j*gramFromDistances X i j -
      gramFromDistances X i j ^ 2 - centeredGram R i j ^ 2)) =
      -(∑ i, ∑ j, (centeredGram X i j-centeredGram R i j)^2) := by
  rw [show gramFromDistances X = centeredGram X from (centered_gram_eq_double_centered X).symm]
  simp only [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem distanceObjective (X : Config 2 n) (r : Fin n × Fin n → ℝ) :
    (∑ e ∈ unorderedPairs n, (2*r e*sqDist X e.1 e.2 - sqDist X e.1 e.2 ^ 2)) -
      (∑ e ∈ unorderedPairs n, r e^2) =
      -(∑ e ∈ unorderedPairs n, (sqDist X e.1 e.2-r e)^2) :=
  deviation (unorderedPairs n) (fun e : Fin n × Fin n => sqDist X e.1 e.2) r

end
end MorseAnd2DLJ.Replay
