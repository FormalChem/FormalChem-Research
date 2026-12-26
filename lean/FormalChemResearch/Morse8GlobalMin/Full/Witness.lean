module

public import FormalChemResearch.Morse8GlobalMin.Full.Attainment

@[expose] public section


/-! A witness is used only as an upper bound, never as a stationary point. -/

namespace Morse8
set_option maxRecDepth 4096
open GeneralSoundnessKernel MorseSeparationAndTransition

abbrev Grid := Fin 8 → Fin 3 → ℤ
def scale : ℕ := 10^19

noncomputable def point (p : Grid) : Shape := fun i a => (p i a : ℝ) / scale

def numerator (p : Grid) (i j : Fin 8) : ℕ :=
  (∑ a : Fin 3, (p i a - p j a)^2).toNat

def radius (q : ℕ) : ℚ × ℚ :=
  ((q.sqrt:ℚ)/scale, ((q.sqrt+1:ℕ):ℚ)/scale)

theorem distance_enclosure (p : Grid) (i j : Fin 8) :
    (↑(radius (numerator p i j)).1 : ℝ) ≤ morseDistance (point p) i j ∧
    morseDistance (point p) i j ≤ ↑(radius (numerator p i j)).2 := by
  have hd : sqDist (point p) i j = (numerator p i j : ℝ) / (scale:ℝ)^2 := by
    have hn : 0 ≤ ∑ a : Fin 3, (p i a - p j a)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← Int.cast_natCast,numerator,Int.toNat_of_nonneg hn]
    simp only [Int.cast_sum,Int.cast_pow,Int.cast_sub,sqDist,point,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    rw [← sub_div,div_pow]
  unfold morseDistance
  rw [hd]
  generalize numerator p i j = q
  have hlo : (q.sqrt:ℝ)^2 ≤ q := by exact_mod_cast Nat.sqrt_le' q
  have hhi : (q:ℝ) ≤ ((q.sqrt+1:ℕ):ℝ)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' q).le
  have hpos : 0 < (scale:ℝ) := by norm_num [scale]
  constructor
  · apply Real.le_sqrt_of_sq_le
    push_cast [radius,div_pow]
    exact div_le_div_of_nonneg_right hlo (by positivity)
  · apply Real.sqrt_le_iff.mpr
    push_cast [radius,div_pow] at hhi ⊢
    exact ⟨by positivity,div_le_div_of_nonneg_right hhi (by positivity)⟩

def pointBox (p : Grid) (e : Pair) := radius (numerator p e.1 e.2)

noncomputable def witnessCheck (p : Grid) : Bool :=
  (decide (∀ e ∈ unorderedPairs 8, |3*(1-(pointBox p e).1)| ≤ 8 ∧
    |3*(1-(pointBox p e).2)| ≤ 8)) &&
  decide ((∑ e ∈ unorderedPairs 8,
    (dyadic 64 (pairRange 10 (pointBox p e).1 (pointBox p e).2)).2 : ℤ) * 100000000 <
    -2204290079 * 2^64)

private theorem upper_cast (z : ℤ) (h : z * 100000000 < -2204290079 * 2^64) :
    (z:ℝ) / 2^64 < (target:ℝ) := by
  unfold target
  push_cast
  rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
  have hc := (Int.cast_lt (R := ℝ)).mpr h
  push_cast at hc
  norm_num
  exact hc

theorem witness_sound (p : Grid) (h : witnessCheck p = true) :
    CollisionFree (point p) ∧ E (point p) < (target:ℝ) := by
  unfold witnessCheck at h
  rw [Bool.and_eq_true] at h
  have hr := of_decide_eq_true h.1
  have hu := of_decide_eq_true h.2
  let bound (e : Pair) := (dyadic 64 (pairRange 10 (pointBox p e).1 (pointBox p e).2)).2
  change (∑ e ∈ unorderedPairs 8, bound e) * 100000000 < -2204290079 * 2^64 at hu
  have hv : E (point p) ≤ ((∑ e ∈ unorderedPairs 8, bound e : ℤ):ℝ) / 2^64 := by
    rw [Int.cast_sum,Finset.sum_div]
    unfold E morseEnergy energy
    refine Finset.sum_le_sum fun e he => ?_
    exact (dyadic_sound 64 _ _ (pairRange_sound 10 _ _ (hr e he).1 (hr e he).2 _
      (distance_enclosure p e.1 e.2))).2
  have hw : E (point p) < (target:ℝ) := by
    exact hv.trans_lt (upper_cast (∑ e ∈ unorderedPairs 8, bound e) hu)
  exact ⟨collision_free _ (hw.le.trans (by norm_num [target])), hw⟩

end Morse8
