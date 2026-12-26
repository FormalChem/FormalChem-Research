module

public import FormalChemResearch.Morse8GlobalMin.Full.Forms
public import FormalChemResearch.Morse8GlobalMin.Full.RadialLower

@[expose] public section


namespace Morse8
open MorseSeparationAndTransition GeneralSoundnessKernel GeneralRigidityUniqueness
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def stepWidth (s : ℚ) : ℚ := 829/20000*s

noncomputable def boundCheck (c : Band) (s a b : ℚ) : Bool :=
  let h := stepWidth s
  let left : Band := ⟨c.lo-h,c.hi⟩
  let right : Band := ⟨c.lo,c.hi+h⟩
  let full : Band := ⟨c.lo-h,c.hi+h⟩
  if c.hi < 11/10 then
    decide (compressionOK left h (235/1000*s) a b ((lowL left-lowA left)/left.hi^2) ∧
      extensionOK right (c.hi^2) a b)
  else decide (compressionOK full h (-9/100*s) a b ((lowL full-lowA full)/full.lo^2))

noncomputable def sliceCheck (k : Fin 32) (e : Orbit) :=
  let s : ℚ := (k.val+1)/32
  let v := (lines e).atStep s
  boundCheck (rootProfile e).r s v.1 v.2

set_option maxHeartbeats 40000000 in
theorem slices_valid : ∀ k e, sliceCheck k e = true := by decide +kernel

theorem slice_edge {c : Band} {s a b : ℚ} (hc : boundCheck c s a b = true)
    {x y m z w : ℝ} (hy : c.holds y) (hp : 0 ≤ y)
    (hd : |x-y| ≤ (stepWidth s:ℝ)) (hm : 0 ≤ m) (hw : w^2 ≤ (stepWidth s:ℝ)^2*m)
    (hz : z^2 ≤ y^2*m) (he : (z+w)^2 = z^2+(x^2-y^2)*m) :
    (a:ℝ)*m + b*z^2 ≤ curvature x m (z+w) := by
  have lo : ((c.lo-stepWidth s:ℚ):ℝ) ≤ x := by
    push_cast
    linarith only [(abs_le.mp hd).1,hy.1]
  have hi : x ≤ ((c.hi+stepWidth s:ℚ):ℝ) := by
    push_cast
    linarith only [(abs_le.mp hd).2,hy.2]
  have hz' : (z+w)^2 ≤ x^2*m := by linarith only [hz,he]
  unfold boundCheck at hc
  dsimp only at hc
  split at hc
  · obtain ⟨hl,hr⟩ := of_decide_eq_true hc
    rcases le_total x y with h|h
    · exact compression_lower hl ⟨lo,h.trans hy.2⟩ hm hw hz'
    · exact extension_lower hr ⟨hy.1.trans h,hi⟩ (by push_cast; exact pow_le_pow_left₀ hp hy.2 2)
        (pow_le_pow_left₀ hp h 2) hz he
  · exact compression_lower (of_decide_eq_true hc) ⟨lo,hi⟩ hm hw hz'

theorem bond_lower (D : Points 3 8) (hD : frobNorm D ≤ 15/512)
    (k : Fin 32) (t : ℝ) (ht : t ∈ Set.Icc (sliceEndpoint 32 k) (sliceEndpoint 32 (k.val+1)))
    (i j : Fin 8) (hn : i ≠ j) :
    let v := (lines (orbitOf i j)).atStep ((k.val+1)/32)
    (v.1:ℝ)*sqDist D i j + v.2*(edgeDot criticalPoint D i j)^2 ≤
      curvature (morseDistance (criticalPoint+t • D) i j) (sqDist D i j)
        (edgeDot (criticalPoint+t • D) D i j) := by
  let s : ℚ := (k.val+1)/32
  have hs : t ≤ (s:ℝ) := by simpa [sliceEndpoint,s] using ht.2
  have hp : 0 ≤ t := le_trans (by unfold sliceEndpoint; positivity) ht.1
  have hf : frobSq D ≤ (15/512:ℝ)^2 := by
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hD 2
    rwa [Real.sq_sqrt (show 0 ≤ frobSq D from Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hh
  have hm : 0 ≤ sqDist D i j := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd : t^2*sqDist D i j ≤ (stepWidth s:ℝ)^2 := by
    have hq : sqDist D i j ≤ (829/20000:ℝ)^2 := by
      linarith only [hf,bond_displacement D i j hn]
    push_cast [stepWidth,mul_pow]
    rw [mul_comm]
    exact mul_le_mul hq (pow_le_pow_left₀ hp hs 2) (sq_nonneg _) (sq_nonneg _)
  have hr := bond_distance_change criticalPoint D i j
    (by push_cast [stepWidth]; exact mul_nonneg (by norm_num) (hp.trans hs)) hd
  have hq : (morseDistance criticalPoint i j)^2 = sqDist criticalPoint i j :=
    Real.sq_sqrt (critical_free i j hn).le
  have hq' : (morseDistance (criticalPoint+t • D) i j)^2 = sqDist (criticalPoint+t • D) i j :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hy : (rootProfile (orbitOf i j)).r.holds (morseDistance criticalPoint i j) := by
    unfold morseDistance criticalPoint
    rw [model_distance _ _ _ hn]
    exact ((rootProfile _).encloses (of_decide_eq_true root_ok _) (orbit_bound critical_window _)).2.1
  rw [(line_geometry criticalPoint D t i j).2]
  refine slice_edge (s := s) (slices_valid k (orbitOf i j)) hy (Real.sqrt_nonneg _) hr hm ?_ ?_ ?_
  · rw [mul_pow, pow_two (sqDist D i j),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hd hm
  · rw [hq]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  · rw [hq,hq',(line_geometry criticalPoint D t i j).1]
    ring

end Morse8
