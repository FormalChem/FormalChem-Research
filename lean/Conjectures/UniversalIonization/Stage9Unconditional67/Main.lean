import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealSublinearMain
import Conjectures.UniversalIonization.Stage9Unconditional67.Critical
import Conjectures.UniversalIonization.Stage9Unconditional67.Near
import Conjectures.UniversalIonization.Stage9Unconditional67.Far

namespace W4Ionization.Unconditional
open OAI.CoulombAtom RealHamiltonian Screening Screening.Refined
open scoped Real
noncomputable section
set_option maxHeartbeats 1200000
attribute [local irreducible] graphComponent graphFormVector fermionGraph E energy formEnergy

namespace Screening.Refined

open private state_of_ground
  from Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealSublinearCases

theorem state_bound {Z m : ℕ} {F : fermionGraph (m+1)}
    (h : State Z (m+1) ((Z:ℝ)^((1:ℝ)/18)) F) (hl : 50 ≤ scale Z ^ 3) :
    ((m+1:ℕ):ℝ) ≤ (Z:ℝ) + 160*(Z:ℝ)^((6:ℝ)/7) := by
  let x := scale Z
  let t := (Z:ℝ)^((1:ℝ)/18)
  have hx : 0 < x := scale_pos h.Zpos
  have hr := reach_pos hx
  obtain ⟨hz,hy,ht,hδ,hnuc⟩ := powers Z
  have hc : t^18 = x^42 := h.charge.trans hz
  have hk : K t = 8*x^77 := congrArg (8 * ·) ht
  have hd : d t = 1/(4*x^35) := congrArg (fun a : ℝ => 1/(4*a)) hδ
  have hn : ((m+1:ℕ):ℝ) ≤ 2*x^42 := by
    rw [← show (Z:ℝ) = x^42 from hz]
    exact_mod_cast h.cap
  rw [hy,hz]
  rcases le_or_gt (t^18) (massAt F (5*reach x)) with hreach|hreach
  · obtain ⟨a,ha,hcross⟩ := intermediate_value_Icc (a := 0) (b := 5*reach x)
      (by positivity) (massAt_continuous F).continuousOn
      (show t^18 ∈ Set.Icc (massAt F 0) (massAt F (5*reach x)) from
        ⟨by rw [massAt_zero]; positivity,hreach⟩)
    have hp : 0 < a := lt_of_le_of_ne ha.1 (by
      intro he
      rw [← he,massAt_zero] at hcross
      exact (show 0 < t^18 by rw [hc]; positivity).ne hcross)
    have hmin : 1 ≤ 4*x^14*a := by
      have hm := (massAt_le F hp).trans (mul_le_mul_of_nonneg_right h.nuclear hp.le)
      rw [hcross,hc,hnuc] at hm
      apply le_of_mul_le_mul_right _ (show 0 < x^42 by positivity)
      linarith only [hm]
    have he := h.exterior a hp
    have hzero : deficit t (massAt F) a = 0 := by simp [deficit,hcross]
    rw [hzero,hd,hk,hc] at he
    have hs := exterior_errors hx hl (Nat.cast_nonneg _) hn hp hmin
    have hf := field_bound hx ha.2 (by norm_num : (0:ℝ) < 251/2) (by norm_num)
    have hm := near_estimate h hp hcross (show 0 < width x a by unfold width; positivity)
      (width_small hx hl hp)
    rw [hk,hc] at hm
    exact near_cost hx hl hp hmin ha.2 hn hm (Nat.cast_nonneg _) (by linarith only [he,hs,hf])
  · have he := h.exterior (reach x) hr
    have hm := far_estimate h hx hl hz hk hreach
    have hu : massAt F (reach x) ≤ t^18 :=
      (RadialIMS.mass_mono F (show reach x ≤ 5*reach x by linarith)).trans hreach.le
    have heq : deficit t (massAt F) (reach x) = t^18 - massAt F (reach x) :=
      max_eq_left (sub_nonneg.mpr hu)
    rw [heq,hd,hk,hc] at he
    rw [hc] at hm hreach
    have hs := exterior_errors hx hl (Nat.cast_nonneg _) hn hr (reach_min hx hl)
    have hf := field_bound hx (show reach x ≤ 1*reach x by simp)
      (by norm_num : (0:ℝ) < 56) (by norm_num)
    linarith only [hs,hf,he,hm,hreach,pow_nonneg hx.le 36]

theorem eigen_bound (Z N : ℕ) (hz : 1 ≤ Z) (he : HasEigenLeThreshold Z N) :
    (N:ℝ) ≤ Z + 160*(Z:ℝ)^((6:ℝ)/7) := by
  rcases le_or_gt (scale Z ^ 3) 50 with hl|hl
  · exact (real_fermion_ionization_s445_Z1 Z N hz he).le.trans (small_scale hz hl)
  rcases le_or_gt N Z with hn|hn
  · exact (show (N:ℝ) ≤ Z by exact_mod_cast hn).trans (le_add_of_nonneg_right (by positivity))
  cases N with
  | zero => omega
  | succ m =>
    obtain ⟨F,_,hw,ht,hg,hm,_,ha⟩ := ground hz (Nat.succ_pos m) he
    exact state_bound (state_of_ground hz hn (particleCap hz he) (large_scale hl.le)
      hw ht hg hm ha) hl.le

end Screening.Refined

theorem real_asymptotic_neutrality_67_from_stage7 (Z N : ℕ) (hz : 1 ≤ Z)
    (hn : (Z:ℝ) + 160*(Z:ℝ)^((6:ℝ)/7) < N) :
    E Z N = E Z (N-1) ∧ ¬ HasEigenLeThreshold Z N := by
  have hno : ¬ HasEigenLeThreshold Z N := fun h => hn.not_ge (eigen_bound Z N hz h)
  have hlt : (Z:ℝ) < N := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hn
  have hzn : Z < N := by exact_mod_cast hlt
  exact ⟨energy_eq_threshold_of_not_hasEigen hz (by omega) hno,hno⟩

theorem universal_ionization_67_refined (Z : ℕ) (hz : 1 ≤ Z) :
    (criticalNumber E Z : ℝ) ≤ Z + 160*(Z:ℝ)^((6:ℝ)/7) :=
  critical_of_eigen (le_add_of_nonneg_right (by positivity))
    (fun _ hn => energy_eq_threshold_of_not_hasEigen hz (by omega)) (eigen_bound Z · hz)

/-- Stage 8's critical number for the spectral bottom of the Stage 7 atom. -/
theorem universal_ionization_67_from_stage7_interface (Z : ℕ) (hz : 1 ≤ Z) :
    (criticalNumber E Z : ℝ) ≤ Z + (16077/100)*(Z:ℝ)^((6:ℝ)/7) :=
  (universal_ionization_67_refined Z hz).trans (strict_gain hz).1.le

end
end W4Ionization.Unconditional
