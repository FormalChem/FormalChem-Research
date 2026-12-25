module

public import FormalChemResearch.UniversalIonization.Spectral.RealHPS7MomentLimit
public import FormalChemResearch.UniversalIonization.Spectral.RealHPS7FiniteWitness

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open RealHamiltonian

namespace HPS7Finite
open HPS7Virial HPS7Witness

noncomputable section
set_option maxHeartbeats 1800000

variable {N n Z : ℕ}

/-- A cube-root upper enclosure at n suffices even for all N above n. -/
theorem q_mono (useBall : Bool) (hl : n ≤ N) {v : ℝ} (hv : 1 ≤ v)
    (hv' : (n : ℝ) ≤ v^3) : q useBall n v ≤ q useBall N (root N) := by
  have h : (n : ℝ) ≤ N := by exact_mod_cast hl
  cases useBall
  · simp only [q,Bool.false_eq_true,ite_false]
    linarith only [h]
  change ballC*n-ballE*v ≤ ballC*N-ballE*root N
  have hc : 0 < ballC := by norm_num [ballC]
  have he : 0 < ballE := by norm_num [ballE]
  rcases le_or_gt (root N) v with h'|h'
  · exact sub_le_sub (mul_le_mul_of_nonneg_left h hc.le)
      (mul_le_mul_of_nonneg_left h' he.le)
  have hf : 0 ≤ root N^2 + root N*v + v^2 - 3 := by nlinarith
  have hg : 3*(root N-v) ≤ N-(n : ℝ) := by
    linarith only [mul_nonneg (sub_nonneg.mpr h'.le) hf,root_cube N,hv']
  have hb := mul_le_mul_of_nonneg_left hg hc.le
  have hi := mul_le_mul_of_nonneg_right (show ballE ≤ 3*ballC by norm_num [ballE,ballC])
    (sub_nonneg.mpr h'.le)
  linarith only [hb,hi]

/-- Hold the witness filling parameter and smearing radius fixed.
Use the lower endpoint for the kinetic denominator and the upper one for q. -/
theorem propagate (useBall : Bool) (hz : 1 ≤ Z) (hn : 9 ≤ n) (hl : n ≤ N)
    {l r u v : ℝ} (hlam : (Z : ℝ) ≤ 2*l) (hr : 0 < r) (hr' : r ≤ 1/3)
    (hu : 0 < u) (hu' : u^3 ≤ n) (hv' : (n : ℝ) ≤ v^3)
    (hD : 0 < 2*l-Z+q useBall n v)
    (hm : rhs Z l r u (2*l-Z+q useBall n v) < HPS7Calibration.k*n) :
    E Z N = E Z (N-1) ∧ ¬ HasEigenLeThreshold Z N := by
  suffices hno : ¬ HasEigenLeThreshold Z N from
    ⟨energy_eq_threshold_of_not_hasEigen hz (by omega) hno, hno⟩
  intro he
  have h : (n : ℝ) ≤ N := by exact_mod_cast hl
  have hc : StrictMono (fun x : ℝ => x^3) := Odd.strictMono_pow (by decide)
  have hv : 1 ≤ v := hc.le_iff_le.mp (by
    simp only [one_pow]
    exact (show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega)).trans hv')
  have hx : u ≤ root N := hc.le_iff_le.mp (by rw [root_cube]; exact hu'.trans h)
  have hi := physical_input useBall hz (by omega) he hlam (q_mono useBall hl hv hv') hD
  have hk : 0 < HPS7Calibration.k := by norm_num [HPS7Calibration.k]
  have ha : 0 < HPS7Calibration.a := by norm_num [HPS7Calibration.a]
  have ht : 0 < cost := by norm_num [cost,fill]
  apply hm.not_ge
  refine (mul_le_mul_of_nonneg_left h hk.le).trans ((hi r hr hr').trans ?_)
  unfold rhs
  gcongr

def lowerQ (useBall : Bool) (w : Row) : ℚ :=
  c useBall*w.n-e useBall*(if useBall then w.hi else 1)

private theorem cast_lowerQ (useBall : Bool) (w : Row) :
    (lowerQ useBall w : ℝ) = q useBall w.n w.hi := by
  cases useBall
  · norm_num [lowerQ, q, HPS7Witness.pair.1, HPS7Witness.pair.2.1]
  · norm_num [lowerQ, q, ballC, ballE, HPS7Witness.ball.1, HPS7Witness.ball.2.1]

def denom (useBall : Bool) (w : Row) : ℚ := 2*w.l-w.z+lowerQ useBall w

private theorem cast_denom (useBall : Bool) (w : Row) :
    (denom useBall w : ℝ) = 2*(w.l : ℝ)-w.z+q useBall w.n w.hi := by
  unfold denom
  push_cast
  rw [cast_lowerQ]

private theorem cast_margin (useBall : Bool) (w : Row)
    (hr : 0 < (w.r : ℝ))
    (hm : (1+a*w.r^2)*((w.z : ℚ)+HPS7Witness.scale*w.l^2/denom useBall w/w.lo^2)
      +1/w.r+b*w.r < k*w.n) :
    rhs w.z w.l w.r w.lo (2*(w.l : ℝ)-w.z+q useBall w.n w.hi) < HPS7Calibration.k*w.n := by
  have h := (Rat.cast_lt (K := ℝ)).mpr hm
  unfold HPS7Witness.scale a b k at h
  push_cast at h
  rw [cast_denom] at h
  have he : (1 + HPS7Calibration.b * (w.r : ℝ)^2) / w.r =
      1/(w.r : ℝ) + HPS7Calibration.b*w.r := by field_simp
  rw [rhs,he,← add_assoc]
  unfold HPS7Calibration.k HPS7Calibration.a HPS7Calibration.b cost fill
  rw [← mul_assoc (7521/3200 : ℝ)]
  exact h

theorem row_sound (useBall : Bool) (w : Row) (hz : 1 ≤ w.z) (hl : w.n ≤ N)
    (hw : witness useBall w = true) :
    E w.z N = E w.z (N-1) ∧ ¬ HasEigenLeThreshold w.z N := by
  unfold witness at hw
  split at hw
  next h =>
    exact real_lieb_bound _ _ hz (by exact_mod_cast (show 2*w.z+1 ≤ N by omega))
  next =>
    obtain ⟨hn,_,_,hlam,hr,hr',hu,hu',hv',hD,hf,hm⟩ := of_decide_eq_true hw
    have hd : 0 < (denom useBall w : ℝ) := by
      exact_mod_cast (show 0 < denom useBall w from hD)
    rw [cast_denom] at hd
    have hp : 0 < (w.r : ℝ) := by exact_mod_cast hr
    refine propagate useBall hz hn hl (l := w.l) (u := w.lo) (r := w.r) (v := w.hi)
      ?_ hp ?_ ?_ ?_ ?_ hd (cast_margin useBall w hp (sub_pos.mp (hf.trans_le hm)))
    · exact_mod_cast hlam
    · have hb := (Rat.cast_le (K := ℝ)).mpr hr'
      push_cast at hb
      exact hb
    · exact_mod_cast hu
    · exact_mod_cast hu'
    · exact_mod_cast hv'

theorem lookup (useBall : Bool) (hz : 1 ≤ Z) (hz' : Z ≤ 118) :
    ∃ w, w.z = Z ∧ w.n = excluded useBall Z ∧ witness useBall w = true := by
  have hall := Bool.and_eq_true_iff.mp (certified useBall)
  have hmap := of_decide_eq_true hall.1
  have hi := congrArg (fun xs : List ℕ => xs[Z-1]?) hmap
  change ((rows useBall).map Row.z)[Z-1]? = (List.range' 1 118)[Z-1]? at hi
  rw [List.getElem?_map,List.getElem?_range' (by omega)] at hi
  cases hw : (rows useBall)[Z-1]? with
  | none => simp [hw] at hi
  | some w =>
    rw [hw,Option.map_some,Option.some.injEq] at hi
    refine ⟨w, by omega, ?_, List.all_eq_true.mp hall.2 w (List.mem_of_getElem? hw)⟩
    rw [excluded,hw]
    rfl

end
end HPS7Finite

/-- Nonbinding at and above the tabulated exclusion for either comparison. -/
theorem real_ionization_bound_finite_table (useBall : Bool) (Z N : ℕ)
    (hZ : 1 ≤ Z) (hZ' : Z ≤ 118) (hN : HPS7Witness.excluded useBall Z ≤ N) :
    E Z N = E Z (N - 1) ∧ ¬ HasEigenLeThreshold Z N := by
  obtain ⟨w,hz,hn,hw⟩ := HPS7Finite.lookup useBall hZ hZ'
  rw [← hz]
  exact HPS7Finite.row_sound useBall w (hz.symm ▸ hZ) (hn.trans_le hN) hw

theorem real_ionization_bound_Z73_le_97 (N : ℕ) (hN : 98 ≤ N) :
    E 73 N = E 73 (N - 1) ∧ ¬ HasEigenLeThreshold 73 N :=
  real_ionization_bound_finite_table true 73 N (by decide) (by decide)
    (HPS7Witness.targets.1.trans_le hN)

theorem real_ionization_bound_Z118_le_148 (N : ℕ) (hN : 149 ≤ N) :
    E 118 N = E 118 (N - 1) ∧ ¬ HasEigenLeThreshold 118 N :=
  real_ionization_bound_finite_table true 118 N (by decide) (by decide)
    (HPS7Witness.targets.2.1.trans_le hN)

end AtomicIonization.Unconditional
