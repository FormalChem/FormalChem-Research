module

public import FormalChemResearch.Morse8GlobalMin.Full.SliceBasis
public import FormalChemResearch.Morse8GlobalMin.Full.SliceBounds
public import FormalChemResearch.Morse8GlobalMin.Full.FactorStart
public import FormalChemResearch.Morse8GlobalMin.Full.FactorEnd

@[expose] public section


/-! The endpoint inequalities are affine in the slice index. They imply
a positive Taylor integral even though the final slices have negative
lower bounds. -/

namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness MorseSeparationAndTransition
open scoped Matrix Matrix.Norms.Frobenius
set_option maxHeartbeats 1800000

def margin (s : ℚ) := (1-s)*(539/100-24/1000) + s*(-947/100-24/1000)

private theorem interpolation (D : Points 3 8) (s : ℚ) :
    energyForm s D = (1-(s:ℝ))*energyForm 0 D + s*energyForm 1 D := by
  unfold energyForm
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Line.atStep]
  push_cast
  ring

theorem form_lower (D : Points 3 8) (hs : rigidSlice criticalPoint D)
    (s : ℚ) (h : 0 ≤ s) (h' : s ≤ 1) :
    (margin s:ℝ)*frobSq D ≤ energyForm s D := by
  have hl := factor_sound checkedStart D hs
  have hr := factor_sound checkedEnd D hs
  have hp : 0 ≤ (s:ℝ) := by exact_mod_cast h
  have hn : (s:ℝ) ≤ 1 := by exact_mod_cast h'
  rw [interpolation]
  unfold margin
  push_cast at hl hr ⊢
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hn),
    mul_le_mul_of_nonneg_left hr hp]

def frac (k : ℕ) : ℚ := (k+1)/32

noncomputable def sliced (k : ℕ) : Matrix (Fin sliceDim) (Fin sliceDim) ℝ :=
  (margin (frac k):ℝ) • (1 : Matrix (Fin sliceDim) (Fin sliceDim) ℝ)

private theorem total_positive : 0 < ∑ k ∈ Finset.range 32, sliceWeight 32 k * (margin (frac k):ℝ) := by
  have h : 0 < ∑ k ∈ Finset.range 32,
      ((2*32-2*(k:ℚ)-1)/(2*32^2))*margin (frac k) := by decide +kernel
  simpa [sliceWeight] using (Rat.cast_lt (K := ℝ)).mpr h

private theorem total_eq :
    integratedHessian 32 sliced =
      (∑ k ∈ Finset.range 32, sliceWeight 32 k * (margin (frac k):ℝ)) •
        (1 : Matrix (Fin sliceDim) (Fin sliceDim) ℝ) := by
  simp only [integratedHessian,sliced,smul_smul,Finset.sum_smul]

theorem local_hessian_lower (D : Points 3 8) (hs : rigidSlice criticalPoint D)
    (hn : frobNorm D ≤ 15/512) (k : ℕ) (hk : k < 32) (t : ℝ)
    (ht : t ∈ Set.Icc (sliceEndpoint 32 k) (sliceEndpoint 32 (k+1))) :
    (margin (frac k):ℝ)*frobSq D ≤ directionalHessian E (criticalPoint+t • D) D := by
  have h1 : frac k ≤ 1 := by
    have : (k:ℚ)+1 ≤ 32 := by exact_mod_cast hk
    unfold frac
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have h0 : 0 ≤ frac k := by unfold frac; positivity
  have ht' : t ∈ Set.Icc (0:ℝ) 1 := by
    have hu : (frac k:ℝ) ≤ 1 := by exact_mod_cast h1
    exact ⟨le_trans (by unfold sliceEndpoint; positivity) ht.1,ht.2.trans (by
      simpa [frac,sliceEndpoint] using hu)⟩
  have hf := critical_ball_free D hn t ht'
  rw [morse_hessian _ D hf]
  refine (form_lower D hs _ h0 h1).trans (Finset.sum_le_sum fun p hp => ?_)
  exact bond_lower D hn ⟨k,hk⟩ t ht p.1 p.2 (ne_of_lt (Finset.mem_filter.mp hp).2)

noncomputable def local_certificate :
    SlicedHessianCertificate E criticalPoint (15/512) 32 localBasis where
  basis_slice := localBasis_slice
  span_slice := localBasis_span
  H := sliced
  symmetric := by rw [total_eq,Matrix.transpose_smul,Matrix.transpose_one]
  positive_margin := by
    intro i
    rw [total_eq]
    have hz (a : ℝ) (j : Fin sliceDim) :
        (if i = j then (0:ℝ) else |if i = j then a else 0|) = 0 := by
      by_cases h : i = j <;> simp [h]
    simpa [gershgorinMargin,Matrix.one_apply,hz] using total_positive
  smooth_on_segments := fun D _ => critical_smooth D
  path_bounds := by
    intro D c hc hs hn k hk t ht
    have h := local_hessian_lower D hs hn k hk t ht
    have he : frobSq D = ∑ i, c i^2 := hc.symm ▸ localBasis_norm c
    rw [he] at h
    rw [quadratic,sliced,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul]
    simpa only [dotProduct,pow_two,smul_eq_mul] using h

theorem local_certificate_exists :
    Nonempty (SlicedHessianCertificate E criticalPoint (15/512) 32 localBasis) :=
  ⟨local_certificate⟩

theorem local_strict (D : Points 3 8) (hs : rigidSlice criticalPoint D)
    (hp : 0 < frobNorm D) (hn : frobNorm D ≤ 15/512) :
    E criticalPoint < E (criticalPoint+D) :=
  sliced_hessian_strict_minimum (by decide) local_certificate critical_stationary hs hp hn

end Morse8
