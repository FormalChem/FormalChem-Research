module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJEwaldData.Part2

@[expose] public section




set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

open LJBochnerKernel LJMod36AtomicCert
open LJ2DAnalyticBridgeAndUniqueness hiding phase
open LJKernelIV LJA2ThetaPoisson
open LJMod36Spectral hiding bGeom bGeom_pos

namespace LJEwaldConstants


/-! The index order is the increasing order of the residues, including the origin.
The polynomial index is the actual coefficient index, so zero frequency is 15. -/

open Polynomial

def finiteDWaveData : List (List CI) :=
  [dWave0, dWave1, dWave2, dWave3, dWave4, dWave5, dWave6, dWave7, dWave8, dWave9, dWave10, dWave11, dWave12, dWave13, dWave14]

def finiteDWaveBox (a : Fin 15) (l : Fin 31) : CI :=
  (finiteDWaveData.getD a.val []).getD l.val (CI.point 0)

def CheckedRow (a : Fin 15) : Prop := ∀ l,
  finiteCWaveBox a l = finiteCRaw a l ∧ finiteDWaveBox a l = finiteDRaw a l

theorem cRaw_mem (a : Fin 15) (l : Fin 31) :
    (cRaw a l).Mem (cCoefficient (residue a) l) := by
  have he : cShiftPolynomial (residue a) =
      C ((4 * kappa^2 : ℝ) : ℂ) * (X^1 * restPolynomial (residue a)) := by
    unfold cShiftPolynomial cAtomPolynomial restPolynomial
    push_cast
    ring
  rw [cCoefficient, he, coeff_C_mul]
  exact CI.mem_mul (CI.mem_ofReal fourKappaSq_mem) (shift_mem (rest_mem a) 1 l.val l.isLt)

theorem dCoeffRaw_mem (a : Fin 15) (l : Fin 31) :
    (dCoeffRaw a l).Mem (dCoefficient (residue a) l) := by
  have he : dAtomPolynomial (residue a) =
      C (Complex.I * (kappa:ℂ)) * (C (phase (residue a)) * restPolynomial (residue a) -
        C (phase (-(residue a))) * (X^2 * restPolynomial (residue a))) := by
    unfold dAtomPolynomial restPolynomial
    ring
  rw [dCoefficient, he, coeff_C_mul, coeff_sub, coeff_C_mul, coeff_C_mul]
  exact CI.mem_mul (CI.mem_mul CI.mem_imag (CI.mem_ofReal kappaBox_mem))
    (CI.mem_sub (CI.mem_mul (phaseBox_mem (residue_mem a)) (rest_mem a l.val l.isLt))
      (CI.mem_mul (conj_phaseBox_mem (residue_mem a)) (shift_mem (rest_mem a) 2 l.val l.isLt)))

theorem residue_mod (a : Fin 15) : residue a % 36 = residue a :=
  Int.emod_eq_of_lt (residue_bounds (residue_mem a)).1 (residue_bounds (residue_mem a)).2

theorem row0 : CheckedRow 0 := by unfold CheckedRow; decide +kernel
theorem row1 : CheckedRow 1 := by unfold CheckedRow; decide +kernel
theorem row2 : CheckedRow 2 := by unfold CheckedRow; decide +kernel
theorem row3 : CheckedRow 3 := by unfold CheckedRow; decide +kernel
theorem row4 : CheckedRow 4 := by unfold CheckedRow; decide +kernel
theorem row5 : CheckedRow 5 := by unfold CheckedRow; decide +kernel
theorem row6 : CheckedRow 6 := by unfold CheckedRow; decide +kernel

end LJEwaldConstants
