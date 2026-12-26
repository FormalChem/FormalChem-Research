module

public import FormalChemResearch.EnzymeCRNT.BandValue

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual
open Matrix

def companion (s : Sextic) : RealMatrix :=
  !![0,0,0,0,0,-s.p₆;
     1,0,0,0,0,-s.p₅;
     0,1,0,0,0,-s.c₄;
     0,0,1,0,0,-s.c₃;
     0,0,0,1,0,-s.c₂;
     0,0,0,0,1,-s.c₁]

set_option maxHeartbeats 2000000 in
theorem companion_eval (s : Sextic) (z : ℂ) :
    characteristic (companion s) z = s.eval z := by
  have eq : Matrix.scalar _ z - complexify (companion s) =
      !![z,0,0,0,0,(s.p₆ : ℂ);
         -1,z,0,0,0,(s.p₅ : ℂ);
         0,-1,z,0,0,(s.c₄ : ℂ);
         0,0,-1,z,0,(s.c₃ : ℂ);
         0,0,0,-1,z,(s.c₂ : ℂ);
         0,0,0,0,-1,z+s.c₁] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [complexify,companion,Matrix.scalar_apply,Matrix.diagonal_apply]
  rw [characteristic,eq,det_succ_row_zero]
  norm_num [Fin.sum_univ_succ]
  norm_num [det_succ_row_zero (n := 4), Fin.sum_univ_succ, Fin.succAbove]
  norm_num [det_succ_row_zero (n := 3), Fin.sum_univ_succ, Fin.succAbove]
  norm_num [det_fin_three, Fin.succAbove]
  unfold Sextic.eval
  ring

def deform (p : Params) (t : ℝ) : Sextic :=
  {coefficients p with p₅ := (coefficients p).p₅ - t*N₅ p, p₆ := (coefficients p).p₆ - t*N₆ p}

theorem deform_eval (p : Params) (t : ℝ) (s : ℂ) :
    (deform p t).eval s = (coefficients p).eval s - t*(N₅ p*s + N₆ p) := by
  simp only [deform,Sextic.eval,Complex.ofReal_sub,Complex.ofReal_mul]
  ring

theorem deform_imaginary (p : Params) (t w : ℝ) :
    (deform p t).eval (w*Complex.I) =
      (((coefficients p).R (w^2)-t*N₆ p : ℝ) : ℂ) +
        (w*((coefficients p).Q (w^2)-t*N₅ p) : ℝ)*Complex.I := by
  apply Complex.ext <;> simp [deform,Sextic.eval,Sextic.R,Sextic.Q,pow_succ] <;> ring
