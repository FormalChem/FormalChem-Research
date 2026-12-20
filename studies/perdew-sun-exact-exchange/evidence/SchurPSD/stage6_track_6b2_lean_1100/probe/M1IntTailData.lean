import PerdewSunSchurPSD6Cert.M1IntWitness

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
noncomputable section
open PerdewSunSchurPSD
namespace PerdewSunSchurPSD6Cert.HermiteTaylor

def widthCap : Fin 4 → ℝ := ![18/100,45/100,112/100,28/10]

def lagCap : ℕ → ℝ
  | 0 => 3/8
  | 1 => 9/8
  | 2 => 6
  | 3 => 40
  | _ => 360

def mixCap (i j : ℕ) : ℝ :=
  if i = 0 ∨ j = 0 then 1 else if i = 2 ∧ j = 2 then 1/16 else 1/4

def tailRow (i : Index) :=
  |directCoeff i.1 i.2| * (widthCap i.1 * lagCap i.2) +
  ∑ j : Index, |gram (some i) (some j)| *
    (mixCap i.2 j.2 * (widthCap j.1 * lagCap (i.2.val+j.2.val)))

theorem gram_eval (i j : Index) :
    gram (some i) (some j) =
    ∑ l : Fin 7, coefficients l i.1 i.2 * coefficients l j.1 j.2 := rfl

theorem row0 : tailRow (0,0) ≤ 69 := by
  norm_num [tailRow, Index, Fintype.sum_prod_type, Fin.sum_univ_succ, gram_eval,
    directCoeff, contact, coefficients, widthCap, lagCap, mixCap]

theorem row1 : tailRow (0,1) ≤ 54 := by
  norm_num [tailRow, Index, Fintype.sum_prod_type, Fin.sum_univ_succ, gram_eval,
    directCoeff, contact, coefficients, widthCap, lagCap, mixCap]

theorem row2 : tailRow (0,2) ≤ 154 := by
  norm_num [tailRow, Index, Fintype.sum_prod_type, Fin.sum_univ_succ, gram_eval,
    directCoeff, contact, coefficients, widthCap, lagCap, mixCap]

theorem row3 : tailRow (1,0) ≤ 125 := by
  norm_num [tailRow, Index, Fintype.sum_prod_type, Fin.sum_univ_succ, gram_eval,
    directCoeff, contact, coefficients, widthCap, lagCap, mixCap]

theorem row4 : tailRow (1,1) ≤ 92 := by
  norm_num [tailRow, Index, Fintype.sum_prod_type, Fin.sum_univ_succ, gram_eval,
    directCoeff, contact, coefficients, widthCap, lagCap, mixCap]

theorem row5 : tailRow (1,2) ≤ 325 := by
  norm_num [tailRow, Index, Fintype.sum_prod_type, Fin.sum_univ_succ, gram_eval,
    directCoeff, contact, coefficients, widthCap, lagCap, mixCap]

theorem row6 : tailRow (2,0) ≤ 49 := by
  norm_num [tailRow, Index, Fintype.sum_prod_type, Fin.sum_univ_succ, gram_eval,
    directCoeff, contact, coefficients, widthCap, lagCap, mixCap]

theorem row7 : tailRow (2,1) ≤ 118 := by
  norm_num [tailRow, Index, Fintype.sum_prod_type, Fin.sum_univ_succ, gram_eval,
    directCoeff, contact, coefficients, widthCap, lagCap, mixCap]

theorem row8 : tailRow (2,2) ≤ 100 := by
  norm_num [tailRow, Index, Fintype.sum_prod_type, Fin.sum_univ_succ, gram_eval,
    directCoeff, contact, coefficients, widthCap, lagCap, mixCap]

theorem row9 : tailRow (3,0) ≤ 11 := by
  norm_num [tailRow, Index, Fintype.sum_prod_type, Fin.sum_univ_succ, gram_eval,
    directCoeff, contact, coefficients, widthCap, lagCap, mixCap]

theorem row10 : tailRow (3,1) ≤ 29 := by
  norm_num [tailRow, Index, Fintype.sum_prod_type, Fin.sum_univ_succ, gram_eval,
    directCoeff, contact, coefficients, widthCap, lagCap, mixCap]

theorem row11 : tailRow (3,2) ≤ 23 := by
  norm_num [tailRow, Index, Fintype.sum_prod_type, Fin.sum_univ_succ, gram_eval,
    directCoeff, contact, coefficients, widthCap, lagCap, mixCap]

theorem sum_rows : ∑ i : Index, tailRow i ≤ 1150 := by
  simp only [Index,Fintype.sum_prod_type,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero]
  exact (add_le_add (add_le_add row0 (add_le_add row1 row2))
    (add_le_add (add_le_add row3 (add_le_add row4 row5))
      (add_le_add (add_le_add row6 (add_le_add row7 row8))
        (add_le_add row9 (add_le_add row10 row11))))).trans (by norm_num)

end PerdewSunSchurPSD6Cert.HermiteTaylor
