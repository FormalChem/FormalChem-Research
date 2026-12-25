module

public import FormalChemResearch.CatalysisHopfERK.Ranks

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.FeliuKaihnsa
open Chemlib.Kinetics
set_option maxHeartbeats 4000000
open Matrix Polynomial

theorem net4Deleted_coefficients {k : Rates (Fin 3)} {x : V}
    (he : (truncate net4).IsPosEquilibrium k x) :
    let v := k 1*x 2
    let A := v/x 0
    let B := v/x 1
    let Y := v/x 2
    (leaf (massActionJac (truncate net4) k x)).charpoly = mono2 (Y-A-B) (A*B-A*Y-3*B*Y) := by
  have p := he.1 0
  have q := he.1 1
  have r := he.1 2
  have h := he.2
  rw [truncate_field, field4] at h
  have a := congrFun h 0
  have b := congrFun h 1
  have c := congrFun h 2
  have extk : withReverse k 0 = ![k 0, k 1, k 2, 0] := by funext i; fin_cases i <;> rfl
  norm_num [extk] at a b c
  let v := k 1*x 2
  have e0 : k 0 = v/(x 0^2*x 1^5) := by
    apply (eq_div_iff (by positivity)).mpr
    unfold v
    linarith
  have e2 : k 2 = v/(x 0*x 1^2) := by
    apply (eq_div_iff (by positivity)).mpr
    unfold v
    linarith
  rw [truncate_matrix, jac4, leaf_char]
  norm_num [extk,leaf,trace_fin_two,det_fin_two,e0,e2,v]
  congr 1 <;> field_simp <;> ring

theorem net5Deleted_coefficients {k : Rates (Fin 4)} {x : V}
    (he : (truncate net5).IsPosEquilibrium k x) :
    let v := k 2*x 2
    let A := v/x 0
    let B := v/x 1
    let Y := v/x 2
    ((massActionJac (truncate net5) k x)).charpoly = mono3 (B+Y) (3*A*B) (2*A*B*Y) := by
  have p := he.1 0
  have q := he.1 1
  have r := he.1 2
  have h := he.2
  rw [truncate_field, field5] at h
  have a := congrFun h 0
  have b := congrFun h 1
  have c := congrFun h 2
  have extk : withReverse k 0 = ![k 0, k 1, k 2, k 3, 0] := by funext i; fin_cases i <;> rfl
  norm_num [extk] at a b c
  let v := k 2*x 2
  have e0 : k 0 = 2*v/x 1^2 := by
    apply (eq_div_iff (by positivity)).mpr
    unfold v
    linarith
  have e1 : k 1 = v/(x 0*x 1^2) := by
    apply (eq_div_iff (by positivity)).mpr
    unfold v
    linarith
  have e3 : k 3 = v/(x 0*x 1) := by
    apply (eq_div_iff (by positivity)).mpr
    unfold v
    linarith
  rw [truncate_matrix, jac5, cubic]
  norm_num [extk,det_fin_three,e0,e1,e3,v]
  congr 1 <;> field_simp <;> ring

theorem netLVDeleted_coefficients {k : Rates (Fin 4)} {x : V}
    (he : (truncate netLV).IsPosEquilibrium k x) :
    let v := k 2*x 2
    let A := v/x 0
    let B := v/x 1
    let Y := v/x 2
    ((massActionJac (truncate netLV) k x)).charpoly = mono3 (Y) (A*B) (A*B*Y) := by
  have p := he.1 0
  have q := he.1 1
  have r := he.1 2
  have h := he.2
  rw [truncate_field, fieldLV] at h
  have a := congrFun h 0
  have b := congrFun h 1
  have c := congrFun h 2
  have extk : withReverse k 0 = ![k 0, k 1, k 2, k 3, 0] := by funext i; fin_cases i <;> rfl
  norm_num [extk] at a b c
  let v := k 2*x 2
  have e0 : k 0 = v/x 0 := by
    apply (eq_div_iff (by positivity)).mpr
    unfold v
    linarith
  have e1 : k 1 = v/(x 0*x 1) := by
    apply (eq_div_iff (by positivity)).mpr
    unfold v
    linarith
  have e3 : k 3 = v/x 1 := by
    apply (eq_div_iff (by positivity)).mpr
    unfold v
    linarith
  rw [truncate_matrix, jacLV, cubic]
  norm_num [extk,det_fin_three,e0,e1,e3,v]
  congr 1 <;> field_simp <;> ring

theorem netLVFull_coefficients {k : Rates (Fin 5)} {x : V}
    (he : netLV.IsPosEquilibrium k x) :
    let v := k 2*x 2
    let A := v/x 0
    let B := v/x 1
    let Y := v/x 2
    ((massActionJac netLV k x)).charpoly = mono3 (k 4*x 2/x 1+k 4+Y) (A*B) ((k 4+Y)*A*B) := by
  have p := he.1 0
  have q := he.1 1
  have r := he.1 2
  have h := he.2
  rw [fieldLV] at h
  have a := congrFun h 0
  have b := congrFun h 1
  have c := congrFun h 2
  norm_num at a b c
  let v := k 2*x 2
  have e0 : k 0 = v/x 0 := by
    apply (eq_div_iff (by positivity)).mpr
    unfold v
    linarith
  have e1 : k 1 = v/(x 0*x 1) := by
    apply (eq_div_iff (by positivity)).mpr
    unfold v
    linarith
  have e3 : k 3 = (v+k 4*x 2)/x 1 := by
    apply (eq_div_iff (by positivity)).mpr
    unfold v
    linarith
  rw [jacLV, cubic]
  norm_num [det_fin_three,e0,e1,e3,v]
  congr 1 <;> field_simp <;> ring

end CatalysisHopfERK.FeliuKaihnsa
