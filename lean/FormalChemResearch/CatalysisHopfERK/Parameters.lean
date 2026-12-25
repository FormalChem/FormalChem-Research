module

public import FormalChemResearch.CatalysisHopfERK.Upper

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

open Polynomial
namespace RatesCurve

variable (k : Rates (Fin 18))

def A : ℝ[X] := C (k 4*(k 16+k 17))*X + C (k 17*k 15)
def B : ℝ[X] := C (k 14*k 13)*X + C (k 10*(k 12+k 14))
def L := A k * B k
def v6 := C (k 9/k 3) * L k
def v5 := C (k 15*k 5*(k 9/k 3)) * B k
def v8 := C ((k 16+k 17)*k 5*(k 9/k 3)) * B k
def v9 := C ((k 12+k 14)*k 11) * A k
def v7 := C (k 13*k 11) * A k * X
def v3 := C (1/k 8) * (C (k 9)*L k + C (k 14)*v7 k)
def v10 := C (1/k 2) * (C (k 17)*v5 k + C (k 3)*v6 k)

def curve : Curve where
  α := v6 k + v7 k + v10 k
  β := L k + v3 k + v5 k
  η := (C ((k 7+k 8)/k 6)*v3 k + v8 k + v9 k)*X + C ((k 1+k 2)/k 0)*v10 k

variable {k}

theorem denom_pos (hk : Active k) {u : ℝ} (hu : 0 ≤ u) : 0 < (L k).eval u := by
  have k10 := hk.2 10 (by decide)
  have k12 := hk.2 12 (by decide)
  have k13 := hk.2 13 (by decide)
  have k14 := hk.2 14 (by decide)
  have k15 := hk.2 15 (by decide)
  have k16 := hk.2 16 (by decide)
  have k17 := hk.2 17 (by decide)
  have h4 := hk.1
  simp [L,A,B]
  positivity

theorem regular (hk : Active k) {j : ℕ} (ha : TopTerm (A k) j) :
    (curve k).Regular (j+1) := by
  have k0 := hk.2 0 (by decide)
  have k1 := hk.2 1 (by decide)
  have k2 := hk.2 2 (by decide)
  have k3 := hk.2 3 (by decide)
  have k5 := hk.2 5 (by decide)
  have k6 := hk.2 6 (by decide)
  have k7 := hk.2 7 (by decide)
  have k8 := hk.2 8 (by decide)
  have k9 := hk.2 9 (by decide)
  have k10 := hk.2 10 (by decide)
  have k11 := hk.2 11 (by decide)
  have k12 := hk.2 12 (by decide)
  have k13 := hk.2 13 (by decide)
  have k14 := hk.2 14 (by decide)
  have k15 := hk.2 15 (by decide)
  have k16 := hk.2 16 (by decide)
  have k17 := hk.2 17 (by decide)
  have h4 := hk.1
  have hb : TopTerm (B k) 1 :=
    ((TopTerm.const (mul_pos k14 k13)).mul TopTerm.var).plus (by rw [natDegree_C]; decide)
  have hl : TopTerm (L k) (j+1) := ha.mul hb
  have h6 : TopTerm (v6 k) (j+1) := by
    simpa only [v6,Nat.zero_add] using (TopTerm.const (div_pos k9 k3)).mul hl
  have h5 : TopTerm (v5 k) 1 :=
    (TopTerm.const (mul_pos (mul_pos k15 k5) (div_pos k9 k3))).mul hb
  have h8 : TopTerm (v8 k) 1 :=
    (TopTerm.const (mul_pos (mul_pos (add_pos k16 k17) k5) (div_pos k9 k3))).mul hb
  have h9 : TopTerm (v9 k) j := by
    simpa only [v9,Nat.zero_add] using (TopTerm.const (mul_pos (add_pos k12 k14) k11)).mul ha
  have h7 : TopTerm (v7 k) (j+1) := by
    simpa only [v7,Nat.zero_add] using ((TopTerm.const (mul_pos k13 k11)).mul ha).mul TopTerm.var
  have h3 : TopTerm (v3 k) (j+1) := by
    simpa only [v3,Nat.zero_add] using (TopTerm.const (one_div_pos.mpr k8)).mul
      (((TopTerm.const k9).mul hl).add ((TopTerm.const k14).mul h7))
  have h10 : (v10 k).natDegree ≤ j+1 := by
    unfold v10
    apply (natDegree_C_mul_le _ _).trans
    apply (natDegree_add_le _ _).trans
    exact max_le ((natDegree_C_mul_le _ _).trans (h5.le.trans (by omega)))
      ((natDegree_C_mul_le _ _).trans h6.le)
  have h38 : TopTerm (C ((k 7+k 8)/k 6)*v3 k + v8 k) (j+1) := by
    have h : TopTerm (C ((k 7+k 8)/k 6)*v3 k) (j+1) := by
      simpa only [Nat.zero_add] using (TopTerm.const (div_pos (add_pos k7 k8) k6)).mul h3
    cases j with
    | zero => exact h.add h8
    | succ j => exact h.plus (lt_of_le_of_lt h8.le (by omega))
  constructor
  · exact (natDegree_add_le _ _).trans (max_le (h6.add h7).le h10)
  · cases j with
    | zero => exact (hl.add h3).add h5
    | succ j => exact (hl.add h3).plus (lt_of_le_of_lt h5.le (by omega))
  · exact ((h38.plus (lt_of_le_of_lt h9.le (by omega))).mul TopTerm.var).plus
      (lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans h10) (by omega))
  all_goals
    intro u hu
    simp [curve,v3,v5,v6,v7,v8,v9,v10,L,A,B]
    positivity

end RatesCurve

end CatalysisHopfERK.ERK
