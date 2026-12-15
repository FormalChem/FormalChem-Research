import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
namespace RefinedBMV.Phase5R5
open Matrix
noncomputable section
abbrev V := Fin 3 → ℝ
abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

def quintic (M : M3) (v : V) (c p : ℝ) :=
  c*M.det - p*(v ⬝ᵥ (M.adjugate *ᵥ v))
def quad (M : M3) (v z : V) (c t : ℝ) :=
  z ⬝ᵥ (M *ᵥ z) + 2*t*(v ⬝ᵥ z) + c

theorem schur_iff (M : M3) (v : V) (c p : ℝ) (hM : M.PosDef) (hp : 0 ≤ p) :
    0 ≤ quintic M v c p ↔ ∀ z : V, ∀ t : ℝ, t^2 ≤ p → 0 ≤ quad M v z c t := by
  have hd : 0 < M.det := hM.det_pos
  let u := M.det⁻¹ • (M.adjugate *ᵥ v)
  have hu : M *ᵥ u = v := by
    simp only [u, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
      inv_smul_smul₀ hd.ne']
  have ht : Mᵀ = M := by simpa using hM.1.eq
  have hpos (z : V) : 0 ≤ z ⬝ᵥ (M *ᵥ z) := by
    simpa using hM.posSemidef.dotProduct_mulVec_nonneg z
  have hv : 0 ≤ v ⬝ᵥ u := by rw [dotProduct_comm]; simpa [hu] using hpos u
  have adj : M.adjugate *ᵥ v = M.det • u := by
    simp only [u, smul_inv_smul₀ hd.ne']
  have equiv : quintic M v c p = M.det*(c-p*(v ⬝ᵥ u)) := by
    rw [quintic, adj, dotProduct_smul, smul_eq_mul]
    ring
  have he (z : V) (t : ℝ) :
      quad M v z c t = (z+t • u) ⬝ᵥ (M *ᵥ (z+t • u)) + (c-t^2*(v ⬝ᵥ u)) := by
    have hz : u ⬝ᵥ (M *ᵥ z) = v ⬝ᵥ z := by rw [dotProduct_mulVec, ← mulVec_transpose, ht, hu]
    simp only [quad, mulVec_add, mulVec_smul, hu, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hz, dotProduct_comm z v, dotProduct_comm u v]
    ring
  rw [equiv, mul_nonneg_iff_of_pos_left hd]
  constructor
  · intro h z t htp
    rw [he]
    exact add_nonneg (hpos _) (h.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right htp hv) _))
  · intro h
    have hc := h (-(Real.sqrt p • u)) (Real.sqrt p) (Real.sq_sqrt hp).le
    rw [he, Real.sq_sqrt hp, neg_add_cancel] at hc
    simpa using hc
#print axioms schur_iff
end
end RefinedBMV.Phase5R5
