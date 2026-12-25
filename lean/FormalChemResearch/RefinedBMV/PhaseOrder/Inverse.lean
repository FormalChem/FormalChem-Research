module

public import FormalChemResearch.RefinedBMV.PhaseOrder.Content

@[expose] public section
namespace FormalChemResearch.RefinedBMV.PhaseOrder
open Matrix MvPolynomial Finset
open scoped ComplexOrder MatrixOrder
noncomputable section

def linear (B : Mat 3) (i : Fin 3) : Poly := ∑ j, X j * C (B i j)

def diagonalCoeff (B : Mat 3) (a : Count) : ℂ :=
  (a.prod (fun i k => linear B i ^ k)).coeff a

def tensor (B : Mat 3) {m : ℕ} (s : Finset (Fin m)) :
    Matrix (Fin m → Fin 3) (Fin m → Fin 3) ℂ :=
  of fun p q => ∏ i ∈ s, B (p i) (q i)

theorem tensor_psd {B : Mat 3} (hb : B.PosSemidef) {m : ℕ} (s : Finset (Fin m)) :
    (tensor B s).PosSemidef := by
  induction s using Finset.induction_on with
  | empty =>
    have e : tensor B (∅ : Finset (Fin m)) =
        vecMulVec (fun _ => (1:ℂ)) (star fun _ => 1) := by
      ext p q
      simp [tensor,vecMulVec_apply]
    rw [e]
    exact posSemidef_vecMulVec_self_star _
  | @insert i s hi ih =>
    have h := (hb.submatrix (fun p : Fin m → Fin 3 => p i)).hadamard ih
    convert h using 1
    ext p q
    simp [tensor,prod_insert hi,Matrix.hadamard_apply]

theorem diagonalCoeff_row (B : Mat 3) {m : ℕ} (p : Fin m → Fin 3) :
    diagonalCoeff B (content p) =
      ∑ q : Fin m → Fin 3, if content q = content p then tensor B univ p q else 0 := by
  rw [diagonalCoeff,content_prod p (linear B)]
  unfold linear
  rw [prod_univ_sum (κ := fun _ : Fin m => Fin 3) (fun _ => univ) (fun i j => X j * C (B (p i) j)),
    Fintype.piFinset_univ,coeff_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [prod_mul_distrib,← map_prod,content_monomial,coeff_monomial]
  rfl

theorem diagonalCoeff_nonneg {B : Mat 3} (hb : B.PosSemidef) {m : ℕ} (p : Fin m → Fin 3) :
    0 ≤ diagonalCoeff B (content p) := by
  let s := univ.filter (fun q : Fin m → Fin 3 => content q = content p)
  let v := fun q : Fin m → Fin 3 => if content q = content p then (1:ℂ) else 0
  have h := (tensor_psd hb (univ : Finset (Fin m))).dotProduct_mulVec_nonneg v
  have e : star v ⬝ᵥ (tensor B univ *ᵥ v) = ∑ _q ∈ s, diagonalCoeff B (content p) := by
    unfold dotProduct
    unfold s
    rw [sum_filter]
    refine sum_congr rfl fun q _ => ?_
    by_cases hq : content q = content p
    · rw [ite_eq_left hq,← hq,diagonalCoeff_row]
      simp [v,hq,mulVec,dotProduct]
    · simp [v,hq]
  rw [e,sum_const,nsmul_eq_mul] at h
  have hs : 0 < s.card := card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hs' : (0:ℝ) < s.card := by exact_mod_cast hs
  rw [Complex.nonneg_iff,Complex.mul_re,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,
    zero_mul,zero_mul,sub_zero,add_zero] at h
  exact Complex.nonneg_iff.mpr ⟨nonneg_of_mul_nonneg_right h.1 hs',
    (mul_eq_zero.mp h.2.symm).resolve_left hs'.ne' |>.symm⟩

end
end FormalChemResearch.RefinedBMV.PhaseOrder
