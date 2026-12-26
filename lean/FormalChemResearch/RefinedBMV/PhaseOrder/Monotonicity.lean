module

public import FormalChemResearch.RefinedBMV.PhaseOrder.Comparison
public import FormalChemResearch.RefinedBMV.QuinticPhase

@[expose] public section
namespace FormalChemResearch.RefinedBMV.PhaseOrder
open Matrix Complex
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {B D A : Mat 3}

structure SameData (B D : Mat 3) : Prop where
  diag : ∀ i, B i i = D i i
  off : ∀ i j, i < j → normSq (B i j) = normSq (D i j)

theorem minor_same (hb : B.IsHermitian) (hd : D.IsHermitian) (h : SameData B D)
    (i j : Fin 3) (hij : i < j) : minor B i j = minor D i j := by
  unfold minor
  rw [h.diag,h.diag,← hb.apply j i,← hd.apply j i,
    star_def,mul_conj,mul_conj,h.off i j hij]

set_option maxHeartbeats 1000000 in
theorem determinant_real (hb : B.IsHermitian) : B.det.re = diagProd B - sigma B + 2 * triple B := by
  have e (i : Fin 3) : (B i i).im = 0 := by
    have h := congrArg Complex.im (hb.apply i i)
    simp at h
    linarith
  rw [det_fin_three]
  simp only [diagProd,sigma,triple,← hb.apply 2 0,← hb.apply 1 0,
    ← hb.apply 2 1,star_def,add_re,sub_re,mul_re,mul_im,conj_re,conj_im,
    e,normSq_apply]
  ring

theorem determinant_order (hb : B.PosSemidef) (hd : D.PosSemidef) (h : SameData B D)
    (ht : triple D ≤ triple B) : D.det ≤ B.det := by
  rw [Complex.le_def]
  refine ⟨?_,(Complex.nonneg_iff.mp hd.det_nonneg).2.symm.trans
    (Complex.nonneg_iff.mp hb.det_nonneg).2⟩
  rw [determinant_real hb.isHermitian,determinant_real hd.isHermitian]
  simp only [diagProd,sigma,h.diag,h.off 0 1 (by decide),h.off 0 2 (by decide),h.off 1 2 (by decide)]
  linarith

theorem denominator_order (hb : B.PosSemidef) (hd : D.PosSemidef) (h : SameData B D)
    (ht : triple D ≤ triple B) : Positive (denominator D - denominator B) := by
  have hc := Positive.term (b := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1)
    (sub_nonneg.mpr (determinant_order hb hd h ht))
  unfold denominator
  rw [h.diag,h.diag,h.diag,minor_same hb.isHermitian hd.isHermitian h 0 1 (by decide),
    minor_same hb.isHermitian hd.isHermitian h 0 2 (by decide),minor_same hb.isHermitian hd.isHermitian h 1 2 (by decide)]
  convert hc using 1
  simp only [term,map_sub]
  ring

theorem defect_monotone_reTriple {x : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hb : B.PosSemidef) (hd : D.PosSemidef) (h : SameData B D)
    (ht : triple D ≤ triple B) (n m : ℕ) (hm : 1 ≤ m) :
    average (diagReal x) D n m -
      ((diagReal (fun i => x i ^ ((n:ℝ)/m)) * D)^m).trace.re ≤
    average (diagReal x) B n m -
      ((diagReal (fun i => x i ^ ((n:ℝ)/m)) * B)^m).trace.re := by
  obtain _|k := m
  · omega
  apply defect_of_trace_order hx
  intro a
  have e := compare_trace hb hd (denominator_order hb hd h ht) (k+1) a
  rw [map_sub,trace_coeff_series,trace_coeff_series] at e
  exact (Complex.nonneg_iff.mp e).1

def rotate (ha : A.PosSemidef) := basisChange ha.isHermitian.eigenvectorUnitary

theorem rotate_psd (ha : A.PosSemidef) (hb : B.PosSemidef) : (rotate ha B).PosSemidef := by
  rw [rotate,basisChange,Unitary.conjStarAlgAut_star_apply]
  exact hb.conjTranspose_mul_mul_same _

theorem defect_rotate (ha : A.PosSemidef) (B : Mat 3) (n m : ℕ) :
    average A B n m - ((A^((n:ℝ)/m)*B)^m).trace.re =
    average (diagReal ha.isHermitian.eigenvalues) (rotate ha B) n m -
      ((diagReal (fun i => ha.isHermitian.eigenvalues i ^ ((n:ℝ)/m)) * rotate ha B)^m).trace.re := by
  unfold average rotate
  rw [← trace_change ha.isHermitian.eigenvectorUnitary (wordSum A B n m),
    ← trace_change ha.isHermitian.eigenvectorUnitary ((A^((n:ℝ)/m)*B)^m),
    word_map,map_pow,map_mul,power_basis ha,show basisChange ha.isHermitian.eigenvectorUnitary A =
      diagReal ha.isHermitian.eigenvalues from ha.isHermitian.conjStarAlgAut_star_eigenvectorUnitary]
  rfl

theorem defect_monotone_inBasis (ha : A.PosSemidef) (hb : B.PosSemidef) (hd : D.PosSemidef)
    (h : SameData (rotate ha B) (rotate ha D)) (ht : triple (rotate ha D) ≤ triple (rotate ha B))
    (n m : ℕ) (hm : 1 ≤ m) :
    average A D n m - ((A^((n:ℝ)/m)*D)^m).trace.re ≤
    average A B n m - ((A^((n:ℝ)/m)*B)^m).trace.re := by
  rw [defect_rotate ha,defect_rotate ha]
  exact defect_monotone_reTriple ha.eigenvalues_nonneg (rotate_psd ha hb) (rotate_psd ha hd) h ht n m hm


def representative (B : Mat 3) (z : ℂ) : Mat 3 :=
  !![B 0 0, ↑‖B 0 1‖, z; ↑‖B 0 1‖, B 1 1, ↑‖B 1 2‖; star z, ↑‖B 1 2‖, B 2 2]

theorem representative_data (B : Mat 3) {z : ℂ} (hz : ‖z‖ = ‖B 0 2‖) :
    SameData B (representative B z) := by
  constructor
  · intro i
    fin_cases i <;> rfl
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
      simp [representative,← Complex.sq_norm,hz]

theorem triple_rep (B : Mat 3) (z : ℂ) :
    triple (representative B z) = ‖B 0 1‖ * ‖B 1 2‖ * z.re := by
  simp [triple,representative,Complex.mul_re,Complex.mul_im]

theorem SameData.compare {C : Mat 3} (h : SameData B D) (g : SameData B C) :
    SameData D C := by
  exact ⟨fun i => (h.diag i).symm.trans (g.diag i),
    fun i j hij => (h.off i j hij).symm.trans (g.off i j hij)⟩

theorem defect_monotone_phase {x : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i)
    {z t : ℂ} (hz : ‖z‖ = ‖B 0 2‖) (ht : ‖t‖ = ‖B 0 2‖)
    (hp : (representative B z).PosSemidef) (hq : (representative B t).PosSemidef)
    (h : z.re ≤ t.re) (n m : ℕ) (hm : 1 ≤ m) :
    average (diagReal x) (representative B z) n m -
      ((diagReal (fun i => x i ^ ((n:ℝ)/m)) * representative B z)^m).trace.re ≤
    average (diagReal x) (representative B t) n m -
      ((diagReal (fun i => x i ^ ((n:ℝ)/m)) * representative B t)^m).trace.re := by
  apply defect_monotone_reTriple hx hq hp
    ((representative_data B ht).compare (representative_data B hz)) _ n m hm
  rw [triple_rep,triple_rep]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end
end FormalChemResearch.RefinedBMV.PhaseOrder
