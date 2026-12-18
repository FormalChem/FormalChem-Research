import Conjectures.CoupledCluster.Stage12CCdeg.Fiber

namespace W4_CoupledCluster.Stage12CCdeg

open Matrix W4_CoupledCluster.CCInfiniteFamiliesAndPfaffian

set_option maxHeartbeats 2400000

variable {K : Type*} [Field K]

/-- A common null vector of the hole forms is a common factor of their duals. -/
private theorem common_factor (w : Fin 6 → K) (t : Fin 4 → K) (ht : skew w *ᵥ t = 0)
    (i a b : Fin 4) :
    t i * dualSkew w a b = t a * dualSkew w i b + t b * dualSkew w a i := by
  have h0 := congrFun ht 0
  have h1 := congrFun ht 1
  have h2 := congrFun ht 2
  have h3 := congrFun ht 3
  simp [skew, mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h2 h3
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [dualSkew] <;>
    first | linear_combination h0 | linear_combination -h0 | linear_combination h1 |
      linear_combination -h1 | linear_combination h2 | linear_combination -h2 |
      linear_combination h3 | linear_combination -h3

private abbrev Rows := Fin 4 × Fin 15

/-- In the deficient case the fibre map factors through two copies of the virtual pair space. -/
theorem rank_le_thirty (x : Fin 90 → K) (t : Fin 4 → K) (ht : t ≠ 0)
    (hk : z511CanonicalK x *ᵥ t = 0) : (z511FiberMatrix x).rank ≤ 30 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ht
  change t i ≠ 0 at hi
  have h (u : Fin 15) : skew (coord x u) *ᵥ t = 0 := by
    funext a
    have ha := congrFun hk (finProdFinEquiv (a,u))
    let e : Rows ≃ Fin 60 := finProdFinEquiv
    change ∑ b, skew (coord x (e.symm (e (a,u))).2) (e.symm (e (a,u))).1 b * t b = 0 at ha
    rw [Equiv.symm_apply_apply] at ha
    exact ha
  let e : Rows ≃ Fin 60 := finProdFinEquiv
  let M := (z511FiberMatrix x).submatrix e e
  have hm (a b : Fin 4) (u v : Fin 15) :
      t i * M (a,u) (b,v) = t a * M (i,u) (b,v) + t b * M (a,u) (i,v) := by
    simp only [M, submatrix_apply, e]
    rw [block_entry, block_entry, block_entry, mul_smul_comm, mul_smul_comm, mul_smul_comm, ← smul_add]
    rw [common_factor _ _ (h _) i a b]
  let L : Matrix Rows (Fin 15 ⊕ Fin 15) K := .of fun r =>
    Sum.elim (fun u => if r.2 = u then t r.1 else 0) (fun v => M r (i,v))
  let R : Matrix (Fin 15 ⊕ Fin 15) Rows K := .of fun j c =>
    Sum.elim (fun u => M (i,u) c) (fun v => if c.2 = v then t c.1 else 0) j
  have he : t i • M = L * R := by
    ext ⟨a,u⟩ ⟨b,v⟩
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp [L, R, ite_mul, mul_ite, hm, mul_comm (t b)]
  rw [← Matrix.rank_submatrix _ e e, ← rank_smul_of_mem_nonZeroDivisors M
    (mem_nonZeroDivisors_iff_ne_zero.mpr hi), he]
  exact (rank_mul_le_left L R).trans (L.rank_le_card_width.trans (by simp))

theorem z410_rank_le_56 (x : Fin 90 → K) (hx : ∀ r, z410Quadric x r = 0) :
    (z511FiberMatrix x).rank ≤ 56 := by
  by_cases hinj : Function.Injective (z511CanonicalK x).mulVec
  · have hr := linearIndependent_iff_card_eq_finrank_span.mp (mulVec_injective_iff.mp hinj)
    rw [Fintype.card_fin] at hr
    have he : (z511CanonicalK x).rank = 4 := (rank_eq_finrank_span_cols _).trans hr.symm
    have hu := rank_add_rank_le_card_of_mul_eq_zero (z511_BK_eq_zero _ hx)
    rw [Fintype.card_fin] at hu
    omega
  · unfold Function.Injective at hinj
    push Not at hinj
    obtain ⟨s,t,hst,hn⟩ := hinj
    exact (rank_le_thirty x (s-t) (sub_ne_zero.mpr hn) (by rw [mulVec_sub, hst, sub_self])).trans
      (by decide)

end W4_CoupledCluster.Stage12CCdeg
