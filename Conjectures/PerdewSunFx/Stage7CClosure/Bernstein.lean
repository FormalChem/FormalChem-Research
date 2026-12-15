import PerdewSunSchurPSD6.S6ChebyshevLobatto

noncomputable section
namespace Stage7C
open PerdewSunSchurPSD6 Polynomial

def param (a b t : ℝ) := (1 + Real.cos (Real.arccos (invAffineMap a b t))) / 2

theorem param_zero (a b t : ℝ) : 0 ≤ param a b t := by
  unfold param
  linarith [Real.neg_one_le_cos (Real.arccos (invAffineMap a b t))]

theorem param_one (a b t : ℝ) : param a b t ≤ 1 := by
  unfold param
  linarith [Real.cos_le_one (Real.arccos (invAffineMap a b t))]

theorem basis_exact (k : ℕ) (hk : k ≤ 16) (θ : ℝ) :
    (∑ i : Fin 17, dct1Lagrange i θ * bernstein1D 16 k ((1+lobattoNode i)/2)) =
      bernstein1D 16 k ((1+Real.cos θ)/2) := by
  let p : ℝ[X] := C (1/2) * (1 + X)
  let q : ℝ[X] := C (Nat.choose 16 k : ℝ) * p^k * (1-p)^(16-k)
  have hp : p.natDegree ≤ 1 := by
    unfold p
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,zero_add]
    exact (natDegree_add_le _ _).trans (by simp)
  have hp' : (1-p).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) hp)
  have hq : q.natDegree ≤ 16 := by
    unfold q
    refine natDegree_mul_le.trans (le_trans (add_le_add natDegree_mul_le le_rfl) ?_)
    rw [natDegree_C, zero_add, natDegree_pow, natDegree_pow]
    nlinarith [Nat.sub_add_cancel hk]
  have ev (x : ℝ) : q.eval x = bernstein1D 16 k ((1+x)/2) := by
    simp only [q, p, eval_mul, eval_C, eval_pow, eval_add, eval_sub, eval_X, eval_one, bernstein1D]
    rw [show (1:ℝ)/2*(1+x) = (1+x)/2 by ring]
  simpa only [dct1Interp,ev] using dct1Interp_poly_exact hq θ

abbrev Controls := Fin 17 → Fin 17 → ℚ

def grid (c : Controls) (i j : Fin 17) : ℝ :=
  ∑ k : Fin 17, ∑ l : Fin 17, (c k l : ℝ) *
    bernstein1D 16 k.val ((1 + lobattoNode i)/2) *
    bernstein1D 16 l.val ((1 + lobattoNode j)/2)

theorem grid_exact (c : Controls) (a b d e t u : ℝ) :
    physDct2InterpMid a b d e (grid c) t u =
      ∑ k : Fin 17, ∑ l : Fin 17, (c k l : ℝ) *
        bernstein1D 16 k.val (param a b t) * bernstein1D 16 l.val (param d e u) := by
  simp only [physDct2InterpMid, grid, Finset.mul_sum, physDct1Lagrange, param]
  conv_lhs =>
    arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs =>
    arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← basis_exact k.val (by omega), ← basis_exact l.val (by omega)]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

def control (c : Controls) (U : ℝ) (k l : ℕ) : ℝ :=
  if hk : k < 17 then
    if hl : l < 17 then c ⟨k,hk⟩ ⟨l,hl⟩ else U
  else U

theorem control_le {c : Controls} {U : ℝ} (h : ∀ i j, (c i j : ℝ) ≤ U) (k l : ℕ) :
    control c U k l ≤ U := by
  unfold control
  split
  · split
    · exact h _ _
    · exact le_rfl
  · exact le_rfl

theorem grid_bernstein (c : Controls) (U a b d e t u : ℝ) :
    physDct2InterpMid a b d e (grid c) t u =
      ∑ k ∈ Finset.range (16+1), ∑ l ∈ Finset.range (16+1), control c U k l *
        bernstein1D 16 k (param a b t) * bernstein1D 16 l (param d e u) := by
  rw [grid_exact, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [control]

end Stage7C
