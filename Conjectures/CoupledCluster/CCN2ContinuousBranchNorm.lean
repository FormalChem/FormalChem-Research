import Conjectures.CoupledCluster.CCN2ContinuousBranchBounds
import Conjectures.CoupledCluster.CCN2ContinuousBranchGram

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

namespace W4_CoupledCluster.CCN2ContinuousBranch
open CCIntervalNorm CCIntervalNorm.PackedInt CCBeH2N2TensorCert CCRealSlaterCondonBridge

noncomputable section

variable {n : ℕ} {κ : Type} [Fintype κ]

private theorem zsum (f : Fin n → ℤ) : (sumZ f : ℝ) = ∑ i, (f i : ℝ) := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih]
    change (↑(Fin.foldr (n+1) (fun i s => f i + s) (0:ℤ)) : ℝ) = _
    rw [Fin.foldr_succ, Int.cast_add]
    rfl

def combination (A : Fin n → Idx → κ → ℤ) (x : Fin n → ℝ) (i : Idx) (k : κ) :=
  ∑ a, (A a i k:ℝ) * x a

def sq (A : Idx → κ → ℝ) := ∑ k, ∑ i, A i k ^ 2

theorem gram_identity (A : Fin n → Idx → κ → ℤ) (x : Fin n → ℝ) :
    sq (combination A x) = ∑ a, ∑ b, (gram A a b:ℝ)*x a*x b := by
  simp only [sq, gram, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  symm
  conv_lhs =>
    arg 2; ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs =>
    arg 2; ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [combination, pow_two, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

theorem gram_value (A : Fin n → Idx → κ → ℤ) (x : Fin n → ℤ) :
    sq (combination A (fun a => x a)) = (quadratic (gram A) x:ℝ) := by
  simp only [gram_identity, quadratic, zsum, Int.cast_mul]

theorem gram_le (A : Fin n → Idx → κ → ℤ) (x : Fin n → ℝ) {r : Fin n → ℤ}
    (hx : ∀ a, |x a| ≤ r a) :
    sq (combination A x) ≤ (envelope (gram A) r:ℝ) := by
  simp only [gram_identity, envelope, quadratic, zsum, Int.cast_mul, Int.cast_abs]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  apply (le_abs_self _).trans
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hx a) (abs_nonneg _)) (hx b)
    (abs_nonneg _) (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hx a)))

theorem linear_combination_bound (f : Fin n → ℤ) (z : Fin n → ℝ)
    (hz : ∀ k, |z k| ≤ 1) :
    |∑ k, (f k:ℝ)*z k| ≤ ↑(sumZ fun k => |f k|) := by
  simp only [zsum, Int.cast_abs]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  exact Finset.sum_le_sum fun k _ => by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hz k)

private theorem abs_le_abs_sub_add (x y : ℝ) : |x| ≤ |x-y| + |y| := by
  simpa using abs_sub_le x y 0

namespace Enclosure

variable {x : Idx → ℝ} {m : Enclosure}

theorem Holds.drift (h : m.Holds x) (a : Idx) : |(D:ℝ)*x a - m.v a| ≤ m.rad a := by
  obtain ⟨z,hz,he⟩ := h
  rw [rad, Int.cast_add]
  exact (abs_le_abs_sub_add _ _).trans ((add_le_add (he a)
    (linear_combination_bound (m.a a) z hz)).trans_eq (add_comm ..))

theorem Holds.full (h : m.Holds x) (r : Key) : |(D:ℝ)*x (idx r)| ≤ m.qrad r := by
  rw [qrad, Int.cast_add, Int.cast_abs, add_comm]
  exact (abs_le_abs_sub_add _ _).trans (add_le_add_left (h.drift _) _)

theorem Holds.res (h : m.Holds x) (d : Cert) (i : Idx) :
    |∑ j, (d.B i j:ℝ) * ((D:ℝ)*x j)| ≤ d.resBound m i := by
  obtain ⟨z,hz,he⟩ := h
  let e (j : Idx) := ((D:ℝ)*x j - m.v j) - ∑ k, (m.a j k:ℝ)*z k
  have eq (j : Idx) : (D:ℝ)*x j = (m.v j:ℝ) + (∑ k, (m.a j k:ℝ)*z k) + e j := by
    dsimp [e]; ring
  have aux : ∑ j, (d.B i j:ℝ) * ∑ k, (m.a j k:ℝ)*z k =
      ∑ k, (↑(sumZ fun j => d.B i j * m.a j k):ℝ)*z k := by
    simp only [zsum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  simp only [eq, mul_add, Finset.sum_add_distrib, aux, Cert.resBound, Int.cast_add]
  apply (abs_add_le ..).trans
  refine add_le_add ((abs_add_le ..).trans (add_le_add ?_
    (linear_combination_bound _ z hz))) ?_
  · simp only [Int.cast_abs, zsum, Int.cast_mul, le_refl]
  · simp only [zsum, Int.cast_mul, Int.cast_abs]
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (he j) (abs_nonneg _))

end Enclosure

theorem sq_defect (A : Idx → Idx → ℝ) (t : ℝ) :
    sq (fun i k => (if i = k then t else 0) - A i k) =
      51*t^2 - 2*t*(∑ i, A i i) + sq A := by
  simp only [sq, sub_sq, ite_pow, zero_pow (by decide : 2 ≠ 0), mul_ite, mul_zero,
    ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ← Finset.mul_sum]
  simp [Idx]

end

end W4_CoupledCluster.CCN2ContinuousBranch
