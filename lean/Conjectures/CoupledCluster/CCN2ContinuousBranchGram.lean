import Conjectures.CoupledCluster.CCN2ContinuousBranchPacked

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

namespace W4_CoupledCluster.CCN2ContinuousBranch
open CCIntervalNorm CCIntervalNorm.PackedInt CCBeH2N2TensorCert CCRealSlaterCondonBridge

open Matrix

variable {n : ℕ} {κ : Type} [Fintype κ]

def project (P : ZMat 51 51) (A : Fin n → Idx → κ → ℤ) (a : Fin n) (i : Idx) (k : κ) :=
  ∑ j, P i j * A a j k

def gram (A : Fin n → Idx → κ → ℤ) : ZMat n n :=
  fun a b => ∑ k, ∑ i, A a i k * A b i k

def mix (A : Fin n → Idx → κ → ℤ) (r : ℤ) (i : Idx) (k : κ) :=
  ∑ a, A a i k * r^a.val

omit [Fintype κ] in
theorem mix_project (P : ZMat 51 51) (A : Fin n → Idx → κ → ℤ) (r : ℤ) (i : Idx) (k : κ) :
    mix (project P A) r i k = ∑ j, P i j * mix A r j k := by
  simp only [mix, project, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem pack_gram (A : Fin n → Idx → κ → ℤ) (r : ℤ) :
    pack2 r (gram A) = ∑ k, ∑ i, mix A (r^n) i k * mix A r i k := by
  simp only [pack2, packRow_eq_sum, gram, Finset.sum_mul]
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
  simp only [mix, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

theorem project_gram (P : ZMat 51 51) (A : Fin n → Idx → κ → ℤ) (r : ℤ) :
    pack2 r (gram (project P A)) =
      ∑ k, ∑ i, mix A (r^n) i k * ∑ j, (Pᵀ * P) i j * mix A r j k := by
  rw [pack_gram]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mix_project, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [mul_comm, mul_assoc, mul_left_comm]

private theorem pack_cap {r : ℤ} (hr : 0 < r) (u v : Fin n → ℤ)
    (hc : ∀ j, |u j - v j| < r) : |packRow r u - packRow r v| < r^n := by
  induction n with
  | zero => simp [packRow]
  | succ n ih =>
    have ht := ih (fun j => u j.succ) (fun j => v j.succ) (fun j => hc j.succ)
    have hs (f : Fin (n+1) → ℤ) :
        packRow r f = f 0 + r * packRow r (fun j : Fin n => f j.succ) := Fin.foldr_succ ..
    rw [hs u, hs v, add_sub_add_comm, ← mul_sub, pow_succ']
    refine lt_of_le_of_lt (abs_add_le ..) ?_
    rw [abs_mul, abs_of_pos hr]
    have hm := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt ht) hr.le
    linarith only [hc 0, hm]

theorem pack2_injective {r : ℤ} (hr : 0 < r) {A B : ZMat n n}
    (hc : ∀ i j, |A i j - B i j| < r) (he : pack2 r A = pack2 r B) : A = B := by
  have h := packRow_injective_of_bound (pow_pos hr n) (fun i => pack_cap hr _ _ (hc i)) he
  exact Matrix.ext fun i j =>
    congrFun (packRow_injective_of_bound hr (hc i) (congrFun h i)) j

theorem sum_cap {ι : Type} [Fintype ι] (f : ι → ℤ) {M : ℤ}
    (hf : ∀ i, |f i| ≤ M) : |∑ i, f i| ≤ (Fintype.card ι : ℤ) * M :=
  (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun i _ => hf i).trans_eq
    (by simp))

theorem gram_cap (A : Fin n → Idx → κ → ℤ) {M : ℤ} (h : ∀ a i k, |A a i k| ≤ M)
    (a b : Fin n) :
    |gram A a b| ≤ (Fintype.card κ : ℤ) * (51 * (M * M)) := by
  apply sum_cap
  intro k
  simpa only [Idx, Fintype.card_fin, Nat.cast_ofNat] using sum_cap
    (fun i => A a i k * A b i k) (M := M*M) (fun i => by
      rw [abs_mul]
      exact mul_le_mul (h ..) (h ..) (abs_nonneg _) ((abs_nonneg _).trans (h a i k)))


end W4_CoupledCluster.CCN2ContinuousBranch
