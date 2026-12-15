import Conjectures.CoupledCluster.Stage10Closure.Prerequisites.CCResolventDegree

set_option autoImplicit false

namespace W4_CoupledCluster.CCIntervalNorm.PackedInt
/-- Signed radix polynomial of a row, with its first column in the units place. -/
def packRow {n : ℕ} (r : ℤ) (v : Fin n → ℤ) : ℤ := Fin.foldr n (fun j s => v j+r*s) 0

private theorem pack_succ {n : ℕ} (r : ℤ) (v : Fin (n+1) → ℤ) :
    packRow r v = v 0 + r*packRow r (fun j => v j.succ) := Fin.foldr_succ ..

theorem packRow_eq_sum {n : ℕ} (r : ℤ) (v : Fin n → ℤ) :
    packRow r v = ∑ j, v j*r^j.val := by
  induction n with
  | zero => simp [packRow]
  | succ n ih =>
    rw [pack_succ, ih, Fin.sum_univ_succ, Finset.mul_sum]
    simp [pow_succ, mul_comm, mul_left_comm]

theorem packRow_injective_of_bound {n : ℕ} {r : ℤ} (hr : 0 < r) {u v : Fin n → ℤ}
    (hcap : ∀ j, |u j-v j| < r) (h : packRow r u = packRow r v) : u = v := by
  induction n with
  | zero => exact Subsingleton.elim ..
  | succ n ih =>
    rw [pack_succ, pack_succ] at h
    have hd : r ∣ u 0 - v 0 := ⟨_, show u 0-v 0 = r*(
      packRow r (fun j : Fin n => v j.succ)-packRow r (fun j : Fin n => u j.succ)) by linarith⟩
    have h₀ := sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd (hcap 0))
    rw [h₀, add_right_inj, mul_right_inj' hr.ne'] at h
    have ht := ih (fun j => hcap j.succ) h
    exact funext (Fin.cases h₀ (fun j => congrFun ht j))

end W4_CoupledCluster.CCIntervalNorm.PackedInt
