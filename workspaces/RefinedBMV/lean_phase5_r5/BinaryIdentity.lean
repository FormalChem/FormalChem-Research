import NewtonChain
import BinaryData

namespace RefinedBMV.Phase5R5
noncomputable section

def edgeScale (M t : ℝ) := (M + 2) * (M + 3) * (M + 4) * (t^4 - 1)^3

def firstForm (M t u : ℝ) :=
  6 * (u^4 * (t^4)^3 - 1 - (t^4 - 1)*(M+4)
    - (t^4 - 1)^2 * ((M+4)*(M+3)/2)) - edgeScale M t * u

def middleForm (M t u : ℝ) :=
  6 * ((t^4 - 1)*(M+4)*(u^4 * (t^4)^2 + 1)
    - 2*(u^4 * (t^4)^3 - 1)) - edgeScale M t * u^2

def lastForm (M t u : ℝ) :=
  6 * ((t^4 - 1)^2 * ((M+4)*(M+3)/2) * (u^4 * t^4)
    - (t^4 - 1)*(M+4)*(u^4 * (t^4)^2) + u^4 * (t^4)^3 - 1)
    - edgeScale M t * u^3

def evalTable (xs : List Cell) (M t u : ℝ) : ℝ :=
  (xs.map fun x => polyVal M x.c * (u ^ x.a * t ^ x.b)).sum

theorem exp_int (z : ℤ) (s : ℝ) : Real.exp ((z : ℝ)*s) = Real.exp s ^ z := by
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · rw [Int.cast_natCast, Real.exp_nat_mul, zpow_natCast]
  · rw [Int.cast_neg, Int.cast_natCast, neg_mul, Real.exp_neg, Real.exp_nat_mul, zpow_neg, zpow_natCast]

theorem evalTable_exp (xs : List Cell) (M s : ℝ) :
    expSum M xs s = evalTable xs M (Real.exp s) (Real.exp ((M+1)*s)) := by
  unfold expSum evalTable
  congr 1
  apply List.map_congr_left
  intro x _
  rw [rate, add_mul, Real.exp_add, mul_assoc, exp_int, exp_int]

set_option maxHeartbeats 5000000 in
theorem firstForm_identity (M t u : ℝ) :
    evalTable oneEdge M t u = firstForm M t u := by
  norm_num [evalTable, oneEdge, polyVal, firstForm, edgeScale]
  ring

set_option maxHeartbeats 15000000 in
theorem edgeDet_identity (M t u : ℝ) :
    evalTable edgeDet M t u = 4 * firstForm M t u * lastForm M t u - middleForm M t u ^ 2 := by
  norm_num [evalTable, edgeDet, polyVal, firstForm, lastForm, middleForm, edgeScale]
  ring

theorem binary_strict_exp {s M : ℝ} (hs : 0 < s) (hM : 0 ≤ M) :
    let t := Real.exp s
    let u := Real.exp ((M+1)*s)
    0 < firstForm M t u ∧
      0 < 4 * firstForm M t u * lastForm M t u - middleForm M t u ^ 2 := by
  have h1 := expSum_strict hM hs (by decide : oneEdge.length ≤ 8) oneEdge_check.1
    (by decide : 0 < 276480) (i := 5) oneEdge_check.2
  have hdet := expSum_strict hM hs (by decide : edgeDet.length ≤ 43) edgeDet_check.1
    (by decide : 0 < 42807066624000) (i := 10) edgeDet_check.2
  rw [evalTable_exp, firstForm_identity] at h1
  rw [evalTable_exp, edgeDet_identity] at hdet
  exact ⟨h1,hdet⟩

end
end RefinedBMV.Phase5R5
