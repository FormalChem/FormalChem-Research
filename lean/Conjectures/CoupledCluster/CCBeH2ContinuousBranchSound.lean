import Conjectures.CoupledCluster.CCBeH2ContinuousBranchModel
import Conjectures.CoupledCluster.CCBeH2ContinuousBranchTensor

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace W4_CoupledCluster.CCBeH2ContinuousBranch

open CCIntervalNorm CCBeH2N2TensorCert CCBeH2N2TensorCert.Insertion
open CCBeH2Integrals CCBeH2Integrals.Packed

noncomputable section

variable {n : ℕ}

/-- The real residual and derivative blocks share exactly the same expressions. -/
def block (v : Fin 27 → ℝ) (t : E 6) (cols : Fin n → Fin 34) : RMat 6 n :=
  fun j k => (jet j (cols k)).eval v t

def residual (v : Fin 27 → ℝ) (t : E 6) := column (block v t (fun _ => 0))


namespace Cert
def Enclosed (z : ℝ) (v : Fin 27 → ℝ) : Prop :=
  ∀ j, |v j - (envelope j).eval z| ≤ 5/1000000

variable {x z : ℝ} {v : Fin 27 → ℝ} {i : Fin 30}

private theorem local_coord (hz : z ∈ patch i) :
    ∃ y : ℝ, |y| ≤ 1 ∧ (arg i).Mem y (coord z) := by
  have lo : (mid i : ℝ) - width i < coord z := by
    unfold mid width coord
    push_cast
    simp only [patch, Set.mem_Ioo, p] at hz
    linarith
  have hi : coord z < (mid i : ℝ) + width i := by
    unfold mid width coord
    push_cast
    simp only [patch, Set.mem_Ioo, p] at hz
    linarith
  have hw : 0 < (width i : ℝ) := by linarith
  let y := (coord z - (mid i : ℝ)) / width i
  have hy : |y| ≤ 1 := by
    rw [abs_le]
    exact ⟨(le_div_iff₀ hw).mpr (by linarith), (div_le_iff₀ hw).mpr (by linarith)⟩
  refine ⟨y,hy,?_⟩
  have he : coord z = (mid i : ℝ) + width i * y := by
    unfold y
    field_simp
    ring
  rw [he]
  exact TM.mem_add (TM.mem_rat _ _) (TM.mem_mul hy (TM.mem_rat _ _) (TM.mem_var _))

private theorem horner_mem (hx : |x| ≤ 1) (ha : (arg i).Mem x (coord z)) (l : List ℤ) :
    (horner (arg i) l).Mem x (TM.value (coord z) l / D) := by
  induction l with
  | nil => simpa [horner,TM.value] using TM.mem_exact x 0
  | cons a l ih =>
    rw [horner,TM.value,add_div,mul_div_assoc]
    exact TM.mem_add (TM.mem_exact _ _) (TM.mem_mul hx ha ih)

private theorem input_mem (hx : |x| ≤ 1) (ha : (arg i).Mem x (coord z))
    (hv : Enclosed z v) (j : Fin 27) : (input i j).Mem x (v j) := by
  intro ho
  let m := horner (arg i) (envelope j).coeff
  obtain ⟨u,hu,he⟩ := horner_mem hx ha (envelope j).coeff ho
  refine ⟨u,hu,?_⟩
  change |(envelope j).eval z*D-u| ≤ (m.e:ℝ) at he
  change _ ≤ ((m.e+((D:ℤ)*5/1000000+1):ℤ):ℝ)
  rw [Int.cast_add,add_comm]
  apply (abs_sub_le _ ((envelope j).eval z * D) _).trans
  apply add_le_add _ he
  rw [← sub_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg D : (0:ℝ) ≤ D)]
  exact (mul_le_mul_of_nonneg_right (hv j) (by positivity : (0:ℝ) ≤ D)).trans (by norm_num [D])

private theorem point_mem (x : ℝ) (a : ℤ) : (point a).Mem x (a/100000000) := by
  simpa only [point, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat] using
    TM.mem_rat ((a:ℚ)/100000000) x

private theorem coeff_mem (hx : |x| ≤ 1) (h : ∀ a, (input i a).Mem x (v a))
    (j : Fin 6) (l : Fin 34) :
    (coeff i j l).Mem x ((jet j l).eval v (center i)) := by
  unfold coeff
  induction jet j l with
  | zero => simpa [Term.model,Term.eval] using TM.mem_exact x 0
  | u a => exact h a
  | c a => exact point_mem x _
  | plus _ _ hu hw => exact TM.mem_add hu hw
  | minus _ hu => exact TM.mem_neg hu
  | times _ _ hu hw => exact TM.mem_mul hx hu hw

private theorem fold_mem {f : Fin n → TM} {g : Fin n → ℝ} (h : ∀ j, (f j).Mem x (g j)) :
    (Fin.foldr n (fun j t => (f j).add t) (TM.exact 0)).Mem x (∑ j, g j) := by
  induction n with
  | zero => simpa using TM.mem_exact x 0
  | succ n ih =>
    rw [Fin.foldr_succ,Fin.sum_univ_succ]
    exact TM.mem_add (h 0) (ih (f := fun i => f i.succ) (fun i => h _))

def P (i : Fin 30) : RMat 6 6 := fun j k => (preNum i j k : ℝ)/100000000

private theorem applyP_mem (hx : |x| ≤ 1) (h : ∀ a, (input i a).Mem x (v a))
    (cols : Fin n → Fin 34) (j : Fin 6) (k : Fin n) :
    (applyP i j (cols k)).Mem x ((P i * block v (center i) cols) j k) := by
  rw [Matrix.mul_apply]
  exact fold_mem fun a => TM.mem_mul hx (point_mem x _) (coeff_mem hx h a _)

private theorem sum_eq (f : Fin n → ℤ) : sumZ f = ∑ j, f j := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih]
    exact Fin.foldr_succ ..

private theorem good_bound {f : Fin 6 → Fin n → TM} {b : ℤ} {M : RMat 6 n}
    (hx : |x| ≤ 1) (hg : Good f b) (hm : ∀ j k, (f j k).Mem x (M j k)) :
    SquareBound M ((b:ℝ)/100000) := by
  obtain ⟨ok,hb,hs⟩ := hg
  simp only [sum_eq] at hs
  have hh : (∑ j, ∑ k, ((f j k).rad:ℝ)^2) * 100000^2 ≤ ((b:ℝ)*D)^2 := by
    exact_mod_cast hs
  refine ⟨by positivity,?_⟩
  have he : (∑ j, ∑ k, M j k ^ 2) * (D:ℝ)^2 ≤ ∑ j, ∑ k, ((f j k).rad:ℝ)^2 := by
    simp only [Finset.sum_mul,← mul_pow]
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
      sq_le_sq.mpr ((TM.rad_bound hx (hm j k) (ok j k)).trans (le_abs_self _))
  apply le_of_mul_le_mul_right _ (show 0 < (D:ℝ)^2 by norm_num [D])
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by norm_num : (0:ℝ)<100000^2),← mul_pow]
  exact (mul_le_mul_of_nonneg_right he (by norm_num)).trans hh


def loss (i : Fin 30) : ℝ := (delta i : ℝ)/1000

theorem projected_bounds (h : Checks i) (hz : z ∈ patch i) (hv : Enclosed z v) :
    loss i < 1 ∧
    ‖matCLM (1-P i * block v (center i) linearCols)‖ ≤ loss i ∧
    ‖matCLM (P i) (residual v (center i))‖ ≤ (1-loss i)*tubeMajorant.β₀ ∧
    SquareBound (P i * block v (center i) cols2) ((1-loss i)*tubeMajorant.M₂) ∧
    SquareBound (P i * block v (center i) cols3) ((1-loss i)*tubeMajorant.M₃) ∧
    SquareBound (P i * block v (center i) cols4) ((1-loss i)*tubeMajorant.M₄) := by
  obtain ⟨x,hx,ha⟩ := local_coord hz
  have hm := input_mem hx ha hv
  have hd (j k : Fin 6) :
      (defect i j k).Mem x ((1-P i * block v (center i) linearCols) j k) := by
    rw [Matrix.sub_apply, Matrix.one_apply]
    apply TM.mem_sub _ (applyP_mem hx hm _ _ _)
    by_cases he : j = k
    · simpa [he] using TM.mem_exact x (D : ℤ)
    · simpa [he] using TM.mem_exact x 0
  obtain ⟨_,hl,h₁,h₀,h₂,h₃,h₄⟩ := h
  have hlin := (good_bound hx h₁ hd).op
  have hsrc := (good_bound hx h₀ (applyP_mem hx hm (fun _ : Fin 1 => 0))).col
  change ‖matCLM (P i) (residual v (center i))‖ ≤ _ at hsrc
  refine ⟨?_, hlin.trans_eq ?_, hsrc.trans_eq ?_, ?_, ?_, ?_⟩
  · rw [loss, div_lt_iff₀ (by norm_num : (0:ℝ)<1000),one_mul]
    exact_mod_cast hl
  · simp only [loss, Int.cast_mul,Int.cast_ofNat]; ring
  · norm_num [loss,tubeMajorant,decimal]; ring
  · convert good_bound hx h₂ (applyP_mem hx hm cols2) using 1
    norm_num [loss,tubeMajorant,decimal]; ring
  · convert good_bound hx h₃ (applyP_mem hx hm cols3) using 1
    norm_num [loss,tubeMajorant,decimal]; ring
  · convert good_bound hx h₄ (applyP_mem hx hm cols4) using 1
    norm_num [loss,tubeMajorant,decimal]; ring

end Cert
end
end W4_CoupledCluster.CCBeH2ContinuousBranch
