import EulerForms
import KernelForms
import FiniteChecks

set_option autoImplicit false
namespace RefinedBMV.AllNCubicFinite
open AllNCubic MvPolynomial

theorem rows_eq_sum (c s t : ℤ) (ts : List Term) (k : ℕ) (u : ℤ) :
    rows c s t k u ts = u*t^k+(ts.map fun e => e.weight*c^e.c*s^e.s*t^e.t).sum := by
  induction ts generalizing k u with
  | nil => simp [rows]
  | cons e ts ih =>
    simp only [rows,List.map_cons,List.sum_cons]
    split <;> rename_i hk
    · rw [ih,eq_of_beq hk]; ring
    · rw [ih]

theorem Form.fast_eq_val (a : Form) (c s t : ℤ) : a.fast c s t = a.val c s t := by
  induction a <;> simp_all [Form.fast,Form.val,rows_eq_sum]

private theorem bound_bits (n : ℕ) : n < 2^(n.log2+1) := Nat.lt_log2_self

private theorem check_zero_sound (a : Form) (hc : a.checkZero = true) : a.physical = 0 := by
  unfold Form.checkZero at hc
  simp only [Bool.and_eq_true,beq_iff_eq,Form.fast_eq_val,Int.cast_ofNat_Int] at hc
  exact a.packed_zero _ hc.1 (bound_bits _) hc.2

private theorem check_sign_sound (a : Form) (hc : a.checkSign = true) :
    ∀ k ∈ a.gaps.support, 0 ≤ a.gaps.coeff k := by
  unfold Form.checkSign at hc
  simp only [Bool.and_eq_true,Form.fast_eq_val,Int.cast_ofNat_Int] at hc
  exact a.packed_sign _ (a.deg+1) _ hc.1 (by omega) (by omega) (bound_bits _) hc.2

private theorem chosen (n : ℕ) : rootIndex n = chosenRoot n := by
  simp [rootIndex,chosenRoot,Nat.dvd_iff_mod_eq_zero]

private theorem diagonal_eq (n r : ℕ) (right : Bool) (hc : (diagonalDiff n r right).checkZero = true) :
    (kernelForm n r (if right then .right else .left)).physical =
      (linearGap right).physical^2*(diagResidual n r right).physical := by
  exact sub_eq_zero.mp (check_zero_sound _ hc)

private theorem gap_physical : gapForm.physical =
    ((X 2-X 0)*(X 2-X 1) : CubicPoly) := by
  simp [gapForm,Form.physical,Form.interpret]; ring

private theorem gap_gaps : gapForm.gaps = (X 2*(X 1+X 2) : CubicPoly) := by
  simp [gapForm,Form.gaps,Form.interpret]; ring

/-- Both diagonal identities and the two coefficient signs imply the frozen mixed-derivative
predicate on every nonnegative center. The radial degree is selected from n. -/
theorem mixed_of_checks (n : ℕ) (hn : 1 ≤ n) (hf : factorCheck n = true)
    (hc : (square n).checkSign = true) : MixedDerivNonpos n := by
  let r := rootIndex n
  let m := r*n
  have hroot : chosenRoot n = r := (chosen n).symm
  simp only [factorCheck,Bool.and_eq_true] at hf
  have hl := diagonal_eq n r false hf.1.1
  have hr := diagonal_eq n r true hf.1.2
  have hq : Qpoly n r = gapForm.physical^2*(h n).physical := by
    change kernelPoly n r (sliceVars .left) * kernelPoly n r (sliceVars .right) = _
    rw [← show (kernelForm n r .left).physical = _ from kernel_form_eq n r .left,
      ← show (kernelForm n r .right).physical = _ from kernel_form_eq n r .right]
    simp only [Bool.false_eq_true,ite_false,ite_true] at hl hr
    rw [hl,
        hr]
    change _ = gapForm.physical^2 *
      ((diagResidual n r false).physical*(diagResidual n r true).physical)
    rw [gap_physical]
    simp [linearGap,Form.physical,Form.interpret]
    ring
  have hz : (z n).physical = Zpoly m (Dpoly n r) := by
    rw [z,z_physical,kernel_form_eq]; rfl
  have hp : Ppoly m (Qpoly n r) = gapForm.physical^3*(reduced n).physical := by
    rw [hq]; exact reducedP_factor m gapForm (h n)
  have hz' : toGaps (Zpoly m (Dpoly n r)) = (z n).gaps := by
    rw [← hz,Form.toGaps_physical]
  apply mixedDeriv_of_ordered_gap n hn (h n).gaps (reduced n).gaps
  · rw [hroot,hq]
    change (eval₂Hom _ _) _ = _
    rw [map_mul,map_pow]
    change toGaps gapForm.physical ^ 2 * toGaps (h n).physical = _
    rw [Form.toGaps_physical,Form.toGaps_physical,gap_gaps]
  · rw [hroot,hp]
    change (eval₂Hom _ _) _ = _
    rw [map_mul,map_pow]
    change toGaps gapForm.physical ^ 3 * toGaps (reduced n).physical = _
    rw [Form.toGaps_physical,Form.toGaps_physical,gap_gaps]
  · rw [hroot,hz']; exact check_sign_sound _ hf.2
  · rw [hroot,hz']; exact check_sign_sound _ hc

end RefinedBMV.AllNCubicFinite
