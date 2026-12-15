import FiniteReduction
import BandedArithmetic

set_option autoImplicit false
namespace RefinedBMV.AllNCubicFinite

private theorem tree_rows_eq (s t : ℤ) (l : List Term) (fuel : ℕ) :
    let q := treeRows s t fuel l
    q.2*t^q.1 = (l.map fun e => e.weight*s^e.s*t^e.t).sum := by
  induction fuel generalizing l with
  | zero =>
    simp only [treeRows,pow_zero,mul_one]
    simpa using rows_eq_sum 1 s t l 0 0
  | succ n ih =>
    cases l with
    | nil => simp [treeRows]
    | cons x l =>
      cases l with
      | nil => simp [treeRows]
      | cons y l =>
        let ts := x::y::l
        let k := ts.length/2
        let a := treeRows s t n (ts.take k)
        let b := treeRows s t n (ts.drop k)
        have ha := ih (ts.take k)
        have hb := ih (ts.drop k)
        change a.2*t^a.1 = _ at ha
        change b.2*t^b.1 = _ at hb
        change (a.2*t^(a.1-min a.1 b.1)+b.2*t^(b.1-min a.1 b.1))*t^(min a.1 b.1) = _
        rw [add_mul,mul_assoc,mul_assoc,← pow_add,← pow_add,
          Nat.sub_add_cancel (min_le_left ..),Nat.sub_add_cancel (min_le_right ..),ha,hb,
          ← List.sum_append,← List.map_append,List.take_append_drop]

private theorem tree_eq (a : Form) (s t : ℤ) : a.tree s t = a.val 1 s t := by
  induction a <;> simp_all [Form.tree,Form.val,tree_rows_eq]

private theorem band_digits_eq (w slots : ℕ) (v : ℤ) :
    bandDigits w slots v = signedDigits w slots v := by
  simp [bandDigits,signedDigits,guard,Nat.shiftLeft_eq]

private theorem prod_bands (M a b p : ℤ) :
    productBand false M a b p + M*productBand true M a b p = a*b-p^2 := by
  simp only [productBand,Bool.false_eq_true,ite_false,ite_true]
  linear_combination
    (Int.emod_add_mul_ediv ((a%M)*(b%M)) M) -
    (Int.emod_add_mul_ediv ((p%M)*(p%M)) M) +
    b*(Int.emod_add_mul_ediv a M) +
    (a%M+M*(a/M))*(Int.emod_add_mul_ediv b M) -
    (p+p%M+M*(p/M))*(Int.emod_add_mul_ediv p M)

/-- Reassemble the low and high convolution columns, including the quotient from
the low-by-low products, and transfer their guard checks to the full square. -/
theorem square_sign_of_bands (n : ℕ) (valid : (square n).valid = true)
    (low : bandCheck n false = true) (high : bandCheck n true = true) :
    (square n).checkSign = true := by
  let f := square n
  let w := f.bound.log2+1
  let d := f.deg
  let slots := d*(d+1)+d+1
  let k := bandSlots n
  let M := (2^( (w+1)*k) : ℤ)
  let base : ℤ := 2^(w+1)
  let s := 1+base
  let t := s+base^(d+1)
  let A := (z n).tree s t * (h n).tree s t
  let B := A*(h n).tree s t
  let P := (reduced n).tree s t
  let lo := productBand false M A B P
  let hi := productBand true M A B P
  simp only [bandCheck,band_digits_eq,Nat.shiftLeft_eq,one_mul,Int.natCast_pow,Int.cast_ofNat_Int,
    Bool.false_eq_true,ite_false,ite_true] at low high
  change (decide (lo < M) && signedDigits w k lo) = true at low
  change signedDigits w (slots-k) hi = true at high
  have hl := Bool.and_eq_true_iff.mp low
  have hh := signedDigits_append w k (slots-k) lo hi hl.2 high (of_decide_eq_true hl.1)
  have hk : k ≤ slots := by
    change (d/2+1)*(d+1) ≤ d*(d+1)+d+1
    nlinarith [Nat.mul_le_mul_right (d+1) (Nat.div_le_self d 2)]
  rw [Nat.add_sub_of_le hk] at hh
  change signedDigits w slots (lo+M*hi) = true at hh
  rw [show lo+M*hi = A*B-P^2 from prod_bands ..] at hh
  unfold Form.checkSign
  rw [valid,Bool.true_and]
  change signedDigits w slots (f.fast 1 s t) = true
  rw [Form.fast_eq_val,← tree_eq]
  convert hh using 2
  dsimp [f,square,Form.tree,A,B,P]
  ring

end RefinedBMV.AllNCubicFinite
