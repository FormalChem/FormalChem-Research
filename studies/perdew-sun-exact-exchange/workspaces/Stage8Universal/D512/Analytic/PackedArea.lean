import Stage8Universal.D512.Analytic.QuinticForm

noncomputable section
namespace Stage8Universal.D512.Candidate
open Stage8Universal.Core Stage8Universal.Bernstein Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 3000

theorem shift (u : ℕ) : ((Nat.shiftLeft u width:ℕ):ℤ) = (u:ℤ)*X := by
  change ((u <<< width:ℕ):ℤ) = _
  rw [X,Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.one_mul,Int.natCast_mul]

theorem tall (u : ℕ) : ((Nat.shiftLeft u (width*63):ℕ):ℤ) = (u:ℤ)*Y := by
  change ((u <<< (width*63):ℕ):ℤ) = _
  rw [Y,Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.one_mul,Nat.mul_comm 63 width,Int.natCast_mul]

theorem line_eq (x j : ℕ) :
    (line x j 63:ℤ) =
      ∑ i ∈ range 63, (read64 x (i+63*j):ℤ)*(62:ℕ).choose i*X^i := by
  have h (n : ℕ) (hn : n ≤ 63) : (line x j n:ℤ) =
      ∑ i ∈ range n, (read64 x (63-n+i+63*j):ℤ)*(62:ℕ).choose (63-n+i)*X^i := by
    induction n with
    | zero => simp [line]
    | succ n ih =>
      rw [line,show Nat.add = (· + ·) by rfl,show Nat.mul = (· * ·) by rfl,Int.natCast_add,
        Int.natCast_mul,shift,ih (by omega),sum_range_succ',sum_mul]
      simp only [pow_zero,mul_one,Nat.add_zero,Laguerre.binom_eq (show 62-n ≤ 62 by omega),
        show 63-n.succ=62-n by omega]
      rw [add_comm]
      refine congrArg (· + _) ?_
      refine sum_congr rfl fun i _ => ?_
      rw [show 62-n+(i+1)=63-n+i by omega,pow_succ,← mul_assoc]
  simpa only [Nat.sub_self,Nat.zero_add] using h 63 le_rfl

theorem area_eq (x : ℕ) :
    (area x 62:ℤ) = ∑ j ∈ range 62, (line x j 63:ℤ)*(61:ℕ).choose j*Y^j := by
  have h (n : ℕ) (hn : n ≤ 62) : (area x n:ℤ) =
      ∑ j ∈ range n, (line x (62-n+j) 63:ℤ)*(61:ℕ).choose (62-n+j)*Y^j := by
    induction n with
    | zero => rw [area,sum_range_zero]; rfl
    | succ n ih =>
      rw [area,show Nat.add = (· + ·) by rfl,show Nat.mul = (· * ·) by rfl,Int.natCast_add,
        Int.natCast_mul,tall,ih (by omega),sum_range_succ',sum_mul]
      simp only [pow_zero,mul_one,Nat.add_zero,Laguerre.binom_eq (show 61-n ≤ 61 by omega),
        show 62-n.succ=61-n by omega]
      rw [add_comm]
      refine congrArg (· + _) ?_
      refine sum_congr rfl fun i _ => ?_
      rw [show 61-n+(i+1)=62-n+i by omega,pow_succ,← mul_assoc]
  simpa only [Nat.sub_self,Nat.zero_add] using h 62 le_rfl

def surfaceInt (a : Table) := blend 62 61 (fun i j => (a i j:ℝ))

theorem packed_surface {x : ℕ} {a : Table} (ha : Bisect.Models x a) :
    Represents 62 61 (area x 62) (2^186)
      (fun r t => surfaceInt a r t + 2^62) := by
  let w := fun i j => (read64 x (i+63*j):ℤ)*(62:ℕ).choose i*(61:ℕ).choose j
  refine ⟨ℕ × ℕ,rect 62 61,Prod.fst,Prod.snd,fun p => w p.1 p.2,?_,?_,?_,?_⟩
  · intro p h
    exact ⟨Nat.le_of_lt_succ (mem_range.mp (mem_product.mp h).1),
      Nat.le_of_lt_succ (mem_range.mp (mem_product.mp h).2)⟩
  · simp only [rect,sum_product]
    apply le_trans (b := ∑ i ∈ range 63, ∑ j ∈ range 62, (2:ℤ)^63*(62:ℕ).choose i*(61:ℕ).choose j)
    · refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      unfold w
      rw [abs_of_nonneg (by positivity),read_eq]
      have h : (Bisect.digit x (i+63*j):ℤ) ≤ (2:ℤ)^63 := by
        exact_mod_cast (ha.1 (i+63*j)).le
      gcongr
    · simp only [← mul_sum,← sum_mul,← Nat.cast_sum, Nat.sum_range_choose]
      norm_num
  · rw [area_eq,rect,sum_product,sum_comm (s := range 63)]
    refine sum_congr rfl fun j _ => ?_
    rw [line_eq,sum_mul,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    unfold w
    ring
  · intro r t
    have he : blend 62 61 (fun i j => (a i j:ℝ)+(2:ℝ)^62) r t = surfaceInt a r t + 2^62 := by
      simp only [surfaceInt,blend,value_add,average_const]
    dsimp only
    rw [← he,blend,expand,rect,sum_product]
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.zero_add,expand,mul_sum,sum_mul]
    refine sum_congr rfl fun j hj => ?_
    dsimp only [w,weight]
    rw [read_eq,ha.2 i (Nat.le_of_lt_succ (mem_range.mp hi)) j
      (Nat.le_of_lt_succ (mem_range.mp hj)),Nat.zero_add,Bisect.offset]
    push_cast
    ring

def signedArea (x : ℕ) := (area x 62:ℤ) - (2:ℤ)^62*E^62*F^61

theorem baseline {x : ℕ} {a : Table} (ha : Bisect.Models x a) :
    Represents 62 61 (signedArea x) (2^187) (surfaceInt a) := by
  have h := ((oneX.pow 62).scale ((2:ℤ)^62)).mul (oneY.pow 61)
  have t := (packed_surface ha).sub h
  simpa only [signedArea,Int.cast_pow,Int.cast_ofNat,one_pow,mul_one,add_sub_cancel_right]
    using t.relax (B := 2^187) (by decide +kernel)

end Stage8Universal.D512.Candidate
