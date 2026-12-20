import BoxFastAxisData
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RefinedBMV.AllNCubic.Interior
open Finset

private theorem step_lower (d n u : ℕ) :
    boxStepPower n (d+1) u = ∑ j ∈ range n, (n.choose j : ℤ)*boxStepPower j d u := by
  induction d generalizing u with
  | zero =>
    simp only [boxStepPower,Nat.cast_add_one,add_pow,sum_range_succ,one_pow,mul_one,
      Nat.choose_self,Nat.cast_zero,zero_add,add_sub_cancel_right,mul_comm]
  | succ d ih =>
    rw [show boxStepPower n (d+1+1) u=boxStepPower n (d+1) (u+1)-boxStepPower n (d+1) u from rfl,
      ih,ih,←sum_sub_distrib]
    apply sum_congr rfl; intro i _
    rw [←mul_sub]; rfl

theorem box_step_power_nonneg (d n u : ℕ) : 0≤boxStepPower n d u := by
  induction d generalizing n u with
  | zero => exact pow_nonneg (Int.natCast_nonneg _) _
  | succ d ih =>
    rw [step_lower]
    exact sum_nonneg fun i _ => mul_nonneg (Int.natCast_nonneg _) (ih ..)

private theorem step_zero (d n u : ℕ) (h : n<d) : boxStepPower n d u=0 := by
  induction d generalizing n u with
  | zero => omega
  | succ d ih =>
    rw [step_lower]
    apply sum_eq_zero
    intro i hi
    rw [ih i u (by have := mem_range.mp hi; omega),mul_zero]

private theorem diff_sum (r b : ℤ) (k d u : ℕ) :
    boxDifferenceWord r b k d u =
      ∑ n ∈ range (k+1), (k.choose n:ℤ)*r^(k-n)*(-3*b)^n*((-1)^d*boxStepPower n d u) := by
  induction d generalizing u with
  | zero =>
    rw [boxDifferenceWord,show r-3*b*(u:ℤ)=(-3*b)*(u:ℤ)+r by ring,add_pow]
    apply sum_congr rfl
    intro i _
    simp only [boxStepPower,pow_zero,one_mul,mul_pow]
    ring
  | succ d ih =>
    rw [boxDifferenceWord,ih,ih,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [boxStepPower,pow_succ]
    ring

private theorem diff_packed (r b : ℤ) (cap k d u D : ℕ) (hk : k≤cap) (hd : k≤D) :
    (cap.factorial:ℤ)*boxDifferenceWord r b k d u =
    boxAxisPack b D (boxAxisInt r cap k d u)*((k.factorial:ℤ)*b^d) := by
  have hf : ((cap.factorial/k.factorial:ℕ):ℤ)*(k.factorial:ℤ)=(cap.factorial:ℤ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial hk)
  rw [diff_sum,boxAxisPack,mul_sum,sum_mul]
  by_cases hdk : d≤k
  · have hs : k+1=d+(k-d+1) := by omega
    rw [hs,sum_range_add]
    have zero : (∑ n ∈ range d, (cap.factorial:ℤ) *
        ((k.choose n:ℤ)*r^(k-n)*(-3*b)^n*((-1)^d*boxStepPower n d u)))=0 := by
      apply sum_eq_zero
      intro i hi; rw [step_zero d i u (mem_range.mp hi)]; ring
    rw [zero,zero_add]
    have ht : D+1=(k-d+1)+(D-(k-d)) := by omega
    conv_rhs => rw [ht,sum_range_add]
    have tail : (∑ j ∈ range (D-(k-d)), boxAxisInt r cap k d u (k-d+1+j)*b^(k-d+1+j)*
        ((k.factorial:ℤ)*b^d))=0 := by
      apply sum_eq_zero; intro j _
      rw [boxAxisInt,if_neg (by omega)]; ring
    rw [tail,add_zero]
    apply sum_congr rfl
    intro j hj
    have hjk := mem_range.mp hj
    have he : j+d≤k := by omega
    have sign : (-1:ℤ)^(d+j)*(-1)^d=(-1)^j := by
      rw [Nat.add_comm d j,pow_add,mul_assoc,←mul_pow]; norm_num
    rw [boxAxisInt,if_pos he,←Nat.choose_eq_fast_choose,show k-(d+j)=k-d-j by omega,
      Nat.add_comm j d,show (-3:ℤ)*b=(-1)*(3*b) by ring,mul_pow,mul_pow,pow_add b]
    rw [←hf]
    linear_combination ((cap.factorial/k.factorial:ℕ):ℤ)*(k.factorial:ℤ)*(k.choose (d+j):ℤ)*
      r^(k-d-j)*3^(d+j)*b^d*b^j*boxStepPower (d+j) d u*sign
  · have z1 : (∑ n ∈ range (k+1), (cap.factorial:ℤ) *
        ((k.choose n:ℤ)*r^(k-n)*(-3*b)^n*((-1)^d*boxStepPower n d u)))=0 := by
      apply sum_eq_zero
      intro i hi; rw [step_zero d i u (by have := mem_range.mp hi; omega)]; ring
    rw [z1,eq_comm]; apply sum_eq_zero
    intro i _; rw [boxAxisInt,if_neg (by omega)]; ring

theorem box_full_integer_axis_word (r b : ℤ) (cap k d u D : ℕ) (hk : k≤cap) (hd : k≤D) (hb : b≠0) :
    boxFullAxisWord r b cap k d u=boxAxisPack b D (boxAxisInt r cap k d u) := by
  rw [boxFullAxisWord,diff_packed r b cap k d u D hk hd,Int.mul_ediv_cancel]
  exact mul_ne_zero (by positivity) (pow_ne_zero _ hb)

theorem box_integer_axis_sign (r : ℤ) (hr : 0≤r) (cap k d u j : ℕ) (_hk : k≤cap) :
    |boxAxisInt r cap k d u j|=boxAxisInt r cap k d u j*(-1)^j := by
  unfold boxAxisInt
  split
  · have hz := box_step_power_nonneg d (j+d) u
    have hn : |(-1:ℤ)^j|=1 := by simp
    have sq : (-1:ℤ)^j*(-1)^j=1 := by rw [←mul_pow]; norm_num
    rw [abs_mul,abs_mul,hn,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    linear_combination -(((cap.factorial/k.factorial:ℕ):ℤ)*(Nat.fast_choose k (j+d):ℤ)*
      r^(k-d-j)*boxStepPower (j+d) d u*3^(j+d))*sq
  · simp

theorem box_integer_axis_mass_le (r : ℤ) (hr : 0≤r) (cap k d u D : ℕ) (hk : k≤cap) :
    boxAxisMass D (boxAxisInt r cap k d u) ≤ boxFullAxisWord r (-1) cap k d u := by
  rw [box_full_integer_axis_word r (-1) cap k d u (max D k) hk (le_max_right ..) (by norm_num)]
  unfold boxAxisMass boxAxisPack
  have h := sum_le_sum_of_subset_of_nonneg
    (f := fun j => |boxAxisInt r cap k d u j|)
    (range_mono (Nat.succ_le_succ (le_max_left D k))) (fun j _ _ => abs_nonneg _)
  simpa only [box_integer_axis_sign r hr cap k d u _ hk] using h

end RefinedBMV.AllNCubic.Interior
