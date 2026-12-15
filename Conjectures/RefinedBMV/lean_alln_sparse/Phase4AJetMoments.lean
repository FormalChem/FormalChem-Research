import Phase4AJetNumbers
import BivariateExpPoly
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Tactic
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip.Jets
open Finset Function
noncomputable section

theorem difference_real (d u : Nat) (f : Nat→Int) (g : ℝ→ℝ) (eq : ∀ j, (f j:ℝ)=g j) :
    (difference d u f:ℝ)=(-1:ℝ)^d*finiteDiff d g u := by
  let h (v : Nat) : ℝ := g v
  have diff (n v : Nat) : ((fwdDiff (1:Nat))^[n] h) v = (-1:ℝ)^n*finiteDiff n g v := by
    induction n generalizing v with
    | zero => simp [finiteDiff,h]
    | succ n ih =>
      simp only [iterate_succ_apply',fwdDiff,ih,finiteDiff,Nat.cast_add_one,pow_succ]
      ring
  rw [← diff,fwdDiff_iter_eq_sum_shift]
  unfold difference
  rw [← List.sum_toFinset _ (List.nodup_range (n:=d+1)),List.toFinset_range]
  push_cast
  simp only [h,eq,← Nat.choose_eq_fast_choose,zsmul_eq_mul,nsmul_eq_mul,mul_one,Int.cast_mul,
    Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,Nat.cast_add]
  norm_cast

def kernelMoment (b : Basis) (i : Nat) : ℝ := cubeMean b.degree (fun t => t^i) b.step

theorem kernelMoment_nonneg (b : Basis) (i : Nat) : 0 ≤ kernelMoment b i := by
  unfold kernelMoment
  rw [← cubeMean_const b.degree 0 (b.step:ℝ)]
  apply cubeMean_mono _ continuous_const (by fun_prop)
  intro x hx
  exact pow_nonneg ((Nat.cast_nonneg _).trans hx.1) _

theorem step_moment (b : Basis) (i : Nat) :
    (difference b.degree b.step (fun u => (u:Int)^(i+b.degree)):ℝ) =
      ((i+b.degree).descFactorial b.degree:ℝ)*kernelMoment b i := by
  rw [difference_real _ _ _ (fun x => x^(i+b.degree)) (by intros; push_cast; rfl)]
  have hf := finiteDiff_moment b.degree i 0 (-1) (b.step:ℝ)
  simp only [neg_one_mul,zero_sub,neg_neg] at hf
  rw [hf]
  have hs : (-1:ℝ)^b.degree*(-1)^b.degree=1 := by rw [←mul_pow]; norm_num
  unfold kernelMoment
  linear_combination ((i+b.degree).descFactorial b.degree:ℝ)*cubeMean b.degree (fun t => t^i) b.step*hs

private theorem mean_sum {ι : Type*} (s : Finset ι) (f : ι→ℝ→ℝ)
    (c : ∀ i∈s, Continuous (f i)) (d : Nat) (x : ℝ) :
    cubeMean d (fun t => ∑ i∈s, f i t) x=∑ i∈s, cubeMean d (f i) x := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    simp only [cubeMean,ih]
    exact intervalIntegral.integral_finsetSum (fun i hi =>
      (((cubeMean_continuous (c i hi) d).comp (continuous_const.add continuous_id)).intervalIntegrable ..))

def normal (peak k : Nat) : ℝ := (2:ℝ)^192*(3/(peak:ℝ))^k
def amplitude (b : Basis) (k peak i : Nat) : ℝ :=
  normal peak k * (k.descFactorial b.degree:ℝ) * ((k-b.degree).choose i:ℝ) *
    ((b.rate:ℝ)/3)^(k-b.degree-i) * (1/22:ℝ)^i * kernelMoment b i

theorem amplitude_nonneg (b : Basis) (k peak i : Nat) : 0 ≤ amplitude b k peak i := by
  unfold amplitude normal
  have := kernelMoment_nonneg b i
  positivity

theorem normalized_axis (b : Basis) (k peak : Nat) (x : ℝ) :
    normal peak k * gapMoment k b.degree ((b.rate:ℝ)/3) (x/22) b.step =
      ∑ i∈range (k-b.degree+1), (-1:ℝ)^i*amplitude b k peak i*x^i := by
  let m := k-b.degree
  let v (i : Nat) := (m.choose i:ℝ)*((b.rate:ℝ)/3)^(m-i)*(-(x/22))^i
  have each (t : ℝ) : ((b.rate:ℝ)/3-(x/22)*t)^m=∑ i∈range (m+1),v i*t^i := by
    rw [show (b.rate:ℝ)/3-(x/22)*t=(-(x/22))*t+(b.rate:ℝ)/3 by ring,add_pow]
    apply sum_congr rfl
    intro i _
    simp only [v,mul_pow]; ring
  have hm := mean_sum (range (m+1)) (fun j t => v j*t^j) (fun i _ => by fun_prop) b.degree (b.step:ℝ)
  simp only [cubeMean_scale] at hm
  unfold gapMoment
  rw [funext each,hm,←mul_assoc,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold amplitude kernelMoment v
  rw [show -(x/22)=(-1:ℝ)*(1/22)*x by ring]
  simp only [mul_pow,m]
  ring

theorem choose_factor (k d j : Nat) :
    k.descFactorial d*(k-d).choose j=k.choose (j+d)*(j+d).descFactorial d := by
  simp only [Nat.descFactorial_eq_factorial_mul_choose]
  have h := Nat.choose_mul (n:=k) (k:=j+d) (s:=d) (by omega)
  simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using congrArg (d.factorial*·) h.symm

end
end RefinedBMV.AllNCubic.Interior.Phase4AStrip.Jets
