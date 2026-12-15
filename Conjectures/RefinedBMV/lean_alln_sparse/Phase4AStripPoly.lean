import FactoredSeriesSound

namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip
open Polynomial Finset
noncomputable section

/-- Forward differences at integral steps, evaluated exactly on a power. -/
def stepPower (n : ℕ) : ℕ → ℕ → ℤ
  | 0, u => (u:ℤ)^n
  | d+1, u => stepPower n d (u+1) - stepPower n d u

private theorem step_power_cast (n d u : ℕ) :
    (stepPower n d u:ℝ) = (-1:ℝ)^d*finiteDiff d (fun t => t^n) u := by
  induction d generalizing u with
  | zero => simp [stepPower,finiteDiff]
  | succ d ih => simp only [stepPower,Int.cast_sub,ih,finiteDiff,Nat.cast_add_one,pow_succ]; ring

def momentRat (d j u : ℕ) : ℚ :=
  (stepPower (j+d) d u:ℚ) / ((j+d).descFactorial d:ℚ)

private theorem momentRat_cast (d j u : ℕ) :
    (momentRat d j u:ℝ) = cubeMean d (fun t => t^j) u := by
  have h := finiteDiff_moment d j 0 (-1) u
  simp only [neg_one_mul,zero_sub,neg_neg] at h
  have hd : (0:ℝ) < (j+d).descFactorial d := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  rw [momentRat,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,step_power_cast,h]
  rw [div_eq_iff hd.ne']
  have hpow : ((-1:ℝ)^d)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  linear_combination (cubeMean d (fun t => t^j) u * ((j+d).descFactorial d : ℝ)) * hpow

private theorem cubeMean_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hc : ∀ i ∈ s, Continuous (f i)) (d : ℕ) (x : ℝ) :
    cubeMean d (fun t => ∑ i ∈ s, f i t) x = ∑ i ∈ s, cubeMean d (f i) x := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    simp only [cubeMean,ih]
    exact intervalIntegral.integral_finsetSum (fun i hi =>
      (((cubeMean_continuous (hc i hi) d).comp (continuous_const.add continuous_id)).intervalIntegrable ..))

def axisPoly (c : ℚ) (k d u : ℕ) : Polynomial ℚ :=
  let m := k-d
  C ((k.descFactorial d:ℚ)/(k.factorial:ℚ)) *
    ∑ j ∈ range (m+1), C ((m.choose j:ℚ)*c^(m-j)*(-1/22:ℚ)^j*momentRat d j u)*X^j

/-- Executable signed ε coefficient corresponding to one entry of a factor axis. -/
def axisEntry (c : ℚ) (k d u j : ℕ) : ℚ :=
  let m := k-d
  if j ≤ m then
    ((k.descFactorial d:ℚ)/k.factorial) *
      ((Nat.fast_choose m j:ℚ)*c^(m-j)*(-1/22:ℚ)^j*momentRat d j u)
  else 0

theorem axis_poly_coeff (c : ℚ) (k d u j : ℕ) :
    (axisPoly c k d u).coeff j = axisEntry c k d u j := by
  simp only [axisPoly,coeff_C_mul,finsetSum_coeff,coeff_C_mul_X_pow,axisEntry,
    ← Nat.choose_eq_fast_choose]
  by_cases h : j ≤ k-d
  · simp [h,Nat.lt_succ_iff]
  · simp [h,Nat.lt_succ_iff]

theorem axis_poly_eval (c : ℚ) (k d u : ℕ) (e : ℝ) :
    evalRat (axisPoly c k d u) (22*e) = gapMoment k d c e u / k.factorial := by
  let m := k-d
  let a (j : ℕ) := (m.choose j:ℝ)*(c:ℝ)^(m-j)*(-e)^j
  have h (t : ℝ) : ((c:ℝ)-e*t)^m = ∑ j ∈ range (m+1), a j*t^j := by
    rw [show (c:ℝ)-e*t = (-e*t)+c by ring,add_pow]
    apply sum_congr rfl; intro j _
    rw [mul_pow]; dsimp [a]; ring
  have hc (j : ℕ) : Continuous (fun t : ℝ => a j*t^j) := by fun_prop
  have hm := cubeMean_sum (range (m+1)) (fun j t => a j*t^j) (fun j _ => hc j) d u
  simp only [cubeMean_scale] at hm
  change _ = (k.descFactorial d:ℝ)*cubeMean d (fun t => ((c:ℝ)-e*t)^m) u / k.factorial
  rw [funext h,hm]
  have alg (r : ℚ) : algebraMap ℚ ℝ r = (r:ℝ) := rfl
  simp only [axisPoly,evalRat,map_mul,map_sum,map_pow,aeval_C,aeval_X,alg,
    Rat.cast_div,Rat.cast_natCast,Rat.cast_mul,Rat.cast_pow,Rat.cast_neg,Rat.cast_one,
    Rat.cast_ofNat,momentRat_cast]
  rw [show ∀ x y z : ℝ, x*y/z = (x/z)*y by intros; ring]
  congr 1
  apply sum_congr rfl; intro j _
  dsimp [a,m]
  rw [show ∀ (A B T : ℝ), A*T^j*B*(22*e)^j = A*B*(T*(22*e))^j by intros; rw [mul_pow]; ring]
  ring_nf

end
end RefinedBMV.AllNCubic.Interior.Phase4AStrip
