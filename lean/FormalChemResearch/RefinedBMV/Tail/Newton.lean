module

public import FormalChemResearch.RefinedBMV.Donor

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Newton
open Real Finset MeasureTheory intervalIntegral
noncomputable section

def J (r : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  exp (r*t) * ∫ u in 0..t, exp (-r*u)*f u

theorem continuous_J (r : ℝ) {f : ℝ → ℝ} (hf : Continuous f) : Continuous (J r f) := by
  have h : Continuous fun u => exp (-r*u)*f u := by fun_prop
  apply Continuous.mul (by fun_prop : Continuous fun t => exp (r*t))
  exact continuous_iff_continuousAt.mpr fun t =>
    (integral_hasDerivAt_right (h.intervalIntegrable 0 t)
      h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).continuousAt

theorem J_nonneg (r : ℝ) {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hf : ∀ u, 0 ≤ u → 0 ≤ f u) :
    0 ≤ J r f t := by
  exact mul_nonneg (exp_pos _).le (intervalIntegral.integral_nonneg ht fun u hu =>
    mul_nonneg (exp_pos _).le (hf u hu.1))

theorem J_exp (r a t : ℝ) :
    exp (a*t) = exp (r*t) + (a-r)*J r (fun u => exp (a*u)) t := by
  have hd (u : ℝ) : HasDerivAt (fun x => exp ((a-r)*x))
      ((a-r)*(exp (-r*u)*exp (a*u))) u := by
    convert ((hasDerivAt_id' u).const_mul (a-r)).exp using 1
    rw [← Real.exp_add,show -r*u+a*u=(a-r)*u by ring]
    ring
  have e := integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun u _ => hd u)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul,mul_zero,Real.exp_zero] at e
  unfold J
  rw [mul_left_comm (a-r),e,mul_sub,← Real.exp_add,show r*t+(a-r)*t=a*t by ring]
  ring

def basis : List ℝ → ℕ → ℝ → ℝ
  | [], _ => fun _ => 0
  | r::_, 0 => fun t => exp (r*t)
  | r::xs, k+1 => J r (basis xs k)

def pivot (a : ℝ) (xs : List ℝ) (k : ℕ) := ((xs.take k).map (a - ·)).prod

theorem continuous_basis (xs : List ℝ) (k : ℕ) : Continuous (basis xs k) := by
  induction xs generalizing k with
  | nil => exact continuous_const
  | cons r xs ih =>
    cases k with
    | zero => simp only [basis]; fun_prop
    | succ k => exact continuous_J r (ih k)

theorem basis_nonneg (xs : List ℝ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ basis xs k t := by
  induction xs generalizing k t with
  | nil => simp [basis]
  | cons r xs ih =>
    cases k with
    | zero => exact (Real.exp_pos _).le
    | succ k => exact J_nonneg r ht fun _ hu => ih k hu

theorem expansion {a : ℝ} {xs : List ℝ} (ha : a ∈ xs) (t : ℝ) :
    exp (a*t) = ∑ i ∈ range xs.length, pivot a xs i * basis xs i t := by
  induction xs generalizing t with
  | nil => simp at ha
  | cons r xs ih =>
    rw [List.length_cons,sum_range_succ']
    simp only [pivot,List.take_succ_cons,List.map_cons,List.prod_cons,basis,List.take_zero,
      List.map_nil,List.prod_nil,one_mul]
    rcases List.mem_cons.mp ha with h|h
    · simp [h]
    rw [J_exp r a t,add_comm]
    congr 1
    unfold J
    conv_lhs => enter [2,2,1,u,2]; dsimp only; rw [ih h u]
    simp only [mul_sum,pivot]
    rw [intervalIntegral.integral_finsetSum]
    · simp only [mul_sum]
      apply sum_congr rfl
      intro i _
      simp_rw [mul_left_comm (exp (-r*_)) (((xs.take i).map (a - ·)).prod),
        intervalIntegral.integral_const_mul]
      ring
    · intro i _
      exact Continuous.intervalIntegrable (by have := continuous_basis xs i; fun_prop) _ _

def cell {ι : Type} (s : Finset ι) (c a b : ι → ℝ) (xs ys : List ℝ) (i j : ℕ) :=
  ∑ z ∈ s, c z * pivot (a z) xs i * pivot (b z) ys j

theorem two_axes {ι : Type} {s : Finset ι} {a b : ι → ℝ} (c : ι → ℝ) {xs ys : List ℝ}
    (ha : ∀ z ∈ s, a z ∈ xs) (hb : ∀ z ∈ s, b z ∈ ys) (t u : ℝ) :
    ∑ z ∈ s, c z * exp (a z*t) * exp (b z*u) =
    ∑ i ∈ range xs.length, ∑ j ∈ range ys.length,
      cell s c a b xs ys i j * basis xs i t * basis ys j u := by
  simp only [cell,sum_mul]
  simp_rw [sum_comm (s := range ys.length) (t := s)]
  rw [sum_comm (s := range xs.length)]
  apply sum_congr rfl
  intro z hz
  rw [expansion (ha z hz),expansion (hb z hz),mul_sum (range xs.length) _ (c z),sum_mul]
  exact sum_congr rfl fun i _ => by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring

theorem regular_J (a d t : ℝ) (hd : 0 < d) (k : ℕ) :
    J a (fun u => regular (a+d) d u k) t = regular a d t (k+1) := by
  let f := fun u => (exp (d*u)-1)/d
  have hf (u : ℝ) : HasDerivAt f (exp (d*u)) u := by
    convert ((((hasDerivAt_id' u).const_mul d).exp.sub_const 1).div_const d) using 1
    field_simp
  have h (u : ℝ) : HasDerivAt (fun v => f v ^ (k+1) / ((k+1).factorial:ℝ))
      (exp (-a*u)*regular (a+d) d u k) u := by
    convert ((hf u).pow (k+1)).div_const ((k+1).factorial:ℝ) using 1
    simp only [regular,f,Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,
      ← mul_div_assoc,← mul_assoc,← exp_add,show -a*u+(a+d)*u=d*u by ring]
    have hk : (0:ℝ) < k+1 := by positivity
    push_cast
    field_simp
  have e := integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun u _ => h u)
    (Continuous.intervalIntegrable (by unfold regular; fun_prop) _ _)
  rw [J,e]
  simp [regular,f,mul_div_assoc]

def progression (a d : ℝ) : ℕ → List ℝ
  | 0 => []
  | n+1 => a :: progression (a+d) d n

theorem regular_basis (a d t : ℝ) (hd : 0 < d) (k : ℕ) (xs : List ℝ) :
    basis (progression a d (k+1) ++ xs) k t = regular a d t k := by
  induction k generalizing t a with
  | zero => simp [progression,basis,regular]
  | succ k ih =>
    rw [progression,List.cons_append,basis,← regular_J a d t hd k]
    exact congrArg (fun f => J a f t) (funext fun u => ih (a+d) u)

end
end FormalChemResearch.RefinedBMV.Newton
