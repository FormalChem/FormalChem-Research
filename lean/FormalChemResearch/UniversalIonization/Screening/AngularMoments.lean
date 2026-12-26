module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Universal

open Polynomial MeasureTheory

noncomputable def rod (l : ℕ) : ℝ[X] := X^l*(1-X)^l

private theorem derivative_factor (p q : ℝ[X]) (l n : ℕ) (h : p^l ∣ q) (hn : n ≤ l) :
    p^(l-n) ∣ derivative^[n] q := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    obtain ⟨g,hg⟩ := ih (by omega)
    have he : l-n = (l-(n+1))+1 := by omega
    rw [Function.iterate_succ_apply',hg,he,derivative_mul,derivative_pow]
    refine ⟨(l-(n+1)+1:ℕ)*derivative p*g + p*derivative g,?_⟩
    simp only [Nat.add_one_sub_one,pow_succ, C_eq_natCast]
    ring

private theorem rod_boundary {l n : ℕ} (hn : n < l) :
    (derivative^[n] (rod l)).eval 0 = 0 ∧ (derivative^[n] (rod l)).eval 1 = 0 := by
  have hp : 0 < l-n := by omega
  obtain ⟨a,ha⟩ := derivative_factor X (rod l) l n (dvd_mul_right _ _) hn.le
  obtain ⟨b,hb⟩ := derivative_factor (1-X) (rod l) l n (dvd_mul_left _ _) hn.le
  constructor
  · rw [ha]
    simp [hp.ne']
  · rw [hb]
    simp [hp.ne']

private theorem polynomial_parts (p q : ℝ[X]) :
    (∫ x in (0:ℝ)..1, p.eval x*q.derivative.eval x) =
    p.eval 1*q.eval 1-p.eval 0*q.eval 0-(∫ x in (0:ℝ)..1,p.derivative.eval x*q.eval x) :=
  intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    p.continuous.continuousOn q.continuous.continuousOn
    (fun x _ => p.hasDerivAt x) (fun x _ => q.hasDerivAt x)
    (p.derivative.continuous.intervalIntegrable _ _) (q.derivative.continuous.intervalIntegrable _ _)

private theorem rod_parts (l n : ℕ) (hn : n ≤ l) (p : ℝ[X]) :
    (∫ x in (0:ℝ)..1, p.eval x*(derivative^[n] (rod l)).eval x) =
    (-1:ℝ)^n * ∫ x in (0:ℝ)..1, (derivative^[n] p).eval x*(rod l).eval x := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    have h := rod_boundary (l := l) (n := n) (by omega)
    rw [Function.iterate_succ_apply' (f := derivative) (x := rod l),polynomial_parts,h.1,h.2]
    rw [ih (by omega),Function.iterate_succ_apply, pow_succ]
    ring

private theorem beta_mass (m l : ℕ) :
    (∫ x in (0:ℝ)..1, x^m*(1-x)^l) =
      (m.factorial:ℝ)*l.factorial/(m+l+1).factorial := by
  have h := Complex.betaIntegral_eq_Gamma_mul_div ((m:ℂ)+1) ((l:ℂ)+1)
    (by simp; positivity) (by simp; positivity)
  rw [Complex.betaIntegral, Complex.Gamma_nat_eq_factorial,Complex.Gamma_nat_eq_factorial,
    show (m:ℂ)+1+((l:ℂ)+1) = ((m+l+1:ℕ):ℂ)+1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial] at h
  simp only [add_sub_cancel_right, Complex.cpow_natCast] at h
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  push_cast
  exact h

/-- P_l(1-2x), in the polar coordinate x on the unit interval. -/
noncomputable def polarLegendre (l : ℕ) (x : ℝ) : ℝ := aeval x (shiftedLegendre l)

def shellMoment (m : ℤ) (l : ℕ) : ℚ :=
  let n := m.natAbs
  if l ≤ n then
    (if m < 0 ∧ l%2 = 1 then -1 else 1) *
      (n.factorial * (n+1).factorial : ℚ) / ((n-l).factorial * (n+l+1).factorial)
  else 0

private theorem legendre_moment_core (m l : ℕ) :
    (∫ x in (0:ℝ)..1, ((m:ℝ)+1)*x^m*polarLegendre l x) =
      if l ≤ m then (-1:ℝ)^l*(m.factorial:ℝ)*(m+1).factorial/
        ((m-l).factorial*(m+l+1).factorial) else 0 := by
  have h := congrArg (Polynomial.map (Int.castRingHom ℝ)) (factorial_mul_shiftedLegendre_eq l)
  simp only [Polynomial.map_mul, Polynomial.map_natCast, ← iterate_derivative_map, Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_sub, Polynomial.map_one] at h
  have hrod (x : ℝ) : (derivative^[l] (rod l)).eval x = (l.factorial:ℝ)*polarLegendre l x := by
    dsimp [rod,polarLegendre]
    rw [← h, eval_mul,eval_natCast,eval_map,aeval_def]
    rfl
  have hh := rod_parts l l le_rfl (X^m)
  simp only [hrod,eval_pow,eval_X] at hh
  have factor (x : ℝ) : x^m*((l.factorial:ℝ)*polarLegendre l x) =
      (l.factorial:ℝ)*(x^m*polarLegendre l x) := by ring
  simp_rw [factor] at hh
  rw [intervalIntegral.integral_const_mul] at hh
  simp_rw [mul_assoc ((m:ℝ)+1)]
  rw [intervalIntegral.integral_const_mul]
  by_cases hle : l ≤ m
  · rw [ite_eq_left hle]
    rw [iterate_derivative_X_pow_eq_C_mul] at hh
    simp only [eval_mul,eval_C,eval_pow,eval_X,rod,eval_sub,eval_one] at hh
    have hr (x : ℝ) : ((m.descFactorial l:ℝ)*x^(m-l))*(x^l*(1-x)^l) =
        (m.descFactorial l:ℝ)*(x^m*(1-x)^l) := by
      calc
        _ = (m.descFactorial l:ℝ)*(x^(m-l)*x^l)*(1-x)^l := by ring
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel hle]; ring
    simp_rw [hr] at hh
    rw [intervalIntegral.integral_const_mul,beta_mass] at hh
    have hd : (m.descFactorial l:ℝ)*(m-l).factorial = m.factorial := by
      rw [mul_comm]
      exact_mod_cast Nat.factorial_mul_descFactorial hle
    have hdc := (eq_div_iff (by positivity : ((m-l).factorial:ℝ) ≠ 0)).2 hd
    have hev : (∫ x in (0:ℝ)..1, x^m*polarLegendre l x) =
        (-1:ℝ)^l*(m.factorial:ℝ)^2/((m-l).factorial*(m+l+1).factorial) := by
      apply mul_left_cancel₀ (by positivity : (l.factorial:ℝ) ≠ 0)
      rw [hh,hdc]
      ring
    rw [hev,Nat.factorial_succ m]
    push_cast
    ring
  · rw [ite_eq_right hle]
    rw [iterate_derivative_eq_zero (p := (X:ℝ[X])^m) (by simp; omega)] at hh
    simp at hh
    rw [hh.resolve_left (Nat.factorial_ne_zero _),mul_zero]

theorem polar_legendre_moment (m l : ℕ) :
    (∫ x in (0:ℝ)..1, ((m:ℝ)+1)*x^m*polarLegendre l x) =
      if l ≤ m then (-1:ℝ)^l*(m.factorial:ℝ)*(m+1).factorial/
        ((m-l).factorial*(m+l+1).factorial) else 0 :=
  legendre_moment_core m l

/-- Polar density of the positive and negative axis branches, in the coordinate
    x = (1 - cos θ)/2. -/
def shellAngularDensity (m : ℤ) (x : ℝ) : ℝ :=
  ((m.natAbs:ℝ)+1) * (if m < 0 then x else 1-x)^m.natAbs

theorem shellMoment_integral (m : ℤ) (l : ℕ) :
    (∫ x in (0:ℝ)..1, shellAngularDensity m x * polarLegendre l x) = (shellMoment m l:ℝ) := by
  let n := m.natAbs
  have base := polar_legendre_moment n l
  have reflect : (∫ x in (0:ℝ)..1, ((n:ℝ)+1)*(1-x)^n*polarLegendre l x) =
      (-1:ℝ)^l * (∫ x in (0:ℝ)..1, ((n:ℝ)+1)*x^n*polarLegendre l x) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ => ((n:ℝ)+1)*(1-x)^n*polarLegendre l x) 1 (a := 0) (b := 1)
    rw [sub_self,sub_zero] at h
    rw [← h,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp
    rw [sub_sub_cancel,show polarLegendre l (1-x) = (-1:ℝ)^l*polarLegendre l x by
      simpa only [polarLegendre,sub_sub_cancel] using shiftedLegendre_eval_symm l (1-x)]
    ring
  have he : l % 2 = 0 ∨ l % 2 = 1 := by omega
  change _ = ((if l ≤ n then _ else 0 : ℚ):ℝ)
  by_cases hm : m < 0
  · simp only [shellAngularDensity,ite_eq_left hm]
    change (∫ x in (0:ℝ)..1, ((n:ℝ)+1)*x^n*polarLegendre l x) = _
    rw [base]
    rcases he with he | he <;> split_ifs <;> simp_all [neg_one_pow_eq_pow_mod_two l] <;> ring
  · simp only [shellAngularDensity,ite_eq_right hm]
    change (∫ x in (0:ℝ)..1, ((n:ℝ)+1)*(1-x)^n*polarLegendre l x) = _
    rw [reflect,base]
    rcases he with he | he <;> split_ifs <;>
      simp_all [neg_one_pow_eq_pow_mod_two l] <;> ring

end AtomicIonization.Universal
