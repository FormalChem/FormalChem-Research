module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.SecondPeriod.SlaterTrials

/-- A term C r^k exp(-a r), recorded as (C, k, a). -/
abbrev Primitive := ℚ × ℕ × ℚ

def moment (n : ℕ) (a : ℚ) : ℚ := n.factorial / a^(n+1)

def overlap (left right : List Primitive) (weight : ℕ) : ℚ :=
  (left.flatMap fun (c,i,a) => right.map fun (d,j,b) =>
    c*d*moment (i+j+weight) (a+b)).sum

def derivative (orbital : List Primitive) : List Primitive :=
  orbital.flatMap fun (c,i,a) => [(c*(i+1),i,a),(-c*a,i+1,a)]

def product (left right : List Primitive) : List Primitive :=
  left.flatMap fun (c,i,a) => right.map fun (d,j,b) => (c*d,i+j+2,a+b)

/-- Integrate r^i s^j exp(-a r-b s) over 0 < s < r, by writing r = s+t. -/
def triangular (i j : ℕ) (a b : ℚ) : ℚ :=
  ((List.range (i+1)).map fun k => (i.choose k : ℚ)*moment (i-k) a*moment (j+k) (a+b)).sum

/-- Slater radial integral with kernel r_<^ell / r_>^(ell+1).
    The orbital radial normalization is computed by the same moment formula. -/
def repulsion (left right : List Primitive) (ell : ℕ) (exchange : Bool) : ℚ :=
  let l := if exchange then product left right else product left left
  let r := if exchange then product left right else product right right
  let f := l.flatMap fun (c,i,a) => r.map fun (d,j,b) =>
    c*d*(triangular (i-ell-1) (j+ell) a b + triangular (j-ell-1) (i+ell) b a)
  f.sum / (overlap left left 2 * overlap right right 2)

def oneBody (Z ell : ℕ) (orbital : List Primitive) : ℚ :=
  let du := derivative orbital
  ((overlap du du 0 + (ell*(ell+1) : ℚ) * overlap orbital orbital 0)/2 -
    Z * overlap orbital orbital 1) / overlap orbital orbital 2

def projection (a b : ℚ) : ℚ := 24 * a^3 / (a+b)^4

/-- Single determinant with doubly occupied s orbitals and the p orbitals
    filled with up to three spin-up electrons before spin-down electrons. -/
def slaterEnergy (Z : ℕ) (a b d : ℚ) : ℚ :=
  let s1 : List Primitive := [(1,0,a)]
  let s2 : List Primitive := [(1,1,b),(-projection a b,0,a)]
  let p : List Primitive := [(1,1,d)]
  let J₀ l r := repulsion l r 0 false
  let K₀ l r := repulsion l r 0 true
  let n := Z - 4
  let sameSpin := (min n 3).choose 2 + (n-3).choose 2
  let core := 2*(oneBody Z 0 s1 + oneBody Z 0 s2) + J₀ s1 s1 + J₀ s2 s2 +
    4*J₀ s1 s2 - 2*K₀ s1 s2
  let pCore := oneBody Z 1 p + 2*(J₀ s1 p + J₀ s2 p) -
    (repulsion s1 p 1 true + repulsion s2 p 1 true)/3
  core + n*pCore + (n.choose 2 : ℚ)*J₀ p p - (sameSpin : ℚ)/5 * repulsion p p 2 true

structure Trial where
  s1 : ℚ
  s2 : ℚ
  p : ℚ

def boronTrial : Trial := ⟨47/10,13/10,6/5⟩
def carbonTrial : Trial := ⟨57/10,8/5,8/5⟩
def nitrogenTrial : Trial := ⟨67/10,19/10,19/10⟩
def oxygenTrial : Trial := ⟨77/10,9/4,11/5⟩
def fluorineTrial : Trial := ⟨87/10,13/5,51/20⟩
def neonTrial : Trial := ⟨97/10,29/10,29/10⟩

def Trial.energy (trial : Trial) (Z : ℕ) : ℚ :=
  slaterEnergy Z trial.s1 trial.s2 trial.p

def boronUpper : ℚ := -2449/100
def carbonUpper : ℚ := -1881/50
def nitrogenUpper : ℚ := -2713/50
def oxygenUpper : ℚ := -7453/100
def fluorineUpper : ℚ := -98938119407233/1000000000000
def neonUpper : ℚ := -639/5

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem boron_trial_upper : boronTrial.energy 5 ≤ boronUpper := by decide +kernel
theorem carbon_trial_upper : carbonTrial.energy 6 ≤ carbonUpper := by decide +kernel
theorem nitrogen_trial_upper : nitrogenTrial.energy 7 ≤ nitrogenUpper := by decide +kernel
theorem oxygen_trial_upper : oxygenTrial.energy 8 ≤ oxygenUpper := by decide +kernel
theorem fluorine_trial_upper : fluorineTrial.energy 9 ≤ fluorineUpper := by decide +kernel
theorem neon_trial_upper : neonTrial.energy 10 ≤ neonUpper := by decide +kernel

open MeasureTheory Set

noncomputable def realMoment (n : ℕ) (a : ℝ) : ℝ := n.factorial / a^(n+1)

private theorem radial_integral (n : ℕ) (a : ℝ) (ha : 0 < a) :
    ∫ r : ℝ in Ioi 0, r^n * Real.exp (-(a*r)) = realMoment n a := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (show 0 < (n : ℝ)+1 by positivity) ha
  simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Real.rpow_natCast] at h
  simpa [realMoment, div_pow, div_eq_mul_inv, mul_comm] using h

theorem orthogonality_1s_2s (a b : ℚ) (ha : 0 < a) (hb : 0 < b) :
    ∫ r : ℝ in Ioi 0, r^2 * Real.exp (-((a : ℝ)*r)) *
      (r*Real.exp (-((b : ℝ)*r)) - (projection a b : ℝ)*Real.exp (-((a : ℝ)*r))) = 0 := by
  let A : ℝ := a
  let B : ℝ := b
  have hA : 0 < A := by dsimp [A]; exact_mod_cast ha
  have hB : 0 < B := by dsimp [B]; exact_mod_cast hb
  let c : ℝ := projection a b
  change (∫ r : ℝ in Ioi 0, r^2*Real.exp (-(A*r))*(r*Real.exp (-(B*r))-c*Real.exp (-(A*r)))) = 0
  have he (r : ℝ) : r^2*Real.exp (-(A*r))*(r*Real.exp (-(B*r))-c*Real.exp (-(A*r))) =
      r^3*Real.exp (-((A+B)*r)) - c*(r^2*Real.exp (-((2*A)*r))) := by
    rw [show -((A+B)*r) = -(A*r)+(-(B*r)) by ring,
      show -((2*A)*r) = -(A*r)+(-(A*r)) by ring, Real.exp_add, Real.exp_add]
    ring
  have hi (n : ℕ) (a : ℝ) (ha : 0 < a) :
      IntegrableOn (fun r : ℝ => r^n*Real.exp (-(a*r))) (Ioi 0) :=
    Integrable.of_integral_ne_zero
      ((radial_integral n a ha).trans_ne (show 0 < realMoment n a by unfold realMoment; positivity).ne')
  simp_rw [he]
  rw [integral_sub (hi 3 (A+B) (by positivity)) ((hi 2 (2*A) (by positivity)).const_mul _),
    integral_const_mul, radial_integral 3 (A+B) (by positivity),
    radial_integral 2 (2*A) (by positivity)]
  have hc : c = 24*A^3/(A+B)^4 := by simp [c, projection, A, B]
  rw [hc]
  norm_num [realMoment, Nat.factorial]
  field_simp [show A ≠ 0 by positivity, show A+B ≠ 0 by positivity]
  ring

end AtomicIonization.SecondPeriod.SlaterTrials
