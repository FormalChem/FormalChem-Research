module

public import FormalChemResearch.UniversalIonization.HeliumSharp.He3WeightData
public import FormalChemResearch.UniversalIonization.HeliumSharp.He3Moments
public import FormalChemResearch.UniversalIonization.HeliumDianion.HeliumTrial

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.HeliumSharp
open AtomicIonization.HeliumDianion Real
noncomputable section

def radialPotential (r : ℝ) := 1/r-1/Real.sqrt (r^2+2)
def radialWeight (b r : ℝ) := 24*b*(3*r^2+7*b*r+3*b^2)/(r*(4*r^2+5*b*r+4*b^2)^2)

theorem full_radius_weight_enclosure (r b : ℝ) (hr : 0 < r) (hb : 1 ≤ b) (hb' : b ≤ 15/14) :
    (25/6)*radialPotential r < radialWeight b r := by
  let s := Real.sqrt (r^2+2)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s^2 = r^2+2 := Real.sq_sqrt (by positivity)
  have hpot : radialPotential r = 2/(r*(s^2+r*s)) := by
    change 1/r-1/s = _
    field_simp
    linear_combination hs2
  have h := full_radius_weight_numerator r b hr.le hb hb'
  change _ < _*(r^2+2+r*s) at h
  rw [← hs2] at h
  have hb0 : 0 < b := by linarith
  rw [hpot, radialWeight]
  field_simp
  linarith only [h]

theorem radial_bound (r b : ℝ) (hr : 0 < r) (hb : 1 ≤ b) (hb' : b ≤ 15/14) :
    radialPotential r ≤ (6/25)*radialWeight b r := by
  linarith only [full_radius_weight_enclosure r b hr hb hb']

def den (r : ℝ) := 4*r^2+5*r+4
def slope (r : ℝ) := (36*r^2+32*r-16)/(den r)^2

private theorem den_pos (r : ℝ) : 0 < den r := by
  unfold den
  nlinarith [sq_nonneg (8*r+5)]

private theorem mode_deriv : deriv radialMode = slope := by
  funext r
  change deriv (fun x : ℝ => 4*x*(x-1)/(4*x^2+5*x+4)) r = _
  have hd : 4*r^2+5*r+4 ≠ 0 := (den_pos r).ne'
  simp (disch := first | assumption | fun_prop) [deriv_fun_div, deriv_fun_mul, deriv_fun_add,
    deriv_fun_sub, slope, den]
  ring

theorem radial_ode_residual (r : ℝ) (hr : 0 < r) :
    deriv (deriv radialMode) r + radialWeight 1 r * radialMode r = 0 := by
  rw [mode_deriv]
  unfold slope den radialWeight radialMode
  have hd : 4*r^2+5*r+4 ≠ 0 := (den_pos r).ne'
  simp (disch := first | positivity | assumption | fun_prop)
    [deriv_fun_div, deriv_fun_mul, deriv_fun_add, deriv_fun_sub]
  field_simp
  ring

def logConvexNumerator (r : ℝ) :=
  16+72*r+123*r^2+206*r^3+306*r^4+240*r^5+64*r^6

theorem mode_log_argument (r : ℝ) (hr : 0 < r) (h1 : r ≠ 1) :
    (radialMode r-(r-1)*deriv radialMode r)/(r*(r-1)^3) =
      16*(r+1)/(r*(den r)^2) := by
  rw [mode_deriv]
  unfold radialMode slope den
  field_simp [(den_pos r).ne',sub_ne_zero.mpr h1]
  ring

theorem log_convex_numerator (r : ℝ) (hr : 0 < r) :
    (1+2*r)*(den r)^2+2*r^2*(1+r)^2*((8*r+5)^2-8*den r) = logConvexNumerator r ∧
    0 < logConvexNumerator r := by
  unfold den logConvexNumerator
  exact ⟨by ring, by positivity⟩

/-- The log argument with its removable singularity at r=1 filled in. -/
def radialLog (r : ℝ) := Real.log (16*(r+1)/(r*(den r)^2))

theorem radial_log_convex (r : ℝ) (hr : 0 < r) : 0 < deriv (deriv radialLog) r := by
  let f := fun x : ℝ => 1/(x+1) - 1/x - 2*(8*x+5)/(4*x^2+5*x+4)
  have dh (x : ℝ) : HasDerivAt den (8*x+5) x := by
    convert (((((hasDerivAt_id x).pow 2).const_mul 4).add
      ((hasDerivAt_id x).const_mul 5)).add_const 4) using 1
    · funext y; dsimp [den]
    · change 8*x+5 = 4*(2*x^1*1)+5*1
      ring
  have first (x : ℝ) (hx : 0 < x) : deriv radialLog x = f x := by
    have hD := den_pos x
    have hn := ((hasDerivAt_id x).add_const 1).const_mul 16
    have hd := (hasDerivAt_id x).mul ((dh x).pow 2)
    have hq := hn.div hd (show x*(den x)^2 ≠ 0 by positivity)
    have hl := hq.log (show 16*(x+1)/(x*(den x)^2) ≠ 0 by positivity)
    calc
      deriv radialLog x = _ := hl.deriv
      _ = f x := by
        dsimp [f, den] at *
        field_simp
        ring
  have near : deriv radialLog =ᶠ[nhds r] f := by
    filter_upwards [lt_mem_nhds hr] with x hx using first x hx
  rw [near.deriv_eq]
  have hD : 0 < 4*r^2+5*r+4 := den_pos r
  have he : deriv f r = logConvexNumerator r/(r^2*(r+1)^2*(den r)^2) := by
    have hD' := den_pos r
    have h1 := (hasDerivAt_const r (1:ℝ)).div ((hasDerivAt_id r).add_const 1)
      (show r+1 ≠ 0 by positivity)
    have h2 := (hasDerivAt_const r (1:ℝ)).div (hasDerivAt_id r) hr.ne'
    have h3 := ((((hasDerivAt_id r).const_mul 8).add_const 5).const_mul 2).div (dh r) hD'.ne'
    calc
      deriv f r = _ := ((h1.sub h2).sub h3).deriv
      _ = _ := by
        dsimp [den, logConvexNumerator]
        field_simp
        ring
  rw [he]
  exact div_pos (log_convex_numerator r hr).2 (by have := den_pos r; positivity)

theorem exponential_moment_signs : 0 < exponentialMoment 2 ∧ exponentialMoment (15/7) < 0 :=
  ⟨(by norm_num : (0:ℝ) < 1392422495673747/576460752303423488).trans_le moment_two_enclosure.1,
   moment_fifteen_sevenths_enclosure.2.trans_lt (by norm_num)⟩

theorem nonradial_potential (r : ℝ) (hr : 0 < r) : r^2*radialPotential r ≤ 1/2 := by
  let s := Real.sqrt (r^2+2)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have he : s^2 = r^2+2 := Real.sq_sqrt (by positivity)
  have hb : (r-1/2)*s ≤ r^2 := by
    by_cases hh : r ≤ 1/2
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) hs.le).trans (sq_nonneg _)
    apply le_of_sq_le_sq _ (sq_nonneg _)
    rw [mul_pow, he]
    have hq : 0 ≤ r^2-7/4*r+9/8 := by nlinarith [sq_nonneg (8*r-7)]
    nlinarith only [mul_nonneg (show 0 ≤ r-1/2 by linarith) hq]
  change r^2*(1/r-1/s) ≤ _
  field_simp
  linarith only [hb]

theorem odd_correction_bound (r : ℝ) :
    r^2/(20*(Real.sqrt (r^2+2))^3) ≤ 1/28 := by
  let s := Real.sqrt (r^2+2)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have he : s^2 = r^2+2 := Real.sq_sqrt (by positivity)
  have hmin : 7/5 ≤ s := by nlinarith [sq_nonneg r]
  change r^2/(20*s^3) ≤ _
  apply (div_le_iff₀ (by positivity : 0 < 20*s^3)).2
  nlinarith only [mul_le_mul_of_nonneg_right hmin (sq_nonneg s),he]

theorem independent_nonradial_bound :
    (1/2+1/28 : ℝ)/(9/4) = 5/21 ∧ (5/21 : ℝ) < 6/25 := by norm_num

theorem nonradial_weight_bound (r : ℝ) (hr : 0 < r) :
    r^2*(radialPotential r + 1/(20*(Real.sqrt (r^2+2))^3)) ≤ (5/21)*(9/4) := by
  rw [mul_add, mul_one_div]
  linarith only [nonradial_potential r hr, odd_correction_bound r]

theorem theta_admissible :
    (-2-1/2 : ℝ) ≤ -35/16 ∧ (-35/16 : ℝ) < 2*(-1/2) ∧
    (2/3 : ℝ) ≤ ((-1/2)-(-2))/(2*(-1/2)-(-2)-(-35/16)/2) := by norm_num

theorem trace_bound (t : ℝ) (ht : t ≤ 1/16) : 1+((2/3)/(2-2/3))*t ≤ 33/32 := by linarith

theorem gradient_coefficient : (1-4*(6/25)*(33/32):ℝ)/2 = 1/200 := by norm_num

def etaShift : ℝ :=
  (1-2/3)*(-2)+(2-2/3)*(-1/2)+(2/3)*(-35/16)+
    (19/200)*(-2-(-1/2)+(2/3)*(-1/2-(-35/16)/2))

theorem eta_coefficient_lower : etaShift = -9269/3200 ∧
    etaShift-heTrialEnergy = 3744132245069/544681591768960 ∧
    1/200 < etaShift-heTrialEnergy := by
  rw [he_trial_energy_exact]
  norm_num [etaShift]

/-- Scalar part of Liang (7.6), with y the square root of the positive trace. -/
theorem section_seven_scalar (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1/4) :
    13/10+(7/2)*(41/500)+3/4-10/3 +
      Real.sqrt (3/2)*(Real.sqrt (27/32)+Real.sqrt ((3/2)*(2*(13/10)/(5/7)+(13/10-3/4)^2)))*y +
      ((3/4-10/3)/2)*y^2 < -(45/1000) := by
  let a : ℝ := 706017349942155071/576460752303423488
  let b : ℝ := 529513012456616303/576460752303423488
  let c : ℝ := 2803697925967247679/1152921504606846976
  have hA : Real.sqrt (3/2) ≤ a := (Real.sqrt_le_iff).2 (by norm_num [a])
  have hB : Real.sqrt (27/32) ≤ b := (Real.sqrt_le_iff).2 (by norm_num [b])
  have hC : Real.sqrt ((3/2)*(2*(13/10)/(5/7)+(13/10-3/4)^2)) ≤ c :=
    (Real.sqrt_le_iff).2 (by norm_num [c])
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul hA (add_le_add hB hC) (by positivity) (by norm_num [a])) hy
  have hi : 0 ≤ a*(b+c)+(3/4-10/3)/2*(y+1/4) := by dsimp [a,b,c]; linarith
  have endpoint : -(13/10+(7/2)*(41/500)+3/4-10/3+a*(b+c)/4+((3/4-10/3)/2)/16) =
      (17021641132681754982656187912265253097/332306998946228968225951765070086144000 : ℝ) := by
    norm_num [a,b,c]
  nlinarith only [h, endpoint, mul_nonneg (sub_nonneg.mpr hy') hi]

/-- Localizing the normalized state in B(R)^3 gives the displayed norm estimate by CAR and Hardy. -/
theorem dirichlet_ball_coercivity {E q g e R : ℝ} (hf : E+(g+e)/200 ≤ q)
    (hlocal : 1 ≤ (1+4*R^2)*(g+e)) : E+1/(200*(1+4*R^2)) ≤ q := by
  have hp : 0 < 1+4*R^2 := by positivity
  have h := (div_le_iff₀ hp).2 (by linarith only [hlocal] : 1 ≤ (g+e)*(1+4*R^2))
  rw [mul_comm 200, div_mul_eq_div_div]
  linarith only [hf,h]

end
end AtomicIonization.HeliumSharp
