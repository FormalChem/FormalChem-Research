import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealRadialIndex
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.Tactic.LinearCombination

/-!
Reduced hydrogenic radial functions, with measure dr and kinetic coefficient 1/2.
The Darboux polynomial recursion follows the mathematical construction of
FormalChemPDE.OpenR3.HydrogenicShells (Apache-2.0), here at unit nuclear charge.
We work directly on a class closed under subtraction of bound states and inversion
of the raising operator. In particular no support restriction near zero is needed.
-/

namespace W4Ionization.Unconditional
open MeasureTheory Set Filter Polynomial
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 800000

def hydrogenEnergy (n : ℕ) : ℝ := -(1 / (2 * (n : ℝ)^2))

theorem hydrogenEnergy_lt {m n : ℕ} (hm : 0 < m) (h : m < n) :
    hydrogenEnergy m < hydrogenEnergy n := by
  unfold hydrogenEnergy
  exact neg_lt_neg (one_div_lt_one_div_of_lt (by positivity) (by gcongr))

def hydrogenPotential (l : ℕ) (r : ℝ) : ℝ :=
  l * ((l : ℝ) + 1) / (2 * r^2) - 1 / r

def hydrogenDensity (l : ℕ) (u v : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv u r * deriv v r / 2 + hydrogenPotential l r * (u r * v r)

def hydrogenPair (l : ℕ) (u v : ℝ → ℝ) : ℝ := ∫ r in Ioi 0, hydrogenDensity l u v r

def hydrogenForm (l : ℕ) (u : ℝ → ℝ) : ℝ := hydrogenPair l u u

def hydrogenFormComplex (l : ℕ) (u : ℝ → ℂ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), ‖deriv u r‖^2 / 2 + hydrogenPotential l r * ‖u r‖^2

namespace HydrogenRadial

/-! A continuous representative with r f(r) → 0 is square integrable on the half-line. -/

private structure Decay (u : ℝ → ℝ) : Prop where
  cont : Continuous u
  tail : Tendsto (fun r => r * u r) atTop (𝓝 0)

variable {u v : ℝ → ℝ}

private theorem Decay.zero (hu : Decay u) : Tendsto u atTop (𝓝 0) := by
  have h := hu.tail.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  field_simp

private theorem Decay.scale (hu : Decay u) (c : ℝ) : Decay (fun r => c * u r) := by
  refine ⟨continuous_const.mul hu.cont, ?_⟩
  simpa only [mul_zero, mul_left_comm c] using hu.tail.const_mul c

private theorem Decay.sub (hu : Decay u) (hv : Decay v) : Decay (fun r => u r - v r) := by
  refine ⟨hu.cont.sub hv.cont, ?_⟩
  simpa only [mul_sub, sub_zero] using hu.tail.sub hv.tail

private theorem Decay.prod (hu : Decay u) (hv : Decay v) :
    IntegrableOn (fun r => u r * v r) (Ioi 0) := by
  have h := (hu.zero.mul hv.zero).add (hu.tail.mul hv.tail)
  simp only [zero_mul, add_zero] at h
  refine IntegrableOn.mono_set (t := Ici (0 : ℝ)) ?_ Ioi_subset_Ici_self
  refine ((hu.cont.mul hv.cont).continuousOn.locallyIntegrableOn measurableSet_Ici).integrableOn_of_isBigO_atTop
    ?_ (show IntegrableAtFilter (fun x : ℝ => (1+x^2)⁻¹) atTop volume from
      ⟨univ, univ_mem, integrable_inv_one_add_sq.integrableOn⟩)
  refine Asymptotics.isBigO_of_div_tendsto_nhds
    (Eventually.of_forall fun x hx => False.elim ((show (1+x^2)⁻¹ ≠ 0 by positivity) hx)) 0 ?_
  apply h.congr
  intro r
  simp only [Pi.div_apply, Pi.mul_apply, div_inv_eq_mul]
  ring

/-- The inverse ladder operation needs only one derivative, including at the origin. -/
private structure Profile (u : ℝ → ℝ) : Prop where
  val : Decay u
  grad : Decay (deriv u)
  diff : Differentiable ℝ u
  origin : u 0 = 0

private theorem of_test (u : RadialTestReal) : Profile u.val := by
  obtain ⟨hs, hc, hz⟩ := u.property
  have h {f : ℝ → ℝ} (hf : Continuous f) (hk : HasCompactSupport f) : Decay f := by
    obtain ⟨b, hb⟩ := hk.isCompact.bddAbove
    refine ⟨hf, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_gt_atTop b] with r hr
    rw [image_eq_zero_of_notMem_tsupport (show r ∉ tsupport f from fun ht =>
      hr.not_ge (hb ht)), mul_zero]
  exact ⟨h hs.continuous hc, h (hs.continuous_deriv (by simp)) hc.deriv,
    hs.differentiable (by simp), hz⟩

private theorem Decay.quot (hu : Decay u) (hd : DifferentiableAt ℝ u 0) (hz : u 0 = 0) :
    Decay (dslope u 0) := by
  refine ⟨continuousOn_univ.mp ((continuousOn_dslope univ_mem).mpr
    ⟨hu.cont.continuousOn, hd⟩), hu.zero.congr fun r => ?_⟩
  simpa [hz] using (sub_smul_dslope u 0 r).symm

private theorem Profile.quot (hu : Profile u) : Decay (dslope u 0) :=
  hu.val.quot (hu.diff 0) hu.origin

private theorem Profile.quot_eq (hu : Profile u) {r : ℝ} (hr : r ≠ 0) :
    dslope u 0 r = u r / r := by
  simp [dslope_of_ne _ hr, slope_def_module, hu.origin, div_eq_mul_inv, mul_comm]

private theorem Profile.scale (hu : Profile u) (c : ℝ) : Profile (fun r => c * u r) := by
  refine ⟨hu.val.scale c, ?_, hu.diff.const_mul _, by simp [hu.origin]⟩
  rw [show deriv (fun r => c * u r) = _ from funext fun r =>
    ((hu.diff r).hasDerivAt.const_mul c).deriv]
  exact hu.grad.scale c

private theorem Profile.sub (hu : Profile u) (hv : Profile v) :
    Profile (fun r => u r - v r) := by
  refine ⟨hu.val.sub hv.val, ?_, hu.diff.sub hv.diff, by simp [hu.origin,hv.origin]⟩
  rw [show deriv (fun r => u r - v r) = _ from funext fun r =>
    ((hu.diff r).hasDerivAt.sub (hv.diff r).hasDerivAt).deriv]
  exact hu.grad.sub hv.grad

private theorem Profile.density (hu : Profile u) (hv : Profile v) (l : ℕ) :
    IntegrableOn (hydrogenDensity l u v) (Ioi 0) := by
  have h := ((hu.grad.prod hv.grad).div_const 2).add
    (((hu.quot.prod hv.quot).const_mul ((l:ℝ)*(l+1)/2)).sub (hu.quot.prod hv.val))
  refine IntegrableOn.congr_fun h ?_ measurableSet_Ioi
  intro r hr
  change 0 < r at hr
  simp only [hydrogenDensity, hydrogenPotential, Pi.add_apply, Pi.sub_apply,
    hu.quot_eq hr.ne', hv.quot_eq hr.ne']
  field_simp

private theorem flux {F f g : ℝ → ℝ} (hc : Continuous F) (hz : F 0 = 0)
    (ht : Tendsto F atTop (𝓝 0)) (hi : IntegrableOn f (Ioi 0)) (hj : IntegrableOn g (Ioi 0))
    (hd : ∀ r : ℝ, 0 < r → HasDerivAt F (f r - g r) r) :
    (∫ r in Ioi 0, f r) = ∫ r in Ioi 0, g r := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (f' := fun r => f r - g r)
    hc.continuousAt.continuousWithinAt hd
    (hi.sub hj) ht
  rw [integral_sub hi hj, hz, sub_zero] at h
  exact sub_eq_zero.mp h

/-- The unscaled first-order operator is d/dr + W. -/
def W (l : ℕ) (r : ℝ) : ℝ := 1 / ((l:ℝ)+1) - ((l:ℝ)+1) / r

private theorem W_deriv (l : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (W l) (((l:ℝ)+1) / r^2) r := by
  convert! (((hasDerivAt_const r ((l:ℝ)+1)).div (hasDerivAt_id' r) hr).const_sub
    (1 / ((l:ℝ)+1))) using 1
  ring

private theorem riccati (l : ℕ) {r : ℝ} (hr : r ≠ 0) :
    W l r ^ 2 - ((l:ℝ)+1) / r^2 = 2*(hydrogenPotential l r - hydrogenEnergy (l+1)) ∧
    W l r ^ 2 + ((l:ℝ)+1) / r^2 = 2*(hydrogenPotential (l+1) r - hydrogenEnergy (l+1)) := by
  unfold W hydrogenPotential hydrogenEnergy
  push_cast
  constructor <;> field_simp <;> ring

private def part (l : ℕ) (u : ℝ → ℝ) (r : ℝ) :=
  (1 / ((l:ℝ)+1))*u r - ((l:ℝ)+1)*dslope u 0 r

private theorem Profile.part_decay (hu : Profile u) (l : ℕ) : Decay (part l u) :=
  (hu.val.scale _).sub (hu.quot.scale _)

private theorem Profile.part_eq (hu : Profile u) (l : ℕ) {r : ℝ} (hr : r ≠ 0) :
    part l u r = W l r * u r := by
  rw [part, hu.quot_eq hr, W]
  ring

private def ladder (s : ℝ) (l : ℕ) (u : ℝ → ℝ) (r : ℝ) := part l u r - (-s)*deriv u r

private theorem Profile.ladder_decay (hu : Profile u) (s : ℝ) (l : ℕ) :
    Decay (ladder s l u) := (hu.part_decay l).sub (hu.grad.scale _)

private theorem Profile.ladder_eq (hu : Profile u) (s : ℝ) (l : ℕ) {r : ℝ} (hr : r ≠ 0) :
    ladder s l u r = W l r * u r + s * deriv u r := by
  rw [ladder, hu.part_eq l hr]
  ring


private theorem factor (hu : Profile u) (l k : ℕ) (s : ℝ) (hs : s^2 = 1)
    (he : ∀ r : ℝ, 0 < r → W l r ^ 2 - s * (((l:ℝ)+1) / r^2) =
      2 * (hydrogenPotential k r - hydrogenEnergy (l+1))) :
    (∫ r in Ioi 0, ladder s l u r * ladder s l u r) =
      2 * (hydrogenForm k u - hydrogenEnergy (l+1) * ∫ r in Ioi 0, u r * u r) := by
  have hL := hu.ladder_decay s l
  have hp := hu.part_decay l
  let F := fun r => s * part l u r * u r
  have hz : F 0 = 0 := by simp [F,hu.origin]
  have ht : Tendsto F atTop (𝓝 0) := by
    simpa only [F,mul_zero] using (hp.zero.const_mul s).mul hu.val.zero
  unfold hydrogenForm hydrogenPair
  rw [← integral_const_mul, ← integral_sub (hu.density hu k)
    ((hu.val.prod hu.val).const_mul _), ← integral_const_mul]
  refine flux (F := F) ((continuous_const.mul hp.cont).mul hu.val.cont) hz ht
    (hL.prod hL) (((hu.density hu k).sub ((hu.val.prod hu.val).const_mul _)).const_mul _) ?_
  intro r hr
  have hd := (hu.diff r).hasDerivAt
  have hF : F =ᶠ[𝓝 r] fun t => s * (W l t * u t) * u t := by
    filter_upwards [eventually_gt_nhds hr] with t ht
    simp only [F, hu.part_eq l ht.ne']
  apply HasDerivAt.congr_of_eventuallyEq _ hF
  convert! ((((W_deriv l hr.ne').mul hd).const_mul s).mul hd) using 1
  simp only [hydrogenDensity, hu.ladder_eq s l hr.ne', Pi.mul_apply]
  linear_combination (u r)^2 * he r hr + (deriv u r)^2 * hs

private theorem forward (hu : Profile u) (l : ℕ) :
    (∫ r in Ioi 0, ladder 1 l u r * ladder 1 l u r) =
      2 * (hydrogenForm l u - hydrogenEnergy (l+1) * ∫ r in Ioi 0, u r * u r) :=
  factor hu l l 1 (by norm_num) (fun _ hr => by simpa using (riccati l hr.ne').1)

private theorem backward (hu : Profile u) (l : ℕ) :
    (∫ r in Ioi 0, ladder (-1) l u r * ladder (-1) l u r) =
      2 * (hydrogenForm (l+1) u - hydrogenEnergy (l+1) * ∫ r in Ioi 0, u r * u r) :=
  factor hu l (l+1) (-1) (by norm_num) (fun _ hr => by simpa using (riccati l hr.ne').2)

private theorem adjoint {l : ℕ} {w : ℝ → ℝ} (hu : Profile u) (hw : Profile w)
    (hv : Profile v) (h : ∀ r : ℝ, 0 < r → deriv w r = W l r * w r - v r) :
    (∫ r in Ioi 0, ladder 1 l u r * w r) = ∫ r in Ioi 0, u r * v r := by
  apply flux (F := fun r => u r * w r) (hu.val.cont.mul hw.val.cont) (by simp [hu.origin])
    (by simpa using hu.val.zero.mul hw.val.zero) ((hu.ladder_decay 1 l).prod hw.val)
    (hu.val.prod hv.val)
  intro r hr
  convert! (hu.diff r).hasDerivAt.mul (hw.diff r).hasDerivAt using 1
  rw [hu.ladder_eq 1 l hr.ne', h r hr]
  ring

/-- Differential equation written for the reduced function on (0,∞). -/
def Solves (l : ℕ) (E : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → HasDerivAt (deriv u) (2 * (hydrogenPotential l r - E) * u r) r

private theorem weak {l : ℕ} {E : ℝ} (hu : Profile u) (hv : Profile v) (he : Solves l E u) :
    hydrogenPair l u v = E * ∫ r in Ioi 0, u r * v r := by
  unfold hydrogenPair
  rw [← integral_const_mul]
  apply flux ((hu.grad.cont.mul hv.val.cont).div_const 2) (by simp [hv.origin])
    (by simpa using (hu.grad.zero.mul hv.val.zero).div_const 2) (hu.density hv l)
    ((hu.val.prod hv.val).const_mul E)
  intro r hr
  convert! ((he r hr).mul (hv.diff r).hasDerivAt).div_const 2 using 1
  unfold hydrogenDensity
  ring


/-! The degree parameter counts applications of -d/dr + W, starting at l = n-1. -/

def rate (n : ℕ) : ℝ := 1 / (n:ℝ)

private theorem rate_pos {n : ℕ} (hn : 0 < n) : 0 < rate n := by
  unfold rate
  positivity

def poly (n l : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | d + 1 =>
    let p := poly n (l+1) d
    (C (rate n + rate (l+1)) * X - C (2*(l:ℝ)+3)) * p - X * derivative p

def raw (n l d : ℕ) (r : ℝ) : ℝ :=
  r^(l+1) * (poly n l d).eval r * Real.exp (-rate n * r)

private theorem poly_nonzero (n l d : ℕ) : poly n l d ≠ 0 := by
  suffices (poly n l d).eval 0 ≠ 0 from fun h => this (by rw [h,eval_zero])
  induction d generalizing l with
  | zero => simp [poly]
  | succ d ih =>
    simp only [poly,eval_sub,eval_mul,eval_C,eval_X,mul_zero,zero_mul,zero_sub,sub_zero]
    exact mul_ne_zero (neg_ne_zero.mpr (by positivity)) (ih (l+1))

private theorem poly_decay {b : ℝ} (hb : 0 < b) (p : ℝ[X]) :
    Decay (fun r => p.eval r * Real.exp (-b*r)) := by
  refine ⟨by fun_prop, ?_⟩
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add,add_mul,mul_add]
    simpa only [add_zero] using hp.add hq
  | monomial k c =>
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(k+1)) b hb).const_mul c
    rw [mul_zero] at h
    apply h.congr
    intro x
    rw [Real.rpow_natCast, pow_succ,eval_monomial]
    ring

private theorem raw_deriv (n l d : ℕ) (r : ℝ) :
    HasDerivAt (raw n l d)
      ((((l:ℝ)+1) * r^l * (poly n l d).eval r +
        r^(l+1) * (derivative (poly n l d)).eval r) * Real.exp (-rate n * r) -
        rate n * raw n l d r) r := by
  convert! (((hasDerivAt_id' r).pow (l+1)).mul ((poly n l d).hasDerivAt r)).mul
    ((hasDerivAt_id' r).const_mul (-rate n)).exp using 1
  simp only [raw, Pi.mul_apply, Pi.pow_apply, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  ring

private theorem raw_profile {n : ℕ} (hn : 0 < n) (l d : ℕ) : Profile (raw n l d) := by
  have h := poly_decay (rate_pos hn) (X^(l+1) * poly n l d)
  simp only [eval_mul,eval_pow,eval_X] at h
  refine ⟨h, ?_, fun r => (raw_deriv n l d r).differentiableAt, by simp [raw]⟩
  have h' := poly_decay (rate_pos hn)
    (C ((l:ℝ)+1) * X^l * poly n l d + X^(l+1) * derivative (poly n l d))
  simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X] at h'
  rw [show deriv (raw n l d) = _ from funext fun r => (raw_deriv n l d r).deriv]
  exact h'.sub (h.scale _)

private theorem raw_pos {n : ℕ} (hn : 0 < n) (l d : ℕ) :
    0 < ∫ r in Ioi 0, raw n l d r * raw n l d r := by
  have hf := (raw_profile hn l d).val
  have hnn : (0 : ℝ → ℝ) ≤ fun r => raw n l d r * raw n l d r :=
    fun r => mul_self_nonneg _
  refine lt_of_le_of_ne (integral_nonneg hnn) fun hz => ?_
  have hae := (integral_eq_zero_iff_of_nonneg hnn (hf.prod hf)).mp hz.symm
  have he := Measure.eqOn_open_of_ae_eq hae isOpen_Ioi
    (hf.cont.mul hf.cont).continuousOn continuousOn_const
  apply poly_nonzero n l d
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Ioi_infinite (0:ℝ)).mono ?_
  intro r hr
  have hr' : 0 < r := hr
  have h : raw n l d r * raw n l d r = 0 := he hr
  simpa [raw,hr'.ne'] using (mul_self_eq_zero.mp h)

private theorem raw_step (n l d : ℕ) {r : ℝ} (hr : 0 < r) :
    raw n l (d+1) r = W l r * raw n (l+1) d r - deriv (raw n (l+1) d) r := by
  rw [(raw_deriv ..).deriv]
  simp only [raw,poly,eval_sub,eval_mul,eval_C,eval_X, W,rate,Nat.cast_add,
    Nat.cast_one,pow_succ]
  field_simp
  ring

private theorem ground_deriv (l : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (raw (l+1) l 0) (-(W l r * raw (l+1) l 0 r)) r := by
  convert! raw_deriv (l+1) l 0 r using 1
  simp only [raw,poly,eval_one,derivative_one,eval_zero,W,rate,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp
  ring

private theorem intertwine {l : ℕ} {E : ℝ} (hv : Profile v) (he : Solves (l+1) E v)
    (h : ∀ r : ℝ, 0 < r → u r = W l r * v r - deriv v r) {r : ℝ} (hr : 0 < r) :
    HasDerivAt u (2 * (E - hydrogenEnergy (l+1)) * v r - W l r * u r) r := by
  have heq : u =ᶠ[𝓝 r] W l * v - deriv v :=
    (eventually_gt_nhds hr).mono fun _ hx => h _ hx
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  convert! ((W_deriv l hr.ne').mul (hv.diff r).hasDerivAt).sub (he r hr) using 1
  rw [h r hr]
  linear_combination -(v r) * (riccati l hr.ne').2

private theorem raw_solves {n l d : ℕ} (hn : n = l+d+1) :
    Solves l (hydrogenEnergy n) (raw n l d) := by
  induction d generalizing l with
  | zero =>
    subst n
    rw [Nat.add_zero]
    intro r hr
    let f := raw (l+1) l 0
    have he : deriv f =ᶠ[𝓝 r] fun t => -(W l t * f t) :=
      (eventually_gt_nhds hr).mono fun _ ht => (ground_deriv l ht.ne').deriv
    apply HasDerivAt.congr_of_eventuallyEq _ he
    convert! ((W_deriv l hr.ne').mul (ground_deriv l hr.ne')).neg using 1
    linear_combination -(raw (l+1) l 0 r) * (riccati l hr.ne').1
  | succ d ih =>
    have hv := raw_profile (n := n) (by omega) (l+1) d
    have hd := fun {r : ℝ} (hr : 0 < r) =>
      intertwine hv (ih (l := l+1) (by omega)) (fun _ hx => raw_step n l d hx) hr
    intro r hr
    let c := 2 * (hydrogenEnergy n - hydrogenEnergy (l+1))
    have he : deriv (raw n l (d+1)) =ᶠ[𝓝 r]
        fun t => c * raw n (l+1) d t - W l t * raw n l (d+1) t :=
      (eventually_gt_nhds hr).mono fun _ ht => (hd ht).deriv
    apply HasDerivAt.congr_of_eventuallyEq _ he
    convert! (((hv.diff r).hasDerivAt.const_mul c).sub
      ((W_deriv l hr.ne').mul (hd hr))) using 1
    unfold c
    linear_combination -(raw n l (d+1) r) * (riccati l hr.ne').1 -
      2 * (hydrogenEnergy n - hydrogenEnergy (l+1)) * raw_step n l d hr

def scale (n l : ℕ) : ℝ :=
  (Real.sqrt (∫ r in Ioi 0, raw n l (n-l-1) r * raw n l (n-l-1) r))⁻¹

private theorem scale_pos {n : ℕ} (hn : 0 < n) (l : ℕ) : 0 < scale n l :=
  inv_pos.mpr (Real.sqrt_pos.2 (raw_pos hn _ _))

end HydrogenRadial

open HydrogenRadial

/-- Normalized reduced function φ, so that the radial coefficient in three
dimensions is φ(r)/r for positive r. The quantum numbers satisfy l < n. -/
def hydrogenRadial (n l : ℕ) (r : ℝ) : ℝ := scale n l * raw n l (n-l-1) r

variable {l n m M : ℕ}

private theorem state_profile (hn : l < n) : Profile (hydrogenRadial n l) :=
  (raw_profile (n := n) (by omega) l (n-l-1)).scale _

theorem hydrogenRadial_smooth (n l : ℕ) : ContDiff ℝ ∞ (hydrogenRadial n l) := by
  have hp (p : ℝ[X]) : ContDiff ℝ ∞ (fun r : ℝ => p.eval r) := by
    induction p using Polynomial.induction_on' with
    | add p q h₁ h₂ =>
      simp only [eval_add]
      exact h₁.add h₂
    | monomial k c =>
      simp only [eval_monomial]
      fun_prop
  have h := hp (poly n l (n-l-1))
  unfold hydrogenRadial raw
  fun_prop

theorem hydrogenRadial_continuous (hn : l < n) : Continuous (hydrogenRadial n l) :=
  (state_profile hn).val.cont

theorem hydrogenRadial_zero (n l : ℕ) : hydrogenRadial n l 0 = 0 := by
  simp [hydrogenRadial,raw]

theorem hydrogenRadial_memLp (hn : l < n) :
    MemLp (hydrogenRadial n l) 2 (volume.restrict (Ioi 0)) := by
  have h := (state_profile hn).val
  rw [memLp_two_iff_integrable_sq h.cont.aestronglyMeasurable]
  simp only [sq]
  exact h.prod h

theorem hydrogenRadial_solves (hn : l < n) :
    Solves l (hydrogenEnergy n) (hydrogenRadial n l) := by
  have h := raw_profile (n := n) (by omega) l (n-l-1)
  have he := raw_solves (by omega : n = l+(n-l-1)+1)
  intro r hr
  have hd : deriv (hydrogenRadial n l) = fun t => scale n l * deriv (raw n l (n-l-1)) t :=
    funext fun t => ((h.diff t).hasDerivAt.const_mul (scale n l)).deriv
  rw [hd]
  convert! (he r hr).const_mul (scale n l) using 1
  unfold hydrogenRadial
  ring


private theorem hydrogenPair_symm (l : ℕ) (u v : ℝ → ℝ) :
    hydrogenPair l u v = hydrogenPair l v u := by
  unfold hydrogenPair
  apply integral_congr_ae
  filter_upwards with r
  unfold hydrogenDensity
  ring

theorem hydrogenRadial_orthonormal (hn : l < n) (hm : l < m) :
    (∫ r in Ioi 0, hydrogenRadial n l r * hydrogenRadial m l r) =
      if n = m then 1 else 0 := by
  split
  · rename_i h
    subst m
    have h := raw_pos (n := n) (by omega) l (n-l-1)
    simp_rw [hydrogenRadial, mul_mul_mul_comm (scale n l) _ (scale n l)]
    rw [integral_const_mul, scale, ← sq, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']
  · rename_i h
    have hne : hydrogenEnergy n ≠ hydrogenEnergy m := by
      rcases lt_or_gt_of_ne h with h|h
      · exact (hydrogenEnergy_lt (by omega) h).ne
      · exact (hydrogenEnergy_lt (by omega) h).ne'
    have eq := hydrogenPair_symm l (hydrogenRadial n l) (hydrogenRadial m l)
    rw [weak (state_profile hn) (state_profile hm) (hydrogenRadial_solves hn),
      weak (state_profile hm) (state_profile hn) (hydrogenRadial_solves hm)] at eq
    simp_rw [mul_comm (hydrogenRadial m l _) (hydrogenRadial n l _)] at eq
    exact (mul_eq_zero.mp (by rw [sub_mul,eq,sub_self] :
      (hydrogenEnergy n - hydrogenEnergy m) * (∫ r in Ioi 0,
        hydrogenRadial n l r * hydrogenRadial m l r) = 0)).resolve_left (sub_ne_zero.mpr hne)

theorem hydrogenRadial_pair (hn : l < n) (u : RadialTestReal) :
    hydrogenPair l (hydrogenRadial n l) u.val =
      hydrogenEnergy n * ∫ r in Ioi 0, hydrogenRadial n l r * u.val r :=
  weak (state_profile hn) (of_test u) (hydrogenRadial_solves hn)

theorem hydrogenRadial_form (hn : l < n) :
    hydrogenForm l (hydrogenRadial n l) = hydrogenEnergy n := by
  rw [hydrogenForm, weak (state_profile hn) (state_profile hn) (hydrogenRadial_solves hn),
    hydrogenRadial_orthonormal hn hn]
  simp

theorem hydrogenDensity_integrableOn (l : ℕ) (u v : RadialTestReal) :
    IntegrableOn (hydrogenDensity l u.val v.val) (Ioi 0) :=
  (of_test u).density (of_test v) l

/-- Factorization of h_l with the factor 1/√2 pulled outside the square. -/
theorem hydrogenForm_factorization (l : ℕ) (u : RadialTestReal) :
    hydrogenForm l u.val = hydrogenEnergy (l+1) * (∫ r in Ioi 0, u.val r ^ 2) +
      (∫ r in Ioi 0, (deriv u.val r + W l r * u.val r)^2) / 2 := by
  have h := forward (of_test u) l
  have he : (∫ r in Ioi 0, (deriv u.val r + W l r * u.val r)^2) =
      ∫ r in Ioi 0, ladder 1 l u.val r * ladder 1 l u.val r := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [(of_test u).ladder_eq 1 l (ne_of_gt hr)]
    ring
  rw [he,h]
  simp_rw [sq]
  ring


namespace HydrogenRadial

variable {u w : ℝ → ℝ}

/-!
Let F be the positive lowest state and P the primitive of F u based at zero.
If u is orthogonal to F then P vanishes at both ends. The quotients P/(r F)
at zero and P/(F/r) at infinity give the endpoint estimates for w = -P/F.
-/

private theorem inverse_origin {P F : ℝ → ℝ} (hu : Profile u) (hP : P 0 = 0)
    (hd : ∀ r, HasDerivAt P (F r * u r) r) (hF : Continuous F)
    (hn : ∀ r, r ≠ 0 → F r ≠ 0)
    (he : ∀ r, r ≠ 0 → HasDerivAt F (-(W l r * F r)) r) :
    HasDerivAt (fun r => -(P r / F r)) 0 0 := by
  let a := fun r : ℝ => (l:ℝ)+2 - r / ((l:ℝ)+1)
  have ha : Tendsto a (𝓝[≠] 0) (𝓝 ((l:ℝ)+2)) := by
    have hc : Continuous a := by unfold a; fun_prop
    simpa [a] using hc.continuousWithinAt (x := 0) (s := {0}ᶜ) |>.tendsto
  have ha0 : (l:ℝ)+2 ≠ 0 := by positivity
  have hx : ∀ᶠ r in 𝓝[≠] (0:ℝ), r ≠ 0 := self_mem_nhdsWithin
  have hG : ∀ᶠ r in 𝓝[≠] (0:ℝ),
      HasDerivAt (fun x => x * F x) (F r * a r) r := by
    filter_upwards [hx] with r hr
    convert! (hasDerivAt_id' r).mul (he r hr) using 1
    unfold a W
    field_simp
    ring
  have hf : Tendsto P (𝓝[≠] 0) (𝓝 0) := by
    simpa only [hP] using
      (hd 0).continuousAt.continuousWithinAt (s := {(0:ℝ)}ᶜ) |>.tendsto
  have hg : Tendsto (fun r => r * F r) (𝓝[≠] 0) (𝓝 0) := by
    have h : Continuous (fun r => r * F r) := continuous_id.mul hF
    simpa only [zero_mul] using
      h.continuousWithinAt (x := 0) (s := {(0:ℝ)}ᶜ) |>.tendsto
  have hu0 : Tendsto u (𝓝[≠] 0) (𝓝 0) := by
    simpa only [hu.origin] using
      hu.val.cont.continuousWithinAt (x := 0) (s := {(0:ℝ)}ᶜ) |>.tendsto
  have hr : Tendsto (fun r => F r * u r / (F r * a r)) (𝓝[≠] 0) (𝓝 0) := by
    have hh := hu0.div ha ha0
    rw [zero_div] at hh
    refine hh.congr' ?_
    filter_upwards [hx] with r hr
    rw [Pi.div_apply,mul_div_mul_left _ _ (hn r hr)]
  have h := HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall hd) hG
    (by filter_upwards [hx,ha.eventually_ne ha0] with r hr ha'; exact mul_ne_zero (hn r hr) ha')
    hf hg hr
  rw [hasDerivAt_iff_tendsto_slope]
  have ht := h.neg
  rw [neg_zero] at ht
  apply ht.congr
  intro r
  simp only [slope_def_module, smul_eq_mul,hP,sub_zero,div_eq_mul_inv,
    mul_inv]
  ring

private theorem inverse_tail {P F : ℝ → ℝ} (hu : Profile u) (hP : Tendsto P atTop (𝓝 0))
    (hd : ∀ r, HasDerivAt P (F r * u r) r) (hF : Decay F)
    (hn : ∀ r, r ≠ 0 → F r ≠ 0)
    (he : ∀ r, r ≠ 0 → HasDerivAt F (-(W l r * F r)) r) :
    Tendsto (fun r => r * -(P r / F r)) atTop (𝓝 0) := by
  let a := fun r : ℝ => (l:ℝ) * r⁻¹ - 1 / ((l:ℝ)+1)
  have ha : Tendsto a atTop (𝓝 (-(1 / ((l:ℝ)+1)))) := by
    simpa only [a,mul_zero,zero_sub] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (l:ℝ)).sub_const (1 / ((l:ℝ)+1))
  have ha0 : -(1 / ((l:ℝ)+1)) ≠ 0 := neg_ne_zero.mpr (by positivity)
  have hx : ∀ᶠ r in atTop, (r:ℝ) ≠ 0 := (eventually_gt_atTop 0).mono fun _ hr => hr.ne'
  have hG : ∀ᶠ r in atTop, HasDerivAt (fun x => F x / x) (F r * a r / r) r := by
    filter_upwards [hx] with r hr
    convert! (he r hr).div (hasDerivAt_id' r) hr using 1
    unfold W a
    field_simp
    ring
  have hg : Tendsto (fun r => F r / r) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using hF.zero.mul tendsto_inv_atTop_zero
  have hr : Tendsto (fun r => F r * u r / (F r * a r / r)) atTop (𝓝 0) := by
    have hh := hu.val.tail.div ha ha0
    rw [zero_div] at hh
    refine hh.congr' ?_
    filter_upwards [hx,ha.eventually_ne ha0] with r hr ha'
    have := hn r hr
    simp only [Pi.div_apply]
    field_simp
  have h := HasDerivAt.lhopital_zero_atTop (Eventually.of_forall hd) hG
    (by filter_upwards [hx,ha.eventually_ne ha0] with r hr ha'
        exact div_ne_zero (mul_ne_zero (hn r hr) ha') hr) hP hg hr
  have ht := h.neg
  rw [neg_zero] at ht
  apply ht.congr
  intro r
  rw [div_div_eq_mul_div]
  ring

private theorem preimage (hu : Profile u)
    (ho : (∫ r in Ioi 0, raw (l+1) l 0 r * u r) = 0) :
    ∃ w, Profile w ∧ ∀ r : ℝ, 0 < r → deriv w r = W l r * w r - u r := by
  let F := raw (l+1) l 0
  let P := fun r => ∫ t in (0:ℝ)..r, F t * u t
  let w := fun r => -(P r / F r)
  have hF : Decay F := (raw_profile (Nat.succ_pos l) l 0).val
  have hn (r : ℝ) (hr : r ≠ 0) : F r ≠ 0 := by simp [F,raw,poly,hr]
  have hc : Continuous fun r => F r * u r := hF.cont.mul hu.val.cont
  have hd (r : ℝ) : HasDerivAt P (F r * u r) r :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable ..)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hz : P 0 = 0 := by simp [P]
  have hP : Tendsto P atTop (𝓝 0) := by
    have h := intervalIntegral_tendsto_integral_Ioi 0 (hF.prod hu.val) tendsto_id
    exact ho ▸ h
  have hw0 : w 0 = 0 := by simp [w,hz]
  have hwz : HasDerivAt w 0 0 :=
    inverse_origin hu hz hd hF.cont hn (fun _ hr => ground_deriv l hr)
  have hw (r : ℝ) (hr : r ≠ 0) : HasDerivAt w (W l r * w r - u r) r := by
    have hn' := hn r hr
    have he : HasDerivAt F (-(W l r * F r)) r := ground_deriv l hr
    convert! ((hd r).div he hn').neg using 1
    unfold w
    field_simp
    ring
  have hdw : Differentiable ℝ w := by
    intro r
    by_cases hr : r = 0
    · exact hr ▸ hwz.differentiableAt
    · exact (hw r hr).differentiableAt
  have ht : Decay w := ⟨hdw.continuous,
    inverse_tail hu hP hd hF hn (fun _ hr => ground_deriv l hr)⟩
  refine ⟨w, ⟨ht, ?_, hdw, hw0⟩, fun r hr => (hw r hr.ne').deriv⟩
  have hgrad : deriv w = fun r => part l w r - u r := by
    funext r
    by_cases hr : r = 0
    · subst r
      simp [hwz.deriv,part,hw0,hu.origin]
    · rw [(hw r hr).deriv,part,dslope_of_ne _ hr,slope_def_module,hw0,W]
      simp only [smul_eq_mul,sub_zero]
      ring
  rw [hgrad]
  exact ((ht.scale _).sub ((ht.quot (hdw 0) hw0).scale _)).sub hu.val


/-- Orthogonality in raw coordinates, convenient for shifting l at fixed n. -/
private def Perp (l M : ℕ) (u : ℝ → ℝ) : Prop :=
  ∀ n d : ℕ, n = l+d+1 → n ≤ M → (∫ r in Ioi 0, raw n l d r * u r) = 0

private theorem shift_perp (hu : Profile u) (hw : Profile w)
    (h : ∀ r : ℝ, 0 < r → deriv w r = W l r * w r - u r)
    (ho : Perp l M u) : Perp (l+1) M w := by
  intro n d hn hm
  have hn' : 0 < n := by omega
  have hf := raw_profile hn' l (d+1)
  have hg := raw_profile hn' (l+1) d
  let c := 2 * (hydrogenEnergy n - hydrogenEnergy (l+1))
  have hc : c ≠ 0 := mul_ne_zero (by norm_num)
    (sub_pos.mpr (hydrogenEnergy_lt (by omega) (by omega))).ne'
  apply (mul_eq_zero.mp (show c * (∫ r in Ioi 0, raw n (l+1) d r * w r) = 0 from ?_)).resolve_left hc
  refine Eq.trans ?_ (ho n (d+1) (by omega) hm)
  rw [← adjoint hf hw hu h, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hder := intertwine hg (raw_solves hn) (fun _ hx => raw_step n l d hx) hr
  dsimp only
  rw [hf.ladder_eq 1 l (ne_of_gt hr), hder.deriv]
  unfold c
  ring

private theorem comparison (hf : Decay u) (hg : Decay w) (γ : ℝ) :
    2 * γ * (∫ r in Ioi 0, u r * w r) - γ^2 * (∫ r in Ioi 0, w r * w r) ≤
      ∫ r in Ioi 0, u r * u r := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((hf.prod hg).const_mul _) ((hg.prod hg).const_mul _)]
  refine integral_mono (((hf.prod hg).const_mul _).sub ((hg.prod hg).const_mul _))
    (hf.prod hf) ?_
  intro r
  dsimp only [Pi.sub_apply]
  nlinarith only [sq_nonneg (u r - γ * w r)]

private theorem gap (M l : ℕ) {u : ℝ → ℝ} (hu : Profile u) (ho : Perp l M u) :
    hydrogenEnergy (M+1) * (∫ r in Ioi 0, u r * u r) ≤ hydrogenForm l u := by
  have hf := forward hu l
  by_cases hl : l < M
  · obtain ⟨w,hw,h⟩ := preimage hu (ho (l+1) 0 rfl hl)
    have hprev := gap M (l+1) hw (shift_perp hu hw h ho)
    have hb := backward hw l
    have heq : (∫ r in Ioi 0, ladder (-1) l w r * ladder (-1) l w r) =
        ∫ r in Ioi 0, u r * u r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [hw.ladder_eq _ l (ne_of_gt hr), h r hr]
      ring
    rw [heq] at hb
    let γ := 2 * (hydrogenEnergy (M+1) - hydrogenEnergy (l+1))
    have hg : 0 < γ := mul_pos (by norm_num)
      (sub_pos.mpr (hydrogenEnergy_lt (by omega) (by omega)))
    have hmass : γ * (∫ r in Ioi 0, w r * w r) ≤ ∫ r in Ioi 0, u r * u r := by
      unfold γ
      linarith only [hb,hprev]
    have hs := comparison (hu.ladder_decay 1 l) hw.val γ
    rw [adjoint hu hw hu h, hf] at hs
    have hm := mul_le_mul_of_nonneg_left hmass hg.le
    unfold γ at hm hs
    linarith only [hm,hs]
  · have he : hydrogenEnergy (M+1) ≤ hydrogenEnergy (l+1) := by
      rcases (not_lt.mp hl).eq_or_lt with h|h
      · rw [h]
      · exact (hydrogenEnergy_lt (by omega) (by omega)).le
    have hi : 0 ≤ ∫ r in Ioi 0, ladder 1 l u r * ladder 1 l u r :=
      integral_nonneg fun _ => mul_self_nonneg _
    have hu0 : 0 ≤ ∫ r in Ioi 0, u r * u r := integral_nonneg fun _ => mul_self_nonneg _
    exact (mul_le_mul_of_nonneg_right he hu0).trans (by linarith only [hi,hf])
termination_by M-l

private theorem gap_normalized (M l : ℕ) (hu : Profile u)
    (ho : ∀ n : ℕ, l < n → n ≤ M → (∫ r in Ioi 0, hydrogenRadial n l r * u r) = 0) :
    hydrogenEnergy (M+1) * (∫ r in Ioi 0, u r * u r) ≤ hydrogenForm l u := by
  apply gap M l hu
  intro n d hn hm
  have h := ho n (by omega) hm
  simp only [hydrogenRadial, show n-l-1 = d by omega, mul_assoc] at h
  rw [integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (scale_pos (by omega) l).ne'

end HydrogenRadial

/-- At l ≥ M the orthogonality condition is empty, also for M = 0. -/
theorem hydrogenRadial_gap (M l : ℕ) (u : RadialTestReal)
    (ho : ∀ n : ℕ, l < n → n ≤ M → (∫ r in Ioi 0, hydrogenRadial n l r * u.val r) = 0) :
    hydrogenEnergy (M+1) * (∫ r in Ioi 0, u.val r ^ 2) ≤ hydrogenForm l u.val := by
  simp_rw [sq]
  exact gap_normalized M l (of_test u) ho

theorem hydrogenRadial_high (h : M ≤ l) (u : RadialTestReal) :
    hydrogenEnergy (M+1) * (∫ r in Ioi 0, u.val r ^ 2) ≤ hydrogenForm l u.val :=
  hydrogenRadial_gap M l u (fun _ _ _ => by omega)


namespace HydrogenRadial

/-!
Subtract the normalized states in any order. This gives a bound for arbitrary
tests with explicit projection costs, so it also passes to limits of tests
without maintaining exact orthogonality along the approximating sequence.
-/

private def overlap (f g : ℝ → ℝ) := ∫ r in Ioi 0, f r * g r

variable {u v f : ℝ → ℝ}

private theorem overlap_symm (u v : ℝ → ℝ) : overlap u v = overlap v u := by
  unfold overlap
  simp_rw [mul_comm (u _) (v _)]

private theorem overlap_sub (hu : Profile u) (hv : Profile v) (hf : Profile f) (c : ℝ) :
    overlap u (fun r => v r - c * f r) = overlap u v - c * overlap u f := by
  unfold overlap
  rw [← integral_const_mul, ← integral_sub (hu.val.prod hv.val) ((hu.val.prod hf.val).const_mul _)]
  apply integral_congr_ae
  filter_upwards with r
  ring

private theorem pair_sub (l : ℕ) (hu : Profile u) (hv : Profile v) (hf : Profile f) (c : ℝ) :
    hydrogenPair l u (fun r => v r - c * f r) =
      hydrogenPair l u v - c * hydrogenPair l u f := by
  unfold hydrogenPair
  rw [← integral_const_mul, ← integral_sub (hu.density hv l) ((hu.density hf l).const_mul _)]
  apply integral_congr_ae
  filter_upwards with r
  have hd : HasDerivAt (fun r => v r - c * f r) (deriv v r - c * deriv f r) r :=
    (hv.diff r).hasDerivAt.sub ((hf.diff r).hasDerivAt.const_mul c)
  simp only [hydrogenDensity, hd.deriv]
  ring

private theorem subtract_state (hu : Profile u) (hn : l < n) :
    let f := hydrogenRadial n l
    let c := overlap f u
    let v := fun r => u r - c * f r
    overlap v v = overlap u u - c^2 ∧
      hydrogenForm l v = hydrogenForm l u - hydrogenEnergy n * c^2 := by
  intro f c v
  have hf : Profile f := state_profile hn
  have hv : Profile v := hu.sub (hf.scale c)
  have he : overlap f f = 1 := by
    unfold overlap f
    rw [hydrogenRadial_orthonormal hn hn]
    simp
  have hz : overlap f v = 0 := by
    rw [overlap_sub hf hu hf c, he, mul_one]
    exact sub_self _
  constructor
  · rw [overlap_sub hv hu hf c,overlap_symm v f,hz,overlap_symm v u,overlap_sub hu hu hf c,
      overlap_symm u f]
    unfold c
    ring
  · have eigen {w : ℝ → ℝ} (hw : Profile w) :
        hydrogenPair l f w = hydrogenEnergy n * overlap f w :=
      weak hf hw (hydrogenRadial_solves hn)
    unfold hydrogenForm
    rw [pair_sub l hv hu hf c,hydrogenPair_symm l v f,eigen hv,hz,hydrogenPair_symm l v u,
      pair_sub l hu hu hf c,hydrogenPair_symm l u f,eigen hu]
    unfold c
    ring

private theorem project (M l : ℕ) (S : Finset ℕ) (hs : S ⊆ Finset.Ioc l M)
    (hu : Profile u) (ho : ∀ n ∈ Finset.Ioc l M, n ∉ S → overlap (hydrogenRadial n l) u = 0) :
    hydrogenEnergy (M+1) * overlap u u ≤ hydrogenForm l u +
      ∑ n ∈ S, (hydrogenEnergy (M+1) - hydrogenEnergy n) * overlap (hydrogenRadial n l) u ^ 2 := by
  induction S using Finset.induction_on generalizing u with
  | empty =>
    rw [Finset.sum_empty,add_zero]
    exact gap_normalized M l hu (fun n hn hm => ho n (Finset.mem_Ioc.mpr ⟨hn,hm⟩)
      (Finset.notMem_empty _))
  | @insert n S hn ih =>
    have hsub : S ⊆ Finset.Ioc l M := (Finset.subset_insert n S).trans hs
    have hln := (Finset.mem_Ioc.mp (hs (Finset.mem_insert_self n S))).1
    let f := hydrogenRadial n l
    let c := overlap f u
    let v := fun r => u r - c * f r
    have hf : Profile f := state_profile hln
    have hv : Profile v := hu.sub (hf.scale c)
    have coeff (m : ℕ) (hm : l < m) :
        overlap (hydrogenRadial m l) v =
          overlap (hydrogenRadial m l) u - c * (if m = n then 1 else 0) := by
      rw [overlap_sub (state_profile hm) hu hf c]
      exact congrArg (fun a => overlap (hydrogenRadial m l) u - c * a)
        (hydrogenRadial_orthonormal hm hln)
    have hv0 (m) (hm : m ∈ Finset.Ioc l M) (hm' : m ∉ S) :
        overlap (hydrogenRadial m l) v = 0 := by
      rw [coeff m (Finset.mem_Ioc.mp hm).1]
      by_cases h : m = n
      · subst m
        simp [c,f]
      · simp [h,ho m hm (by simp [h,hm'])]
    have he :
        (∑ m ∈ S, (hydrogenEnergy (M+1) - hydrogenEnergy m) * overlap (hydrogenRadial m l) v ^ 2) =
        ∑ m ∈ S, (hydrogenEnergy (M+1) - hydrogenEnergy m) * overlap (hydrogenRadial m l) u ^ 2 := by
      apply Finset.sum_congr rfl
      intro m hm
      have h : m ≠ n := by rintro rfl; exact hn hm
      rw [coeff m (Finset.mem_Ioc.mp (hsub hm)).1]
      simp [h]
    have h := ih hsub hv hv0
    obtain ⟨h₁,h₂⟩ := subtract_state hu hln
    change overlap v v = overlap u u - c^2 at h₁
    change hydrogenForm l v = hydrogenForm l u - hydrogenEnergy n * c^2 at h₂
    rw [he,h₁,h₂] at h
    rw [Finset.sum_insert hn]
    unfold c f at h
    linarith only [h]

end HydrogenRadial

theorem hydrogenRadial_projected (M l : ℕ) (u : RadialTestReal) :
    hydrogenEnergy (M+1) * (∫ r in Ioi 0, u.val r ^ 2) ≤ hydrogenForm l u.val +
      ∑ n ∈ Finset.Ioc l M, (hydrogenEnergy (M+1) - hydrogenEnergy n) *
        (∫ r in Ioi 0, hydrogenRadial n l r * u.val r)^2 := by
  have h := project M l (Finset.Ioc l M) (Finset.Subset.refl _) (of_test u)
    (fun _ hm h => (h hm).elim)
  simp only [overlap,← sq] at h
  exact h


/-! Complex-valued radial coefficients, with the same real eigenfunctions. -/

private theorem complex_density_eq (l : ℕ) (u : RadialTestComplex) (r : ℝ) :
    ‖deriv u.val r‖^2 / 2 + hydrogenPotential l r * ‖u.val r‖^2 =
      hydrogenDensity l (radialRe u).val (radialRe u).val r +
      hydrogenDensity l (radialIm u).val (radialIm u).val r := by
  have hd (p : ℂ →L[ℝ] ℝ) : deriv (radialPart p u).val r = p (deriv u.val r) :=
    (p.hasFDerivAt.comp_hasDerivAt r ((u.property.1.differentiable (by simp) r).hasDerivAt)).deriv
  simp only [hydrogenDensity, radialRe, radialIm, hd, Complex.sq_norm, Complex.normSq_apply]
  simp only [radialPart, Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  ring

theorem hydrogenDensityComplex_integrableOn (l : ℕ) (u : RadialTestComplex) :
    IntegrableOn (fun r => ‖deriv u.val r‖^2 / 2 + hydrogenPotential l r * ‖u.val r‖^2)
      (Ioi 0) := by
  simp_rw [complex_density_eq]
  exact (hydrogenDensity_integrableOn l (radialRe u) (radialRe u)).add
    (hydrogenDensity_integrableOn l (radialIm u) (radialIm u))

theorem hydrogenFormComplex_eq_add (l : ℕ) (u : RadialTestComplex) :
    hydrogenFormComplex l u.val =
      hydrogenForm l (radialRe u).val + hydrogenForm l (radialIm u).val := by
  unfold hydrogenFormComplex hydrogenForm hydrogenPair
  simp_rw [complex_density_eq]
  rw [integral_add (hydrogenDensity_integrableOn l (radialRe u) (radialRe u))
    (hydrogenDensity_integrableOn l (radialIm u) (radialIm u))]

private theorem complex_mass_eq (u : RadialTestComplex) :
    (∫ r in Ioi 0, ‖u.val r‖^2) =
      (∫ r in Ioi 0, (radialRe u).val r ^ 2) + ∫ r in Ioi 0, (radialIm u).val r ^ 2 := by
  have hi (v : RadialTestReal) : IntegrableOn (fun r => v.val r ^ 2) (Ioi 0) := by
    simp_rw [sq]
    exact (of_test v).val.prod (of_test v).val
  rw [← integral_add (hi _) (hi _)]
  apply integral_congr_ae
  filter_upwards with r
  rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
  rfl

theorem hydrogenRadial_overlap_integrableOn (hn : l < n) (u : RadialTestComplex) :
    IntegrableOn (fun r => (hydrogenRadial n l r : ℂ) * u.val r) (Ioi 0) :=
  ((Complex.continuous_ofReal.comp (hydrogenRadial_continuous hn)).mul
    u.property.1.continuous).integrable_of_hasCompactSupport u.property.2.1.mul_left

private theorem complex_overlap_eq (hn : l < n) (u : RadialTestComplex) :
    ‖∫ r in Ioi 0, (hydrogenRadial n l r : ℂ) * u.val r‖^2 =
      (∫ r in Ioi 0, hydrogenRadial n l r * (radialRe u).val r)^2 +
      (∫ r in Ioi 0, hydrogenRadial n l r * (radialIm u).val r)^2 := by
  have h := hydrogenRadial_overlap_integrableOn hn u
  rw [Complex.sq_norm,Complex.normSq_apply,← RCLike.re_eq_complex_re,← RCLike.im_eq_complex_im,
    ← integral_re h,← integral_im h]
  simp only [RCLike.re_eq_complex_re,RCLike.im_eq_complex_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,sq]
  rfl

/-- The finite projection bound for a general angular coefficient. -/
theorem hydrogenRadial_projected_complex (M l : ℕ) (u : RadialTestComplex) :
    hydrogenEnergy (M+1) * (∫ r in Ioi 0, ‖u.val r‖^2) ≤ hydrogenFormComplex l u.val +
      ∑ n ∈ Finset.Ioc l M, (hydrogenEnergy (M+1) - hydrogenEnergy n) *
        ‖∫ r in Ioi 0, (hydrogenRadial n l r : ℂ) * u.val r‖^2 := by
  have h := add_le_add (hydrogenRadial_projected M l (radialRe u))
    (hydrogenRadial_projected M l (radialIm u))
  rw [add_add_add_comm (hydrogenForm ..), ← Finset.sum_add_distrib, ← mul_add,
    ← complex_mass_eq, ← hydrogenFormComplex_eq_add] at h
  refine h.trans_eq (congrArg (_ + ·) (Finset.sum_congr rfl ?_))
  intro n hn
  rw [complex_overlap_eq (Finset.mem_Ioc.mp hn).1, mul_add]

theorem hydrogenRadial_gap_complex (M l : ℕ) (u : RadialTestComplex)
    (ho : ∀ n : ℕ, l < n → n ≤ M →
      (∫ r in Ioi 0, (hydrogenRadial n l r : ℂ) * u.val r) = 0) :
    hydrogenEnergy (M+1) * (∫ r in Ioi 0, ‖u.val r‖^2) ≤ hydrogenFormComplex l u.val := by
  have h := hydrogenRadial_projected_complex M l u
  refine h.trans_eq ?_
  rw [Finset.sum_eq_zero, add_zero]
  intro n hn
  obtain ⟨hl,hm⟩ := Finset.mem_Ioc.mp hn
  simp [ho n hl hm]

end
end W4Ionization.Unconditional
