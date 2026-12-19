import Stage8Universal.Analytic.LaguerreBasis

noncomputable section
namespace Stage8Universal.Laguerre
open Real MeasureTheory Set
set_option maxHeartbeats 900000

def rowG (cs : List ℤ) (a b w : ℝ) : ℝ := ∫ t in Ioi (0:ℝ),
  t * (a*feature cs (a*t)) * (b*feature cs (b*t)) * sin (w*t)

def kernelSum (wd : ℕ) (a b w : ℝ) : List Core.Factor → ℝ
  | [] => 0
  | f::fs => (f.weight:ℝ)/wd * rowG f.coeff a b w + kernelSum wd a b w fs

def G (wd : ℕ) (fs : List Core.Factor) (y x : ℝ) :=
  kernelSum wd (y/(x+y)) (x/(x+y)) (6*x*y/(x+y)) fs

theorem feature_int (cs : List ℤ) :
    IntegrableOn (fun t => t * feature cs t ^ 2) (Ioi (0:ℝ)) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff
    (fun t => series 0 cs t ^ 2 * (t^3 * exp (-t))) 0 (a := 2) (by norm_num)).mpr
      (by rw [mul_zero]; exact (series_norm 0 cs).1)
  refine (h.div_const (8*10^44)).congr (.of_forall fun t => ?_)
  unfold feature
  dsimp only
  rw [show -(2*t) = -t + -t by ring, Real.exp_add]
  ring

def sq (cs : List ℤ) (a t : ℝ) := t * (a*feature cs (a*t))^2

theorem scaled (cs : List ℤ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (sq cs a) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), sq cs a t) = ∫ t in Ioi (0:ℝ), t * feature cs t ^ 2 := by
  let f (t : ℝ) := t * feature cs t ^ 2
  have e : sq cs a = fun t => a * f (a*t) := by funext t; unfold sq f; ring
  rw [e]
  constructor
  · exact ((integrableOn_Ioi_comp_mul_left_iff f 0 ha).mpr
      (by rw [mul_zero]; exact feature_int cs)).const_mul a
  · rw [integral_const_mul, integral_comp_mul_left_Ioi f 0 ha, mul_zero, smul_eq_mul,
      mul_inv_cancel_left₀ ha.ne']

theorem row_bound (cs : List ℤ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℝ) :
    |rowG cs a b w| ≤ ∫ t in Ioi (0:ℝ), t * feature cs t ^ 2 := by
  let f (t : ℝ) := t * (a*feature cs (a*t)) * (b*feature cs (b*t)) * sin (w*t)
  obtain ⟨hia,hea⟩ := scaled cs ha
  obtain ⟨hib,heb⟩ := scaled cs hb
  by_cases hf : IntegrableOn f (Ioi 0)
  · have aux : (fun t => |f t|) ≤ᵐ[volume.restrict (Ioi 0)]
        fun t => (sq cs a t + sq cs b t) / 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      unfold f sq
      rw [abs_mul]
      apply (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans
      rw [abs_mul, abs_mul, abs_of_pos ht']
      nlinarith only [mul_nonneg ht'.le (sq_nonneg (|a*feature cs (a*t)|-|b*feature cs (b*t)|)),
        congrArg (fun z => t*z) (sq_abs (a*feature cs (a*t))),
        congrArg (fun z => t*z) (sq_abs (b*feature cs (b*t)))]
    apply (abs_integral_le_integral_abs (μ := volume.restrict (Ioi 0)) (f := f)).trans
    apply (integral_mono_ae hf.abs ((hia.add hib).div_const 2) aux).trans
    simp only [integral_div, Pi.add_apply, integral_add hia hib, hea, heb]
    exact le_of_eq (by ring)
  · unfold rowG
    rw [integral_undef hf, abs_zero, feature_norm]
    positivity

theorem kernel_bound (wd : ℕ) (fs : List Core.Factor) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (w : ℝ) : |kernelSum wd a b w fs| ≤ total wd fs := by
  induction fs with
  | nil => simp [kernelSum,total]
  | cons f fs ih =>
    rw [kernelSum, total]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (f.weight:ℝ)/wd)]
    exact add_le_add (mul_le_mul_of_nonneg_left (row_bound f.coeff ha hb w) (by positivity)) ih

theorem G_bound (wd : ℕ) (fs : List Core.Factor) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |G wd fs y x| ≤ (Core.energy fs:ℝ) / Core.energyDen wd := by
  rw [← total_eq]
  exact kernel_bound wd fs (by positivity : 0 < y/(x+y)) (by positivity : 0 < x/(x+y)) _

end Stage8Universal.Laguerre
