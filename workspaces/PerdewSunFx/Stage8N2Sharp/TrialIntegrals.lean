import Stage8N2Sharp.TrialData
import Stage8N2Sharp.Radial

open Stage8N2Sharp.Poly MeasureTheory PerdewSunSchurPSD
noncomputable section
namespace Stage8N2Sharp.Radial
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem bernstein (x : ℝ) : ev p x =
    100081*(1-x)^10 + 99505*10*x*(1-x)^9 + 84621*45*x^2*(1-x)^8 +
    39257*120*x^3*(1-x)^7 + 42902*210*x^4*(1-x)^6 + 19416*252*x^5*(1-x)^5 +
    19215*210*x^6*(1-x)^4 + 9997*120*x^7*(1-x)^3 + 6777*45*x^8*(1-x)^2 +
    2881*10*x^9*(1-x) + 0*x^10 := by
  norm_num [p,ev]
  ring

theorem profile_nonneg (x : ℝ) (h : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ ev p x := by
  rw [bernstein]
  have := sub_nonneg.mpr h1
  positivity

theorem ef (x : ℝ) : ev f x = ev p x ^ 3 := by
  rw [← cube_cert,ev_mul,ev_mul]
  ring

theorem eg (x : ℝ) : ev g x = ev p x ^ 4 := by
  rw [← four_cert,ev_mul,ef]
  ring

private theorem nz : (den:ℝ) ≠ 0 := by norm_num [den]
private theorem nzE : (denE:ℝ) ≠ 0 := by norm_num [denE]

theorem innerA (r : ℝ) :
    (∫ t in (0:ℝ)..r, t^2*ev f t) = r*ev iP r / den := by
  have h (t : ℝ) : t^2*ev f t = ev (0::0::f) t := by rw [ev,ev,Int.cast_zero]; ring
  simp_rw [h]
  rw [primitive nz iw_cert,zero_mul,sub_zero]

theorem innerJ (r : ℝ) :
    (∫ t in r..1, t*ev f t) = ((jOne:ℝ)-r*ev jP r)/den := by
  have h (t : ℝ) : t*ev f t = ev (0::f) t := by rw [ev,Int.cast_zero,zero_add]
  simp_rw [h]
  rw [primitive nz jw_cert,one_mul,show ev jP 1 = (jOne:ℝ) by norm_num [ev,jP,jOne]]

theorem integralA : (∫ t in (0:ℝ)..1, t^2*ev f t) = A := by
  rw [innerA]
  norm_num [ev,iP,A,den]

theorem integralB : (∫ t in (0:ℝ)..1, t^2*ev g t) = B := by
  have h (t : ℝ) : t^2*ev g t = ev (0::0::g) t := by rw [ev,ev,Int.cast_zero]; ring
  simp_rw [h]
  rw [primitive nz kw_cert,zero_mul]
  norm_num [ev,kP,B,den]

theorem integralD :
    (∫ r in (0:ℝ)..1, r*ev f r *
      ((∫ t in (0:ℝ)..r, t^2*ev f t) + r * ∫ t in r..1, t*ev f t)) = D0 := by
  have h (r : ℝ) : r*ev f r * (r*ev iP r / den + r * (((jOne:ℝ)-r*ev jP r)/den)) =
      ev energy r / den := by
    rw [← energy_cert,ev_mul,← shell_cert,ev_add,ev,ev,ev,ev_scale]
    push_cast
    ring
  simp_rw [innerA,innerJ,h]
  rw [intervalIntegral.integral_div,primitive nzE nw_cert,zero_mul]
  norm_num [ev,nP,D0,den,denE]

def sample := radialBall 1 (ev f)

theorem sample_nonneg (x : Space) : 0 ≤ sample x := by
  apply Set.indicator_nonneg
  intro y hy
  rw [ef]
  exact pow_nonneg (profile_nonneg _ (norm_nonneg _) (by simpa using (Metric.mem_ball.mp hy).le)) _

theorem sample_int : Integrable sample := radialBall_integrable (cont f) _

theorem sample_mass : (∫ x, sample x) = 4*Real.pi*A := by
  rw [sample,radialBall_integral _ one_pos,integralA]

theorem sample_pow : (fun x => sample x^(4/3:ℝ)) = radialBall 1 (ev g) := by
  funext x
  unfold sample radialBall
  by_cases hx : x ∈ Metric.ball (0:Space) 1
  · have h := profile_nonneg ‖x‖ (norm_nonneg _) (by simpa using (Metric.mem_ball.mp hx).le)
    rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx,ef,eg,← Real.rpow_natCast_mul h]
    norm_num
  · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem hx,Real.zero_rpow (by norm_num)]

theorem sample_moment : (∫ x, sample x^(4/3:ℝ)) = 4*Real.pi*B := by
  rw [sample_pow,radialBall_integral _ one_pos,integralB]

theorem sample_energy : (∫ x, ∫ y, coulombHalf x y * sample x * sample y) = 8*Real.pi^2*D0 := by
  rw [sample,radial_energy one_pos (cont f),integralD]

end Stage8N2Sharp.Radial
