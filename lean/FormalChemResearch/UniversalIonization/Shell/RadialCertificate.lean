module

public import FormalChemResearch.UniversalIonization.Shell.SubharmonicCoherentCore
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open Real
noncomputable section
namespace AtomicIonization.Unconditional.Screening.Coherent

-- Rational endpoints from scripts/pin_c_spec_67.py. B here is 2b.
def x : ℝ := 1193/1000
def B : ℝ := x^12
def h₂ : ℝ := 12839/10000
def w : ℝ := 1543/10000
def t : ℝ := 15181/10000
def M : ℝ := 7997/5000
def d : ℝ := h₂ + 7/12
def Cplus : ℝ := 2121/100
def Cminus : ℝ := 4901/100
def Cspec : ℝ := 3511/50

theorem scaled_CLR : 2 * (116/1000) * (2 * √2) ≤ (3281/5000 : ℝ) := by
  have hs : √2 ≤ 141421357/100000000 := sqrt_le_iff.mpr (by norm_num)
  linarith only [hs]

theorem partition_bounds :
    (π / (2 * log 4))^2 ≤ h₂ ∧ (π/2)^2 * 4^2/16^2 ≤ w ∧ w ≤ B := by
  have hlog : (693147/1000000 : ℝ) ≤ log 2 := by linarith only [log_two_gt_d9]
  have h₄ : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^(2:ℕ) by norm_num, log_pow]
    norm_num
  rw [h₄]
  have hpos : 0 < log 2 := by linarith only [hlog]
  have hp := pi_lt_d6.le
  refine ⟨?_, ?_, by norm_num [w, B, x]⟩
  · calc
      _ ≤ ((3.141593:ℝ) / (2 * (2 * (693147/1000000))))^2 := by gcongr
      _ ≤ _ := by norm_num [h₂]
  · calc
      _ ≤ ((3.141593:ℝ)/2)^2 * 4^2/16^2 := by gcongr
      _ ≤ _ := by norm_num [w]

theorem turning_parameters :
    0 < t ∧ 3*t/x^4 + 5/4 ≤ t^3 ∧ 1 + d/B + t/(2*x^4) ≤ M := by
  norm_num [x, t, d, B, M, h₂]

def innerCost : ℝ :=
  3281/5000 * 16*π/5 * √(2*B) * (1+h₂/B)^2 * √(1+h₂/B)

def outerCost : ℝ :=
  8/(3*π) * ((1+2*w/B)*√M * (2*d*M/x^6 + 9/2*t^2/x^2) + 8/5*w/x^6)

def nuclearCost : ℝ := 16/(3*π)*√(4*B)
def envelopeCost : ℝ := (h₂+1/4)*4/(3*x^6)
def fisherCost : ℝ := 5*(1+1/x^6)*√(1+1/x^6)/x^3
def windowCost : ℝ := 4*w/(5*x^6)
def trialCost : ℝ := 4/π*((√envelopeCost+√fisherCost)^2 + windowCost)

theorem inner_bound : innerCost ≤ 385169/10000 := by
  have hp := pi_lt_d6.le
  have hi : √(2*B) ≤ 407715911/100000000 := sqrt_le_iff.mpr (by norm_num [B,x])
  have hj : √(1+h₂/B) ≤ 107446295/100000000 := sqrt_le_iff.mpr (by norm_num [B,x,h₂])
  have hb : 0 < B := by norm_num [B,x]
  have hh : 0 < h₂ := by norm_num [h₂]
  unfold innerCost
  calc
    _ ≤ 3281/5000 * 16*(3.141593:ℝ)/5 * (407715911/100000000) *
        (1+h₂/B)^2 * (107446295/100000000) := by gcongr
    _ ≤ _ := by norm_num [B,x,h₂]

theorem outer_bound : outerCost ≤ 2623/250 := by
  have hp := pi_gt_d6.le
  have hs : √M ≤ 126467388/100000000 := sqrt_le_iff.mpr (by norm_num [M])
  have hx : 0 < x := by norm_num [x]
  have hb : 0 < B := by norm_num [B,x]
  have hw : 0 < w := by norm_num [w]
  have hm : 0 < M := by norm_num [M]
  have hd : 0 < d := by norm_num [d,h₂]
  unfold outerCost
  calc
    _ ≤ 8/(3*(3.141592:ℝ)) * ((1+2*w/B)*(126467388/100000000) *
          (2*d*M/x^6 + 9/2*t^2/x^2) + 8/5*w/x^6) := by gcongr
    _ ≤ _ := by norm_num [B,x,d,h₂,t,w,M]

theorem nuclear_bound : nuclearCost ≤ 97887/10000 := by
  have hp := pi_gt_d6.le
  have hs : √(4*B) ≤ 576597371/100000000 := sqrt_le_iff.mpr (by norm_num [B,x])
  unfold nuclearCost
  calc
    _ ≤ 16/(3*(3.141592:ℝ))*(576597371/100000000) := by gcongr
    _ ≤ _ := by norm_num

theorem fisher_bound : fisherCost ≤ 4603/1000 := by
  have hx : 0 < x := by norm_num [x]
  have hs : √(1+1/x^6) ≤ 116054405/100000000 := sqrt_le_iff.mpr (by norm_num [x])
  unfold fisherCost
  calc
    _ ≤ 5*(1+1/x^6)*(116054405/100000000)/x^3 := by gcongr
    _ ≤ _ := by norm_num [x]

theorem trial_bound : trialCost ≤ 114207/10000 := by
  have hp := pi_gt_d6.le
  have he : √envelopeCost ≤ 84231823/100000000 := by
    apply sqrt_le_iff.mpr
    exact ⟨by norm_num, le_trans (b := 1419/2000) (by norm_num [envelopeCost,h₂,x])
      (by norm_num)⟩
  have hf : √fisherCost ≤ 214546033/100000000 :=
    sqrt_le_iff.mpr ⟨by norm_num, fisher_bound.trans (by norm_num)⟩
  have hw : windowCost ≤ 429/10000 := by norm_num [windowCost,w,x]
  have hw' : 0 < windowCost := by norm_num [windowCost,w,x]
  unfold trialCost
  calc
    _ ≤ 4/(3.141592:ℝ)*((84231823/100000000+214546033/100000000)^2+429/10000) := by
      gcongr
    _ ≤ _ := by norm_num

theorem certificate :
    nuclearCost + trialCost ≤ Cplus ∧ innerCost + outerCost ≤ Cminus ∧
    Cplus + Cminus = Cspec := by
  unfold Cplus Cminus Cspec
  exact ⟨(add_le_add nuclear_bound trial_bound).trans (by norm_num),
    (add_le_add inner_bound outer_bound).trans (by norm_num), by norm_num⟩

-- E is the neutral energy. traceNeg is the signed sum of negative eigenvalues.
def discrepancy (E traceNeg D : ℝ) : ℝ := E - traceNeg + D

-- Dimensionless radial integrals. Exterior uses L=2Zr, the CLR ball uses Zr.
def headMass (b : ℝ) : ℝ := ∫ L in (0:ℝ)..b, L ^ ((-1:ℝ)/2)
def tailMass (p : ℝ) : ℝ := ∫ L in Set.Ioi B, L ^ (-1-p)

theorem head_mass (b : ℝ) : headMass b = 2*√b := by
  rw [headMass, integral_rpow (Or.inl (by norm_num)), show (-1:ℝ)/2+1 = 1/2 by norm_num,
      zero_rpow (by norm_num : (1:ℝ)/2 ≠ 0), ← sqrt_eq_rpow]
  ring

theorem tail_mass {p : ℝ} (hp : 0 < p) :
    tailMass p = (x^(12*p))⁻¹ / p := by
  have hx : 0 < x := by norm_num [x]
  have hb : 0 < B := by unfold B; positivity
  rw [tailMass, integral_Ioi_rpow_of_lt (by linarith : -1-p < -1) hb,
    show -1-p+1 = -p by ring, rpow_neg hb.le, B, ← rpow_natCast_mul hx.le]
  norm_num

theorem radial_integrals :
    tailMass (1/2) = 2/x^6 ∧ tailMass (1/4) = 4/x^3 ∧ tailMass (1/6) = 6/x^2 := by
  constructor
  · rw [tail_mass (by norm_num), show (12:ℝ)*(1/2) = ((6:ℕ):ℝ) by norm_num, rpow_natCast]
    ring
  constructor
  · rw [tail_mass (by norm_num), show (12:ℝ)*(1/4) = ((3:ℕ):ℝ) by norm_num, rpow_natCast]
    ring
  · rw [tail_mass (by norm_num), show (12:ℝ)*(1/6) = ((2:ℕ):ℝ) by norm_num, rpow_natCast]
    ring

def gradientIntegral : ℝ :=
  4/π*((√((h₂+1/4)*2/3*tailMass (1/2)) +
        √((1+1/x^6)*√(1+1/x^6)*(1/x^3 + tailMass (1/4))))^2 +
        (2/5)*w*tailMass (1/2))

def exteriorIntegral : ℝ :=
  8/(3*π)*((1+2*w/B)*√M*(d*M*tailMass (1/2) + 3/4*t^2*tailMass (1/6)) +
    4/5*w*tailMass (1/2))

theorem integrate_gradient : gradientIntegral = trialCost := by
  obtain ⟨h₁,h₂',_⟩ := radial_integrals
  rw [gradientIntegral, h₁, h₂', trialCost, envelopeCost, fisherCost, windowCost]
  ring_nf

theorem integrate_exterior : exteriorIntegral = outerCost := by
  obtain ⟨h₁,_,h₃⟩ := radial_integrals
  rw [exteriorIntegral, h₁, h₃, outerCost]
  ring

open MeasureTheory

def shell₁ : ℝ := (1+2*w/B)*√M*d*M + 4/5*w
def shell₂ : ℝ := (1+2*w/B)*√M*(3/4)*t^2

def angularError (L V G τ e : ℝ) : ℝ :=
  ((1+e)*√(1+e)*(2/5*G^2*√G + τ^2/2*√G) - 2/5*V^2*√V)/L^3

theorem turning_scale {L : ℝ} (hL : B ≤ L) :
    3*L*(t*L^((2:ℝ)/3)) + 5/4*L^2 ≤ (t*L^((2:ℝ)/3))^3 ∧
    d + t*L^((2:ℝ)/3)/2 ≤ (M-1)*L := by
  have hx : 0 < x := by norm_num [x]
  have hb : 0 < B := by unfold B; positivity
  have hl := hb.trans_le hL
  have ht := turning_parameters.1
  have hd : 0 < d := by norm_num [d,h₂]
  have hroot : x^4 ≤ L^((1:ℝ)/3) := by
    calc
      x^4 = B^((1:ℝ)/3) := by
        rw [B, ← rpow_natCast_mul hx.le]
        norm_num
      _ ≤ _ := rpow_le_rpow hb.le hL (by norm_num)
  have hlow : L^((2:ℝ)/3) ≤ L/x^4 := by
    apply (le_div_iff₀ (by positivity : 0 < x^4)).mpr
    refine (mul_le_mul_of_nonneg_left hroot (by positivity : 0 ≤ L^((2:ℝ)/3))).trans_eq ?_
    rw [← rpow_add hl, show (2:ℝ)/3+1/3 = 1 by norm_num, rpow_one]
  constructor
  · rw [mul_pow, ← rpow_mul_natCast hl.le, show (2:ℝ)/3*(↑(3:ℕ):ℝ) = 2 by norm_num, rpow_two]
    calc
      _ ≤ 3*L*(t*(L/x^4)) + 5/4*L^2 := by gcongr
      _ = (3*t/x^4+5/4)*L^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right turning_parameters.2.1 (sq_nonneg _)
  · have hd' : d ≤ d/B*L :=
      (div_mul_cancel₀ d hb.ne').symm.le.trans (mul_le_mul_of_nonneg_left hL (by positivity))
    have h₁ := mul_le_mul_of_nonneg_right turning_parameters.2.2 hl.le
    have h₂' := mul_le_mul_of_nonneg_left hlow ht.le
    rw [show t*(L/x^4) = 2*(t/(2*x^4)*L) by ring] at h₂'
    linarith only [hd', h₁, h₂']

theorem angular_density_bound {L V G e : ℝ} (hl : B ≤ L)
    (hv : 0 ≤ V) (hvl : V ≤ L) (hg : V + d ≤ G)
    (hi : 4*G*(G-(V+d)) = (t*L^((2:ℝ)/3))^2) (he : 0 ≤ e) (he' : e ≤ w/L) :
    angularError L V G (t*L^((2:ℝ)/3)) e ≤
      shell₁*L^(-1-(1:ℝ)/2) + shell₂*L^(-1-(1:ℝ)/6) := by
  let τ := t*L^((2:ℝ)/3)
  have hb : 0 < B := by norm_num [B,x]
  have hp := hb.trans_le hl
  have ht := turning_parameters.1
  have ht' : 0 < τ := by unfold τ; positivity
  have hd : 0 ≤ d := by norm_num [d,h₂]
  have hm : 0 < M := by norm_num [M]
  have hw : 0 ≤ w := by norm_num [w]
  have hw' : w ≤ B := partition_bounds.2.2
  have hvg : V ≤ G := by linarith
  have hg' : 0 ≤ G := hv.trans hvg
  have hgm : G ≤ M*L := by
    have hc : G-(V+d) ≤ τ/2 := by
      apply le_of_sq_le_sq _ (by positivity)
      change 4*G*(G-(V+d)) = τ^2 at hi
      nlinarith only [hi, mul_nonneg (add_nonneg hv hd) (sub_nonneg.mpr hg)]
    have h := (turning_scale hl).2
    change d + τ/2 ≤ _ at h
    linarith only [hvl,hc,h]
  have hε : w/L ≤ 1 := (div_le_one hp).mpr (hw'.trans hl)
  have hε' : w/L ≤ w/B := by gcongr
  have hrem := angular_remainder hv hvg hi
  have hsmall : (1+e)*√(1+e) ≤ 1+2*(w/L) :=
    (window_shift he (he'.trans hε)).trans (by gcongr)
  let principal := 2/5*V^2*√V
  let total := 2/5*G^2*√G + τ^2/2*√G
  let error := d*G*√G + 3/4*τ^2*√G
  have htot : 0 ≤ total := by unfold total; positivity
  have herr : 0 ≤ error := by unfold error; positivity
  have hex : (1+e)*√(1+e)*total - principal ≤
      (1+2*w/B)*(d*(M*L)*√(M*L)+3/4*τ^2*√(M*L)) + 2*(w/L)*(2/5*L^2*√L) := by
    calc
      _ ≤ (1+2*(w/L))*error + 2*(w/L)*principal := by
        have h₁ := mul_le_mul_of_nonneg_right hsmall htot
        have h₂' := mul_le_mul_of_nonneg_left
          (show total-principal ≤ error from hrem) (by positivity : 0 ≤ 1+2*(w/L))
        linarith only [h₁,h₂']
      _ ≤ _ := by
        rw [show 1+2*w/B = 1+2*(w/B) by ring]
        unfold error principal
        gcongr
  have h₁ : L^(-1-(1:ℝ)/2) = L * √L / L^3 := by
    rw [sqrt_eq_rpow, mul_comm L, ← rpow_add_one hp.ne', ← rpow_natCast, ← rpow_sub hp]
    norm_num
  have h₂' : L^(-1-(1:ℝ)/6) = (L^((2:ℝ)/3))^2 * √L / L^3 := by
    rw [sqrt_eq_rpow, ← rpow_mul_natCast hp.le, ← rpow_add hp, ← rpow_natCast, ← rpow_sub hp]
    norm_num
  refine (div_le_div_of_nonneg_right hex (by positivity : 0 ≤ L^3)).trans_eq ?_
  rw [h₁,h₂',sqrt_mul hm.le]
  unfold shell₁ shell₂ τ
  field_simp
  ring

-- Inequality for the integrated exterior remainder after angular Jensen.
structure ExteriorTrace (Z J outer : ℝ) where
  remainder : ℝ → ℝ
  integrable : IntegrableOn remainder (Set.Ioi B)
  frame : outer ≤ critical*J + 8/(3*π)*(∫ L in Set.Ioi B, remainder L)*Z^2
  angular : ∀ L : ℝ, B < L → ∃ V G e : ℝ, 0 ≤ V ∧ V ≤ L ∧ V+d ≤ G ∧
    4*G*(G-(V+d)) = (t*L^((2:ℝ)/3))^2 ∧ 0 ≤ e ∧ e ≤ w/L ∧
    remainder L ≤ angularError L V G (t*L^((2:ℝ)/3)) e

theorem exterior_trace_bound {Z J outer : ℝ} (h : ExteriorTrace Z J outer) :
    outer ≤ critical*J + outerCost*Z^2 := by
  have hb : 0 < B := by norm_num [B,x]
  have h₁ := (integrableOn_Ioi_rpow_of_lt (by norm_num : -1-(1:ℝ)/2 < -1) hb).integrable.const_mul shell₁
  have h₂' := (integrableOn_Ioi_rpow_of_lt (by norm_num : -1-(1:ℝ)/6 < -1) hb).integrable.const_mul shell₂
  have hi := integral_mono_ae h.integrable.integrable (h₁.fun_add h₂') (by
    filter_upwards [ae_restrict_mem (μ := MeasureTheory.volume) measurableSet_Ioi] with L hL
    obtain ⟨V,G,e,hv,hvl,hg,heq,he,he',hr⟩ := h.angular L hL
    exact hr.trans (angular_density_bound (le_of_lt hL) hv hvl hg heq he he'))
  rw [integral_add h₁ h₂', integral_const_mul, integral_const_mul] at hi
  change _ ≤ shell₁ * tailMass (1/2) + shell₂ * tailMass (1/6) at hi
  have hx : outerCost = 8/(3*π)*(shell₁*tailMass (1/2)+shell₂*tailMass (1/6)) := by
    rw [← integrate_exterior]
    unfold exteriorIntegral shell₁ shell₂
    ring
  rw [hx]
  exact h.frame.trans (by gcongr)

-- Continuum estimates still required. The trial comparison drops exchange
-- and uses rho <= n_TF. The lower comparison uses whole-space IMS forms.
structure RadialComparison (Z E traceNeg D : ℝ) where
  T : ℝ
  A : ℝ
  P : ℝ
  ETF : ℝ
  J : ℝ
  tf : Virial T A D P ETF J
  nuclearLoss : ℝ
  gradient : ℝ
  inner : ℝ
  outer : ℝ
  variational : E ≤ ETF + nuclearLoss + gradient
  nuclear : nuclearLoss ≤ 8/(3*π) * headMass (4*B) * Z^2
  kinetic : gradient ≤ gradientIntegral * Z^2
  ims : -traceNeg ≤ inner + outer
  clr : inner ≤ (2*(116/1000)*(2*√2)) * (2/5) * (4*π) *
    headMass (2*B) * (1+h₂/B)^2 * √(1+h₂/B) * Z^2
  weyl : ExteriorTrace Z J outer

variable {Z E traceNeg D : ℝ}

theorem one_sided (h : RadialComparison Z E traceNeg D) :
    E ≤ h.ETF + Cplus * Z^2 ∧ -traceNeg ≤ critical * h.J + Cminus * Z^2 := by
  have hu := mul_le_mul_of_nonneg_right certificate.1 (sq_nonneg Z)
  have hl := mul_le_mul_of_nonneg_right certificate.2.1 (sq_nonneg Z)
  have hn := h.nuclear
  have hk := h.kinetic
  have hw := exterior_trace_bound h.weyl
  rw [head_mass, show 8/(3*π)*(2*√(4*B)) = nuclearCost by unfold nuclearCost; ring] at hn
  rw [integrate_gradient] at hk
  have hi : h.inner ≤ innerCost * Z^2 := by
    have hclr := h.clr
    rw [head_mass] at hclr
    refine hclr.trans ?_
    calc
      _ ≤ (3281/5000) * (2/5) * (4*π) * (2*√(2*B)) * (1+h₂/B)^2 * √(1+h₂/B) * Z^2 := by
        have hc := scaled_CLR
        gcongr
      _ = _ := by unfold innerCost; ring
  exact ⟨by linarith only [h.variational, hn, hk, hu],
         by linarith only [h.ims, hi, hw, hl]⟩

theorem spectral_bound (h : RadialComparison Z E traceNeg D) :
    discrepancy E traceNeg D ≤ Cspec * Z^2 := by
  obtain ⟨hu,hl⟩ := one_sided h
  obtain ⟨_,_,_,he,hc⟩ := virial_cancellation h.tf
  rw [← certificate.2.2, discrepancy]
  linarith only [hu,hl,he,hc]

end AtomicIonization.Unconditional.Screening.Coherent
