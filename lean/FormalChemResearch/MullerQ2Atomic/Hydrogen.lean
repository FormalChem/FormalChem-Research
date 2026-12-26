module

public import FormalChemResearch.MullerQ2Atomic.Orbitals

@[expose] public section
noncomputable section
namespace FormalChemResearch.MullerQ2Atomic

/-- IMS partition data for one or two electrons. -/
structure IMS (R L N E : ℝ) where
  left : ℝ
  right : ℝ
  patch₁ : ℝ
  patch₂ : ℝ
  mass : left + right = N
  h₁ : (-1/2 - 1/(R/2-L))*left ≤ patch₁
  h₂ : (-1/2 - 1/(R/2-L))*right ≤ patch₂
  localization : patch₁ + patch₂ - N*(Real.pi^2/(32*L^2)) ≤ E

def imsBound (R L : ℝ) := -1/2 - 1/(R/2-L) - (22/7)^2/(32*L^2)

theorem ims_lower {R L N : ℝ} (s : Spectrum) (hn : 0 ≤ N)
    (h : ∀ x, IMS R L N (s.energy x)) : N * imsBound R L ≤ s.bottom := by
  apply s.lower
  intro x
  let p := h x
  have a := add_le_add p.h₁ p.h₂
  rw [← mul_add, p.mass] at a
  have b := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (show Real.pi^2 ≤ (22/7 : ℝ)^2 from pow_le_pow_left₀ Real.pi_pos.le
      (by linarith [Real.pi_lt_d4]) 2) (by positivity : 0 ≤ 32*L^2)) hn
  unfold imsBound
  linarith [p.localization]

def sto (R : ℝ) :=
  -1/2 - 1/R + Real.exp (-2*R)*(1+1/R) - (5/8)/4 +
    (1/R - Real.exp (-2*R)*(1/R+11/8+3*R/4+R^2/6))/4

def stoBound (R : ℝ) := -1/2 - 5/32 - 3/(4*R)

theorem sto_upper {R : ℝ} (hr : 19 ≤ R) : sto R ≤ stoBound R := by
  have a : 1/R ≤ 1/19 := one_div_le_one_div_of_le (by norm_num) hr
  have b : 21/32 + 3/4*(1/R) - 3*R/16 - R^2/24 ≤ 0 := by nlinarith
  have c := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-2*R)).le b
  unfold sto stoBound
  rw [div_mul_eq_div_div, div_eq_mul_one_div (3/4 : ℝ) R]
  linarith

theorem ims_all_radii {R : ℝ} (hr : 19 ≤ R) : stoBound R < imsBound R 3 := by
  have h : 0 < R := by linarith
  have p : 0 < R/2-3 := by linarith
  have a : 1/(R/2-3) ≤ (38/13)/R := by
    rw [div_le_div_iff₀ p h]
    linarith
  rw [div_eq_mul_one_div (38/13 : ℝ) R] at a
  have b := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 19) hr
  unfold imsBound stoBound
  rw [div_mul_eq_div_div, div_eq_mul_one_div (3/4 : ℝ) R]
  linarith

theorem chf_h2plus_continuum_upper_bound_disproof {R : ℝ} (hr : 19 ≤ R)
    (ex chf : Spectrum) (trial : chf.State) (e : chf.energy trial = sto R)
    (h : ∀ x, IMS R 3 1 (ex.energy x)) :
    chf.energy trial < ex.bottom ∧ chf.bottom < ex.bottom := by
  have a := ims_lower ex (by norm_num : (0:ℝ) ≤ 1) h
  have b := (sto_upper hr).trans_lt (ims_all_radii hr)
  constructor <;> linarith [chf.trial trial]

theorem ims_rational_radii :
    131708237/7884868320 ≤ imsBound 20 (386/125) - stoBound 20 ∧
    29633357279/663455575888 ≤ imsBound 24 (707/200) - stoBound 24 ∧
    107971667674057/1392474320506752 ≤ imsBound 32 (4369/1000) - stoBound 32 ∧
    211289472720437/1960748946993088 ≤ imsBound 48 (5873/1000) - stoBound 48 ∧
    0.1216923004 ≤ imsBound 64 (904/125) - stoBound 64 := by
  norm_num [imsBound,stoBound]

theorem h2plus_twenty (ex chf : Spectrum) (trial : chf.State) (e : chf.energy trial = sto 20)
    (h : ∀ x, IMS 20 (386/125) 1 (ex.energy x)) :
    131708237/7884868320 ≤ ex.bottom - chf.energy trial := by
  have a := ims_lower ex (by norm_num : (0:ℝ) ≤ 1) h
  have b := sto_upper (by norm_num : (19:ℝ) ≤ 20)
  unfold imsBound at a
  unfold stoBound at b
  linarith

theorem h2plus_sixty_four (ex chf : Spectrum) (trial : chf.State) (e : chf.energy trial = sto 64)
    (h : ∀ x, IMS 64 (904/125) 1 (ex.energy x)) :
    0.1216923004 ≤ ex.bottom - chf.energy trial := by
  have a := ims_lower ex (by norm_num : (0:ℝ) ≤ 1) h
  have b := sto_upper (by norm_num : (19:ℝ) ≤ 64)
  unfold imsBound at a
  unfold stoBound at b
  linarith

/-- Occupations per spin in the neutral trial. -/
def occS : ℝ := (1-1/10000)/2
def occP : ℝ := 1/20000

structure Site (err E : ℝ) where
  s : ℝ
  p : ℝ
  Jss : ℝ
  Jpp : ℝ
  Jsp : ℝ
  K : ℝ
  hs : s ≤ -1/2 + err
  hp : p ≤ -1/8 + err
  direct : 2*Jsp ≤ Jss + Jpp
  hardy : |K - 112/6561| ≤ 16/10^9
  expansion : E = 2*occS*s + 2*occP*p + 4*occS*occP*(Jsp-(Jss+Jpp)/2) -
    2*(occS*occP + Real.sqrt (occS*(1-occS)*occP*(1-occP)))*K

theorem site_upper {e E : ℝ} (u : Site e E) : E ≤ -0.500040625 + e := by
  have a : (1/64:ℝ) ≤ u.K := by linarith [(abs_le.mp u.hardy).1]
  have b : (1/400:ℝ) ≤ Real.sqrt (occS*(1-occS)*occP*(1-occP)) :=
    Real.le_sqrt_of_sq_le (by norm_num [occS,occP])
  have c := mul_le_mul (show 1/200 ≤
      2*(occS*occP + Real.sqrt (occS*(1-occS)*occP*(1-occP))) by
        linarith [show 0 ≤ occS*occP by norm_num [occS,occP]]) a
     (by norm_num) (by linarith [show 0 ≤ occS*occP by norm_num [occS,occP]])
  rw [u.expansion]
  unfold occS occP at c ⊢
  linarith [u.hs,u.hp,u.direct]

theorem chf_hydrogen_disproof (ex chf : Spectrum) (a : ex.bottom = -1/2)
    (trial : chf.State) (u : Site 0 (chf.energy trial)) :
    chf.bottom < -50004/100000 ∧ chf.bottom < ex.bottom := by
  constructor <;> linarith [site_upper u,chf.trial trial]

theorem chf_neutral_h2_continuum_upper_bound_disproof (ex chf : Spectrum)
    (trial : chf.State) {A B J V : ℝ} (a : Site (1/10^18) A) (b : Site (1/10^18) B)
    (hj : J ≤ 1/(200000-2*65)) (hv : V ≤ 0) (eq : chf.energy trial = A+B+J+V)
    (ims : ∀ x, IMS 200000 50000 2 (ex.energy x)) :
    17749240953649020637/489681500000000000000000 ≤ ex.bottom - chf.bottom ∧
    chf.bottom < ex.bottom := by
  have t := ims_lower ex (by norm_num : (0:ℝ) ≤ 2) ims
  unfold imsBound at t
  constructor <;> linarith [site_upper a,site_upper b,chf.trial trial]

end FormalChemResearch.MullerQ2Atomic
