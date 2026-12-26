module

public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearGround

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Screening
open OAI.CoulombAtom RealHamiltonian
noncomputable section
attribute [local irreducible] E H energy formEnergy fermionGraph fermionGraphValue graphFormVector

open Filter Topology
set_option maxHeartbeats 5000000
def radius (t : ℝ) : ℝ := (5/2)/t
def deficit (t : ℝ) (m : ℝ → ℝ) (r : ℝ) := max (t^18-m r) 0
def K (t : ℝ) := 8*t^33
def d (t : ℝ) := 1/(4*t^15)
def lam (t : ℝ) := 2/t^4
structure Estimates (t n : ℝ) (m : ℝ → ℝ) : Prop where
  cont : Continuous m
  empty : m 0 = 0
  pos : ∀ u, 0 < u → 0 ≤ m u
  mass : ∀ u, 0 < u → m u ≤ 4*t^24*u
  exterior : ∀ u, 0 < u →
    n-t^18 ≤ m (5*u)-t^18 + 1 + 2*deficit t m u + 6*n*d t/u +
      14*Real.sqrt (u*K t) + Real.sqrt (7*n/u)
  near : ∀ a, 0 < a → a ≤ 5*radius t → m a = t^18 →
    (m (5*a)-t^18)^2/(10*a) ≤ K t + (5/2)*t^18/(lam t*a)^2 + lam t*t^36/a
  far : m (5*radius t) < t^18 → ∀ r, 0 < r → r ≤ radius t →
    (deficit t m (2*r))^2/(4*r) ≤ K t + 4480*t^30/r^2 + deficit t m r^2/(12*r)

variable {t n : ℝ} {m : ℝ → ℝ}
theorem iterate (ht : 0 < t) (h : Estimates t n m) (hf : m (5*radius t) < t^18) :
    deficit t m (radius t)^2 ≤ (12/5)*K t*radius t + 107520*t^30/radius t := by
  have hr : 0 < radius t := by unfold radius; positivity
  have hb (j : ℕ) (u : ℝ) (hu : 0 < u) (hul : u ≤ radius t) :
      deficit t m u ^ 2 ≤ (12/5)*K t*u + 107520*t^30/u + (1/3:ℝ)^j*t^36 := by
    induction j generalizing u with
    | zero =>
      have hp : deficit t m u ≤ t^18 := max_le (by linarith only [h.pos u hu]) (by positivity)
      have hh : deficit t m u ^ 2 ≤ (t^18)^2 := pow_le_pow_left₀ (le_max_right _ _) hp 2
      rw [pow_zero,one_mul]
      unfold K
      linarith only [hh,show 0 ≤ 8*t^33*u by positivity, show 0 ≤ 107520*t^30/u by positivity]
    | succ j ih =>
      have ha := h.far hf (u/2) (by positivity) (by linarith)
      rw [show 2*(u/2) = u by ring] at ha
      have hd := (div_le_iff₀ (by positivity : 0 < 4*(u/2))).mp ha
      have he : (K t + 4480*t^30/(u/2)^2 + deficit t m (u/2)^2/(12*(u/2)))*(4*(u/2)) =
          2*K t*u + 35840*t^30/u + deficit t m (u/2)^2/3 := by field_simp; ring
      rw [he] at hd
      have hi := ih (u/2) (by positivity) (by linarith)
      rw [show 107520*t^30/(u/2) = 2*(107520*t^30/u) by ring] at hi
      rw [pow_succ (1/3:ℝ) j]
      linear_combination hd + hi/3
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num : (1:ℝ)/3 < 1)).mul_const (t^36)
  simpa using ge_of_tendsto' (lim.const_add ((12/5)*K t*radius t+107520*t^30/radius t))
    (fun j => hb j _ hr le_rfl)

theorem smallTerms (ht : 0 < t) (hy : 180 ≤ t^2) (_hn : 0 ≤ n) (hn' : n ≤ 2*t^18)
    {u : ℝ} (hu : 0 < u) (hl : 1 ≤ 4*t^6*u) :
    1 + 6*n*d t/u + Real.sqrt (7*n/u) ≤ t^16 := by
  have ht1 : 1 ≤ t := by nlinarith only [ht,hy]
  have h1 : 1 ≤ t^12 := one_le_pow₀ ht1
  have h9 : t^9 ≤ t^12 := pow_le_pow_right₀ ht1 (by decide)
  have h16 : 21*t^12 ≤ t^16 := by
    have h4 : 21 ≤ t^4 := calc
      (21:ℝ) ≤ 180^2 := by norm_num
      _ ≤ (t^2)^2 := pow_le_pow_left₀ (by norm_num) hy _
      _ = t^4 := by ring
    linarith only [mul_le_mul_of_nonneg_right h4 (pow_nonneg ht.le 12)]
  have hroot : Real.sqrt (7*n/u) ≤ 8*t^12 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, (div_le_iff₀ hu).mpr ?_⟩
    linarith only [hn',mul_le_mul_of_nonneg_left hl (show 0 ≤ 16*t^18 by positivity),
                   show 0 ≤ t^18 by positivity]
  have hs : 6*n*d t/u ≤ 12*t^9 := by
    unfold d
    field_simp
    linarith only [hn',mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*t^18 by positivity)]
  linarith only [hs,hroot,h16,h9,h1]

theorem fieldCost (ht : 0 < t) {u C L : ℝ} (hu : 0 < u) (hl : u*t ≤ C)
    (hp : 0 ≤ L) (hc : 14^2*8*C ≤ L^2) :
    14*Real.sqrt (u*K t) ≤ L*t^16 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  rw [mul_pow,Real.sq_sqrt (by unfold K; positivity)]
  unfold K
  linarith only [mul_le_mul_of_nonneg_right hl (pow_nonneg ht.le 32),
    mul_le_mul_of_nonneg_right hc (pow_nonneg ht.le 32)]

theorem scalar (ht : 0 < t) (hy : 180 ≤ t^2) (hn : 0 ≤ n) (hn' : n ≤ 2*t^18)
    (h : Estimates t n m) : n ≤ t^18+180*t^16 := by
  have hrt : radius t*t = 5/2 := div_mul_cancel₀ _ ht.ne'
  have hr : 0 < radius t := by unfold radius; positivity
  rcases le_or_gt (t^18) (m (5*radius t)) with hc|hc
  · obtain ⟨a,ha,hma⟩ := intermediate_value_Icc (a := 0) (b := 5*radius t)
      (by positivity) h.cont.continuousOn
      (show t^18 ∈ Set.Icc (m 0) (m (5*radius t)) from ⟨by rw [h.empty]; positivity,hc⟩)
    have hp : 0 < a := lt_of_le_of_ne ha.1 (by
      intro hz
      rw [← hz,h.empty] at hma
      exact (by positivity : 0 < t^18).ne hma)
    have hlow : 1 ≤ 4*t^6*a := by
      apply le_of_mul_le_mul_right _ (show 0 < t^18 by positivity)
      linarith only [h.mass a hp,hma]
    have hup : a*t ≤ 25/2 := by
      linarith only [mul_le_mul_of_nonneg_right ha.2 ht.le,hrt]
    have hm : (m (5*a)-t^18)^2 ≤ (33*t^16)^2 := by
      have hx := (div_le_iff₀ (by positivity : 0 < 10*a)).mp (h.near a hp ha.2 hma)
      have he : (K t + 5/2*t^18/(lam t*a)^2+lam t*t^36/a)*(10*a) =
          80*t^33*a + 25/4*t^26/a + 20*t^32 := by unfold K lam; field_simp; ring
      rw [he] at hx
      have hy' : t^26/a ≤ 4*t^32 := by
        apply (div_le_iff₀ hp).mpr
        linarith only [mul_le_mul_of_nonneg_right hlow (pow_nonneg ht.le 26)]
      rw [show 25/4*t^26/a = 25/4*(t^26/a) by ring] at hx
      linarith only [hx,hy',mul_le_mul_of_nonneg_right hup (pow_nonneg ht.le 32),
        show 0 ≤ t^32 by positivity]
    have hm' := le_of_sq_le_sq hm (by positivity : 0 ≤ 33*t^16)
    have hf := fieldCost ht hp hup (by norm_num : (0:ℝ) ≤ 140) (by norm_num)
    have hs := smallTerms ht hy hn hn' hp hlow
    have hq : deficit t m a = 0 := by simp [deficit,hma]
    linarith only [h.exterior a hp,hm',hf,hs,hq,show 0 ≤ t^16 by positivity]
  · have ht1 : 1 ≤ t := by nlinarith only [ht,hy]
    have ht13 : 13 ≤ t := by nlinarith only [ht,hy]
    have hl : 1 ≤ 4*t^6*radius t := by
      linarith only [hrt,
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht1 (show 1 ≤ 6 by decide)) hr.le]
    have hs := smallTerms ht hy hn hn' hr hl
    have hf := fieldCost ht hr hrt.le (by norm_num : (0:ℝ) ≤ 63) (by norm_num)
    have hm := iterate ht h hc
    have hb : t^30 / radius t ≤ 2/65*t^32 := by
      apply (div_le_iff₀ hr).mpr
      rw [show 2/65*t^32*radius t = 2/65*t^31*(radius t*t) by ring,hrt]
      linarith only [mul_le_mul_of_nonneg_right ht13 (pow_nonneg ht.le 30)]
    have hnq : deficit t m (radius t) ^ 2 ≤ (58*t^16)^2 := by
      unfold K at hm
      rw [show 107520*t^30/radius t = 107520*(t^30/radius t) by ring] at hm
      linarith only [hm,hb,congrArg (fun x => x*t^32) hrt,show 0 ≤ t^32 by positivity]
    have hq := le_of_sq_le_sq hnq (by positivity : 0 ≤ 58*t^16)
    linarith only [h.exterior (radius t) hr,hc,hq,hs,hf]

def massAt {N : ℕ} (F : fermionGraph N) (r : ℝ) :=
  weightedMass F (fun x => ∑ i, if ‖x i‖ ≤ r then (1:ℝ) else 0)
def Analytic : Prop :=
  ∀ (Z N : ℕ), 1 ≤ Z → Z < N → N ≤ 2*Z → 180 < (Z:ℝ)^((1:ℝ)/9) →
    ∀ F : fermionGraph N, ‖fermionGraphValue N F‖ ^ 2 = 1 → WeakEigen Z (E Z N) F →
      E Z N ≤ E Z (N-1) → formEnergy Z (graphFormVector F) = E Z N →
      formMass (graphFormVector F) = 1 → SobolevFermion (graphFormVector F) →
      formNuclear (graphFormVector F) ≤ 4 * (Z:ℝ)^((4:ℝ)/3) →
      Estimates ((Z:ℝ)^((1:ℝ)/18)) N (massAt F)

theorem fromAnalytic (ha : Analytic) : Goal := by
  apply reduction
  intro Z N hz hzn hn hy F hfn hw he hfe hm hs hA
  have est := ha Z N hz hzn hn hy F hfn hw he hfe hm hs hA
  let t := (Z:ℝ)^((1:ℝ)/18)
  have hp : 0 < (Z:ℝ) := Nat.cast_pos.mpr hz
  have hd : t^2 = (Z:ℝ)^((1:ℝ)/9) := by
    unfold t; rw [← Real.rpow_mul_natCast hp.le]; norm_num
  have hz' : t^18 = Z := by
    unfold t; rw [← Real.rpow_mul_natCast hp.le]; norm_num
  have h8 : t^16 = (Z:ℝ)^((8:ℝ)/9) := by
    unfold t; rw [← Real.rpow_mul_natCast hp.le]; norm_num
  have result := scalar (show 0 < t by unfold t; positivity) (hd.symm ▸ hy.le)
    (Nat.cast_nonneg N) (by rw [hz']; exact_mod_cast hn) est
  rw [hz',h8] at result
  exact result

/-- Dimensionless constants used before the two exterior estimates. -/
theorem normalized_costs :
    (2:ℝ) * (8/3 * (11449/10000))^3 ≤ 4^3 ∧
    (2:ℝ)/2*4 + 1/4*4^2 ≤ 8 ∧ (9:ℝ)*4*8/(3*2) ≤ 7^2 ∧
    ((9:ℝ)/4+1/4)^2 ≤ 7 ∧ (5:ℝ) ≤ (9/4)^2 ∧
    ((19:ℝ)^2+2)/16^2 < (6/5)^2 ∧ (2:ℝ)*(22/7)^2/8 ≤ 5/2 ∧
    (2:ℝ)*(22/7)^2*16^2/8 + 3/2*(22/7)^2*4*8^2 ≤ 4480 ∧
    (8:ℝ)*61/3 ≤ 13^2 ∧ (2:ℝ)/180^2 ≤ 1/2 := by norm_num

theorem normalized_exponents :
    (11:ℝ)/6-1/18 ≤ 16/9 ∧ (2:ℝ)-2/9 ≤ 16/9 ∧
    (1:ℝ)+1/3+4/9 ≤ 16/9 ∧ (5:ℝ)/3+1/18+1/18 ≤ 16/9 := by norm_num

theorem normalized_rounding :
    (10:ℝ)*(5*(5/2)*8+2+(5/2)*4/4) ≤ 33^2 ∧ (14:ℝ)^2*5*(5/2)*8 ≤ 140^2 ∧
    ((4:ℝ)/2)/(1-1/6) = 12/5 ∧ ((8:ℝ)*4480)/(1-2/3) = 107520 ∧
    (13:ℝ)^2 ≤ 180 ∧ (12:ℝ)/5*8*(5/2)+107520/(5/2*13) ≤ 58^2 ∧
    (14:ℝ)^2*8*(5/2) ≤ 63^2 ∧ (7:ℝ)*2*4 ≤ 8^2 ∧ (21:ℝ) ≤ 180^2 ∧
    (33:ℝ)+140+1 = 174 ∧ (174:ℝ) ≤ 180 ∧ (2:ℝ)*58+63+1 = 180 ∧
    (2:ℝ)*58+63+1 ≤ 180 := by norm_num

end
end AtomicIonization.Unconditional.Screening
