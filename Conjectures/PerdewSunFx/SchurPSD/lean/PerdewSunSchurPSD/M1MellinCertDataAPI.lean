import PerdewSunSchurPSD.M1ContactBridge
import PerdewSunSchurPSD.M1MellinInterval

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace PerdewSunSchurPSD.MellinInterval
def SBox.divSigned (a b : SBox) :=
  if 0 < b.norm.p.lo then a.div b.norm.p else (a.div b.norm.n).neg

theorem SHas.divSigned {a b : SBox} {x y : ℝ} (h : SHas a x) (g : SHas b y)
    (hb : 0 < b.norm.p.lo ∨ 0 < b.norm.n.lo) : SHas (a.divSigned b) (x/y) := by
  unfold SBox.divSigned
  split
  · rename_i hv
    have hh := g.posPart
    have hy : 0 ≤ y := by have := hh.pos hv; grind
    rw [max_eq_left hy] at hh
    exact h.div hh hv
  · rename_i hv
    have hn := hb.resolve_left hv
    have hh := g.neg.posPart
    have hy : 0 ≤ -y := by have := hh.pos hn; grind
    rw [max_eq_left hy] at hh
    simpa only [div_neg,neg_neg,SBox.norm,SBox.neg] using (h.div hh hn).neg

def SBox.sqrt (a : SBox) := a.norm.p.sqrt.signed

theorem SHas.sqrt {a : SBox} {x : ℝ} (h : SHas a x) (hx : 0 ≤ x) :
    SHas a.sqrt (Real.sqrt x) := by
  have hh := h.posPart
  rw [max_eq_left hx] at hh
  exact hh.sqrt.signed


theorem phi_eq_integral (x : ℝ) : phi x = yukawaPhi x := by
  by_cases hx : x = 0
  · simp [hx,phi]
  rw [phi,ite_eq_right hx,yukawaPhi_of_ne_zero hx]

theorem NHas.yukawaPhi {a : NBox} {x : ℝ} (h : NHas a x) :
    NHas a.phi (PerdewSunSchurPSD.yukawaPhi x) := by
  rw [← phi_eq_integral]
  exact h.phi

theorem NHas.yukawaPair {a b r : NBox} {p q u : ℝ}
    (hp : NHas a p) (hq : NHas b q) (hu : NHas r u)
    (hd : 0 < ((piBox.scale 4).mul (a.add b)).lo) :
    NHas (a.yuk b r) (PerdewSunSchurPSD.yukawaPair p q u) := by
  rw [PerdewSunSchurPSD.yukawaPair,← phi_eq_integral]
  exact hp.yuk hq hu hd

theorem NHas.pref_rpow {a : NBox} {p : ℝ} (h : NHas a p) :
    NHas a.pref ((p/Real.pi)^(3/2:ℝ)) := by
  have hp : 0 ≤ p/Real.pi := div_nonneg h.nonneg Real.pi_pos.le
  rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add_of_nonneg hp
    (by norm_num) (by norm_num),Real.rpow_one,← Real.sqrt_eq_rpow]
  exact h.pref

def lagBox (a : NBox) : ℕ → SBox
  | 0 => (a.joint 0).signed
  | 1 => SHerm 3 2 0 |>.sub (a.joint 1).signed
  | 2 => ((SHerm 15 4 0).sub (SHerm 5 1 1)).add (a.joint 2).signed
  | 3 => (((SHerm 105 8 0).sub (SHerm 105 4 1)).add (SHerm 21 2 2)).sub (a.joint 3).signed
  | 4 => ((((SHerm 945 16 0).sub (SHerm 315 2 1)).add (SHerm 189 2 2)).sub
      (SHerm 18 1 3)).add (a.joint 4).signed
  | _ => (point 0).signed
where
  SHerm (n d j : ℕ) := ((rat n d).mul (a.joint j)).signed

theorem NHas.hermiteLaguerre {a : NBox} {z : ℝ} (ha : NHas a z) (m : ℕ) (hm : m ≤ 4) :
    SHas (lagBox a m) (PerdewSunSchurPSD.hermiteLaguerre m z * Real.exp (-z)) := by
  have ht (n d j : ℕ) (hd : 0 < d) (hj : j ≤ 4) :=
    ((rat_has n hd).mul (ha.joint j hj)).signed
  interval_cases m
  · simpa only [PerdewSunSchurPSD.hermiteLaguerre,lagBox,pow_zero] using (ha.joint 0 (by decide)).signed
  · convert! (ht 3 2 0 (by decide) (by decide)).sub (ha.joint 1 (by decide)).signed using 1
    norm_num [PerdewSunSchurPSD.hermiteLaguerre]; ring
  · convert! ((ht 15 4 0 (by decide) (by decide)).sub (ht 5 1 1 (by decide) (by decide))).add
      (ha.joint 2 (by decide)).signed using 1
    norm_num [PerdewSunSchurPSD.hermiteLaguerre]; ring
  · convert! (((ht 105 8 0 (by decide) (by decide)).sub (ht 105 4 1 (by decide) (by decide))).add
      (ht 21 2 2 (by decide) (by decide))).sub (ha.joint 3 (by decide)).signed using 1
    norm_num [PerdewSunSchurPSD.hermiteLaguerre]; ring
  · convert! ((((ht 945 16 0 (by decide) (by decide)).sub (ht 315 2 1 (by decide) (by decide))).add
      (ht 189 2 2 (by decide) (by decide))).sub (ht 18 1 3 (by decide) (by decide))).add
      (ha.joint 4 (by decide)).signed using 1
    norm_num [PerdewSunSchurPSD.hermiteLaguerre]; ring

def singleBox (a : NBox) (m : ℕ) (r : NBox) :=
  (lagBox (a.mul (r.pow 2)) m).mulN a.pref

theorem NHas.hermiteSingle {a r : NBox} {p u : ℝ}
    (hp : NHas a p) (hu : NHas r u) (m : ℕ) (hm : m ≤ 4) :
    SHas (singleBox a m r) (PerdewSunSchurPSD.hermiteSingle p m u) := by
  rw [PerdewSunSchurPSD.hermiteSingle,mul_assoc,mul_comm]
  exact ((hp.mul (hu.pow 2)).hermiteLaguerre m hm).mulN hp.pref_rpow

def pairBox (a b : NBox) (m n : ℕ) (r : NBox) :=
  let d := a.add b
  let s := (a.mul b).div d
  (singleBox s (m+n) r).mulN (((b.div d).pow m).mul ((a.div d).pow n))

theorem NHas.hermitePair {a b r : NBox} {p q u : ℝ} (hp : NHas a p) (hq : NHas b q)
    (hu : NHas r u) (m n : ℕ) (hmn : m+n ≤ 4) (hd : 0 < (a.add b).lo) :
    SHas (pairBox a b m n r) (PerdewSunSchurPSD.hermitePair p q m n u) := by
  rw [PerdewSunSchurPSD.hermitePair,mul_comm]
  have h := hp.add hq
  exact ((((hp.mul hq).div h hd).hermiteSingle hu _ hmn).mulN
    (((hq.div h hd).pow m).mul ((hp.div h hd).pow n)))

/-- Cancel the contact cross terms' factor 1/t before rounding near zero. -/
def hermiteSum (s : MellinCertSpec) (t u : ℝ) :=
  t * ∑ i, mellinBlockKernel (s.E i) (hermiteEntry s.p) 1 t u

def yukawaSum (s : MellinCertSpec) (t u : ℝ) :=
  u * t * ∑ i, mellinBlockKernel (s.Y i) (yukawaEntry s.a) 1 t u

theorem reduced_iff_radial (s : MellinCertSpec) (α : ℝ) (h : ℝ → ℝ) :
    MellinReducedOK s α (fun u => h u/u) ↔
      ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ u > 0,
        radialV α t u (hermiteSum s t u) (yukawaSum s t u) ≤ h u+t^6*h (t*u) := by
  unfold MellinReducedOK
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  apply forall_congr'
  intro u
  apply forall_congr'
  intro hu
  have htp := ht.1
  rw [← mul_le_mul_iff_left₀ hu]
  have hleft :
      2*t^3*(1/(2*u) + mellinOffDiagKernel s 1 t u - α/2*(1+t))*u =
        radialV α t u (hermiteSum s t u) (yukawaSum s t u) := by
    unfold radialV hermiteSum yukawaSum mellinOffDiagKernel
    field_simp
    ring
  have hright : (h u/u + t^7*(h (t*u)/(t*u)))*u = h u+t^6*h (t*u) := by
    field_simp
  rw [hleft,hright]

/-- Interface between the normalized radial inequality and the contact theorem. -/
theorem m1_mellin_bound_of_radial {N : ℕ} (γ : FiniteRankRDM N)
    (s : MellinCertSpec) {α : ℝ} (hα : 0 < α) (h : ℝ → ℝ) (hn : ∀ u ≥ 0, 0 ≤ h u)
    (hi : IntegrableOn (fun u : ℝ => u^2 * (h u/u)) (Set.Ioi 0))
    (hr : ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ u > 0, MellinInterval.radialV α t u
      (MellinInterval.hermiteSum s t u) (MellinInterval.yukawaSum s t u) ≤ h u + t^6*h (t*u)) :
    extendedExchangeMagnitude γ ≤
      ENNReal.ofReal (α + c0 s + 4*Real.pi*∫ u in Set.Ioi (0:ℝ), u^2 * (h u/u)) *
        extendedDensityMoment γ :=
  m1_mellin_contact_bound_ennreal γ s hα (g := fun u => h u/u)
    (fun u hu => div_nonneg (hn u hu) hu) hi ((MellinInterval.reduced_iff_radial s α h).mpr hr)

end PerdewSunSchurPSD.MellinInterval
