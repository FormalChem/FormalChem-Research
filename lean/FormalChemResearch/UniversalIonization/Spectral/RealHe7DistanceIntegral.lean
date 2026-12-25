module

public import FormalChemResearch.UniversalIonization.Spectral.RealRadialIntegrals
public import FormalChemResearch.UniversalIonization.Spectral.RealHylleraasCoordinates

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 750000

open Set Hylleraas

theorem integrable_space_distance (i j : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun p : Space × Space =>
      radialPrimitive i a ‖p.1‖ * radialPrimitive j b ‖p.2‖ * ‖p.1-p.2‖) := by
  have hm (k : ℕ) {c : ℝ} (h : 0 < c) : Integrable (fun x : Space => radialPrimitive k c ‖x‖) :=
    Integrable.of_integral_ne_zero ((space_moment k h).trans_ne (by positivity))
  rw [Measure.volume_eq_prod]
  refine Integrable.mono_nonneg (((hm (i+1) ha).mul_prod (hm j hb)).add
    ((hm i ha).mul_prod (hm (j+1) hb))) (by unfold radialPrimitive; fun_prop)
    (Eventually.of_forall fun _ => by unfold radialPrimitive; positivity) ?_
  filter_upwards with p
  apply (mul_le_mul_of_nonneg_left (norm_sub_le p.1 p.2) (by unfold radialPrimitive; positivity)).trans_eq
  simp only [Pi.add_apply, radialPrimitive, pow_succ]
  ring

namespace DistanceIntegral

private theorem slice (r t : ℝ) {i j : ℕ} {a b : ℝ} (hr : 0 < r) (ht : 0 < t) :
    (∫ u in Ioo |r-t| (r+t), r*t*u * (radialPrimitive i a r * radialPrimitive j b t * u)) =
    2 * (radialPrimitive (i+2) a r * radialPrimitive (j+2) b t *
      (max r t + (min r t)^2 / (3*max r t))) := by
  have h : |r-t| ≤ r+t := abs_le.mpr ⟨by linarith,by linarith⟩
  simp_rw [show ∀ u, r*t*u * (radialPrimitive i a r * radialPrimitive j b t * u) =
      (r*t*radialPrimitive i a r*radialPrimitive j b t) * u^2 from fun u => by ring]
  rw [integral_const_mul, restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le h,
    integral_pow]
  simp only [radialPrimitive,pow_add]
  rcases le_total t r with htr|hrt
  · rw [max_eq_left htr,min_eq_right htr,abs_of_nonneg (sub_nonneg.mpr htr)]
    norm_num
    field_simp
    ring
  · rw [max_eq_right hrt,min_eq_left hrt,abs_of_nonpos (sub_nonpos.mpr hrt)]
    norm_num
    field_simp
    ring

private theorem fubini (f : Triple → ℝ) (hi : IntegrableOn f Hylleraas.triangle) :
    (∫ p in Hylleraas.triangle, f p) =
    ∫ r in Ioi (0:ℝ), ∫ t in Ioi (0:ℝ), ∫ u in Ioo |r-t| (r+t), f (r,t,u) := by
  have hm := hi.integrable_indicator measurable_triangle
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod (α := ℝ) (β := ℝ)] at hm
  rw [← integral_indicator measurable_triangle, Measure.volume_eq_prod,
    Measure.volume_eq_prod (α := ℝ) (β := ℝ), integral_prod _ hm]
  refine Eq.trans (setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioi (0:ℝ)) ?_).symm ?_
  · intro r hr
    simp only [mem_Ioi,not_lt] at hr
    have h0 (t u : ℝ) : (r,t,u) ∉ Hylleraas.triangle := by
      rintro ⟨h1,h2⟩
      change |r-t| < u at h1
      change u < r+t at h2
      linarith [neg_le_abs (r-t)]
    exact integral_eq_zero_of_ae (Eventually.of_forall fun p => indicator_of_notMem (h0 p.1 p.2) _)
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hm.prod_right_ae] with r h
  rw [integral_prod _ h]
  refine Eq.trans (setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioi (0:ℝ)) ?_).symm ?_
  · intro t ht
    simp only [mem_Ioi,not_lt] at ht
    have h0 (u : ℝ) : (r,t,u) ∉ Hylleraas.triangle := by
      rintro ⟨h1,h2⟩
      change |r-t| < u at h1
      change u < r+t at h2
      linarith [le_abs_self (r-t)]
    exact integral_eq_zero_of_ae (Eventually.of_forall fun u => indicator_of_notMem (h0 u) _)
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ =>
    integral_indicator (s := Ioo |r-t| (r+t)) (f := fun u => f (r,t,u)) measurableSet_Ioo

theorem radial (i j : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ p : Space × Space, radialPrimitive i a ‖p.1‖ * radialPrimitive j b ‖p.2‖ * ‖p.1-p.2‖) =
    (4*Real.pi)^2 * ∫ r in Ioi (0:ℝ), ∫ t in Ioi (0:ℝ),
      radialPrimitive (i+2) a r * radialPrimitive (j+2) b t *
        (max r t + (min r t)^2 / (3*max r t)) := by
  let f : Triple → ℝ := fun p => radialPrimitive i a p.1 * radialPrimitive j b p.2.1 * p.2.2
  have hf : Measurable f := by unfold f radialPrimitive; fun_prop
  have hm : Integrable f ((volume : Measure (Space × Space)).map radii) :=
    (integrable_map_measure hf.aestronglyMeasurable
      (show Measurable radii by unfold radii; fun_prop).aemeasurable).mpr
        (integrable_space_distance i j ha hb)
  rw [map_radii, integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hm
  have hi : IntegrableOn (fun p : Triple => p.1*p.2.1*p.2.2*f p) Hylleraas.triangle := by
    refine (hm.div_const (8*Real.pi^2)).congr ?_
    filter_upwards [ae_restrict_mem measurable_triangle] with p hp
    obtain ⟨h1,h2⟩ := hp
    have h3 : 0 < p.1 := by linarith [neg_le_abs (p.1-p.2.1)]
    have h4 : 0 < p.2.1 := by linarith [le_abs_self (p.1-p.2.1)]
    have h5 : 0 < p.2.2 := (abs_nonneg _).trans_lt h1
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    field_simp
  refine (integral_radii f hf).trans ?_
  rw [fubini _ hi, show (4*Real.pi)^2 = 8 * Real.pi^2 * 2 by ring, mul_assoc (8*Real.pi^2) 2]
  apply congrArg ((8*Real.pi^2) * ·)
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht => slice (i := i) (j := j) (a := a) (b := b) r t hr ht

end DistanceIntegral

theorem radial_distance (i j : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ p : Space × Space, radialPrimitive i a ‖p.1‖ * radialPrimitive j b ‖p.2‖ * ‖p.1-p.2‖) =
    (4*Real.pi)^2 * ∫ r in Ioi (0:ℝ), ∫ t in Ioi (0:ℝ),
      radialPrimitive (i+2) a r * radialPrimitive (j+2) b t *
        (max r t + (min r t)^2 / (3*max r t)) :=
  DistanceIntegral.radial i j a b ha hb

open AtomicIonization.SecondPeriod.SlaterTrials
namespace DistanceIntegral

abbrev positiveLine : Measure ℝ := volume.restrict (Ioi 0)

def piece (i j : ℕ) (a b : ℝ) (p : ℝ × ℝ) :=
  if p.2 < p.1 then radialPrimitive i a p.1 * radialPrimitive j b p.2 else 0

private theorem piece_integrable (i j : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (piece i j a b) (positiveLine.prod positiveLine) :=
  ((integrable_radial_moment i ha).mul_prod (integrable_radial_moment j hb)).indicator
    (measurableSet_lt measurable_snd measurable_fst)

private theorem piece_eq (i j : ℕ) {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    (∫ p, piece i j a b p ∂(positiveLine.prod positiveLine)) =
      (triangular i j a b : ℝ) := by
  rw [integral_prod_symm _ (piece_integrable i j (by exact_mod_cast ha) (by exact_mod_cast hb)),
    ← integral_triangular i j ha hb]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  change (∫ r in Ioi (0 : ℝ), (Ioi t).indicator
    (fun r => radialPrimitive i a r * radialPrimitive j b t) r) = _
  rw [setIntegral_indicator measurableSet_Ioi,
    inter_eq_self_of_subset_right (Ioi_subset_Ioi ht.le)]

end DistanceIntegral

namespace DistanceIntegral

def halfEntry (i j : ℕ) (a b : ℚ) :=
  triangular (i+3) (j+2) a b + triangular (i+1) (j+4) a b / 3

def entry (i j : ℕ) (a b : ℚ) := halfEntry i j a b + halfEntry j i b a

def side (i j : ℕ) (a b : ℚ) (p : ℝ × ℝ) :=
  piece (i+3) (j+2) a b p + piece (i+1) (j+4) a b p / 3

private theorem side_int (i j : ℕ) {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (side i j a b) (positiveLine.prod positiveLine) ∧
    (∫ p, side i j a b p ∂(positiveLine.prod positiveLine)) = (halfEntry i j a b : ℝ) := by
  have h1 := piece_integrable (i+3) (j+2) (a := (a:ℝ)) (b := (b:ℝ))
    (by exact_mod_cast ha) (by exact_mod_cast hb)
  have h2 := piece_integrable (i+1) (j+4) (a := (a:ℝ)) (b := (b:ℝ))
    (by exact_mod_cast ha) (by exact_mod_cast hb)
  refine ⟨h1.add (h2.div_const 3), ?_⟩
  unfold side halfEntry
  rw [integral_add h1 (h2.div_const 3),integral_div,piece_eq _ _ ha hb,piece_eq _ _ ha hb]
  push_cast
  rfl

theorem exact_entry (i j : ℕ) {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    (∫ p : Space × Space, radialPrimitive i a ‖p.1‖ * radialPrimitive j b ‖p.2‖ * ‖p.1-p.2‖) =
      (4*Real.pi)^2 * (entry i j a b : ℝ) := by
  obtain ⟨hl,h1⟩ := side_int i j ha hb
  obtain ⟨hr,h2⟩ := side_int j i hb ha
  have hs : Integrable (fun p : ℝ × ℝ => side j i b a p.swap) (positiveLine.prod positiveLine) :=
    hr.swap
  rw [radial_distance _ _ _ _ (by exact_mod_cast ha) (by exact_mod_cast hb),entry,Rat.cast_add,
    ← h1,← h2,← integral_prod_swap (side j i b a)]
  apply congrArg ((4*Real.pi)^2 * ·)
  refine Eq.trans ?_ ((integral_prod _ (hl.add hs)).symm.trans (integral_add hl hs))
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr' : 0 < r) => ?_
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne positiveLine r,ae_restrict_mem measurableSet_Ioi] with t hne ht
  have ht' : 0 < t := ht
  rcases lt_or_gt_of_ne hne with h|h
  · simp only [max_eq_left h.le,min_eq_right h.le,Pi.add_apply,Prod.swap_prod_mk,
      side,piece,ite_eq_left h,ite_eq_right (not_lt.mpr h.le),radialPrimitive,pow_add]
    field_simp
    ring
  · simp only [max_eq_right h.le,min_eq_left h.le,Pi.add_apply,Prod.swap_prod_mk,
      side,piece,ite_eq_left h,ite_eq_right (not_lt.mpr h.le),radialPrimitive,pow_add]
    field_simp
    ring

theorem direct_2s :
    128 * (entry 0 0 4 2 - 2 * entry 0 1 4 2 + entry 0 2 4 2) = 1007/324 := by
  decide +kernel

theorem exchange_2s :
    128 * (entry 0 0 3 3 - entry 1 0 3 3 - entry 0 1 3 3 + entry 1 1 3 3) = -(448/19683) := by
  decide +kernel

end DistanceIntegral

end
end AtomicIonization.Unconditional
