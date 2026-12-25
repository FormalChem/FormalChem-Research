module

public import FormalChemResearch.UniversalIonization.Spectral.RealRadialIntegrals

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Hylleraas
open OAI.CoulombAtom MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000

local notation "R" => ENNReal.ofReal

private theorem radial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f ‖x‖ ∂μ) = μ.toSphere univ *
      ∫⁻ y in Ioi (0 : ℝ), R (y ^ (Module.finrank ℝ E - 1)) * f y := by
  calc
    _ = ∫⁻ x : ({(0)}ᶜ : Set E), f ‖x.1‖ ∂μ.comap (↑) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl (fun x => f ‖x‖),
        restrict_compl_singleton]
    _ = ∫⁻ x, f x.2 ∂μ.toSphere.prod (.volumeIoiPow (Module.finrank ℝ E - 1)) := by
      simpa using μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
        (Homeomorph.measurableEmbedding _) (f ∘ Subtype.val ∘ Prod.snd)
    _ = _ := by
      rw [lintegral_prod _ (by fun_prop)]
      dsimp only
      rw [lintegral_const, mul_comm]
      congr 1
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
        (by fun_prop), ← lintegral_subtype_comap measurableSet_Ioi]
      rfl

abbrev Plane := EuclideanSpace ℝ (Fin 2)
private theorem plane_slice (F : ℝ → ℝ≥0∞) (hF : Measurable F) (z : ℝ) :
    (∫⁻ y : Plane, F (Real.sqrt (z^2 + ‖y‖^2))) =
      R (2 * Real.pi) * ∫⁻ t in Ioi |z|, R t * F t := by
  let φ (u : ℝ) := Real.sqrt (z^2 + u^2)
  have hφ : φ '' Ioi 0 = Ioi |z| := by
    ext t
    constructor
    · rintro ⟨u, hu : 0 < u, rfl⟩
      exact Real.lt_sqrt_of_sq_lt (x := |z|) (by rw [sq_abs]; linarith [sq_pos_of_pos hu])
    · intro (ht : |z| < t)
      have h : 0 < t^2 - z^2 := by nlinarith [sq_abs z, abs_nonneg z]
      refine ⟨Real.sqrt (t^2-z^2), Real.sqrt_pos.2 h, ?_⟩
      simp [φ, Real.sq_sqrt h.le, Real.sqrt_sq ((abs_nonneg z).trans ht.le)]
  have hmono : MonotoneOn φ (Ioi 0) := by
    intro u hu v _ huv
    exact Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ (le_of_lt hu) huv 2) _)
  have hd (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt φ (u / φ u) (Ioi 0) u := by
    have hu' : 0 < u := hu
    have h := (((hasDerivAt_id' u).pow 2).const_add (z^2)).sqrt (by dsimp; positivity)
    convert h.hasDerivWithinAt using 1
    simp [φ]
    ring
  rw [radial volume (fun u => F (φ u)) (by unfold φ; fun_prop), ← hφ,
    lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi hd hmono]
  norm_num [Plane, Measure.toSphere_apply_univ, ENNReal.ofReal_mul]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => ?_
  have hp : 0 < φ u := by unfold φ; positivity
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hp.ne']

def axisSplit : Space ≃ᵐ ℝ × Plane :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

private theorem axisSplit_preserving : MeasurePreserving axisSplit := by
  exact ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
      (PiLp.volume_preserving_ofLp (Fin 3)))

private theorem axisSplit_norm (p : ℝ × Plane) :
    ‖axisSplit.symm p‖ = Real.sqrt (p.1^2 + ‖p.2‖^2) := by
  have e : axisSplit.symm p = WithLp.toLp 2 (Fin.cons (α := fun _ : Fin 3 => ℝ) p.1
      (WithLp.ofLp p.2)) := by
    simp [axisSplit, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    exact ⟨rfl, rfl⟩
  rw [e, ← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 _))]
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Real.norm_eq_abs]

private theorem chord {r q : ℝ} (hr : 0 < r) (hq : 0 < q) (F : ℝ → ℝ≥0∞) :
    (∫⁻ z in Ioo (-q) q, F (Real.sqrt (r^2 + q^2 - 2*r*z))) =
      ∫⁻ u in Ioo |r-q| (r+q), R (u/r) * F u := by
  let g := fun u : ℝ => (r^2 + q^2 - u^2)/(2*r)
  have hd (u : ℝ) (_hu : u ∈ Ioo |r-q| (r+q)) :
      HasDerivWithinAt g (-(u/r)) (Ioo |r-q| (r+q)) u := by
    convert (((hasDerivAt_id' u).pow 2).const_sub (r^2+q^2)).div_const
      (2*r) |>.hasDerivWithinAt using 1
    ring
  have hm : AntitoneOn g (Ioo |r-q| (r+q)) := by
    intro a ha b _ hab
    exact div_le_div_of_nonneg_right (sub_le_sub_left
      (pow_le_pow_left₀ ((abs_nonneg _).trans ha.1.le) hab 2) _) (by positivity)
  have eq (u : ℝ) (hu : 0 ≤ u) : Real.sqrt (r^2 + q^2 - 2*r*g u) = u := by
    unfold g
    rw [mul_div_cancel₀ _ (by positivity), sub_sub_cancel, Real.sqrt_sq hu]
  have hg : g '' Ioo |r-q| (r+q) = Ioo (-q) q := by
    ext z
    constructor
    · rintro ⟨u, ⟨hu,hu'⟩,rfl⟩
      have h := sq_lt_sq' (by linarith [abs_nonneg (r-q)] : -(r+q) < u) hu'
      have h' := sq_lt_sq.mpr (by rw [abs_of_pos ((abs_nonneg _).trans_lt hu)]; exact hu :
        |r-q| < |u|)
      exact ⟨(lt_div_iff₀ (by positivity : 0 < 2*r)).mpr (by nlinarith),
        (div_lt_iff₀ (by positivity : 0 < 2*r)).mpr (by nlinarith)⟩
    · rintro ⟨hz,hz'⟩
      have he : (r-q)^2 < r^2 + q^2 - 2*r*z := by nlinarith
      refine ⟨Real.sqrt (r^2 + q^2 - 2*r*z), ⟨Real.lt_sqrt_of_sq_lt (by rwa [sq_abs]),
        (Real.sqrt_lt' (by positivity)).mpr (by nlinarith)⟩, ?_⟩
      unfold g
      rw [Real.sq_sqrt ((sq_nonneg _).trans he.le), sub_sub_cancel, mul_div_cancel_left₀ _
        (by positivity)]
  rw [← hg, lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn measurableSet_Ioo hd hm]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  rw [neg_neg, eq u ((abs_nonneg _).trans hu.1.le)]

private theorem inner_shell (x : Space) (hx : x ≠ 0) (F : ℝ → ℝ → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    (∫⁻ y : Space, F ‖y‖ ‖x-y‖) =
      R (2*Real.pi) * ∫⁻ q in Ioi (0 : ℝ), R q *
        ∫⁻ u in Ioo |‖x‖-q| (‖x‖+q), R (u/‖x‖) * F q u := by
  let v : Space := EuclideanSpace.single 0 ‖x‖
  let e := (ℝ ∙ (v - x))ᗮ.reflection
  have hv : ‖v‖ = ‖x‖ := by simp [v]
  have he : e v = x := Submodule.reflection_sub hv
  let G := fun (z q : ℝ) => F q (Real.sqrt (‖x‖^2 + q^2 - 2*‖x‖*z))
  have hG : Measurable (Function.uncurry G) :=
    hF.comp (show Measurable (fun p : ℝ × ℝ =>
      (p.2, Real.sqrt (‖x‖^2 + p.2^2 - 2*‖x‖*p.1))) by fun_prop)
  have eq (y : Space) : F ‖e y‖ ‖x - e y‖ = G (y 0) ‖y‖ := by
    have hn : ‖v-y‖^2 = ‖x‖^2 + ‖y‖^2 - 2*‖x‖*y 0 := by
      rw [norm_sub_sq_real, hv]
      simp [v, EuclideanSpace.inner_single_left]
      ring
    rw [e.norm_map, show x - e y = e (v-y) by rw [map_sub, he], e.norm_map]
    unfold G
    rw [← hn, Real.sqrt_sq (norm_nonneg _)]
  rw [← e.measurePreserving.lintegral_comp_emb e.toHomeomorph.measurableEmbedding]
  simp_rw [eq]
  rw [← axisSplit_preserving.symm.lintegral_comp_emb axisSplit.symm.measurableEmbedding,
    Measure.volume_eq_prod]
  have h0 (p : ℝ × Plane) : (axisSplit.symm p) 0 = p.1 :=
    congrArg Prod.fst (axisSplit.apply_symm_apply p)
  simp_rw [h0, axisSplit_norm]
  rw [lintegral_prod _ (by exact (hG.comp (show Measurable fun p : ℝ × Plane =>
    (p.1, Real.sqrt (p.1^2 + ‖p.2‖^2)) by fun_prop)).aemeasurable)]
  let K := fun (z q : ℝ) => if |z| < q then R q * G z q else 0
  have hk : Measurable (Function.uncurry K) :=
    Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
      (measurable_snd.ennreal_ofReal.mul hG) measurable_const
  have hk' (z : ℝ) : (∫⁻ y : Plane, G z (Real.sqrt (z^2 + ‖y‖^2))) =
      R (2*Real.pi) * ∫⁻ q in Ioi (0 : ℝ), K z q := by
    rw [plane_slice (G z) (hG.comp (measurable_const.prodMk measurable_id)) z]
    congr 1
    change _ = ∫⁻ q in Ioi (0 : ℝ), (Ioi |z|).indicator (fun q => R q * G z q) q
    rw [setLIntegral_indicator measurableSet_Ioi,
      inter_eq_self_of_subset_left (Ioi_subset_Ioi (abs_nonneg z))]
  simp_rw [hk']
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hk.aemeasurable]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun q hq => ?_
  rw [← chord (norm_pos_iff.mpr hx) hq (F q), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator measurableSet_Ioo]
  exact lintegral_congr (fun z => by simp [K, G, indicator, abs_lt])

abbrev Triple := ℝ × ℝ × ℝ

def radii (p : Space × Space) : Triple := (‖p.1‖, ‖p.2‖, ‖p.1 - p.2‖)

def triangle : Set Triple := {p | |p.1-p.2.1| < p.2.2 ∧ p.2.2 < p.1+p.2.1}

theorem measurable_triangle : MeasurableSet triangle := by
  unfold triangle
  exact (measurableSet_lt (f := fun p : Triple => |p.1-p.2.1|) (g := fun p => p.2.2)
    (by fun_prop) (by fun_prop)).inter (measurableSet_lt (f := fun p : Triple => p.2.2)
      (g := fun p : Triple => p.1+p.2.1) (by fun_prop) (by fun_prop))

private theorem restrict_pos (f : ℝ → ℝ≥0∞) (h : ∀ r, r ≤ 0 → f r = 0) :
    (∫⁻ r in Ioi (0 : ℝ), f r) = ∫⁻ r, f r := by
  rw [← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun r => ?_
  by_cases hr : 0 < r
  · simp [indicator, hr]
  · simp [indicator, hr, h r (not_lt.mp hr)]

private theorem radial_shell (F : Triple → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p : Space × Space, F (radii p)) =
      ∫⁻ r, ∫⁻ q, ∫⁻ u, triangle.indicator
        (fun p => R (8 * Real.pi^2 * p.1 * p.2.1 * p.2.2) * F p) (r,q,u) := by
  let G := fun (r q u : ℝ) => triangle.indicator
    (fun p => R (u/r) * F p) (r,q,u)
  have mg : Measurable (fun p : (ℝ × ℝ) × ℝ => G p.1.1 p.1.2 p.2) := by
    have m : Measurable (fun p : Triple =>
        triangle.indicator (fun x => R (x.2.2/x.1) * F x) p) :=
      Measurable.indicator (by fun_prop) measurable_triangle
    simpa only [Function.comp_def, G, indicator] using
      m.comp (show Measurable fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.1.2,p.2) by fun_prop)
  let H := fun r => R (2*Real.pi) * ∫⁻ q in Ioi (0 : ℝ), R q * ∫⁻ u, G r q u
  have mh : Measurable H := measurable_const.mul
    (Measurable.lintegral_prod_right' (measurable_snd.ennreal_ofReal.mul mg.lintegral_prod_right'))
  have step (x : Space) (hx : x ≠ 0) :
      (∫⁻ y, F (radii (x,y))) = H ‖x‖ := by
    simp only [radii]
    rw [inner_shell x hx (fun q u => F (‖x‖,q,u))
      (hF.comp (measurable_const.prodMk measurable_id))]
    unfold H
    congr 1
    refine lintegral_congr fun q => congrArg (R q * ·) ?_
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun u => ?_
    by_cases hh : |‖x‖-q| < u ∧ u < ‖x‖+q <;> simp [indicator, G, triangle, hh]
  rw [Measure.volume_eq_prod, lintegral_prod _ (by unfold radii; fun_prop)]
  have e : (∫⁻ x : Space, ∫⁻ y, F (radii (x,y))) = ∫⁻ x : Space, H ‖x‖ :=
    lintegral_congr_ae (by filter_upwards [Measure.ae_ne volume (0 : Space)] with x hx using step x hx)
  rw [e, radial volume H mh]
  have area : (volume : Measure Space).toSphere univ = R (4 * Real.pi) := by
    apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.ofReal_ne_top |>.mp
    norm_num [ENNReal.toReal_ofReal Real.pi_pos.le, Space, Measure.toSphere_apply_univ, ENNReal.toReal_ofReal (by positivity :
      0 ≤ Real.pi * 4 / 3), ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * Real.pi)]
    ring
  rw [area, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← restrict_pos (fun r => ∫⁻ q, ∫⁻ u,
    triangle.indicator (fun p => R (8 * Real.pi^2 * p.1 * p.2.1 * p.2.2) * F p) (r,q,u))
      (by
        intro r hr
        have hz (q u : ℝ) : (r,q,u) ∉ triangle := by
          rintro ⟨h,h'⟩
          dsimp at *
          linarith [neg_le_abs (r-q)]
        simp [indicator, hz])]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  simp only [H, Space, finrank_euclideanSpace_fin, Nat.reduceSub]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← restrict_pos (fun q => ∫⁻ u,
      triangle.indicator (fun p => R (8 * Real.pi^2 * p.1 * p.2.1 * p.2.2) * F p) (r,q,u))
      (by
        intro q hq
        have hz (u : ℝ) : (r,q,u) ∉ triangle := by
          rintro ⟨h,h'⟩
          dsimp at *
          linarith [le_abs_self (r-q)]
        simp [indicator, hz])]
  refine setLIntegral_congr_fun measurableSet_Ioi fun q (hq : 0 < q) => ?_
  simp only [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u => ?_
  by_cases hu : (r,q,u) ∈ triangle
  · simp only [G, indicator_of_mem hu, ← mul_assoc]
    repeat rw [← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
    ring
  · simp [G, indicator_of_notMem hu]

/-- Pushforward on the open triangle. Its boundary has measure zero. -/
theorem map_radii : (volume : Measure (Space × Space)).map radii =
    (volume.restrict triangle).withDensity
      (fun p => R (8 * Real.pi^2 * p.1 * p.2.1 * p.2.2)) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (by unfold radii; fun_prop), radial_shell f hf,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf, ← lintegral_indicator measurable_triangle]
  have hm := Measurable.indicator (show Measurable (fun p : Triple =>
    R (8 * Real.pi^2 * p.1 * p.2.1 * p.2.2) * f p) by fun_prop) measurable_triangle
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod (α := ℝ) (β := ℝ),
    lintegral_prod _ (by exact hm.aemeasurable)]
  exact lintegral_congr fun r => (lintegral_prod _ (hm.comp
    (measurable_const.prodMk measurable_id)).aemeasurable).symm

theorem integral_radii (f : Triple → ℝ) (hf : Measurable f) :
    (∫ p : Space × Space, f (‖p.1‖, ‖p.2‖, ‖p.1-p.2‖)) =
      8 * Real.pi^2 * ∫ p in triangle, p.1 * p.2.1 * p.2.2 * f p := by
  change (∫ p, f (radii p)) = _
  rw [← integral_map (show Measurable radii by unfold radii; fun_prop).aemeasurable
    hf.aestronglyMeasurable, map_radii, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine setIntegral_congr_fun measurable_triangle fun ⟨r,q,u⟩ ⟨hu,hs⟩ => ?_
  change |r-q| < u at hu
  change u < r+q at hs
  have hr : 0 < r := by linarith [neg_le_abs (r-q)]
  have hq : 0 < q := by linarith [le_abs_self (r-q)]
  have h := (abs_nonneg _).trans_lt hu
  dsimp only
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  ring

private theorem shear (F : ℝ → ℝ → ℝ≥0∞) (hf : Measurable (Function.uncurry F)) :
    (∫⁻ r, ∫⁻ q, F r q) =
      ∫⁻ s, ∫⁻ t, R (1/2) * F ((s+t)/2) ((s-t)/2) := by
  let G := fun r s => F r (s-r)
  have hg : Measurable (Function.uncurry G) :=
    hf.comp (show Measurable fun p : ℝ × ℝ => (p.1,p.2-p.1) by fun_prop)
  have h (r : ℝ) : (∫⁻ q, F r q) = ∫⁻ s, G r s := (lintegral_sub_right_eq_self (F r) r).symm
  simp_rw [h]
  rw [lintegral_lintegral_swap hg.aemeasurable]
  refine lintegral_congr fun s => ?_
  let g := fun t : ℝ => (s+t)/2
  have he : g '' univ = univ := by
    ext r
    exact iff_of_true ⟨2*r-s, mem_univ _, by unfold g; ring⟩ (mem_univ _)
  have hd (t : ℝ) (_ : t ∈ univ) : HasDerivWithinAt g (1/2) univ t :=
    (((hasDerivAt_id' t).const_add s).div_const 2).hasDerivWithinAt
  have hm : MonotoneOn g univ := fun a _ b _ hab => by unfold g; gcongr
  have eq := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn MeasurableSet.univ hd hm
    (fun r => G r s)
  rw [he, setLIntegral_univ, setLIntegral_univ] at eq
  rw [eq]
  simp [G, g, show ∀ t : ℝ, s-(s+t)/2 = (s-t)/2 from fun t => by ring]

def stu (p : Space × Space) : Triple := (‖p.1‖+‖p.2‖, ‖p.1‖-‖p.2‖, ‖p.1-p.2‖)

def weight (s t u : ℝ) := (s^2-t^2)*u

/-- The two radial substitutions have determinant 1/2. The common factor
    left after replacing the product of radii by (s²-t²)/4 is π². -/
theorem lintegral_stu (f : Triple → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f (stu p)) = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ u in Ioo (0 : ℝ) s,
      ∫⁻ t in Ioo (-u) u, R (Real.pi^2 * weight s t u) * f (s,t,u) := by
  let F := fun p : Triple => f (p.1+p.2.1,p.1-p.2.1,p.2.2)
  have mF : Measurable F := by unfold F; fun_prop
  change (∫⁻ p, F (radii p)) = _
  let H := triangle.indicator (fun p =>
    R (8 * Real.pi^2 * p.1 * p.2.1 * p.2.2) * F p)
  have mH : Measurable H := Measurable.indicator (by fun_prop) measurable_triangle
  let K := fun r q => ∫⁻ u, H (r,q,u)
  have mK : Measurable (Function.uncurry K) :=
    Measurable.lintegral_prod_right' (mH.comp
      (show Measurable fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.1.2,p.2) by fun_prop))
  rw [radial_shell F mF]
  change (∫⁻ r, ∫⁻ q, K r q) = _
  rw [shear K mK, restrict_pos _ (by intro s hs; rw [Ioo_eq_empty_of_le hs]; simp)]
  refine lintegral_congr fun s => ?_
  let L := fun t u => R (1/2) * H ((s+t)/2,(s-t)/2,u)
  have mL : Measurable (Function.uncurry L) := measurable_const.mul
    (mH.comp (show Measurable fun p : ℝ × ℝ => ((s+p.1)/2,(s-p.1)/2,p.2) by fun_prop))
  simp only [K, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_lintegral_swap mL.aemeasurable, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun u => ?_
  by_cases h : u ∈ Ioo (0 : ℝ) s
  · rw [indicator_of_mem h, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t => ?_
    have eq : ((s+t)/2,(s-t)/2,u) ∈ triangle ↔ t ∈ Ioo (-u) u := by
      simp only [triangle, mem_ofPred_eq, mem_Ioo, show (s+t)/2-(s-t)/2=t by ring,
        show (s+t)/2+(s-t)/2=s by ring, h.2, and_true, abs_lt]
    by_cases ht : t ∈ Ioo (-u) u
    · simp only [L,H,indicator_of_mem (eq.mpr ht),indicator_of_mem ht,F,
        show (s+t)/2-(s-t)/2=t by ring, show (s+t)/2+(s-t)/2=s by ring,
        ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
      unfold weight
      congr 2
      ring
    · simp [L,H,indicator_of_notMem (mt eq.mp ht),indicator_of_notMem ht]
  · have hn (t : ℝ) : ((s+t)/2,(s-t)/2,u) ∉ triangle := by
      intro he
      apply h
      simp only [triangle, mem_ofPred_eq, show (s+t)/2-(s-t)/2=t by ring,
        show (s+t)/2+(s-t)/2=s by ring] at he
      exact ⟨(abs_nonneg _).trans_lt he.1,he.2⟩
    simp [L, H, indicator_of_notMem (hn _), indicator_of_notMem h]

end
end AtomicIonization.Unconditional.Hylleraas
