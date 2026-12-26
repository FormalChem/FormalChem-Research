module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJ2DAnalyticBridgeAndUniqueness.Part1

@[expose] public section




set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set LJBochnerKernel
open scoped Topology BigOperators

noncomputable section

namespace LJ2DAnalyticBridgeAndUniqueness

/-! ## Radial Fourier inversion -/


theorem annulus_count {ι : Type*} (s : Finset ι) (Y : ι → Point2) {b t : ℝ}
    (hb : 1/2 ≤ b) (ht : b ≤ t)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ dist (Y i) (Y j))
    (hmin : ∀ i ∈ s, b ≤ ‖Y i‖) (hmax : ∀ i ∈ s, ‖Y i‖ ≤ t) :
    (s.card : ℝ) ≤ 4*((t+1/2)^2-(b-1/2)^2) := by
  let U := ⋃ i ∈ s, Metric.ball (Y i) (1/2 : ℝ)
  have hballs : (s : Set ι).PairwiseDisjoint (fun i => Metric.ball (Y i) (1/2 : ℝ)) := by
    intro i hi j hj hij
    apply Metric.ball_disjoint_ball
    linarith [hsep i hi j hj hij]
  have harea : volume.real U = s.card * ((1/2 : ℝ)^2 * Real.pi) := by
    rw [show volume.real U = _ from measureReal_biUnion_finset hballs
      (fun _ _ => measurableSet_ball) (fun _ _ => measure_ball_ne_top)]
    simp only [disk_area _ (by norm_num : (0:ℝ) ≤ 1/2), Finset.sum_const, nsmul_eq_mul]
  have hdisj : Disjoint U (Metric.ball (0 : Point2) (b-1/2)) := by
    apply Set.disjoint_left.mpr
    intro x hx hx0
    obtain ⟨i,hi, hxi⟩ := Set.mem_iUnion₂.mp hx
    have h := dist_triangle (Y i) x 0
    rw [dist_zero_right, dist_zero_right, dist_comm (Y i)] at h
    rw [Metric.mem_ball, dist_zero_right] at hx0
    exact (not_lt_of_ge (hmin i hi)) (by linarith [Metric.mem_ball.mp hxi])
  have hsub : U ∪ Metric.ball 0 (b-1/2) ⊆ Metric.ball (0:Point2) (t+1/2) := by
    rintro x (hx|hx)
    · obtain ⟨i,hi,hxi⟩ := Set.mem_iUnion₂.mp hx
      apply Metric.mem_ball.mpr
      apply (dist_triangle x (Y i) 0).trans_lt
      rw [dist_zero_right]
      linarith [hmax i hi, Metric.mem_ball.mp hxi]
    · exact Metric.ball_subset_ball (by linarith) hx
  have hU : volume U ≠ ⊤ := (measure_mono (Set.Subset.trans Set.subset_union_left hsub)).trans_lt
    (measure_ball_lt_top (μ := volume)) |>.ne
  have h := measureReal_mono (μ := volume) hsub
  rw [measureReal_union hdisj measurableSet_ball hU measure_ball_ne_top, harea,
    disk_area _ (by linarith : 0 ≤ b-1/2), disk_area _ (by linarith : 0 ≤ t+1/2)] at h
  apply (mul_le_mul_iff_of_pos_right Real.pi_pos).mp
  linarith only [h]

def invMoment (n : ℕ) (t : ℝ) : ℝ := t⁻¹ ^ n

theorem moment_tail {c : ℝ} (hc : 0 < c) (n : ℕ) (hn : 0 < n) :
    IntegrableOn (invMoment (n+1)) (Ioi c) ∧
    ∫ t in Ioi c, invMoment (n+1) t = c⁻¹ ^ n / n := by
  let s : ℝ := -((n+1 : ℕ) : ℝ)
  have hs : s < -1 := by dsimp [s]; push_cast; linarith [Nat.cast_pos (α := ℝ).mpr hn]
  have he (t : ℝ) (ht : t ∈ Ioi c) : invMoment (n+1) t = t ^ s := by
    dsimp only [s]
    rw [Real.rpow_neg (hc.trans ht).le, Real.rpow_natCast, invMoment, inv_pow]
  refine ⟨(integrableOn_Ioi_rpow_of_lt hs hc).congr_fun (fun t ht => (he t ht).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_Ioi_rpow_of_lt hs hc]
  have he' : s + 1 = -(n:ℝ) := by dsimp [s]; push_cast; ring
  rw [he', Real.rpow_neg hc.le, Real.rpow_natCast, inv_pow]
  ring

theorem separated_tail_sum_bound {ι : Type*} (s : Finset ι) (Y : ι → Point2)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ dist (Y i) (Y j))
    (hmin : ∀ i ∈ s, Real.sqrt 3 ≤ ‖Y i‖) :
    ∑ i ∈ s, 2 * ‖Y i‖⁻¹ ^ 6 ≤ 4 / (Real.sqrt 3 - 1/2)^4 := by
  classical
  let b := (173/100 : ℝ)
  have hb : b ≤ Real.sqrt 3 := by
    dsimp [b]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  let H (i : ι) := (Ioi ‖Y i‖).indicator (fun t => 12 * invMoment 7 t)
  have hJ (i) (hi : i ∈ s) : IntegrableOn (H i) (Ioi b) ∧
      ∫ t in Ioi b, H i t = 2 * ‖Y i‖⁻¹ ^ 6 := by
    have hb' := hb.trans (hmin i hi)
    have hr : 0 < ‖Y i‖ := (by norm_num [b] : 0 < b).trans_le hb'
    have hm := moment_tail hr 6 (by decide)
    have hsub := Set.Ioi_subset_Ioi hb'
    constructor
    · apply (integrable_indicator_iff measurableSet_Ioi).mpr
      rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioi, Set.inter_eq_left.mpr hsub]
      exact hm.1.const_mul 12
    · dsimp only [H]
      rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        Set.inter_eq_left.mpr hsub, integral_const_mul, hm.2]
      ring
  let C := 48 * (1/4 - (b-1/2)^2)
  let B := fun t => 48*invMoment 5 t + 48*invMoment 6 t + C*invMoment 7 t
  have hb0 : 0 < b := by norm_num [b]
  have h5 := moment_tail hb0 4 (by decide)
  have h6 := moment_tail hb0 5 (by decide)
  have h7 := moment_tail hb0 6 (by decide)
  have hB : IntegrableOn B (Ioi b) := ((h5.1.const_mul 48).add (h6.1.const_mul 48)).add (h7.1.const_mul C)
  have hle : ∀ t ∈ Ioi b, ∑ i ∈ s, H i t ≤ B t := by
    intro t ht
    let u := s.filter (fun i => ‖Y i‖ < t)
    have hc := annulus_count u Y (b := b) (by norm_num [b]) ht.le
      (fun i hi j hj hij => hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij)
      (fun i hi => hb.trans (hmin i (Finset.mem_filter.mp hi).1))
      (fun i hi => (Finset.mem_filter.mp hi).2.le)
    have ht0 := hb0.trans ht
    have hsum : ∑ i ∈ s, H i t = (u.card:ℝ)*(12*invMoment 7 t) := by
      simp only [H, Set.indicator_apply, Set.mem_Ioi, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, u]
    rw [hsum]
    apply (mul_le_mul_of_nonneg_right hc (show 0 ≤ 12 * invMoment 7 t by unfold invMoment; positivity)).trans_eq
    dsimp [B, C, invMoment]
    field_simp [ht0.ne']
    ring
  have h := setIntegral_mono_on (integrable_finsetSum _ (fun i hi => (hJ i hi).1)) hB measurableSet_Ioi hle
  rw [integral_finsetSum _ (fun i hi => (hJ i hi).1),
    Finset.sum_congr rfl (fun i hi => (hJ i hi).2)] at h
  apply h.trans
  dsimp only [B]
  have h56 : IntegrableOn (fun t => 48*invMoment 5 t + 48*invMoment 6 t) (Ioi b) :=
    (h5.1.const_mul 48).add (h6.1.const_mul 48)
  rw [integral_add h56 (h7.1.const_mul C),
    integral_add (h5.1.const_mul 48) (h6.1.const_mul 48)]
  simp only [integral_const_mul, h5.2, h6.2, h7.2]
  have hu : Real.sqrt 3 ≤ 174/100 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hd : (Real.sqrt 3 - 1/2)^4 ≤ ((174/100:ℝ)-1/2)^4 :=
    pow_le_pow_left₀ (by dsimp [b] at hb; linarith) (by linarith) _
  rw [le_div_iff₀ (pow_pos (by dsimp [b] at hb; linarith : 0 < Real.sqrt 3-1/2) _)]
  norm_num [C, b] at hd ⊢
  linarith

def localEnergy (P : Set Point2) (x : Point2) : ℝ :=
  ∑' y : P, ljPotential ‖y.1-x‖

theorem localEnergy_eq_off_diagonal (P : Set Point2) (x : Point2) :
    localEnergy P x = ∑' y : (P \ {x} : Set Point2), ljPotential ‖y.1-x‖ :=
  tsum_eq_tsum_sdiff_singleton (f := fun y : Point2 => ljPotential ‖y-x‖) P (b := x) (by simp [ljPotential])

/-- The disk packing estimate applies to the full infinite configuration by absolute convergence. -/
theorem no_equilateral_local_energy_lower_bound {a : ℝ} (ha : 98/100 ≤ a) (P : Set Point2)
    (x : Point2) (hx : x ∈ P)
    (hsep : ∀ y ∈ P, ∀ z ∈ P, y ≠ z → a ≤ ‖y-z‖)
    (hnear : ∀ s : Finset Point2, (∀ y ∈ s, y ∈ P ∧ ‖y-x‖ = a) → s.card ≤ 3)
    (hgap : ∀ y ∈ P, y ≠ x → ‖y-x‖ ≠ a → Real.sqrt 3*a ≤ ‖y-x‖) :
    Summable (fun y : P => ljPotential ‖y.1-x‖) ∧
    -3 - 4/(a^6*(Real.sqrt 3-1/2)^4) ≤ localEnergy P x ∧
    -(13/2 : ℝ) < -3 - 4/(a^6*(Real.sqrt 3-1/2)^4) := by
  classical
  let f (p : P) := -ljPotential ‖p.1-x‖
  have ha0 : 0 < a := by linarith
  have hpos (p : P) : 0 ≤ f p := by
    by_cases he : p.1 = x
    · simp [f, he, ljPotential]
    have hr := hsep p.1 p.2 x hx he
    have ht := a2_pair_potential_strictly_neg (a := ‖p.1-x‖) (by linarith) (q := 1) (by decide)
    simpa [f] using ht.le
  let Y (p : P) := a⁻¹ • (p.1-x)
  have hY (p : P) : ‖Y p‖ = ‖p.1-x‖ / a := by
    simp [Y, norm_smul, abs_of_pos ha0, div_eq_inv_mul]
  have hf s : ∑ p ∈ s, f p ≤ 3 + 4/(a^6*(Real.sqrt 3-1/2)^4) := by
    let near := s.filter (fun p : P => ‖p.1-x‖ = a)
    let far := s.filter (fun p : P => p.1 ≠ x ∧ ‖p.1-x‖ ≠ a)
    have hn : (near.card : ℝ) ≤ 3 := by
      have h := hnear (near.image Subtype.val) (by
        intro y hy
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
        exact ⟨p.2, (Finset.mem_filter.mp hp).2⟩)
      rw [Finset.card_image_of_injective _ Subtype.val_injective] at h
      exact_mod_cast h
    have ht := separated_tail_sum_bound far Y (by
      intro i hi j hj hij
      have h := hsep _ i.2 _ j.2 (Subtype.val_injective.ne hij)
      rw [dist_eq_norm, show Y i-Y j = a⁻¹ • (i.val-j.val) by simp [Y, ← smul_sub],
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha0), ← div_eq_inv_mul]
      exact (one_le_div ha0).mpr h) (by
        intro i hi
        have h := (Finset.mem_filter.mp hi).2
        rw [hY, le_div_iff₀ ha0]
        exact hgap i.1 i.2 h.1 h.2)
    have hpoint (p : P) : f p ≤ (if ‖p.1-x‖ = a then 1 else 0) +
        (if p.1 ≠ x ∧ ‖p.1-x‖ ≠ a then (2 * ‖Y p‖⁻¹^6)/a^6 else 0) := by
      by_cases he : p.1 = x
      · simp [f, he, ha0.ne, ljPotential]
      by_cases hn : ‖p.1-x‖ = a
      · simp [hn, f]; linarith [ljPotential_ge_neg_one a]
      · simp only [hn, he, ne_eq, not_false_eq_true, and_self, ↓reduceIte, zero_add,
          hY, inv_div, div_pow, f, ljPotential]
        have hcancel : 2 * (a ^ 6 / ‖p.1-x‖^6) / a^6 = 2 * ‖p.1-x‖⁻¹^6 := by
          rw [inv_pow]; field_simp [ha0.ne', norm_ne_zero_iff.mpr (sub_ne_zero.mpr he)]
        rw [hcancel]
        linarith [show 0 ≤ ‖p.1-x‖⁻¹^12 by positivity]
    calc
      _ ≤ _ := Finset.sum_le_sum (fun p _ => hpoint p)
      _ = near.card + (∑ p ∈ far, 2*‖Y p‖⁻¹^6)/a^6 := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_filter, near, far,
          Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_div]
      _ ≤ _ := by
        rw [show 4/(a^6*(Real.sqrt 3-1/2)^4) = (4/(Real.sqrt 3-1/2)^4)/a^6 by rw [div_div, mul_comm (a^6)]]
        exact add_le_add hn (div_le_div_of_nonneg_right ht (pow_nonneg ha0.le _))
  have hs := summable_of_sum_le hpos hf
  have ht := hs.tsum_le_of_sum_le hf
  simp only [f, tsum_neg] at ht
  refine ⟨by simpa [f] using hs.neg, ?_, local_energy_bound_strict ha⟩
  unfold localEnergy
  linarith

def a2Grid (p0 v1 v2 : Point2) : Set Point2 :=
  {z | ∃ m n : ℤ, z = p0 + (m:ℝ) • v1 + (n:ℝ) • v2}

def a2Set (a : ℝ) : Set Point2 := range (fun p : ℤ × ℤ => a • a2Vec p.1 p.2)

theorem frame_isometry {a : ℝ} (ha : 0 < a) (o u v : Point2)
    (hu : ‖u‖ = a) (hv : ‖v‖ = a) (huv : ‖u-v‖ = a) :
    ∃ T : Point2 → Point2, Isometry T ∧ a2Grid o u v = T '' a2Set a := by
  let U := a⁻¹ • u
  let V := a⁻¹ • v
  have nU : ‖U‖ = 1 := by simp [U, norm_smul, abs_of_pos ha, hu, ha.ne']
  have nV : ‖V‖ = 1 := by simp [V, norm_smul, abs_of_pos ha, hv, ha.ne']
  have nUV : ‖U-V‖ = 1 := by simp [U,V,← smul_sub, norm_smul, abs_of_pos ha, huv, ha.ne']
  have hinner := norm_sub_sq_real U V
  rw [nU,nV,nUV] at hinner
  have hI : inner ℝ U V = 1/2 := by linarith
  let coeff (x : Point2) := x 1 / Real.sqrt 3
  let L (x : Point2) := (x 0 - coeff x) • U + (2*coeff x) • V
  let T (x : Point2) := o + L x
  have hQ (b c : ℝ) : ‖b • U + c • V‖^2 = b^2+b*c+c^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      (real_inner_self_eq_norm_sq U).trans (congrArg (·^2) nU),
      (real_inner_self_eq_norm_sq V).trans (congrArg (·^2) nV), hI, (real_inner_comm U V).trans hI]
    ring
  have hn (x : Point2) : ‖L x‖ = ‖x‖ := by
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
    dsimp only [L]
    rw [hQ,EuclideanSpace.norm_sq_eq]
    simp [coeff, Fin.sum_univ_two]
    field_simp [show Real.sqrt 3 ≠ 0 by positivity]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
      show (x 1)^2 * Real.sqrt 3^2 = (x 1)^2*3 by rw [Real.sq_sqrt (by norm_num)],
      show (x 0)^2 * Real.sqrt 3^2 = (x 0)^2*3 by rw [Real.sq_sqrt (by norm_num)]]
  have hT : Isometry T := by
    apply Isometry.of_dist_eq
    intro x y
    simp only [T, dist_eq_norm, add_sub_add_left_eq_sub]
    rw [← hn (x-y)]
    congr 1
    dsimp [L,coeff]
    simp only [sub_div, sub_smul, mul_sub]
    module
  have hsite (m n : ℤ) : T (a • a2Vec m n) = o + (m:ℝ) • u + (n:ℝ) • v := by
    have hcoeff : coeff (a • a2Vec m n) = a*n/2 := by
      change (a * (Real.sqrt 3 * n / 2)) / Real.sqrt 3 = _
      field_simp [show Real.sqrt 3 ≠ 0 by positivity]
    dsimp only [T,L]
    rw [hcoeff]
    change o + ((a * ((m:ℝ)+n/2)-a*n/2) • U + (2*(a*n/2)) • V) = _
    simp only [U,V,smul_smul]
    rw [show (a * ((m:ℝ)+n/2)-a*n/2)*a⁻¹ = m by field_simp [ha.ne']; ring,
        show (2*(a*n/2))*a⁻¹ = n by field_simp [ha.ne']]
    abel
  refine ⟨T,hT,?_⟩
  ext z
  constructor
  · rintro ⟨m,n,rfl⟩
    exact ⟨a • a2Vec m n, ⟨(m,n),rfl⟩, hsite m n⟩
  · rintro ⟨_,⟨⟨m,n⟩,rfl⟩,rfl⟩
    exact ⟨m,n,hsite m n⟩

theorem local_grid_comparison {a : ℝ} (ha : 891/1000 ≤ a) {P : Set Point2}
    {T : Point2 → Point2} (hT : Isometry T) (hP : P ⊆ T '' a2Set a) {x : Point2} (hx : x ∈ P) :
    (P = T '' a2Set a → localEnergy P x = 2*e_lat Z_A2_6 Z_A2_12 a) ∧
    (P ≠ T '' a2Set a → 2*e_lat Z_A2_6 Z_A2_12 a < localEnergy P x) := by
  classical
  have ha0 : 0 < a := by linarith
  let loc (i : Site) := T (a • a2Vec i.1 i.2)
  have hrange : T '' a2Set a = range loc := by rw [a2Set, ← range_comp]; rfl
  rw [hrange] at hP ⊢
  obtain ⟨p,rfl⟩ := hP hx
  let loc' (d : Site) := loc (p+d)
  have hsur : range loc' = range loc := by
    ext z
    constructor
    · rintro ⟨d,rfl⟩; exact ⟨p+d,rfl⟩
    · rintro ⟨q,rfl⟩; exact ⟨q-p,by simp [loc',add_comm p]⟩
  have hnorm (d : Site) : ‖loc' d-loc p‖ = ‖a • a2Vec d.1 d.2‖ := by
    rw [← dist_eq_norm, show loc' d = T (a • a2Vec (p+d).1 (p+d).2) from rfl,
      show loc p = T (a • a2Vec p.1 p.2) from rfl, hT.dist_eq, dist_eq_norm, ← smul_sub]
    congr 2
    ext j
    fin_cases j <;> simp [a2Vec] <;> ring
  have hinj : Function.Injective loc' := by
    intro d e h
    have he := smul_right_injective _ ha0.ne' (hT.injective h)
    have h1 := congrArg (fun x : Point2 => x 1) he
    have h0 := congrArg (fun x : Point2 => x 0) he
    simp [a2Vec, Prod.fst_add, Prod.snd_add] at h1 h0
    rw [h1] at h0
    exact Prod.ext (by exact_mod_cast add_left_cancel (add_right_cancel h0)) h1
  let D := loc' ⁻¹' P
  have hImage : loc' '' D = P := Set.image_preimage_eq_of_subset (hsur ▸ hP)
  have hlocal : localEnergy P (loc p) = ∑' d, D.indicator (latticePair a) d := by
    unfold localEnergy
    rw [← hImage, tsum_image (s := D) (fun y : Point2 => ljPotential ‖y-loc p‖) hinj.injOn,
      ← tsum_subtype D (latticePair a)]
    exact tsum_congr (fun d => congrArg ljPotential (hnorm d))
  have hn {d : Site} (hd : d ≠ 0) : latticePair a d < 0 := by
    have hq := quad_pos ⟨d,hd⟩
    let q := (a2QuadForm d.1 d.2).toNat
    have hcast : (q : ℝ) = (a2QuadForm d.1 d.2 : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (a2QuadForm_nonneg d.1 d.2)
    have hq1 : 1 ≤ q := by exact_mod_cast (show (0:ℝ) < q by rwa [hcast])
    have h := a2_pair_potential_strictly_neg ha hq1
    simpa [latticePair, norm_smul, abs_of_pos ha0, hcast, ← a2Vec_norm_sq, Real.sqrt_sq (norm_nonneg _)] using h
  have hs := latticePair_hasSum ha0
  constructor
  · intro hfull
    have hD : D = univ := Set.eq_univ_of_forall fun d => by
      change loc' d ∈ P
      rw [hfull, ← hsur]
      exact mem_range_self d
    rw [hlocal, hD, Set.indicator_univ, hs.tsum_eq]
  intro hproper
  obtain ⟨z,hz,hzP⟩ := Set.exists_of_ssubset (Set.ssubset_iff_subset_ne.mpr ⟨hP,hproper⟩)
  rw [← hsur] at hz
  obtain ⟨d,rfl⟩ := hz
  have hd : d ≠ 0 := by rintro rfl; exact hzP (by simpa [loc'] using hx)
  rw [hlocal, ← hs.tsum_eq]
  apply hs.summable.tsum_lt_tsum (i := d) _ _ (hs.summable.indicator D)
  · intro j
    by_cases hj : j ∈ D
    · simp [Set.indicator_of_mem hj]
    · rw [Set.indicator_of_notMem hj]
      exact (hn (fun he => hj (by simpa [D,loc',he] using hx))).le
  · rw [Set.indicator_of_notMem (show d ∉ D from hzP)]
    exact hn hd

/-- Per-particle energy for a cell containing the sites indexed by the motif. -/
def motifEnergy {M : ℕ} (P : Set Point2) (motif : Fin M → Point2) : ℝ :=
  (∑ i, localEnergy P (motif i)) / (2*M)

theorem proper_a2_sublattice_strictly_higher_energy {a : ℝ} (ha : 891/1000 ≤ a)
    {o u v : Point2} (hu : ‖u‖ = a) (hv : ‖v‖ = a) (huv : ‖u-v‖ = a)
    {P : Set Point2} (hP : P ⊂ a2Grid o u v) {M : ℕ} (hM : 0 < M)
    (motif : Fin M → Point2) (hmem : ∀ i, motif i ∈ P) :
    e_lat Z_A2_6 Z_A2_12 a < motifEnergy P motif := by
  obtain ⟨T,hT,hgrid⟩ := frame_isometry (by linarith : 0 < a) o u v hu hv huv
  rw [hgrid] at hP
  have : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  have he := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun (i : Fin M) _ => (local_grid_comparison ha hT hP.le (hmem i)).2 hP.ne)
  rw [motifEnergy, lt_div_iff₀ (by positivity)]
  simpa [mul_comm, mul_assoc, mul_left_comm] using he

/-- A full-rank period lattice and a nonredundant motif in its quotient. -/
structure PeriodicConfiguration (M : ℕ) where
  periods : Module.Basis (Fin 2) ℝ Point2
  motif : Fin M → Point2
  distinctCosets : ∀ i j : Fin M, ∀ m n : ℤ,
    motif i = motif j + (m : ℝ) • periods 0 + (n : ℝ) • periods 1 → i = j

def PeriodicConfiguration.sites {M : ℕ} (C : PeriodicConfiguration M) : Set Point2 :=
  {x | ∃ i, x ∈ a2Grid (C.motif i) (C.periods 0) (C.periods 1)}

def PeriodicConfiguration.energy {M : ℕ} (C : PeriodicConfiguration M) : ℝ :=
  motifEnergy C.sites C.motif

theorem a2_periodic_global_uniqueness {a : ℝ} (ha : 98/100 ≤ a)
    {M : ℕ} (hM : 0 < M) (C : PeriodicConfiguration M)
    (henergy : C.energy = e_tri Z_A2_6 Z_A2_12)
    (hd : ∀ x ∈ C.sites, ∀ y ∈ C.sites, x ≠ y →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℤ) % 36 ∈ mod36Residues ∧ ‖x-y‖^2 = (q:ℝ)*a^2) :
    ∃ T : Point2 → Point2, Isometry T ∧ C.sites = T '' a2Set a := by
  classical
  have he := e_tri_lt_neg_thirteen_fourths
  let P := C.sites
  have ha0 : 0 < a := by linarith
  have hm (i) : C.motif i ∈ P := ⟨i, 0, 0, by simp⟩
  have hs (x) (hx : x ∈ P) (y) (hy : y ∈ P) (hxy : x ≠ y) :
      ∃ q : ℕ, 1 ≤ q ∧ q ≠ 2 ∧ ‖x-y‖^2 = (q:ℝ)*a^2 := by
    obtain ⟨q,hq,hr,h⟩ := hd x hx y hy hxy
    refine ⟨q,hq,?_,h⟩
    rintro rfl
    norm_num [mod36Residues] at hr
  have hsep (x) (hx : x ∈ P) (y) (hy : y ∈ P) (hne : x ≠ y) : a ≤ ‖x-y‖ := by
    obtain ⟨q,hq,_,h⟩ := hs x hx y hy hne
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith [mul_le_mul_of_nonneg_right hq' (sq_nonneg a), norm_nonneg (x-y)]
  have hgap (x) (hx : x ∈ P) (y) (hy : y ∈ P) (hne : y ≠ x) (hneq : ‖y-x‖ ≠ a) :
      Real.sqrt 3*a ≤ ‖y-x‖ := by
    obtain ⟨q,hq,h2,h⟩ := hs y hy x hx hne
    have h1 : q ≠ 1 := by rintro rfl; simp at h; exact hneq ((sq_eq_sq₀ (norm_nonneg _) ha0.le).mp h)
    have hq' : (3 : ℝ) ≤ q := by exact_mod_cast (by omega : 3 ≤ q)
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num),h]
    exact mul_le_mul_of_nonneg_right hq' (sq_nonneg a)
  have htriangle : ∃ o ∈ P, ∃ u ∈ P, ∃ v ∈ P,
      ‖u-o‖ = a ∧ ‖v-o‖ = a ∧ ‖u-v‖ = a := by
    by_contra hnone
    have hnear (x) (hx : x ∈ P) (s : Finset Point2)
        (h : ∀ y ∈ s, y ∈ P ∧ ‖y-x‖ = a) : s.card ≤ 3 := by
      by_contra! hcard
      obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
        (α := Fin 4) (β := ↥s) (by simpa using (show 4 ≤ s.card by omega))
      let y (i : Fin 4) := (j i : Point2)
      have hy (i) := h (y i) (j i).2
      obtain ⟨i,k,_,hik⟩ := four_neighbors_force_equilateral_triangle ha0 x y
        (fun i => (hy i).2) (fun i k hik =>
          hs _ (hy i).1 _ (hy k).1 ((Subtype.val_injective.comp j.injective).ne hik))
      exact hnone ⟨x,hx,y i,(hy i).1,y k,(hy k).1,(hy i).2,(hy k).2,hik⟩
    have hrow (i : Fin M) : -(13/2 : ℝ) < localEnergy P (C.motif i) := by
      obtain ⟨_,hl,ht⟩ := no_equilateral_local_energy_lower_bound ha P (C.motif i) (hm i)
        hsep (hnear _ (hm i)) (hgap _ (hm i))
      exact ht.trans_le hl
    have : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
    have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hrow i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hc : -(13/4 : ℝ) < C.energy := by
      change -(13/4 : ℝ) < (∑ i, localEnergy P (C.motif i)) / (2*(M:ℝ))
      rw [lt_div_iff₀ (by positivity)]
      linarith
    linarith
  obtain ⟨o,ho,u,hu,v,hv,huo,hvo,huv⟩ := htriangle
  have hgrid : P ⊆ a2Grid o (u-o) (v-o) :=
    equilateral_triangle_forces_a2_sublattice ha0 P (fun x hx y hy hxy => by
      obtain ⟨q,hq,_,h⟩ := hs x hx y hy hxy; exact ⟨q,hq,h⟩) ho hu hv huo hvo huv
  have hdiff : ‖(u-o)-(v-o)‖ = a := by simpa using huv
  obtain ⟨T,hT,himg⟩ := frame_isometry ha0 o (u-o) (v-o) huo hvo hdiff
  refine ⟨T,hT,?_⟩
  rw [← himg]
  apply hgrid.antisymm
  by_contra h
  have hstrict := proper_a2_sublattice_strictly_higher_energy (by linarith : 891/1000 ≤ a)
    huo hvo hdiff (show P ⊂ a2Grid o (u-o) (v-o) from ⟨hgrid,h⟩) hM C.motif hm
  have hopt := (a2_optimal_scaling_energy _ _ Z_A2_6_pos Z_A2_12_pos).1 a ha0
  change e_lat _ _ _ < C.energy at hstrict
  linarith

theorem a2_periodic_optimal_spacing {a : ℝ} (ha : 98/100 ≤ a)
    {M : ℕ} (hM : 0 < M) (C : PeriodicConfiguration M)
    (henergy : C.energy = e_tri Z_A2_6 Z_A2_12)
    (hd : ∀ x ∈ C.sites, ∀ y ∈ C.sites, x ≠ y →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℤ) % 36 ∈ mod36Residues ∧ ‖x-y‖^2 = (q:ℝ)*a^2) :
    a = a_star Z_A2_6 Z_A2_12 ∧
    ∃ T : Point2 → Point2, Isometry T ∧ C.sites = T '' a2Set (a_star Z_A2_6 Z_A2_12) := by
  obtain ⟨T,hT,hP⟩ := a2_periodic_global_uniqueness ha hM C henergy hd
  have hrow (i) : localEnergy C.sites (C.motif i) = 2 * e_lat Z_A2_6 Z_A2_12 a :=
    (local_grid_comparison (by linarith : 891/1000 ≤ a) hT hP.le
      (show C.motif i ∈ C.sites from ⟨i,0,0,by simp⟩)).1 hP
  have he : C.energy = e_lat Z_A2_6 Z_A2_12 a := by
    simp only [PeriodicConfiguration.energy, motifEnergy, hrow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [show (M:ℝ) ≠ 0 by positivity]
  have hscale := ((a2_optimal_scaling_energy _ _ Z_A2_6_pos Z_A2_12_pos).2.2 a
    (by linarith)).mp (he.symm.trans henergy)
  exact ⟨hscale,T,hT,hscale ▸ hP⟩

end LJ2DAnalyticBridgeAndUniqueness
end
