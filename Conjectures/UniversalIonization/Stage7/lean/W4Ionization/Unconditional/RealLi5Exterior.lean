import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealRadialIntegrals
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHe4Exterior
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealExteriorIMS
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHydrogenGap
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.LithiumDianion.Li5Tail

noncomputable section
open OAI.CoulombAtom MeasureTheory Filter
open scoped Topology ContDiff InnerProductSpace

namespace W4Ionization.Unconditional

set_option maxHeartbeats 1000000

def dValues : ℕ → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 1 / 2
  | 3 => 173205 / 100000
  | 4 => 3674234 / 1000000
  | 5 => 6324555 / 1000000
  | _ => 0

namespace Li5Exterior
variable {n : ℕ} {s : Finset (Fin n)} {x : Configuration n} {R L q : ℝ}

def rep (s : Finset (Fin n)) (x : Configuration n) :=
  (1/2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, 1 / ‖x i - x j‖

def potential (s : Finset (Fin n)) (x : Configuration n) (q : ℝ) :=
  (∑ i ∈ s, -(q / ‖x i‖)) + rep s x

def score (m : ℕ) (q : ℝ) :=
  (Finset.range (m+1)).sup' ⟨0, by simp⟩ fun i => q * (i : ℝ) - (dValues i : ℝ)

private lemma cubic {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    3 * b^2 ≤ 2 * b^3 * (1/a) + a^2 := by
  field_simp
  linarith only [show 0 ≤ (a-b)^2 * (a+2*b) by positivity]

private lemma distance_sq (hr : ∀ i ∈ s, ‖x i‖ = R) :
    (∑ i ∈ s, ∑ j ∈ s, ‖x i - x j‖^2) =
      2 * ((s.card : ℝ)^2 * R^2 - ‖∑ i ∈ s, x i‖^2) := by
  have he (i) (hi : i ∈ s) : (∑ j ∈ s, ‖x i - x j‖^2) =
      s.card * (R^2 + R^2) - 2 * ⟪x i, ∑ j ∈ s, x j⟫_ℝ := by
    rw [inner_sum, Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j hj => by rw [norm_sub_sq_real, hr i hi, hr j hj]; ring
  rw [Finset.sum_congr rfl he, Finset.sum_sub_distrib, ← Finset.mul_sum _ _ (2 : ℝ),
    ← sum_inner, real_inner_self_eq_norm_sq, Finset.sum_const, nsmul_eq_mul]
  ring

private lemma sphere (hm : s.card ≤ 5) (hR : 0 < R)
    (hx : Set.InjOn x ↑s) (hr : ∀ i ∈ s, ‖x i‖ = R) :
    (dValues s.card : ℝ) / R ≤ rep s x := by
  by_cases h : 2 ≤ s.card
  · let r : ℝ := s.card
    let M := r * (r-1) / 2
    let u := Real.sqrt (2*r/(r-1))
    let b := R*u
    have hr2 : 2 ≤ r := by unfold r; exact_mod_cast h
    have hr1 : 0 < r-1 := by linarith
    have hr0 : 0 < r := by linarith
    have hu : 0 < u := by unfold u; positivity
    have hb : 0 < b := mul_pos hR hu
    have hu2 : u^2 = 2*r/(r-1) := Real.sq_sqrt (by positivity)
    have hb2 : r^2 * R^2 = M * b^2 := by
      rw [show b^2 = R^2*u^2 from mul_pow _ _ _, hu2]
      unfold M
      field_simp
    have hd : (dValues s.card : ℝ) * u ≤ M := by
      apply le_of_sq_le_sq _ (by unfold M; positivity)
      rw [mul_pow, hu2]
      unfold M r
      generalize s.card = k at h hm ⊢
      interval_cases k <;> norm_num [dValues]
    have hp (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
        3*b^2 - (if i = j then 3*b^2 else 0) ≤
          2*b^3*(1/‖x i-x j‖) + ‖x i-x j‖^2 := by
      split_ifs with hij
      · subst j; simp
      rw [sub_zero]
      exact cubic (norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => hij (hx hi hj he)))) hb
    have ht := Finset.sum_le_sum fun i hi => Finset.sum_le_sum (hp i hi)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq] at ht
    rw [Finset.sum_congr (s₁ := s) (f := fun i => if i ∈ s then 3*b^2 else 0)
      rfl (fun i hi => ite_eq_left hi), Finset.sum_const, nsmul_eq_mul, distance_sq hr] at ht
    have hrep : M ≤ rep s x * b := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hb)
      unfold rep
      change 3 * (r * (r * b^2)) - r * (3*b^2) ≤ _ + 2*(r^2 * R^2 - _) at ht
      rw [hb2, show 3 * (r * (r * b^2)) - r * (3*b^2) = 6*M*b^2 by unfold M; ring] at ht
      linarith only [ht, sq_nonneg ‖∑ i ∈ s, x i‖]
    apply le_of_mul_le_mul_right _ hb
    refine le_trans (le_of_eq ?_) (hd.trans hrep)
    unfold b
    field_simp
  · have he : dValues s.card = 0 := by
      generalize s.card = k at h ⊢
      interval_cases k <;> rfl
    rw [he, Rat.cast_zero, zero_div]
    unfold rep
    positivity

/-- Cylindrical integration and rotation in newton_potential, with constant
density on the solid ball. The offset is measured from the pole. -/
private lemma ball_average {c : Space} {ρ : ℝ} (hρ : 0 < ρ) (hc : ρ < ‖c‖) :
    IntegrableOn (fun y => 1 / ‖c-y‖) (Metric.ball (0 : Space) ρ) ∧
    (∫ y in Metric.ball (0 : Space) ρ, 1 / ‖c-y‖) =
      volume.real (Metric.ball (0 : Space) ρ) * (1/‖c‖) := by
  let g := (Set.Iio ρ).indicator (fun _ : ℝ => (1 : ℝ))
  have hi : IntegrableOn (fun t => g t*t^2) (Set.Ioi 0) := by
    have he : (fun t => g t*t^2) = (Set.Iio ρ).indicator (fun t => t^2) := by
      ext t; by_cases ht : t < ρ <;> simp [g, ht]
    rw [he, integrableOn_indicator_iff measurableSet_Iio.nullMeasurableSet]
    exact (continuous_id.pow 2).continuousOn.integrableOn_compact
      (isCompact_Icc (a := 0) (b := ρ)) |>.mono_set (fun t ht => ⟨le_of_lt ht.2, le_of_lt ht.1⟩)
  obtain ⟨ha, he⟩ := newton_potential g (measurable_const.indicator measurableSet_Iio)
    hi c (norm_pos_iff.mp (hρ.trans hc))
  have eg : (fun y : Space => g ‖y‖ / ‖c-y‖) =
      (Metric.ball 0 ρ).indicator (fun y => 1 / ‖c-y‖) := by
    ext y; by_cases hy : ‖y‖ < ρ <;> simp [g, Metric.mem_ball, hy, Set.indicator]
  rw [eg, integrable_indicator_iff measurableSet_ball] at ha
  rw [eg, integral_indicator measurableSet_ball] at he
  have ev : volume.real (Metric.ball (0 : Space) ρ) = ∫ y : Space, g ‖y‖ := by
    rw [show (fun y : Space => g ‖y‖) = (Metric.ball 0 ρ).indicator (fun _ => (1 : ℝ))
        by ext y; simp [g, Set.indicator, Metric.mem_ball],
      integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one]
  refine ⟨ha, ?_⟩
  rw [he, ev, integral_radial, mul_assoc (4 * Real.pi), ← integral_mul_const]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  by_cases ht : t < ρ
  · rw [max_eq_left (ht.trans hc).le]; ring
  simp [g, ht]

private def single (s : Finset (Fin n)) (x : Configuration n) (q : ℝ) (z : Space) :=
  -q * (1 / ‖z‖) + ∑ j ∈ s, 1 / ‖z - x j‖

private lemma mean {z : Space} {ρ : ℝ} (hρ : 0 < ρ) (hz : ρ < ‖z‖)
    (hj : ∀ j ∈ s, ρ < ‖z-x j‖) (q : ℝ) :
    IntegrableOn (fun y => single s x q (z-y)) (Metric.ball (0 : Space) ρ) ∧
    (∫ y in Metric.ball (0 : Space) ρ, single s x q (z-y)) =
      volume.real (Metric.ball (0 : Space) ρ) * single s x q z := by
  have hi := (ball_average hρ hz).1.const_mul (-q)
  have hi' := fun j h => (ball_average hρ (hj j h)).1
  unfold single
  simp_rw [sub_right_comm z _ (x _)]
  refine ⟨hi.add (integrable_finsetSum _ hi'), ?_⟩
  rw [integral_add hi (integrable_finsetSum _ hi'), integral_const_mul, (ball_average hρ hz).2,
    integral_finsetSum _ hi', mul_add, Finset.mul_sum, mul_left_comm (-q)]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j h => (ball_average hρ (hj j h)).2)

/- Minimize away from every pole. On the minimum set, maximize the radius.
A solid ball about an interior maximizer would contain a larger minimizer. -/
private lemma boundary {z₀ : Space} (q : ℝ) (hR : 0 < R)
    (hz₀ : R ≤ ‖z₀‖) (hL : ‖z₀‖ ≤ L) (hj : ∀ j ∈ s, z₀ ≠ x j) :
    ∃ z, (‖z‖ = R ∨ ‖z‖ = L) ∧ (∀ j ∈ s, z ≠ x j) ∧
      single s x q z ≤ single s x q z₀ := by
  let f := single s x q
  let C := |f z₀| + |q| / R + 2
  let δ := 1 / C
  have hp : 0 < C := by unfold C; positivity
  have hd : 0 < δ := by unfold δ; positivity
  have far (z : Space) (hz : R ≤ ‖z‖) (hne : ∀ j ∈ s, z ≠ x j) (hf : f z ≤ f z₀)
      (j) (h : j ∈ s) : δ < ‖z-x j‖ := by
    have hs := Finset.single_le_sum (f := fun l => 1 / ‖z-x l‖)
      (fun _ _ => by positivity) h
    have hq : q / ‖z‖ ≤ |q| / R :=
      div_le_div₀ (abs_nonneg _) (le_abs_self q) hR hz
    have hc : 1 / ‖z-x j‖ < C := by
      change -q * (1/‖z‖) + _ ≤ _ at hf
      rw [neg_mul, mul_one_div] at hf
      unfold C
      linarith only [hs, hf, hq, le_abs_self (f z₀)]
    exact (div_lt_iff₀ hp).mpr (by
      rw [mul_comm]; exact (div_lt_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hne j h)))).mp hc)
  let K := {z : Space | R ≤ ‖z‖ ∧ ‖z‖ ≤ L ∧ ∀ j ∈ s, δ ≤ ‖z-x j‖}
  have h0 : z₀ ∈ K := ⟨hz₀,hL,fun j h => (far z₀ hz₀ hj le_rfl j h).le⟩
  have hK : IsCompact K := by
    apply (isCompact_closedBall (0 : Space) L).of_isClosed_subset
    · have hi : IsClosed {z : Space | ∀ j ∈ s, δ ≤ ‖z-x j‖} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun j => isClosed_iInter fun _ =>
          isClosed_le continuous_const (continuous_id.sub continuous_const).norm
      exact (isClosed_le continuous_const continuous_norm).inter
        ((isClosed_le continuous_norm continuous_const).inter hi)
    exact fun z hz => by simpa using hz.2.1
  have ne (z) (hz : z ∈ K) (j) (h : j ∈ s) : z ≠ x j :=
    sub_ne_zero.mp (norm_pos_iff.mp (hd.trans_le (hz.2.2 j h)))
  have cf : ContinuousOn f K := by
    exact continuousOn_const.mul (continuousOn_const.div (s := K) continuous_norm.continuousOn
      (fun z hz => (hR.trans_le hz.1).ne')) |>.add
        (continuousOn_finsetSum _ fun j h => continuousOn_const.div (s := K)
          (continuous_id.sub continuous_const).norm.continuousOn
          (fun z hz => (hd.trans_le (hz.2.2 j h)).ne'))
  obtain ⟨w, hw, hwmin⟩ := hK.exists_isMinOn ⟨_,h0⟩ cf
  have hS : IsCompact (K ∩ f ⁻¹' {f w}) := hK.of_isClosed_subset
    (cf.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton) Set.inter_subset_left
  obtain ⟨z, ⟨hz, hzw⟩, hmax⟩ := hS.exists_isMaxOn ⟨w,hw,rfl⟩ continuous_norm.continuousOn
  change f z = f w at hzw
  have hmin (v) (hv : v ∈ K) : f z ≤ f v := hzw.le.trans (hwmin hv)
  refine ⟨z, ?_, ne z hz, hmin _ h0⟩
  by_contra! h
  have hlo := hz.1.lt_of_ne h.1.symm
  have hhi := hz.2.1.lt_of_ne h.2
  have hnear : ∀ᶠ y : Space in 𝓝 0, z-y ∈ K ∧ ‖y‖ < ‖z‖ ∧ ∀ j ∈ s, ‖y‖ < ‖z-x j‖ := by
    have ct : Tendsto (fun y : Space => z-y) (𝓝 0) (𝓝 z) := by
      exact (show Continuous (fun y : Space => z-y) from continuous_const.sub continuous_id).tendsto' 0 z (sub_zero z)
    have cn : Tendsto (fun y : Space => ‖y‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm : Continuous (fun y : Space => ‖y‖)).tendsto 0
    have ht : ∀ᶠ y : Space in 𝓝 0, ∀ j ∈ s, δ < ‖z-y-x j‖ ∧ ‖y‖ < ‖z-x j‖ := by
      refine (eventually_all_finite s.finite_toSet).mpr fun j hj' => ?_
      have hdj := far z hz.1 (ne z hz) (hmin _ h0) j hj'
      exact (((ct.sub_const (x j)).norm).eventually (lt_mem_nhds hdj)).and
        (cn.eventually (gt_mem_nhds (hd.trans hdj)))
    filter_upwards [ht, ct.norm.eventually (lt_mem_nhds hlo), ct.norm.eventually (gt_mem_nhds hhi),
      cn.eventually (gt_mem_nhds (hR.trans hlo))] with y hy hy₁ hy₂ hy₃
    exact ⟨⟨le_of_lt hy₁,le_of_lt hy₂, fun j hj' => (hy j hj').1.le⟩, hy₃, fun j hj' => (hy j hj').2⟩
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp hnear
  let t := ρ/2
  have ht : 0 < t := by unfold t; positivity
  let y := -(t/‖z‖) • z
  have hz0 := hR.trans hlo
  have hy : y ∈ Metric.ball (0 : Space) ρ := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_pos (by positivity), div_mul_cancel₀ _ hz0.ne']
    unfold t; linarith
  have hy' : ‖y‖ = t := by
    unfold y
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), div_mul_cancel₀ _ hz0.ne']
  have hm := hball hy
  simp only [Set.mem_ofPred_eq] at hm
  rw [hy'] at hm
  obtain ⟨hi,he⟩ := mean ht hm.2.1 hm.2.2 q
  have sub : Set.MapsTo (fun v => z-v) (Metric.ball 0 t) K :=
    fun _ hv => (hball (Metric.ball_subset_ball (by unfold t; linarith) hv)).1
  have hi0 : IntegrableOn (fun _ : Space => f z) (Metric.ball 0 t) :=
    integrableOn_const measure_ball_lt_top.ne
  have ha := (integral_eq_iff_of_ae_le hi0 hi
    ((ae_restrict_mem measurableSet_ball).mono fun v hv => hmin _ (sub hv))).mp
      (by rw [he, setIntegral_const, smul_eq_mul])
  have eq := Measure.eqOn_open_of_ae_eq ha Metric.isOpen_ball continuousOn_const
    (cf.comp (continuous_const.sub continuous_id).continuousOn sub)
  let v := -(t/2/‖z‖) • z
  have hv : v ∈ Metric.ball (0 : Space) t := by
    unfold v
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity), div_mul_cancel₀ _ hz0.ne']
    linarith
  have hl : ‖z-v‖ ≤ ‖z‖ := hmax (show z-v ∈ K ∩ f ⁻¹' {f w} from
    ⟨sub hv, (eq hv).symm.trans hzw⟩)
  rw [show z-v = (1+t/2/‖z‖) • z by unfold v; rw [add_smul, one_smul, neg_smul, sub_neg_eq_add],
    norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), add_mul,
    div_mul_cancel₀ _ hz0.ne'] at hl
  linarith

private lemma insert_energy (i : Fin n) (hi : i ∉ s) (x : Configuration n) (q : ℝ) :
    potential (insert i s) x q = potential s x q + single s x q (x i) := by
  unfold potential single rep
  simp only [Finset.sum_insert hi, Finset.sum_add_distrib, sub_self, norm_zero, div_zero]
  rw [Finset.sum_congr (s₁ := s) (f := fun j => 1 / ‖x j-x i‖) rfl
    (fun j _ => congrArg (fun u : ℝ => 1 / u) (norm_sub_rev (x j) (x i)))]
  ring

private lemma replace_energy (i : Fin n) (hi : i ∉ s) (x : Configuration n) (q : ℝ) (z : Space) :
    potential (insert i s) (Function.update x i z) q = potential s x q + single s x q z := by
  rw [insert_energy i hi, Function.update_self]
  have he (j) (hj : j ∈ s) : Function.update x i z j = x j :=
    Function.update_of_ne (by rintro rfl; contradiction) _ _
  unfold potential single rep
  congr 2
  · exact Finset.sum_congr rfl fun j hj => by rw [he j hj]
  · exact congrArg (_ * ·) (Finset.sum_congr rfl fun j hj =>
      Finset.sum_congr rfl fun k hk => by rw [he j hj, he k hk])
  · exact Finset.sum_congr rfl fun j hj => by rw [he j hj]

private lemma reduce (q : ℝ) (hR : 0 < R) (hRL : R ≤ L)
    (hx : Set.InjOn x ↑s) (hr : ∀ i ∈ s, R ≤ ‖x i‖ ∧ ‖x i‖ ≤ L)
    (t : Finset (Fin n)) (ht : t ⊆ s) :
    ∃ y : Configuration n, Set.InjOn y ↑s ∧ (∀ i ∈ s, R ≤ ‖y i‖ ∧ ‖y i‖ ≤ L) ∧
      (∀ i ∈ t, ‖y i‖ = R ∨ ‖y i‖ = L) ∧ potential s y q ≤ potential s x q := by
  induction t using Finset.induction_on with
  | empty => exact ⟨x,hx,hr,by simp,le_rfl⟩
  | @insert i t hit ih =>
    obtain ⟨y,hy,hr',hb,hp⟩ := ih ((Finset.subset_insert i t).trans ht)
    have hi := ht (Finset.mem_insert_self i t)
    have hj (j) (h : j ∈ s.erase i) : y i ≠ y j :=
      fun e => (Finset.mem_erase.mp h).1 (hy (Finset.mem_erase.mp h).2 hi e.symm)
    obtain ⟨z,hz,hne,hle⟩ := boundary q hR (hr' i hi).1 (hr' i hi).2 hj
    refine ⟨Function.update y i z, ?_, ?_, ?_, le_trans ?_ hp⟩
    · intro j hj' k hk' eq
      by_cases hji : j = i <;> by_cases hki : k = i
      · exact hji.trans hki.symm
      · rw [hji, Function.update_self, Function.update_of_ne hki] at eq
        exact (hne k (Finset.mem_erase.mpr ⟨hki,hk'⟩) eq).elim
      · rw [hki, Function.update_self, Function.update_of_ne hji] at eq
        exact (hne j (Finset.mem_erase.mpr ⟨hji,hj'⟩) eq.symm).elim
      rw [Function.update_of_ne hji, Function.update_of_ne hki] at eq
      exact hy hj' hk' eq
    · intro j hj'
      by_cases hji : j = i
      · rw [hji, Function.update_self]
        rcases hz with h|h <;> rw [h] <;> exact ⟨by order, by order⟩
      rw [Function.update_of_ne hji]
      exact hr' j hj'
    · intro j hj'
      rcases Finset.mem_insert.mp hj' with rfl|h
      · rwa [Function.update_self]
      rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
      exact hb j h
    · have e₁ := replace_energy i (Finset.notMem_erase i s) y q z
      have e₂ := insert_energy i (Finset.notMem_erase i s) y q
      rw [Finset.insert_erase hi] at e₁ e₂
      rw [e₁,e₂]
      exact add_le_add le_rfl hle

private lemma shell_lower (hm : s.card ≤ 5) (hR : 0 < R) (hL : 0 < L)
    (hx : Set.InjOn x ↑s) (hr : ∀ i ∈ s, ‖x i‖ = R ∨ ‖x i‖ = L) :
    -score s.card q / R - s.card * max q 0 / L ≤ potential s x q := by
  let t := s.filter (fun i => ‖x i‖ = R)
  have hts : t ⊆ s := Finset.filter_subset _ _
  have ht := Finset.card_le_card hts
  have hp := sphere (ht.trans hm) hR (hx.mono hts)
    (fun _ h => (Finset.mem_filter.mp h).2)
  have hrp : rep t x ≤ rep s x := by
    unfold rep
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine le_trans (Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum_of_subset_of_nonneg hts (fun j _ _ => by positivity)) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hts (fun _ _ _ => by positivity)
  have hn : (t.card : ℝ) * (-(q/R)) - s.card * (max q 0 / L) ≤ ∑ i ∈ s, -(q / ‖x i‖) := by
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_const,
      show t = s.filter (fun i => ‖x i‖ = R) from rfl, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    split_ifs with he
    · rw [he]; exact sub_le_self _ (by positivity)
    rw [(hr i hi).resolve_left he, zero_sub]
    exact neg_le_neg (div_le_div_of_nonneg_right (le_max_left _ _) hL.le)
  have hs : q * t.card - dValues t.card ≤ score s.card q :=
    Finset.le_sup' (fun i : ℕ => q * (i : ℝ) - (dValues i : ℝ))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
  have he := div_le_div_of_nonneg_right hs hR.le
  unfold potential
  rw [sub_div, mul_comm q, mul_div_assoc] at he
  rw [neg_div, mul_div_assoc]
  linarith only [hp.trans hrp, hn, he]

theorem potential_lower (hm : s.card ≤ 5) (hR : 0 < R) (hx : Function.Injective x)
    (hr : ∀ i ∈ s, R ≤ ‖x i‖) (q : ℝ) :
    -score s.card q / R ≤ potential s x q := by
  have ht := (tendsto_const_nhds (x := -score s.card q / R)).sub
    (tendsto_const_nhds (x := (s.card : ℝ)*max q 0) |>.div_atTop (tendsto_id (α := ℝ)))
  rw [sub_zero] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop R, eventually_ge_atTop ‖x‖] with L hL hL'
  obtain ⟨y,hy,_,hb,hp⟩ := reduce q hR hL (hx.injOn (s := ↑s))
    (fun i hi => ⟨hr i hi,(norm_le_pi_norm x i).trans hL'⟩) s (by rfl)
  exact (shell_lower hm hR (hR.trans_le hL) hy hb).trans hp

end Li5Exterior

open Li5Exterior

/-- Exterior Coulomb bound, allowing any number of the charges to escape. -/
theorem outer_coulomb_dvalues_bound {m : ℕ} (hm : m ≤ 5) {R q : ℝ} (hR : 0 < R)
    (x : Fin m → Space) (hinj : Function.Injective x) (houter : ∀ i, R ≤ ‖x i‖) :
    -(Finset.sup' (Finset.range (m + 1)) ⟨0, by simp⟩
        (fun i => q * (i : ℝ) - (dValues i : ℝ))) / R ≤
      (∑ i : Fin m, -(q / ‖x i‖)) +
        ∑ i : Fin m, ∑ j : Fin m, if i < j then 1 / ‖x i - x j‖ else 0 := by
  have h := potential_lower (s := Finset.univ) (by simpa) hR hinj (fun i _ => houter i) q
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [sum_pairs_half (fun i j => 1 / ‖x i - x j‖) (by intro i j; rw [norm_sub_rev])]
  have he (i j : Fin m) : (if i ≠ j then 1 / ‖x i - x j‖ else 0) = 1 / ‖x i - x j‖ := by
    by_cases hij : i = j <;> simp [hij]
  simp_rw [he]
  exact h

def secondMinRadius (x : Configuration 5) : ℝ :=
  ‖x (Tuple.sort (fun i : Fin 5 => ‖x i‖) ⟨1, by decide⟩)‖

theorem secondMinRadius_permute (x : Configuration 5) (π : Equiv.Perm (Fin 5)) :
    secondMinRadius (x ∘ π) = secondMinRadius x :=
  congrFun (Tuple.comp_perm_comp_sort_eq_comp_sort (f := fun i => ‖x i‖) (σ := π)) 1

private def order (x : Configuration 5) := Tuple.sort fun i => ‖x i‖

private theorem second_le (x : Configuration 5) (j : Fin 5) (hj : j ≠ order x 0) :
    secondMinRadius x ≤ ‖x j‖ := by
  obtain ⟨k,rfl⟩ := (order x).surjective j
  have hk : k ≠ 0 := fun h => hj (by rw [h])
  exact Tuple.monotone_sort (fun i => ‖x i‖) (show (1 : Fin 5) ≤ k by omega)

theorem secondMinRadius_le_max (x : Configuration 5) {i j : Fin 5} (h : i ≠ j) :
    secondMinRadius x ≤ max ‖x i‖ ‖x j‖ := by
  by_cases hi : i = order x 0
  · exact le_max_of_le_right (second_le x j (by rw [← hi]; exact h.symm))
  exact le_max_of_le_left (second_le x i hi)

theorem secondMinRadius_unique {x : Configuration 5} {b : ℝ} (h : b < secondMinRadius x)
    {i j : Fin 5} (hi : ‖x i‖ ≤ b) (hj : ‖x j‖ ≤ b) : i = j := by
  by_contra hn
  exact (not_le.mpr h) ((secondMinRadius_le_max x hn).trans (max_le hi hj))

theorem secondMinRadius_lipschitz : LipschitzWith 1 secondMinRadius := by
  apply LipschitzWith.of_le_add
  intro x y
  have hn (i : Fin 5) (h : i ≤ 1) : ‖x (order y i)‖ ≤ secondMinRadius y + dist x y := by
    have hle : ‖y (order y i)‖ ≤ secondMinRadius y := Tuple.monotone_sort (fun j => ‖y j‖) h
    have hd := dist_le_pi_dist x y (order y i)
    rw [dist_eq_norm] at hd
    linarith [norm_sub_norm_le (x (order y i)) (y (order y i))]
  simpa using (secondMinRadius_le_max x ((order y).injective.ne (show (0 : Fin 5) ≠ 1 by decide))).trans
    (max_le (hn 0 (by decide)) (hn 1 le_rfl))

private theorem second_local (x : Configuration 5) (i : Fin 5) (hi : secondMinRadius x = ‖x i‖)
    (hx : ∀ j, i ≠ j → ‖x i‖ ≠ ‖x j‖) :
    secondMinRadius =ᶠ[𝓝 x] fun y => ‖y i‖ := by
  have ht : ∀ᶠ y : Configuration 5 in 𝓝 x, ∀ j, i ≠ j → secondMinRadius y ≠ ‖y j‖ := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : i = j
    · exact Eventually.of_forall fun _ h => (h hj).elim
    have he : secondMinRadius x ≠ ‖x j‖ := hi ▸ hx j hj
    have hc : ContinuousAt (fun y : Configuration 5 => ‖y j‖) x := (continuous_apply j).norm.continuousAt
    exact ((secondMinRadius_lipschitz.continuous.continuousAt.ne_iff_eventually_ne hc).mp he).mono fun _ h _ => h
  filter_upwards [ht] with y hy
  rw [show i = order y 1 from by_contra fun h => hy _ h rfl]
  rfl

def ExteriorLowerSecond (Z b Eext : ℝ) : Prop :=
  ∀ G : fermionGraph 5, (∀ s, ∀ᵐ x, secondMinRadius x ≤ b → graphComponent s none G x = 0) →
    Eext * ‖fermionGraphValue 5 G‖ ^ 2 ≤ formEnergy Z (graphFormVector G)

section Moments
attribute [local irreducible] fermionGraph fermionGraphValue graphComponent graphFormVector
  coulombFormOperator formEnergy FermionMultiplier.apply FermionLipschitzMultiplier.apply

namespace Second
def secondRamp (b L : ℝ) (x : Configuration 5) : ℝ := min (max 0 (secondMinRadius x - b)) L

theorem secondRamp_lipschitz (b L : ℝ) : LipschitzWith 1 (secondRamp b L) := by
  have h : LipschitzWith 1 (fun x : Configuration 5 => secondMinRadius x - b) := by
    apply LipschitzWith.of_le_add
    intro x y
    have hh := secondMinRadius_lipschitz.dist_le_mul x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at hh
    linarith [le_abs_self (secondMinRadius x - secondMinRadius y)]
  exact (h.const_max 0).min_const L

def exteriorMultiplierSecond (b L : ℝ) (hL : 0 < L) :
    FermionLipschitzMultiplier 5 where
  value := secondRamp b L
  constant := 1
  lipschitz := secondRamp_lipschitz b L
  bound := ⟨L, fun x => by
    unfold secondRamp
    rw [abs_of_nonneg (le_min (le_max_left _ _) hL.le)]
    exact min_le_right _ _⟩
  symmetric π x := by simp only [secondRamp, secondMinRadius_permute]

private theorem radius_derivative (x : Configuration 5) (i j : Fin 5)
    (a : Fin 3) (b : ℝ) (hx : x i ≠ 0) :
    lineDeriv ℝ (fun y : Configuration 5 => ‖y i‖ - b) x (direction j a) =
      if i = j then x i a / ‖x i‖ else 0 := by
  have h := (((hasFDerivAt_apply (𝕜 := ℝ) i x).norm_sq.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).sub_const b)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  rw [h.differentiableAt.lineDeriv_eq_fderiv, h.fderiv]
  by_cases hij : i = j
  · subst j
    simp [direction, EuclideanSpace.inner_single_right]
    ring
  · simp [direction, hij]

theorem secondRamp_gradient_bound (b : ℝ) {L : ℝ} (hL : 0 < L) :
    ∀ᵐ x : Configuration 5,
      ∑ j, ∑ a, (lineDeriv ℝ (secondRamp b L) x (direction j a)) ^ 2 ≤
        if b ≤ secondMinRadius x then 1 else 0 := by
  have hp : ∀ᵐ x : Configuration 5, ∀ i j, i ≠ j → ‖x i‖ ≠ ‖x j‖ := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    · exact (ae_pair_radius_ne i j h).mono fun _ hx _ => hx
  filter_upwards [hp, ae_all_iff.mpr (fun i : Fin 5 => ae_radius_ne i b),
    ae_all_iff.mpr (fun i : Fin 5 => ae_radius_ne i (b+L)),
    ae_all_iff.mpr (fun i : Fin 5 => configuration_nuclear_ne i)] with x hx hb ht hn
  let i := order x 1
  have hi : secondMinRadius x = ‖x i‖ := rfl
  have hc := secondMinRadius_lipschitz.continuous.tendsto x
  rcases lt_or_gt_of_ne (show secondMinRadius x ≠ b by rw [hi]; exact hb i) with h|h
  · have he : secondRamp b L =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hc.eventually (eventually_lt_nhds h)] with y hy
      simp only [secondRamp, max_eq_left (sub_nonpos.mpr hy.le), min_eq_left hL.le]
    simp_rw [he.lineDeriv_eq (𝕜 := ℝ)]
    simp only [lineDeriv, deriv_const, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero, ite_eq_right (not_le.mpr h), le_refl]
  rw [ite_eq_left h.le]
  rcases lt_or_gt_of_ne (show secondMinRadius x ≠ b+L by rw [hi]; exact ht i) with hl|hl
  · have he : secondRamp b L =ᶠ[𝓝 x] fun y => ‖y i‖ - b := by
      filter_upwards [hc.eventually (eventually_gt_nhds h),
        hc.eventually (eventually_lt_nhds hl), second_local x i hi (hx i)] with y hy hz he
      rw [secondRamp, max_eq_right (sub_nonneg.mpr hy.le), min_eq_left (by linarith), he]
    simp_rw [he.lineDeriv_eq (𝕜 := ℝ), radius_derivative x i _ _ b (hn i)]
    rw [Finset.sum_eq_single i]
    · simp only [ite_true, div_pow, ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq,
        div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hn i))), le_refl]
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  · have he : secondRamp b L =ᶠ[𝓝 x] fun _ => L := by
      filter_upwards [hc.eventually (eventually_gt_nhds hl)] with y hy
      exact min_eq_right (le_max_of_le_right (by linarith))
    simp_rw [he.lineDeriv_eq (𝕜 := ℝ)]
    simp [lineDeriv]

def exteriorIndicatorSecond (b : ℝ) (x : Configuration 5) : ℝ :=
  if b ≤ secondMinRadius x then 1 else 0

private theorem exterior_integrable (b : ℝ) (F : fermionGraph 5) (s : Spins 5) :
    Integrable (fun x => exteriorIndicatorSecond b x * ‖graphComponent s none F x‖ ^ 2) := by
  apply (graph_sq_integrable F s).bdd_mul (c := 1)
  · exact (Measurable.ite (measurableSet_le measurable_const
      secondMinRadius_lipschitz.continuous.measurable) measurable_const measurable_const).aestronglyMeasurable
  · exact Eventually.of_forall fun x => by unfold exteriorIndicatorSecond; split <;> simp

private theorem ims_error_le (F : fermionGraph 5) (b : ℝ) {L : ℝ} (hL : 0 < L) :
    (∑ s, ∑ j, ∑ a, ∫ x, (lineDeriv ℝ (secondRamp b L) x (direction j a)) ^ 2 *
      ‖graphComponent s none F x‖ ^ 2) ≤ weightedMass F (exteriorIndicatorSecond b) := by
  apply Finset.sum_le_sum
  intro s _
  let w := fun (j : Fin 5) (a : Fin 3) (x : Configuration 5) =>
    (lineDeriv ℝ (secondRamp b L) x (direction j a)) ^ 2 * ‖graphComponent s none F x‖ ^ 2
  have hi (j : Fin 5) (a : Fin 3) : Integrable (w j a) := by
    apply (graph_sq_integrable F s).bdd_mul (c := ‖direction j a‖ ^ 2)
    · exact (aestronglyMeasurable_lineDeriv (secondRamp_lipschitz b L).continuous volume).pow 2
    · refine Eventually.of_forall fun x => ?_
      rw [norm_pow]
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa using norm_lineDeriv_le_of_lipschitz ℝ (secondRamp_lipschitz b L)
        (x₀ := x) (v := direction j a)
  have hj (j) := integrable_finsetSum Finset.univ (fun a _ => hi j a)
  change (∑ j, ∑ a, ∫ x, w j a x) ≤ _
  simp_rw [← integral_finsetSum _ (fun a _ => hi _ a)]
  rw [← integral_finsetSum _ (fun j _ => hj j)]
  apply integral_mono_ae (integrable_finsetSum _ fun j _ => hj j) (exterior_integrable b F s)
  filter_upwards [secondRamp_gradient_bound b hL] with x hx
  simp only [w, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

variable {Z b e d Eext U : ℝ} {F : fermionGraph 5}

set_option maxHeartbeats 950000 in
theorem exterior_ims_second (hF : WeakEigen Z e F) (he : e ≤ U)
    (hgap : U + d ≤ Eext) (hext : ExteriorLowerSecond Z b Eext) {L : ℝ} (hL : 0 < L) :
    d * weightedMass F (fun x => secondRamp b L x ^ 2) ≤
      1 / 2 * weightedMass F (exteriorIndicatorSecond b) := by
  let p := exteriorMultiplierSecond b L hL
  have hs (s : Spins 5) : ∀ᵐ x, secondMinRadius x ≤ b → graphComponent s none (p.apply F) x = 0 := by
    filter_upwards [p.apply_value F s] with x hx
    intro hi
    rw [hx]
    change (secondRamp b L x : ℂ) * _ = 0
    rw [secondRamp, max_eq_left (sub_nonpos.mpr hi),
      min_eq_left hL.le, Complex.ofReal_zero, zero_mul]
  have hm : weightedMass F (fun x => secondRamp b L x ^ 2) = ‖fermionGraphValue 5 (p.apply F)‖ ^ 2 := by
    rw [graphValue_norm_sq]
    apply Finset.sum_congr rfl
    intro s _
    rw [l2_norm_sq]
    apply integral_congr_ae
    filter_upwards [p.apply_value F s] with x hx
    rw [hx, scaled_norm_sq]
    rfl
  rw [hm]
  have hims := p.form_ims Z F
  rw [hF.lipschitz_pairing p] at hims
  refine le_trans ?_ (hims.le.trans (mul_le_mul_of_nonneg_left (ims_error_le F b hL) (by norm_num)))
  have hi : d ≤ Eext - e := by linarith
  have h := mul_le_mul_of_nonneg_right hi (sq_nonneg ‖fermionGraphValue 5 (p.apply F)‖)
  rw [sub_mul] at h
  exact h.trans (sub_le_sub (hext _ hs) le_rfl)

def exteriorMomentSecond (b d : ℝ) (x : Configuration 5) : ℝ :=
  (max 0 (secondMinRadius x - b)) ^ 2 - 1 / (2*d) * exteriorIndicatorSecond b x

private theorem cut_moment_bounds (hb : 0 ≤ b) (hd : 0 < d) (k : ℕ)
    (x : Configuration 5) (m : ℝ) (hm : - (1 / (2*d)) ≤ m)
    (hu : m ≤ exteriorMomentSecond b d x) :
    let t := (truncationMultiplier 5 k).value x ^ 2;
    let c := 1 / (2*d);
    let L := 2 * truncationRadius k;
    (-c) ≤ m*t ∧ m*t ≤ L^2 ∧
      m*t ≤ secondRamp b L x ^ 2 - c * exteriorIndicatorSecond b x +
        c * (if truncationRadius k < ‖x‖ then 1 else 0) := by
  intro t c L
  have hc : 0 ≤ c := by unfold c; positivity
  have ht : t ≤ 1 := cut_sq_le_one k x
  have ht0 : 0 ≤ t := sq_nonneg _
  have hw : 0 ≤ exteriorIndicatorSecond b x := by unfold exteriorIndicatorSecond; split <;> norm_num
  have hw1 : exteriorIndicatorSecond b x ≤ 1 := by unfold exteriorIndicatorSecond; split <;> norm_num
  have hL : 0 ≤ L := mul_nonneg (by norm_num) (truncationRadius_pos k).le
  have hp : m*t ≤ secondRamp b L x ^ 2 - c * exteriorIndicatorSecond b x * t := by
    by_cases h : max 0 (secondMinRadius x - b) ≤ L
    · rw [secondRamp, min_eq_left h]
      exact (mul_le_mul_of_nonneg_right hu ht0).trans (by
        unfold exteriorMomentSecond
        rw [sub_mul]
        exact sub_le_sub (mul_le_of_le_one_right (sq_nonneg _) ht) le_rfl)
    · have hi : L < secondMinRadius x - b := (lt_max_iff.mp (not_le.mp h)).resolve_left (not_lt.mpr hL)
      have he : t = 0 := by
        unfold t
        rw [truncation_value_zero k x (order x 1) ((show L ≤ secondMinRadius x by linarith).trans
          (show secondMinRadius x ≤ ‖x (order x 1)‖ from le_rfl)), zero_pow (by decide : 2 ≠ 0)]
      rw [he, mul_zero, mul_zero, sub_zero]
      exact sq_nonneg _
  refine ⟨(le_mul_of_le_one_right (neg_nonpos.mpr hc) ht).trans
    (mul_le_mul_of_nonneg_right hm ht0), hp.trans ?_, hp.trans ?_⟩
  · exact (sub_le_self _ (mul_nonneg (mul_nonneg hc hw) ht0)).trans
      (pow_le_pow_left₀ (le_min (le_max_left _ _) hL) (min_le_right _ _) 2)
  · split
    · linarith [mul_nonneg (mul_nonneg hc hw) ht0, mul_le_of_le_one_right hc hw1]
    · rename_i h
      have he : t = 1 := by
        unfold t
        rw [truncation_value_one k x (fun i => (norm_le_pi_norm x i).trans (not_lt.mp h)), one_pow]
      rw [he, mul_one, mul_zero, add_zero]

private theorem g_sq_integrable (F : fermionGraph 5) (s : Spins 5)
    (b : ℝ) {L : ℝ} (hL : 0 < L) :
    Integrable (fun x => secondRamp b L x ^ 2 * ‖graphComponent s none F x‖ ^ 2) := by
  apply (graph_sq_integrable F s).bdd_mul (c := L ^ 2)
  · exact ((secondRamp_lipschitz b L).continuous.pow 2).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_min (le_max_left _ _) hL.le) (min_le_right _ _) 2

theorem cut_moment_integrable_second (hb : 0 ≤ b) (hd : 0 < d) (F : fermionGraph 5)
    (k : ℕ) (M : Configuration 5 → ℝ) (hm : Measurable M)
    (hl : ∀ x, -(1/(2*d)) ≤ M x) (hu : ∀ x, M x ≤ exteriorMomentSecond b d x) (s : Spins 5) :
    Integrable (fun x => M x * ‖graphComponent s none (cutState F k) x‖ ^ 2) := by
  let t := fun x => (truncationMultiplier 5 k).value x ^ 2
  have ht : Measurable t := ((truncationMultiplier 5 k).regular.continuous.pow 2).measurable
  have hi : Integrable (fun x => (M x * t x) * ‖graphComponent s none F x‖ ^ 2) := by
    apply (graph_sq_integrable F s).bdd_mul (hm.mul ht).aestronglyMeasurable
      (c := max (1/(2*d)) ((2*truncationRadius k)^2))
    refine Eventually.of_forall fun x => ?_
    have h := cut_moment_bounds hb hd k x (M x) (hl x) (hu x)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans h.1, h.2.1.trans (le_max_right _ _)⟩
  apply hi.congr
  filter_upwards [cutState_value_sq F k s] with x hx
  rw [hx, mul_assoc]

private theorem moment_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p g h t : X → ℝ} {c : ℝ} (hp : Integrable p μ) (hg : Integrable g μ)
    (hh : Integrable h μ) (ht : Integrable t μ)
    (hl : ∀ᵐ x ∂μ, p x ≤ g x - c * h x + c * t x) :
    (∫ x, p x ∂μ) ≤ (∫ x, g x ∂μ) - c * (∫ x, h x ∂μ) + c * (∫ x, t x ∂μ) := by
  have h₁ := integral_add (hg.sub (hh.const_mul c)) (ht.const_mul c)
  simp only [Pi.sub_apply] at h₁
  have hi : Integrable (fun x => g x - c * h x + c * t x) μ :=
    (hg.sub (hh.const_mul c)).add (ht.const_mul c)
  refine (integral_mono_ae hp hi hl).trans_eq ?_
  rw [h₁, integral_sub hg (hh.const_mul c), integral_const_mul, integral_const_mul]

set_option maxHeartbeats 1300000 in
theorem cut_exterior_comparison_second (hF : WeakEigen Z e F) (he : e ≤ U)
    (hgap : U + d ≤ Eext) (hext : ExteriorLowerSecond Z b Eext) (hb : 0 ≤ b) (hd : 0 < d)
    (k : ℕ) (M : Configuration 5 → ℝ) (hm : Measurable M)
    (hl : ∀ x, -(1/(2*d)) ≤ M x) (hu : ∀ x, M x ≤ exteriorMomentSecond b d x) :
    weightedMass (cutState F k) M ≤ 1/(2*d) * tailMass F k := by
  let L := 2 * truncationRadius k
  let c := 1/(2*d)
  have hL : 0 < L := mul_pos (by norm_num) (truncationRadius_pos k)
  have haux : weightedMass F (fun x => secondRamp b L x ^ 2) ≤ c * weightedMass F (exteriorIndicatorSecond b) := by
    apply le_of_mul_le_mul_left _ hd
    rw [← mul_assoc, show d*c = 1/2 by unfold c; field_simp]
    exact exterior_ims_second hF he hgap hext hL
  refine le_trans (b := weightedMass F (fun x => secondRamp b L x ^ 2) -
    c * weightedMass F (exteriorIndicatorSecond b) + c * tailMass F k) ?_
    (add_le_of_nonpos_left (sub_nonpos.mpr haux))
  unfold tailMass weightedMass
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  refine moment_integral_le (cut_moment_integrable_second hb hd F k M hm hl hu s)
    (g_sq_integrable F s b hL) (exterior_integrable b F s) (tail_integrable F k s) ?_
  filter_upwards [cutState_value_sq F k s] with x hx
  simp only [hx]
  have hh := (cut_moment_bounds hb hd k x (M x) (hl x) (hu x)).2.2
  simpa only [mul_assoc, add_mul, sub_mul, c, L] using
    mul_le_mul_of_nonneg_right hh (sq_nonneg ‖graphComponent s none F x‖)

end Second

export Second (exteriorMomentSecond cut_moment_integrable_second)

variable {Z b e d Eext U : ℝ} {F : fermionGraph 5}
open Second in
theorem cut_exterior_moment_second (hF : WeakEigen Z e F) (he : e ≤ U)
    (hgap : U + d ≤ Eext) (hext : ExteriorLowerSecond Z b Eext) (hb : 0 ≤ b) (hd : 0 < d)
    (k : ℕ) : weightedMass (cutState F k) (exteriorMomentSecond b d) ≤ 1/(2*d) * tailMass F k := by
  apply cut_exterior_comparison_second hF he hgap hext hb hd k _ _ _ (fun _ => le_rfl)
  · have hm := secondMinRadius_lipschitz |>.continuous.measurable
    unfold exteriorMomentSecond exteriorIndicatorSecond
    exact (((measurable_const.max (hm.sub measurable_const)).pow_const 2).sub
      (measurable_const.mul (Measurable.ite (measurableSet_le measurable_const hm)
        measurable_const measurable_const)))
  · intro x
    unfold exteriorMomentSecond exteriorIndicatorSecond
    have hc : 0 ≤ 1 / (2*d) := by positivity
    split <;> linarith [sq_nonneg (max 0 (secondMinRadius x - b))]

end Moments

namespace Li5Exterior
private def eps : ℝ := 1/100000000

structure Region where
  R : ℝ
  lam : ℝ
  σ : ℝ
  hR : 0 < R
  hl : 0 < lam

namespace Region
variable (p : Region)

private def coeff (r : ℝ) := (-(r - p.R)⁻¹ + r⁻¹ + p.lam) / r

private def coeffDeriv (r : ℝ) :=
  ((1 / (r - p.R)^2 - 1/r^2) * r - (-(r - p.R)⁻¹ + r⁻¹ + p.lam)) / r^2

def field (x : Space) : Space := p.coeff ‖x‖ • x

def smoothField (x : Space) : Space :=
  Real.smoothTransition (400000000 * (‖x‖ - (p.R + eps/4))) • p.field x

theorem smoothField_zero {x : Space} (hx : ‖x‖ ≤ (p.R + eps/4)) : p.smoothField x = 0 := by
  rw [smoothField, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]

theorem smoothField_eq {x : Space} (hx : (p.R + eps/2) ≤ ‖x‖) : p.smoothField x = p.field x := by
  rw [smoothField, Real.smoothTransition.one_of_one_le (by unfold eps at hx ⊢; linarith), one_smul]

theorem smoothField_smooth : ContDiff ℝ ∞ p.smoothField := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : ‖x‖ < (p.R + eps/4)
  · apply (contDiffAt_const (c := (0 : Space))).congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact p.smoothField_zero (le_of_lt hy)
  have hr : 0 < ‖x‖ := by linarith [p.hR, show 0 < eps by norm_num [eps]]
  have hn : ContDiffAt ℝ ∞ (fun y : Space => ‖y‖) x :=
    contDiffAt_id.norm ℝ (norm_pos_iff.mp hr)
  have hc : ContDiffAt ℝ ∞ (fun y : Space => p.coeff ‖y‖) x := by
    have hd : ‖x‖ - p.R ≠ 0 := by linarith [p.hR, show 0 < eps by norm_num [eps]]
    exact ((((hn.sub contDiffAt_const).inv hd).neg.add
      (hn.inv hr.ne')).add contDiffAt_const).div hn hr.ne'
  have ht : ContDiffAt ℝ ∞ (fun y : Space => Real.smoothTransition (400000000 * (‖y‖ - (p.R + eps/4)))) x :=
    (Real.smoothTransition.contDiff (n := ⊤)).contDiffAt.comp x
      (contDiffAt_const.mul (hn.sub contDiffAt_const))
  exact ht.smul (hc.smul contDiffAt_id)

private lemma coeff_hasDerivAt {r : ℝ} (hr : p.R < r) :
    HasDerivAt p.coeff (p.coeffDeriv r) r := by
  have h : r ≠ 0 := (p.hR.trans hr).ne'
  have hd : r - p.R ≠ 0 := (sub_pos.mpr hr).ne'
  have hi := hasDerivAt_id r
  have hh := (((((hi.sub_const (p.R)).inv hd).neg.add (hi.inv h)).add_const
    (p.lam : ℝ)).div hi h)
  convert hh using 1
  · rfl
  change p.coeffDeriv r = ((-(-1 / (r - p.R)^2) + -1 / r^2) * r -
    (-(r - p.R)⁻¹ + r⁻¹ + p.lam) * 1) / r^2
  unfold coeffDeriv
  ring

def divergence (B : Space → Space) (x : Space) : ℝ :=
  ∑ a : Fin 3, fderiv ℝ (fun y => B y a) x (EuclideanSpace.single a 1)

private lemma field_diagonal (a : Fin 3) {x : Space} (hx : p.R < ‖x‖) :
    fderiv ℝ (fun y => p.field y a) x (EuclideanSpace.single a 1) =
      p.coeff ‖x‖ + p.coeffDeriv ‖x‖ / ‖x‖ * (x a)^2 := by
  have hr : 0 < ‖x‖ := p.hR.trans hx
  have hn := (Real.hasDerivAt_sqrt (by positivity : ‖x‖ ^ 2 ≠ 0)).comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] at hn
  have hd := (p.coeff_hasDerivAt hx).comp_hasFDerivAt x hn
  have hh := ((EuclideanSpace.proj a).hasFDerivAt (x := x)).mul hd
  have he : (fun y => p.field y a) = (EuclideanSpace.proj a : Space → ℝ) *
      (p.coeff ∘ fun y : Space => ‖y‖) := by
    funext y
    exact mul_comm _ _
  rw [he, hh.fderiv]
  have hsing : (EuclideanSpace.single a (1 : ℝ)) a = 1 := by simp
  simp only [add_apply, smul_apply,
    smul_eq_mul, innerSL_apply_apply, EuclideanSpace.inner_single_right,
    conj_trivial, one_mul, EuclideanSpace.proj, PiLp.proj_apply, hsing,
    Function.comp_apply, nsmul_eq_mul]
  push_cast
  ring

theorem field_identity {x : Space} (hx : p.R < ‖x‖) :
    (1/2 : ℝ) * (divergence p.field x - ‖p.field x‖ ^ 2) =
      p.lam / (‖x‖ - p.R) - p.lam^2 / 2 := by
  have hr : 0 < ‖x‖ := p.hR.trans hx
  have hd := sub_pos.mpr hx
  unfold divergence
  simp_rw [fun a => p.field_diagonal a hx]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_coordinate_sq, field, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  unfold coeff coeffDeriv
  generalize ‖x‖ - p.R = y at hd ⊢
  field_simp
  ring

theorem smoothField_identity {x : Space} (hx : (p.R + eps/2) < ‖x‖) :
    (1/2 : ℝ) * (divergence p.smoothField x - ‖p.smoothField x‖ ^ 2) =
      p.lam / (‖x‖ - p.R) - p.lam^2 / 2 := by
  have he : divergence p.smoothField x = divergence p.field x := by
    apply Finset.sum_congr rfl; intro a _
    have he' : (fun y => p.smoothField y a) =ᶠ[𝓝 x] fun y => p.field y a := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
      rw [p.smoothField_eq (le_of_lt hy)]
    rw [he'.fderiv_eq]
  rw [he, p.smoothField_eq hx.le]
  exact p.field_identity (by linarith [p.hR, show 0 < eps by norm_num [eps]])

private def liftField {N : ℕ} (i : Fin N) (a : Fin 3) (x : Configuration N) : ℝ :=
  p.smoothField (x i) a

private lemma liftField_smooth {N : ℕ} (i : Fin N) (a : Fin 3) :
    ContDiff ℝ ∞ (p.liftField i a) :=
  (EuclideanSpace.proj a : Space →L[ℝ] ℝ).contDiff.comp (p.smoothField_smooth.comp (electronProjection i).contDiff)

private lemma liftField_derivative {N : ℕ} (i : Fin N) (a : Fin 3) (x : Configuration N) :
    fderiv ℝ (p.liftField i a) x (direction i a) =
      fderiv ℝ (fun z => p.smoothField z a) (x i) (EuclideanSpace.single a 1) := by
  have hd : ContDiff ℝ ∞ (fun z => p.smoothField z a) :=
    (EuclideanSpace.proj a : Space →L[ℝ] ℝ).contDiff.comp p.smoothField_smooth
  change fderiv ℝ ((fun z => p.smoothField z a) ∘ electronProjection i) x _ = _
  rw [(((hd.differentiable (by simp)) (electronProjection i x)).hasFDerivAt.comp x
    (electronProjection i).hasFDerivAt).fderiv]
  simp [electronProjection, direction]

private def remainder {N : ℕ} (f : Configuration N → ℂ) (i : Fin N) (a : Fin 3)
    (x : Configuration N) : ℝ :=
  ‖fderiv ℝ f x (direction i a)‖ ^ 2 -
    (fderiv ℝ (p.liftField i a) x (direction i a) - p.liftField i a x ^ 2) * ‖f x‖ ^ 2

private lemma remainder_integral {N : ℕ} {f : Configuration N → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (i : Fin N) (a : Fin 3) :
    Integrable (p.remainder f i a) ∧ 0 ≤ ∫ x, p.remainder f i a x := by
  let v := direction i a
  let b := p.liftField i a
  have hb : ContDiff ℝ ∞ b := p.liftField_smooth i a
  have ik : Integrable (fun x => ‖fderiv ℝ f x v‖ ^ 2) :=
    ((smooth_derivative_continuous hf v).norm.pow 2).integrable_of_hasCompactSupport
      (compact_norm_sq (compact_derivative hc v))
  have hq : Continuous (fun x => ‖f x‖ ^ 2) := hf.continuous.norm.pow 2
  have ib : Integrable (fun x => b x ^ 2 * ‖f x‖ ^ 2) :=
    ((hb.continuous.pow 2).mul hq).integrable_of_hasCompactSupport (compact_norm_sq hc).mul_left
  have idb : Integrable (fun x => fderiv ℝ b x v * ‖f x‖ ^ 2) :=
    (((hb.continuous_fderiv (by simp)).clm_apply continuous_const).mul hq
      ).integrable_of_hasCompactSupport (compact_norm_sq hc).mul_left
  have he : p.remainder f i a = fun x =>
      ‖fderiv ℝ f x v‖ ^ 2 + b x ^ 2 * ‖f x‖ ^ 2 - fderiv ℝ b x v * ‖f x‖ ^ 2 := by
    funext x
    unfold remainder
    dsimp [b, v]
    ring
  rw [he]
  refine ⟨(ik.add ib).sub idb, ?_⟩
  have hp : Integrable (fun x => ‖fderiv ℝ f x v‖ ^ 2 + b x ^ 2 * ‖f x‖ ^ 2) := ik.add ib
  rw [integral_sub hp idb, integral_add ik ib, ← square_completion_integral hf hc hb v]
  exact integral_nonneg fun _ => sq_nonneg _

private lemma remainder_sum {N : ℕ} (f : Configuration N → ℂ) (i : Fin N)
    (x : Configuration N) :
    (∑ a, p.remainder f i a x) = (∑ a, ‖fderiv ℝ f x (direction i a)‖ ^ 2) -
      (divergence p.smoothField (x i) - ‖p.smoothField (x i)‖ ^ 2) * ‖f x‖ ^ 2 := by
  simp only [remainder, liftField_derivative, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [← sum_coordinate_sq (p.smoothField (x i))]
  rfl

def credit (z : Space) := (1/2 : ℝ) * (divergence p.smoothField z - ‖p.smoothField z‖^2)

def fee := p.lam^2/2 + p.lam*(p.σ-1)^2/p.R

def cost (m : ℕ) (Z : ℝ) :=
  m * p.fee + score m (Z - p.lam*p.σ^2) / p.R

private lemma radial (Z : ℝ) {z : Space} (hz : p.R + eps/2 < ‖z‖) :
    -p.fee + -((Z-p.lam*p.σ^2)/‖z‖) ≤ p.credit z + -(Z/‖z‖) := by
  have hr : p.R < ‖z‖ := by linarith [show 0 < eps by norm_num [eps]]
  have hh := sub_pos.mpr hr
  have hp := p.hR.trans hr
  have hR := p.hR
  rw [credit, p.smoothField_identity hz]
  unfold fee
  field_simp
  linarith only [mul_nonneg p.hl.le (sq_nonneg ((p.σ-1)*‖z‖ - p.σ*p.R))]

private lemma regional {s : Finset (Fin 5)} {x : Configuration 5}
    (Z : ℝ) (hx : Function.Injective x) (hr : ∀ i ∈ s, p.R + eps/2 < ‖x i‖) :
    -p.cost s.card Z ≤ (∑ i ∈ s, p.credit (x i)) + potential s x Z := by
  have hm : s.card ≤ 5 := by simpa using Finset.card_le_univ s
  have ht := potential_lower hm p.hR hx (fun i hi => by
    linarith [hr i hi, show 0 < eps by norm_num [eps]]) (Z-p.lam*p.σ^2)
  have hs := Finset.sum_le_sum fun i hi => p.radial Z (hr i hi)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at hs
  unfold potential at ht ⊢
  rw [neg_div] at ht
  unfold cost
  linarith only [ht, hs]

private lemma check_cost {m : ℕ} {Z A : ℝ}
    (h : ∀ i : ℕ, i ≤ m → (Z - p.lam*p.σ^2) * i - dValues i ≤ (A-m*p.fee)*p.R) :
    p.cost m Z ≤ A := by
  rw [cost, add_comm, ← le_sub_iff_add_le, div_le_iff₀ p.hR]
  exact Finset.sup'_le _ _ fun i hi => h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

end Region

private def a : ℝ := 2918153/5000000
private def one : Region :=
  ⟨23/20 - eps, 3051831/5000000, 17019211/10000000, by norm_num [eps], by norm_num⟩
private def vacant : Region :=
  ⟨a - eps, 249547/250000, 15825731/10000000, by norm_num [a, eps], by norm_num⟩
private def occupied : Region :=
  ⟨2 - eps, 1/2, 2, by norm_num [eps], by norm_num⟩
private def screen := occupied.R/(occupied.R+2)
private def localCost : ℝ := 499999996850000005/79999999400000001

private lemma one_cost : one.cost 5 3 ≤ 197339/50000 := by
  refine le_trans (b := 1512932275191596217081/383333330000000000000) ?_ (by norm_num)
  apply Region.check_cost
  intro i hi
  interval_cases i <;> norm_num [one, Region.fee, eps, dValues]

private lemma vacant_cost : vacant.cost 5 3 ≤ localCost := by
  refine le_trans (b := 91191924528056446711/14590764750000000000) ?_ (by norm_num [localCost])
  apply Region.check_cost
  intro i hi
  interval_cases i <;> norm_num [vacant, a, Region.fee, eps, dValues]

private lemma occupied_cost : occupied.cost 4 (3-screen) ≤ localCost-9/2 := by
  apply Region.check_cost
  intro i hi
  interval_cases i <;> norm_num [occupied, screen, Region.fee, eps, dValues, localCost]

private abbrev X := Configuration 5
private abbrev I := Fin 5
private abbrev State := X → ℂ

private def gradSq (f : State) (i : I) (x : X) :=
  ∑ a, ‖fderiv ℝ f x (direction i a)‖^2

private def density (f : State) (x : X) :=
  (1/2 : ℝ) * (∑ i, gradSq f i x) + potential Finset.univ x 3 * ‖f x‖^2

private def PositiveIntegral (g : X → ℝ) :=
  Integrable g ∧ 0 ≤ ∫ x, g x

private lemma sum_pos {α : Type} (s : Finset α) {g : α → X → ℝ}
    (h : ∀ i, PositiveIntegral (g i)) : PositiveIntegral (fun x => ∑ i ∈ s, g i x) := by
  refine ⟨integrable_finsetSum _ fun i _ => (h i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (h i).1]
  exact Finset.sum_nonneg fun i _ => (h i).2

/- Each spin component carries a remainder with nonnegative integral.
The components need no exchange symmetry. Only their sum is compared
with the density of the original fermionic form. -/
private def Lower (f : State) (E : ℝ) :=
  ∃ g : X → ℝ, PositiveIntegral g ∧ ∀ x : X, Function.Injective x →
    E * ‖f x‖^2 + g x ≤ density f x

variable {f : State}

private lemma outer_remainder (p : Region) (s : Finset I)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ g : X → ℝ, PositiveIntegral g ∧ ∀ x, g x =
      1/2 * (∑ i ∈ s, gradSq f i x) - (∑ i ∈ s, p.credit (x i)) * ‖f x‖^2 := by
  have ht := sum_pos s (fun i => sum_pos Finset.univ (fun j => p.remainder_integral hf hc i j))
  refine ⟨_, ⟨ht.1.const_mul (1/2 : ℝ), ?_⟩, ?_⟩
  · rw [integral_const_mul]
    exact mul_nonneg (by norm_num) ht.2
  intro x
  simp_rw [Region.remainder_sum, Region.credit]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  unfold gradSq
  ring

private lemma all_outer (p : Region) {C : ℝ} (hC : p.cost 5 3 ≤ C)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : ∀ x, f x ≠ 0 → ∀ i, p.R + eps/2 < ‖x i‖) : Lower f (-C) := by
  obtain ⟨g,hg,he⟩ := outer_remainder p Finset.univ hf hc
  refine ⟨g,hg,fun x hx => ?_⟩
  rw [he, density]
  by_cases hz : f x = 0
  · simp [hz]
  have h := p.regional (s := Finset.univ) 3 hx (fun i _ => hs x hz i)
  rw [Finset.card_univ, Fintype.card_fin] at h
  linarith only [mul_le_mul_of_nonneg_right ((neg_le_neg hC).trans h) (sq_nonneg ‖f x‖)]

private lemma nuclear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {u : E → ℂ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (P : E →L[ℝ] Space) (v : Fin 3 → E)
    (hv : ∀ j, P (v j) = EuclideanSpace.single j 1) :
    Integrable (fun x => ‖u x‖^2 / ‖P x‖) := by
  apply linear_coulomb_integrable P v hv (g := fun j x => fderiv ℝ u x (v j))
    (hu.continuous.memLp_of_hasCompactSupport hc)
  · exact fun j => (smooth_derivative_continuous hu _).memLp_of_hasCompactSupport
      (compact_derivative hc _)
  exact fun _ _ hφ hcφ => smooth_weak_gradient hu hc hφ hcφ _

private lemma hydrogen {u : Space → ℂ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    0 ≤ ∫ x, (1/2 : ℝ) * (∑ j, ‖fderiv ℝ u x (spaceDirections j)‖^2) -
      3 * (‖u x‖^2 / ‖x‖) + 9/2 * ‖u x‖^2 := by
  have h := hydrogen_projected_gap_scaled (show (0 : ℝ) < 3 by norm_num) 0 hu hc
  have hm := (hu.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc).norm.integrable_sq
  have hn : Integrable (fun x => ‖u x‖^2 / ‖x‖) :=
    nuclear hu hc (ContinuousLinearMap.id ℝ Space) spaceDirections (fun _ => rfl)
  have hi (j : Fin 3) : Integrable (fun x => ‖fderiv ℝ u x (spaceDirections j)‖^2) :=
    ((smooth_derivative_continuous hu _).norm.pow 2).integrable_of_hasCompactSupport
      (compact_norm_sq (compact_derivative hc _))
  have ht := (integrable_finsetSum Finset.univ fun j _ => hi j).const_mul (1/2 : ℝ)
  have hsum := integral_add (ht.sub (hn.const_mul 3)) (hm.const_mul (9/2 : ℝ))
  simp only [Pi.sub_apply] at hsum
  rw [hsum,
    integral_sub ht (hn.const_mul 3), integral_const_mul, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun j _ => hi j]
  have e (x v) := (hu.differentiable (by simp) x).lineDeriv_eq_fderiv (v := v)
  norm_num [hydrogenEnergy, hydrogenQuadratic, e] at h
  linarith only [h]

private def innerError (f : State) (i : I) (x : X) :=
  1/2 * gradSq f i x - 3 * (‖f x‖^2/‖x i‖) + 9/2 * ‖f x‖^2

private lemma inner_positive (i : I) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    PositiveIntegral (innerError f i) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 5 => Space) i
  have hp : MeasurePreserving e.symm :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 5 => Space) i).symm
  have hn : Integrable (fun x => ‖f x‖^2 / ‖x i‖) :=
    nuclear hf hc (electronProjection i) (direction i) (fun j => by simp [electronProjection,direction])
  have ht : Integrable (gradSq f i) := integrable_finsetSum _ fun j _ =>
    ((smooth_derivative_continuous hf _).norm.pow 2).integrable_of_hasCompactSupport
      (compact_norm_sq (compact_derivative hc _))
  have hi : Integrable (innerError f i) := ((ht.const_mul _).sub (hn.const_mul _)).add
    ((hf.continuous.norm.pow 2).integrable_of_hasCompactSupport (compact_norm_sq hc) |>.const_mul _)
  refine ⟨hi, ?_⟩
  have hj := (hp.integrable_comp_emb e.symm.measurableEmbedding).mpr hi
  simp only [Function.comp_def] at hj
  rw [← hp.integral_comp', Measure.volume_eq_prod, integral_prod_symm _ hj]
  apply integral_nonneg
  intro y
  let P := ContinuousLinearMap.single ℝ (fun _ : I => Space) i
  let u := fun z : Space => e.symm (z,y)
  have eu (z) : u z i = z := by simp [u,e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  have hu : u = fun z => P z + u 0 := by
    funext z j
    by_cases h : j = i
    · simp [h,eu,P]
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
    simp [u,e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,P,Fin.succAbove_ne]
  have hd (z) : HasFDerivAt u P z := by
    rw [hu]
    exact P.hasFDerivAt.add_const _
  have hs : ContDiff ℝ ∞ (f ∘ u) := hf.comp (by rw [hu]; exact P.contDiff.add contDiff_const)
  have hk : HasCompactSupport (f ∘ u) := by
    apply HasCompactSupport.of_support_subset_isCompact (hc.image (continuous_apply i))
    intro z hz
    exact ⟨u z,subset_tsupport _ hz,eu z⟩
  refine (hydrogen hs hk).trans_eq (integral_congr_ae (Eventually.of_forall fun z => ?_))
  change _ = innerError f i (u z)
  dsimp only
  rw [innerError, gradSq, eu, ((hf.differentiable (by simp) (u z)).hasFDerivAt.comp z (hd z)).fderiv]
  rfl

private lemma screened (i : I) (x : X) (hx : Function.Injective x) (hi : ‖x i‖ ≤ 2)
    (ho : ∀ j, j ≠ i → occupied.R < ‖x j‖) :
    potential (Finset.univ.erase i) x (3-screen) - 3/‖x i‖ ≤ potential Finset.univ x 3 := by
  have he := insert_energy i (Finset.notMem_erase i Finset.univ) x 3
  rw [Finset.insert_erase (Finset.mem_univ i)] at he
  rw [he, single, neg_mul, mul_one_div]
  have h (j) (hj : j ∈ Finset.univ.erase i) :
      -((3-screen)/‖x j‖) ≤ -(3/‖x j‖) + 1/‖x i - x j‖ := by
    have hji := (Finset.mem_erase.mp hj).1
    have hr := ho j hji
    have hR := occupied.hR
    have hp := hR.trans hr
    have hd := norm_pos_iff.mpr (sub_ne_zero.mpr (hx.ne hji.symm))
    rw [sub_div]
    have hl : screen / ‖x j‖ ≤ 1/‖x i - x j‖ := by
      unfold screen
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left (norm_sub_le (x i) (x j)) hR.le]
    linarith only [hl]
  have ht := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib] at ht
  unfold potential
  linarith only [ht]

private lemma one_inner (i : I) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : ∀ x, f x ≠ 0 → ‖x i‖ ≤ 2 ∧ ∀ j, j ≠ i → occupied.R + eps/2 < ‖x j‖) :
    Lower f (-localCost) := by
  let s := Finset.univ.erase i
  obtain ⟨g,hg,he⟩ := outer_remainder occupied s hf hc
  have hi := inner_positive i hf hc
  refine ⟨fun x => g x + innerError f i x, ⟨hg.1.add hi.1, ?_⟩, fun x hx => ?_⟩
  · rw [integral_add hg.1 hi.1]
    exact add_nonneg hg.2 hi.2
  have ht : (∑ j ∈ s, gradSq f j x) + gradSq f i x = ∑ j, gradSq f j x :=
    Finset.sum_erase_add _ _ (Finset.mem_univ i)
  dsimp only
  rw [he, innerError, density, ← ht]
  by_cases hz : f x = 0
  · simp [hz]; linarith
  obtain ⟨hix,ho⟩ := hs x hz
  have hr := occupied.regional (s := s) (3-screen) hx
    (fun j hj => ho j (Finset.mem_erase.mp hj).1)
  rw [show s.card = 4 by simp [s]] at hr
  have hp := screened i x hx hix (fun j hj => by linarith [ho j hj, show 0 < eps by norm_num [eps]])
  have ha : -localCost + 9/2 - 3/‖x i‖ ≤
      (∑ j ∈ s, occupied.credit (x j)) + potential Finset.univ x 3 := by
    change potential s x (3-screen) - 3/‖x i‖ ≤ _ at hp
    linarith only [hr,hp,occupied_cost]
  have hw := mul_le_mul_of_nonneg_right ha (sq_nonneg ‖f x‖)
  rw [sub_mul, div_mul_eq_mul_div, mul_div_assoc (3 : ℝ)] at hw
  linarith only [hw]

/- A flat-ended angular interpolation. Its derivative has a constant plateau
of length 2-a-2ε. The remaining space allows for the support of the convolution. -/
private def c : ℝ := 2 - 3*eps/4
private def width : ℝ := 2-a-2*eps
private def slope : ℝ := (355/113) / (2*width)
private def bump (r : ℝ) :=
  Real.smoothTransition (100000000*(r-a)) * Real.smoothTransition (400000000*(c-r))
private def area (r : ℝ) := ∫ t in a..r, bump t
private def phase (r : ℝ) := Real.pi/(2*area c) * area r
private def angle (i : I) (x : X) := phase ‖x i‖

private lemma bump_smooth : ContDiff ℝ ∞ bump :=
  ((Real.smoothTransition.contDiff (n := ⊤)).comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
      ((Real.smoothTransition.contDiff (n := ⊤)).comp
        (contDiff_const.mul (contDiff_const.sub contDiff_id)))

private lemma bump_nonneg (r : ℝ) : 0 ≤ bump r :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma area_bound : width ≤ area c := by
  have hle : a+eps ≤ 2-eps := by norm_num [a,eps]
  have he : (∫ t in a+eps..2-eps, bump t) = width := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) ?_,
      intervalIntegral.integral_const, smul_eq_mul]
    · unfold width; ring
    rw [Set.uIcc_of_le hle]
    intro t ht
    obtain ⟨hl,hu⟩ := ht
    unfold eps at hl hu
    rw [bump, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by unfold c eps; linarith), one_mul]
  rw [← he]
  exact intervalIntegral.integral_mono_interval (by norm_num [eps]) hle (by norm_num [c,eps])
    (Eventually.of_forall bump_nonneg) (bump_smooth.continuous.intervalIntegrable ..)

private lemma area_pos : 0 < area c :=
  lt_of_lt_of_le (by norm_num [width, a, eps]) area_bound

private lemma area_deriv (r : ℝ) : HasDerivAt area (bump r) r := by
  have hc := bump_smooth.continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable ..)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private lemma phase_smooth : ContDiff ℝ ∞ phase := by
  have hs : ContDiff ℝ ∞ area := contDiff_infty_iff_deriv.mpr
    ⟨fun r => (area_deriv r).differentiableAt,
      (show deriv area = bump from funext fun r => (area_deriv r).deriv).symm ▸ bump_smooth⟩
  exact contDiff_const.mul hs

private lemma phase_zero {r : ℝ} (hr : r ≤ a) : phase r = 0 := by
  have he : area r = 0 := by
    unfold area
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
    · simp
    rw [Set.uIcc_of_ge hr]
    intro t ht
    rw [bump, Real.smoothTransition.zero_of_nonpos (by linarith [ht.2]), zero_mul]
  rw [phase, he, mul_zero]

private lemma phase_full {r : ℝ} (hr : c ≤ r) : phase r = Real.pi/2 := by
  have he : (∫ t in c..r, bump t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
    · simp
    rw [Set.uIcc_of_le hr]
    intro t ht
    rw [bump, Real.smoothTransition.zero_of_nonpos (show 400000000*(c-t) ≤ 0 by linarith [ht.1]), mul_zero]
  have hi := bump_smooth.continuous
  have ha : area r = area c := by
    unfold area
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable a c)
      (hi.intervalIntegrable c r), he, add_zero]
  rw [phase, ha]
  have := area_pos
  field_simp

private lemma angle_smooth (i : I) : ContDiff ℝ ∞ (angle i) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : ‖x i‖ < a
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [((continuous_apply i).norm.tendsto x).eventually (gt_mem_nhds h)] with y hy
    exact phase_zero (le_of_lt hy)
  have hz : x i ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num [a]) (not_lt.mp h))
  exact phase_smooth.contDiffAt.comp x ((electronProjection i).contDiff.contDiffAt.norm ℝ hz)

private lemma angle_gradient (i : I) (x : X) :
    ∑ j, ∑ k, (fderiv ℝ (angle i) x (direction j k))^2 ≤ slope^2 := by
  by_cases h : ‖x i‖ < a
  · have he : angle i =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [((continuous_apply i).norm.tendsto x).eventually (gt_mem_nhds h)] with y hy
      exact phase_zero (le_of_lt hy)
    rw [he.fderiv_eq]
    simpa using sq_nonneg slope
  have hz : 0 < ‖x i‖ := lt_of_lt_of_le (by norm_num [a]) (not_lt.mp h)
  let d := Real.pi/(2*area c) * bump ‖x i‖
  have hd : HasDerivAt phase d ‖x i‖ := (area_deriv _).const_mul _
  have hh := (hasFDerivAt_apply (𝕜 := ℝ) i x).norm_sq.sqrt (pow_ne_zero 2 hz.ne')
  simp only [Real.sqrt_sq (norm_nonneg _)] at hh
  have he (j : I) (k : Fin 3) : fderiv ℝ (angle i) x (direction j k) =
      if i = j then d * (x i k / ‖x i‖) else 0 := by
    change fderiv ℝ (phase ∘ fun y : X => ‖y i‖) x _ = _
    rw [(hd.comp_hasFDerivAt x hh).fderiv]
    by_cases hij : i = j
    · subst j
      simp [direction, EuclideanSpace.inner_single_right]
      ring_nf
      simp
    simp [direction,hij]
  have hm : d^2 ≤ slope^2 := by
    have ha := area_pos
    have hb := bump_nonneg ‖x i‖
    apply pow_le_pow_left₀ (by unfold d; positivity)
    have h1 : bump ‖x i‖ ≤ 1 := (mul_le_of_le_one_right (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)
    refine (mul_le_of_le_one_right (by positivity : 0 ≤ Real.pi/(2*area c)) h1).trans ?_
    exact div_le_div₀ (by norm_num) (by linarith [Real.pi_lt_d20]) (by norm_num [width,a,eps])
      (mul_le_mul_of_nonneg_left area_bound (by norm_num))
  simp_rw [he]
  rw [Finset.sum_eq_single i]
  · simpa only [ite_true, mul_pow, div_pow, ← Finset.mul_sum, ← Finset.sum_div,
      ← EuclideanSpace.real_norm_sq_eq, div_self (pow_ne_zero 2 hz.ne'), mul_one] using hm
  · intro j _ hj; simp [Ne.symm hj]
  · simp

private def component (f : State) (p : X → ℝ) : State := fun x => p x • f x

private lemma component_smooth (hf : ContDiff ℝ ∞ f) {p : X → ℝ} (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (component f p) := hp.smul hf

private lemma component_compact (hc : HasCompactSupport f) (p : X → ℝ) :
    HasCompactSupport (component f p) := by
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro x hx
  apply subset_tsupport
  exact fun hz => hx (by change p x • f x = 0; rw [hz,smul_zero])

private lemma pair_deriv (hf : ContDiff ℝ ∞ f) (i : I) (x v : X) :
    ‖fderiv ℝ (component f (fun y => Real.sin (angle i y))) x v‖^2 +
    ‖fderiv ℝ (component f (fun y => Real.cos (angle i y))) x v‖^2 =
      ‖fderiv ℝ f x v‖^2 + (fderiv ℝ (angle i) x v)^2 * ‖f x‖^2 := by
  have hd := (angle_smooth i).differentiable (by simp) x
  have hu := hf.differentiable (by simp) x
  unfold component
  rw [fderiv_fun_smul hd.sin hu, fderiv_fun_smul hd.cos hu, fderiv_sin hd, fderiv_cos hd]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
  linear_combination (‖fderiv ℝ f x v‖^2 + (fderiv ℝ (angle i) x v)^2 * ‖f x‖^2) *
    Real.sin_sq_add_cos_sq (angle i x)

private lemma pair_ims (hf : ContDiff ℝ ∞ f) (i : I) (x : X) :
    let u := component f (fun y => Real.sin (angle i y))
    let v := component f (fun y => Real.cos (angle i y))
    ‖u x‖^2 + ‖v x‖^2 = ‖f x‖^2 ∧
      density u x + density v x ≤ density f x + slope^2/2 * ‖f x‖^2 := by
  intro u v
  have hm : ‖u x‖^2 + ‖v x‖^2 = ‖f x‖^2 := by
    simp only [u,v,component,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      ← add_mul,Real.sin_sq_add_cos_sq,one_mul]
  refine ⟨hm, ?_⟩
  have he : (∑ j, gradSq u j x) + (∑ j, gradSq v j x) =
      (∑ j, gradSq f j x) + (∑ j, ∑ k, (fderiv ℝ (angle i) x (direction j k))^2) * ‖f x‖^2 := by
    simp only [gradSq,u,v,Finset.sum_mul,← Finset.sum_add_distrib,pair_deriv hf]
  unfold density
  rw [← hm]
  linarith only [mul_le_mul_of_nonneg_right (angle_gradient i x) (sq_nonneg ‖f x‖),
    he, congrArg (fun t => slope^2*t) hm]

private def emptyCut (x : X) := ∏ j, Real.sin (angle j x)
private def innerCut (i : I) (x : X) :=
  Real.cos (angle i x) * ∏ j ∈ Finset.univ.erase i, Real.sin (angle j x)

private lemma emptyCut_smooth : ContDiff ℝ ∞ emptyCut :=
  contDiff_prod fun j _ => (angle_smooth j).sin

private lemma innerCut_smooth (i : I) : ContDiff ℝ ∞ (innerCut i) :=
  (angle_smooth i).cos.mul (contDiff_prod fun j _ => (angle_smooth j).sin)

private lemma innerCut_zero (i : I) {x : X} (hx : c ≤ ‖x i‖) : innerCut i x = 0 := by
  rw [innerCut, angle, phase_full hx, Real.cos_pi_div_two, zero_mul]

private def net (f : State) (x : X) := density f x + localCost * ‖f x‖^2

private lemma net_congr {u v : State} {x : X} (h : u =ᶠ[𝓝 x] v) : net u x = net v x := by
  simp only [net,density,gradSq,h.eq_of_nhds,h.fderiv_eq]

private lemma net_zero (x : X) : net (fun _ => 0) x = 0 := by
  simp [net,density,gradSq]

private def cutoffRadius : ℝ := 2-eps/4

/- On the support, all but at most one angle are locally π/2. Thus the
six components reduce locally to a single sine and cosine pair. -/
private lemma localized_energy (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x, secondMinRadius x ≤ cutoffRadius → f x = 0) (x : X) :
    net (component f emptyCut) x + (∑ i, net (component f (innerCut i)) x) ≤
      density f x + (localCost + slope^2/2)*‖f x‖^2 := by
  by_cases h : c < secondMinRadius x
  · let i := order x 0
    have hnear : ∀ᶠ y : X in 𝓝 x, ∀ j, j ≠ i → c ≤ ‖y j‖ := by
      refine eventually_all.mpr fun j => ?_
      by_cases hj : j = i
      · exact Eventually.of_forall fun _ hne => (hne hj).elim
      exact (((continuous_apply j).norm.tendsto x).eventually
        (lt_mem_nhds (h.trans_le (second_le x j hj)))).mono fun _ hy _ => le_of_lt hy
    have hprod : ∀ᶠ y : X in 𝓝 x, (∏ j ∈ Finset.univ.erase i, Real.sin (angle j y)) = 1 := by
      filter_upwards [hnear] with y hy
      exact Finset.prod_eq_one fun j hj => by
        rw [angle, phase_full (hy j (Finset.mem_erase.mp hj).1), Real.sin_pi_div_two]
    have he : component f emptyCut =ᶠ[𝓝 x] component f (fun y => Real.sin (angle i y)) := by
      filter_upwards [hprod] with y hy
      rw [component,emptyCut,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),hy,mul_one]
      rfl
    have hi : component f (innerCut i) =ᶠ[𝓝 x] component f (fun y => Real.cos (angle i y)) := by
      filter_upwards [hprod] with y hy
      rw [component,innerCut,hy,mul_one]
      rfl
    rw [Finset.sum_eq_single i, net_congr he, net_congr hi]
    · obtain ⟨hm,hp⟩ := pair_ims hf i x
      unfold net
      linarith only [hp,congrArg (fun z => localCost*z) hm]
    · intro j _ hj
      have hj' : component f (innerCut j) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hnear] with y hy
        rw [component,innerCut_zero j (hy j hj),zero_smul]
      exact (net_congr hj').trans (net_zero x)
    · simp
  · have ht : secondMinRadius x < cutoffRadius :=
      lt_of_le_of_lt (not_lt.mp h) (by norm_num [c, cutoffRadius, eps])
    have hz : f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(secondMinRadius_lipschitz.continuous.tendsto x).eventually
        (gt_mem_nhds ht)] with y hy
      exact hs y (le_of_lt hy)
    have he (p : X → ℝ) : net (component f p) x = 0 := by
      refine Eq.trans (net_congr (v := fun _ => 0) ?_) (net_zero x)
      filter_upwards [hz] with y hy
      rw [component,hy,smul_zero]
    simp only [he,Finset.sum_const_zero,zero_add]
    simp [density,gradSq,hz.eq_of_nhds,hz.fderiv_eq]

private lemma second_lower (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : ∀ x, secondMinRadius x ≤ cutoffRadius → f x = 0) :
    Lower f (-(1372995/200000)) := by
  have h0 : Lower (component f emptyCut) (-localCost) := by
    apply all_outer vacant vacant_cost (component_smooth hf emptyCut_smooth) (component_compact hc _)
    intro x hx j
    have hj : a < ‖x j‖ := by
      by_contra! hj
      have he : emptyCut x = 0 := Finset.prod_eq_zero (Finset.mem_univ j)
        (by rw [angle,phase_zero hj,Real.sin_zero])
      exact hx (by rw [component,he,zero_smul])
    simpa [vacant] using lt_trans (show a - eps + eps/2 < a by norm_num [a,eps]) hj
  have h1 (i : I) : Lower (component f (innerCut i)) (-localCost) := by
    apply one_inner i (component_smooth hf (innerCut_smooth i)) (component_compact hc _)
    intro x hx
    have hi : ‖x i‖ < c := by
      by_contra! hi
      exact hx (by rw [component,innerCut_zero i hi,zero_smul])
    have hn : cutoffRadius < secondMinRadius x := by
      by_contra! hn
      exact hx (by rw [component,hs x hn,smul_zero])
    refine ⟨hi.le.trans (by norm_num [c,eps]), fun j hj => ?_⟩
    have ht := lt_max_iff.mp (hn.trans_le (secondMinRadius_le_max x hj))
    exact lt_trans (by norm_num [occupied,eps,cutoffRadius]) (ht.resolve_right
      (not_lt.mpr (hi.le.trans (by norm_num [c,eps,cutoffRadius]))))
  obtain ⟨g,hg,hg'⟩ := h0
  choose w hw hw' using h1
  have ht := sum_pos Finset.univ hw
  refine ⟨fun x => g x + ∑ i, w i x, ⟨hg.1.add ht.1,?_⟩,fun x hx => ?_⟩
  · rw [integral_add hg.1 ht.1]
    exact add_nonneg hg.2 ht.2
  have hwx : (∑ i, w i x) ≤ ∑ i, net (component f (innerCut i)) x := by
    apply Finset.sum_le_sum
    intro i _
    unfold net
    linarith only [hw' i x hx]
  have hgx : g x ≤ net (component f emptyCut) x := by
    unfold net
    linarith only [hg' x hx]
  have hcost : localCost + slope^2/2 ≤ 1372995/200000 := by
    norm_num [localCost,slope,width,a,eps]
  linarith only [(add_le_add hgx hwx).trans (localized_energy hf hs x),
    mul_le_mul_of_nonneg_right hcost (sq_nonneg ‖f x‖)]

private lemma density_eq (u : FormVector 5) (s : Spins 5)
    (hd : ∀ i j x, fderiv ℝ (u.value s) x (direction i j) = u.gradient s i j x) (x : X) :
    density (u.value s) x = quantumEnergyDensity 3 u s x := by
  let m := ‖u.value s x‖^2
  have he (i j : I) : (if i ≠ j then m / ‖x i-x j‖ else 0) = m / ‖x i-x j‖ := by
    by_cases hij : i = j <;> simp [hij]
  have hp : potential Finset.univ x 3 * m =
      -(3 * ∑ i, m/‖x i‖) + 1/2 * (∑ i, ∑ j, if i ≠ j then m / ‖x i-x j‖ else 0) := by
    simp_rw [he]
    unfold potential rep
    rw [add_mul, mul_assoc (1/2 : ℝ)]
    simp only [Finset.sum_mul, neg_mul, div_mul_eq_mul_div, one_mul,
      mul_div_assoc, Finset.sum_neg_distrib, ← Finset.mul_sum]
  simp only [density,gradSq,hd,quantumEnergyDensity]
  rw [hp]
  dsimp [m]
  ring

private lemma ae_inj : ∀ᵐ x : X, Function.Injective x := by
  have h (i j : I) : ∀ᵐ x : X, i ≠ j → x i ≠ x j := by
    by_cases hij : i = j
    · simp [hij]
    exact (configuration_pair_ne i j hij).mono fun _ hx _ => hx
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i))] with x hx
  exact fun i j he => by_contra fun hne => hx i j hne he

private lemma smooth_lower {E : ℝ} {u : FormVector 5} (hu : SobolevFermion u)
    (hd : ∀ s i j x, fderiv ℝ (u.value s) x (direction i j) = u.gradient s i j x)
    (hl : ∀ s, Lower (u.value s) E) :
    E * formMass u ≤ formEnergy 3 u := by
  rw [formEnergy_eq_density hu,formMass,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  obtain ⟨g,hg,h⟩ := hl s
  have hm := (hu.1 s).norm.integrable_sq.const_mul E
  have ha : ∀ᵐ x : X, E*‖u.value s x‖^2 + g x ≤ quantumEnergyDensity 3 u s x := by
    filter_upwards [ae_inj] with x hx
    rw [← density_eq u s (hd s)]
    exact h x hx
  have ht := integral_mono_ae (hm.add hg.1) (hu.quantumEnergyDensity_integrable 3 s) ha
  simp only [Pi.add_apply] at ht
  rw [integral_add hm hg.1,integral_const_mul] at ht
  exact (le_add_of_nonneg_right hg.2).trans ht

private def LocalBound (r : X → ℝ) (b E : ℝ) :=
  ∀ {f : State}, ContDiff ℝ ∞ f → HasCompactSupport f →
    (∀ x, r x ≤ b - eps/4 → f x = 0) → Lower f E

private lemma compact_lower {E b : ℝ} {r : X → ℝ} (hr : LipschitzWith 1 r)
    (hl : LocalBound r b E) {u : FormVector 5} (hu : SobolevFermion u)
    {L : ℝ} (hc : SupportedInBox u L)
    (hs : ∀ s, ∀ᵐ x, r x ≤ b → u.value s x = 0) :
    E * formMass u ≤ formEnergy 3 u := by
  have hv (m : ℕ) := mollifyFermion_sobolev m hu hc
  have ht := mollifyFermion_strongH1 hu
  refine le_of_tendsto_of_tendsto ((ht.mass hv hu).const_mul _) (ht.energy hv hu 3) ?_
  filter_upwards [eventually_ge_atTop (800000000 : ℕ)] with m hm
  have he : mollifierRadius m < eps/4 := by
    have hh : (800000000 : ℝ) ≤ m := by exact_mod_cast hm
    unfold mollifierRadius eps
    rw [div_lt_iff₀ (by positivity)]
    linarith
  apply smooth_lower (hv m) (mollifyFermion_derivative m hu)
  intro s
  apply hl (mollifyFermion_smooth m hu s) (mollifyFermion_compact m hc s)
  intro x hx
  apply mollify_zero_of_ae
  filter_upwards [hs s] with y hy hxy
  apply hy
  have hd := hr.dist_le_mul y x
  rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_comm,dist_eq_norm] at hd
  linarith [le_abs_self (r y-r x)]

private lemma graph_lower {E b : ℝ} {r : X → ℝ} (hr : LipschitzWith 1 r)
    (hl : LocalBound r b E) (G : fermionGraph 5)
    (hs : ∀ s, ∀ᵐ x, r x ≤ b → graphComponent s none G x = 0) :
    E * ‖fermionGraphValue 5 G‖^2 ≤ formEnergy 3 (graphFormVector G) := by
  have he : ‖fermionGraphValue 5 G‖ ^ 2 = formMass (graphFormVector G) := by
    rw [graphValue_norm_sq, formMass]
    exact Finset.sum_congr rfl (fun s _ => lp_norm_sq (graphComponent s none G))
  rw [he]
  have hu := graphFormVector_sobolev G
  refine le_of_tendsto_of_tendsto ((truncateForm_mass_tendsto hu).const_mul _)
    (truncateForm_energy_tendsto hu 3) (Eventually.of_forall fun k => ?_)
  have hc : SupportedInBox (truncateForm k (graphFormVector G)) (2 * truncationRadius k) := by
    intro s
    filter_upwards with x hx
    obtain ⟨i,hi⟩ := hx
    exact truncateForm_support k _ s x i hi.le
  apply compact_lower hr hl (hu.truncate k) hc
  intro s
  filter_upwards [hs s] with x hx h
  change ((truncationMultiplier 5 k).value x : ℂ) * graphComponent s none G x = 0
  rw [hx h, mul_zero]

end Li5Exterior

/-- The smallest radius exceeds 23/20. -/
theorem real_li5_exterior_gap_one : ExteriorLower 3 (23/20) (-(197339/50000)) 5 := by
  intro G hs
  apply graph_lower (r := minRadius) (b := 23/20) minRadius_lipschitz _ G
  · intro s
    filter_upwards [hs s] with x hx h
    obtain ⟨i,hi⟩ := minRadius_attained x
    exact hx ⟨i,hi ▸ h⟩
  intro f hf hc h
  apply all_outer one one_cost hf hc
  intro x hx i
  have ht := lt_of_not_ge (fun he => hx (h x he))
  exact lt_of_lt_of_le ((show one.R + eps/2 < 23/20 - eps/4 by norm_num [one,eps]).trans ht)
    (minRadius_le x i)

/-- The second smallest radius exceeds 2. -/
theorem real_li5_exterior_gap_two : ExteriorLowerSecond 3 2 (-(1372995/200000)) :=
  graph_lower secondMinRadius_lipschitz (fun hf hc hs => second_lower hf hc hs)

open LithiumDianion

private lemma moment_scale (b d lam r : ℝ) :
    li5Moment b d lam r =
      lam * ((max 0 (r-b))^2 - 1/(2*d) * (if b ≤ r then 1 else 0)) := by
  unfold li5Moment
  by_cases h : r < b
  · simp [h,not_le.mpr h,max_eq_left (sub_nonpos.mpr h.le)]
  rw [ite_eq_right h,ite_eq_left (not_lt.mp h),max_eq_right (sub_nonneg.mpr (not_lt.mp h))]
  ring

private lemma weighted_scale (F : fermionGraph 5) (lam : ℝ) (w : X → ℝ) :
    weightedMass F (fun x => lam * w x) = lam * weightedMass F w := by
  unfold weightedMass
  simp only [mul_assoc,integral_const_mul,Finset.mul_sum]

variable {e : ℝ} {F : fermionGraph 5}

theorem li5_cut_moment_first (hF : WeakEigen 3 e F) (he : e ≤ -(374851/50000)) (k : ℕ) :
    weightedMass (cutState F k)
      (fun x => li5Moment (23/20) (22189/6250) (2407/10000) (minRadius x)) ≤
      (2407/10000)/(2*(22189/6250)) * tailMass F k := by
  have ht := cut_exterior_moment hF he (d := 22189/6250) (by norm_num)
    real_li5_exterior_gap_one (by norm_num) (by norm_num) k
  simp_rw [moment_scale]
  rw [weighted_scale]
  exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 2407/10000)).trans_eq (by ring)

theorem li5_cut_moment_second (hF : WeakEigen 3 e F) (he : e ≤ -(374851/50000)) (k : ℕ) :
    weightedMass (cutState F k)
      (fun x => li5Moment 2 (126409/200000) (5161/10000) (secondMinRadius x)) ≤
      (5161/10000)/(2*(126409/200000)) * tailMass F k := by
  have ht := cut_exterior_moment_second hF he (d := 126409/200000) (by norm_num)
    real_li5_exterior_gap_two (by norm_num) (by norm_num) k
  simp_rw [moment_scale]
  rw [weighted_scale]
  exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 5161/10000)).trans_eq (by ring)

end W4Ionization.Unconditional
