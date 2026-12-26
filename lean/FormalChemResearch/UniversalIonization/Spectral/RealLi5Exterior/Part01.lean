module

public import FormalChemResearch.UniversalIonization.Spectral.RealRadialIntegrals
public import FormalChemResearch.UniversalIonization.Spectral.RealHe4Exterior
public import FormalChemResearch.UniversalIonization.Spectral.RealExteriorIMS
public import FormalChemResearch.UniversalIonization.Spectral.RealHydrogenGap
public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5Tail

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open OAI.CoulombAtom MeasureTheory Filter
open scoped Topology ContDiff InnerProductSpace

namespace AtomicIonization.Unconditional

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

def single (s : Finset (Fin n)) (x : Configuration n) (q : ℝ) (z : Space) :=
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

lemma insert_energy (i : Fin n) (hi : i ∉ s) (x : Configuration n) (q : ℝ) :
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

lemma reduce (q : ℝ) (hR : 0 < R) (hRL : R ≤ L)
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

def order (x : Configuration 5) := Tuple.sort fun i => ‖x i‖

theorem second_le (x : Configuration 5) (j : Fin 5) (hj : j ≠ order x 0) :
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
def eps : ℝ := 1/100000000

end Li5Exterior
end AtomicIonization.Unconditional
end
