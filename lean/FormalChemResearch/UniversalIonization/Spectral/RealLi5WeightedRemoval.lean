module

public import FormalChemResearch.UniversalIonization.Spectral.RealLiAnionTrial
public import FormalChemResearch.UniversalIonization.Spectral.RealLi5WeightedRemoval.Part01

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open MeasureTheory Filter OAI.CoulombAtom
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace AtomicIonization.Unconditional
open LithiumDianion Occupation MultiLevel
set_option maxHeartbeats 1200000
namespace Li5Removal
attribute [local irreducible] li5Screen
section Fibre
open HydrogenAngular
variable {u : FormVector 5}
/-- The sorting permutation is constant over a whole angular fibre. Reindex
only the finite sum of angular energies, leaving the wave function in its
original variables. This handles every strict ordering with multiplicity one. -/
private theorem fibre_lower (h : SmoothState u) (s : Spins 5) (r : Radii)
    (π : Perm) (hπ : StrictMono ((fun i => (r i).val) ∘ π))
    (hg : Integrable (fun n => deficitAt u s (point r n)) angularMeasure)
    (hk : ∀ i, Integrable (fun n => kineticRow u s i (point r n)) angularMeasure) :
    (∫ n, deficitAt u s (point r n) ∂angularMeasure) ≤
      ∫ n, ∑ i, kineticRow u s i (point r n) ∂angularMeasure := by
  let ρ := fun i => (r i).val
  obtain ⟨f,ha,hf⟩ := li5_geometry_pure_kernel (ρ ∘ π) hπ.monotone
    (fun j => (show 0 < (r (π j)).val from (r (π j)).property).le)
  let T := fun i n => row f π i n * ‖u.value s (point r n)‖^2
  have hi (i) : Integrable (T i) angularMeasure := row_int h s r π f i
  refine le_trans (integral_mono_ae hg (integrable_finsetSum Finset.univ (fun i _ => hi i)) ?_) ?_
  · filter_upwards with n
    let x := point r n
    have hx : li5Radius x = ρ := funext (point_norm r n)
    have hi : Function.Injective (x ∘ π) := by
      intro i j he
      apply hπ.injective
      change ρ (π i) = ρ (π j)
      rw [← hx]
      exact congrArg norm he
    have h0 := hf (x ∘ π) (dirs π n) (funext fun j => point_norm r n (π j)) hi
      (fun j => unit _) (fun j => rfl)
    have he : V x = li5ZeroBarta (x ∘ π) := by
      have heq : π = Tuple.sort ρ := unique_order hπ
      rw [sorted_V,hx,heq]
    change 77/2 * ‖u.value s x‖^2 - V x * ‖u.value s x‖^2 ≤
      ∑ i, row f π i n * ‖u.value s x‖^2
    rw [← sub_mul,← Finset.sum_mul,he]
    exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr h0) (sq_nonneg _)
  rw [integral_finsetSum _ (fun i _ => hi i),integral_finsetSum _ (fun i _ => hk i),
    ← Equiv.sum_comp π (fun i => ∫ n, kineticRow u s i (point r n) ∂angularMeasure)]
  exact Finset.sum_le_sum fun i _ => row_integral h s r π f ha i (hk _)

private theorem mp : MeasurePreserving (fun z : Radii × Angles => point z.1 z.2)
    (radialMeasure.prod angularMeasure) volume :=
  point_mp.comp Measure.measurePreserving_swap

private theorem to_polar {g : X → ℝ} (hi : Integrable g) :
    (∫ x, g x) = ∫ r, ∫ n, g (point r n) ∂angularMeasure ∂radialMeasure := by
  have he := integral_map mp.measurable.aemeasurable
    (show AEStronglyMeasurable g (Measure.map (fun z : Radii × Angles => point z.1 z.2)
      (radialMeasure.prod angularMeasure)) by rw [mp.map_eq]; exact hi.aestronglyMeasurable)
  rw [mp.map_eq] at he
  exact he.trans (integral_prod _ (mp.integrable_comp_of_integrable hi))

private theorem compare_sectors {g k : X → ℝ} (hg : Integrable g) (hk : Integrable k)
    (h : ∀ π : Perm, ∀ᵐ r ∂radialMeasure, StrictMono ((fun i => (r i).val) ∘ π) →
      (∫ n, g (point r n) ∂angularMeasure) ≤ ∫ n, k (point r n) ∂angularMeasure) :
    (∫ x, g x) ≤ ∫ x, k x := by
  rw [partition_integral hg,partition_integral hk]
  refine Finset.sum_le_sum fun π _ => ?_
  have h₁ := hg.indicator (sector_measurable π)
  have h₂ := hk.indicator (sector_measurable π)
  rw [to_polar h₁,to_polar h₂]
  refine integral_mono_ae (mp.integrable_comp_of_integrable h₁).integral_prod_left
    (mp.integrable_comp_of_integrable h₂).integral_prod_left ?_
  filter_upwards [h π] with r hr
  have he (n : Angles) : point r n ∈ sector π ↔ StrictMono ((fun i => (r i).val) ∘ π) := by
    change StrictMono (li5Radius (point r n) ∘ π) ↔ _
    rw [show li5Radius (point r n) = _ from funext (point_norm r n)]
  by_cases hs : StrictMono ((fun i => (r i).val) ∘ π)
  · simp only [Set.indicator,he,hs,ite_true]
    exact hr hs
  simp only [Set.indicator,he,hs,ite_false,le_refl]

theorem component_lower (h : SmoothState u) (s : Spins 5)
    (hi : Integrable (fun x => V x * ‖u.value s x‖^2)) :
    77/2 * (∫ x, ‖u.value s x‖^2) - (∫ x, V x * ‖u.value s x‖^2) ≤
      ∑ i, ∫ x, kineticRow u s i x := by
  have hm := (h.sobolev.1 s).norm.integrable_sq
  have hg : Integrable (deficitAt u s) := (hm.const_mul _).sub hi
  have hk (i) : Integrable (kineticRow u s i) := (reserveAt_int h i s).2
  have ht := integrable_finsetSum Finset.univ (fun i _ => hk i)
  rw [← integral_const_mul,← integral_sub (hm.const_mul _) hi,← integral_finsetSum _ (fun i _ => hk i)]
  change (∫ x, deficitAt u s x) ≤ _
  refine compare_sectors hg ht fun π => ?_
  filter_upwards [(mp.integrable_comp_of_integrable hg).prod_right_ae,
    ae_all_iff.mpr (fun i => (mp.integrable_comp_of_integrable (hk i)).prod_right_ae)]
    with r hg' hk' hr
  exact fibre_lower h s r π hr hg' hk'

end Fibre

section Limits

/-- Convergence of nonnegative densities in integral and almost everywhere
allows a bounded measurable factor, including either discontinuous moment. -/
private theorem bounded_factor {p : ℕ → X → ℝ} {q w : X → ℝ} {C : ℝ}
    (hp : ∀ m, Integrable (p m)) (hq : Integrable q)
    (hp0 : ∀ m x, 0 ≤ p m x) (hq0 : ∀ x, 0 ≤ q x)
    (ht : Tendsto (fun m => ∫ x, p m x) atTop (𝓝 (∫ x, q x)))
    (ha : ∀ᵐ x, Tendsto (fun m => p m x) atTop (𝓝 (q x)))
    (hw : Measurable w)
    (hs : ∀ m, ∀ᵐ x, C < ‖w x‖ → p m x = 0 ∧ q x = 0) :
    (∀ m, Integrable fun x => w x * p m x) ∧ Integrable (fun x => w x * q x) ∧
    Tendsto (fun m => ∫ x, w x * p m x) atTop (𝓝 (∫ x, w x * q x)) := by
  have hi {v : X → ℝ} (hv : Integrable v)
      (h : ∀ᵐ x, C < ‖w x‖ → v x = 0) : Integrable fun x => w x * v x := by
    apply (hv.norm.const_mul C).mono' (hw.aestronglyMeasurable.mul hv.aestronglyMeasurable)
    filter_upwards [h] with x hx
    rcases le_or_gt ‖w x‖ C with hle | hlt
    · rw [Pi.mul_apply,norm_mul]
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    simp [hx hlt]
  have h1 (m) := hi (hp m) ((hs m).mono fun _ hx he => (hx he).1)
  have h2 := hi hq ((hs 0).mono fun _ hx he => (hx he).2)
  refine ⟨h1,h2,?_⟩
  let g := fun m x => min (p m x) (q x)
  have hg (m) : Integrable (g m) := (hp m).inf hq
  have hlim : Tendsto (fun m => ∫ x, g m x) atTop (𝓝 (∫ x, q x)) := by
    refine tendsto_integral_of_dominated_convergence q
      (fun m => (hg m).aestronglyMeasurable) hq (fun m => Eventually.of_forall fun x => ?_) ?_
    · unfold g
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hp0 m x) (hq0 x))]
      exact min_le_right _ _
    filter_upwards [ha] with x hx
    simpa only [min_self] using hx.min (tendsto_const_nhds (x := q x))
  have hdiff : Tendsto (fun m => C * ((∫ x, p m x) + (∫ x, q x) - 2*(∫ x, g m x)))
      atTop (𝓝 0) := by
    simpa only [show ∀ a : ℝ, a+a-2*a = 0 by intro; ring,mul_zero] using
      (((ht.add_const (∫ x, q x)).sub (hlim.const_mul 2)).const_mul C)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hdiff
  have hiq : Integrable (fun x => p m x + q x) := (hp m).add hq
  rw [← integral_sub (h1 m) h2,← integral_const_mul,← integral_add (hp m) hq,
    ← integral_sub hiq ((hg m).const_mul 2),← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    ((h1 m).sub (h2)).norm ((((hp m).add hq).sub ((hg m).const_mul 2)).const_mul C) ?_)
  filter_upwards [hs m] with x hx
  change ‖w x * p m x - w x * q x‖ ≤ C * (p m x + q x - 2 * min (p m x) (q x))
  rw [← mul_sub,norm_mul,Real.norm_eq_abs (p m x - q x)]
  rcases le_or_gt ‖w x‖ C with hle | hlt
  · rw [show p m x + q x - 2 * min (p m x) (q x) = |p m x - q x| by
          rcases le_total (p m x) (q x) with h|h
          · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
          · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  simp [(hx hlt).1,(hx hlt).2]

def rho (u : FormVector 5) (s : Spins 5) (w : X → ℝ) (x : X) := w x * ‖u.value s x‖^2

structure Stable (u : FormVector 5) (s : Spins 5) (w : X → ℝ) : Prop where
  seq : ∀ m, Integrable (rho (mollifyFermion m u) s w)
  lim : Integrable (rho u s w)
  conv : Tendsto (fun m => ∫ x, rho (mollifyFermion m u) s w x)
    atTop (𝓝 (∫ x, rho u s w x))

variable {u : FormVector 5} {s : Spins 5} {w v : X → ℝ} {L : ℝ}

theorem Stable.add (hw : Stable u s w) (hv : Stable u s v) :
    Stable u s (fun x => w x + v x) := by
  have he (z) : rho z s (fun x => w x + v x) = rho z s w + rho z s v :=
    funext fun _ => add_mul ..
  constructor
  · intro m
    rw [he]
    exact (hw.seq m).add (hv.seq m)
  · rw [he]
    exact hw.lim.add hv.lim
  simp only [he,Pi.add_apply,integral_add (hw.seq _) (hv.seq _),integral_add hw.lim hv.lim]
  exact hw.conv.add hv.conv

theorem stable_sum {f : Fin 5 → X → ℝ} (h : ∀ i, Stable u s (f i)) :
    Stable u s (fun x => ∑ i, f i x) := by
  have he (z) : rho z s (fun x => ∑ i, f i x) = fun x => ∑ i, rho z s (f i) x :=
    funext fun _ => Finset.sum_mul ..
  constructor
  · intro m
    rw [he]
    exact integrable_finsetSum _ fun i _ => (h i).seq m
  · rw [he]
    exact integrable_finsetSum _ fun i _ => (h i).lim
  simp only [he,integral_finsetSum _ (fun i _ => (h i).seq _),
    integral_finsetSum _ (fun i _ => (h i).lim)]
  exact tendsto_finsetSum _ fun i _ => (h i).conv

private theorem outside (hs : SupportedInBox u L) (s : Spins 5) (m : ℕ) :
    ∀ᵐ x, x ∉ Metric.closedBall (0 : X) (max 0 (L+2)) →
      (mollifyFermion m u).value s x = 0 ∧ u.value s x = 0 := by
  filter_upwards [hs s] with x hx hn
  simp only [Metric.mem_closedBall,dist_zero_right,
    pi_norm_le_iff_of_nonneg (show 0 ≤ max 0 (L+2) from le_max_left _ _),not_forall,not_le] at hn
  obtain ⟨i,hi⟩ := hn
  have ht := (le_max_right 0 (L+2)).trans_lt hi
  have hr : mollifierRadius m ≤ 2 := div_le_self (by norm_num) (by simp)
  exact ⟨mollifyFermion_support m hs s x i (by linarith),hx ⟨i,by linarith⟩⟩

theorem stable_regular (hu : SobolevFermion u) (hs : SupportedInBox u L) (s : Spins 5)
    (hw : Measurable w) (hv : Continuous v) (hd : ∀ x, ‖w x‖ ≤ ‖v x‖) :
    Stable u s w := by
  have hz m := mollifyFermion_sobolev m hu hs
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : X) (max 0 (L+2))).exists_bound_of_continuousOn
    hv.continuousOn
  have hi m := ((hz m).1 s).norm.integrable_sq
  have ht := (mollifyFermion_strongH1 hu).1 s
  have hh := bounded_factor hi (hu.1 s).norm.integrable_sq (fun _ _ => sq_nonneg _)
    (fun _ => sq_nonneg _) (ht.integral_sq (fun m => (hz m).1 s) (hu.1 s))
    ((mollify_ae_tendsto (hu.1 s)).mono fun _ hx => hx.norm.pow 2) hw
    (C := max 0 C) (by
      intro m
      filter_upwards [outside hs s m] with x hx he
      obtain ⟨h1,h2⟩ := hx fun h => he.not_ge ((hd x).trans ((hC x h).trans (le_max_right _ _)))
      simp [h1,h2])
  exact ⟨hh.1,hh.2.1,hh.2.2⟩

theorem stable_moment (hu : SobolevFermion u) (hs : SupportedInBox u L) (s : Spins 5)
    (b d l : ℝ) {r : X → ℝ} (hr : Continuous r) :
    Stable u s (fun x => li5Moment b d l (r x)) := by
  refine stable_regular hu hs s (v := fun x => l * (r x-b)^2 - l/(2*d)) ?_ (by fun_prop) ?_
  · exact Measurable.ite (measurableSet_lt hr.measurable measurable_const) measurable_const
      (by fun_prop)
  intro x
  unfold li5Moment
  split
  · rw [norm_zero]; exact norm_nonneg _
  exact le_rfl

def pairW (i j : Fin 5) (x : X) :=
  ((5/2 + ‖x i‖^2 + ‖x j‖^2)/2) / ‖x i - x j‖

private theorem stable_pair (hu : SobolevFermion u) (hs : SupportedInBox u L)
    (s : Spins 5) (i j : Fin 5) : Stable u s (pairW i j) := by
  by_cases hij : i = j
  · subst j
    have he : pairW i i = fun _ => 0 := by funext x; simp [pairW]
    rw [he]
    exact stable_regular hu hs s measurable_const (v := fun _ => 0) continuous_const
      (fun _ => le_rfl)
  let g := fun x : X => (5/2 + ‖x i‖^2 + ‖x j‖^2)/2
  have hg : Continuous g := by unfold g; fun_prop
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : X) (max 0 (L+2))).exists_bound_of_continuousOn
    hg.continuousOn
  let p := fun (z : FormVector 5) (x : X) => ‖z.value s x‖^2 / ‖x i - x j‖
  have hz m := mollifyFermion_sobolev m hu hs
  have hi {z : FormVector 5} (h : SobolevFermion z) : Integrable (p z) :=
    pair_integrable i j hij (h.1 s) (h.2.1 s i) (h.2.2.1 s i)
  have hp (z : FormVector 5) (x : X) : 0 ≤ p z x := by unfold p; positivity
  have ha : ∀ᵐ x, Tendsto (fun m => p (mollifyFermion m u) x) atTop (𝓝 (p u x)) := by
    filter_upwards [mollify_ae_tendsto (hu.1 s)] with x hx
    exact (hx.norm.pow 2).div_const _
  have hh := bounded_factor (fun m => hi (hz m)) (hi hu) (fun _ => hp _) (hp _)
    ((mollifyFermion_strongH1 hu).pair hz hu s i j hij) ha hg.measurable (C := max 0 C) (by
      intro m
      filter_upwards [outside hs s m] with x hx he
      obtain ⟨h1,h2⟩ := hx fun h => he.not_ge ((hC x h).trans (le_max_right _ _))
      simp [p,h1,h2])
  have he (z : FormVector 5) : rho z s (pairW i j) = fun x => g x * p z x := by
    funext x
    unfold rho pairW g p
    ring
  constructor
  · intro m
    rw [he]
    exact hh.1 m
  · rw [he]
    exact hh.2.1
  simp only [he]
  exact hh.2.2

theorem stable_screen (hu : SobolevFermion u) (hs : SupportedInBox u L)
    (s : Spins 5) : Stable u s (screenedPotential 3 (5/2) li5Screen) := by
  let z := fun x : X => -(3 * ∑ i, ‖x i‖) - ∑ i, li5Screen ‖x i‖
  have h : Continuous z := by
    have hc := li5Screen_continuous
    unfold z
    fun_prop
  have he : screenedPotential 3 (5/2) li5Screen (N := 5) =
      fun x => (∑ i, ∑ j, pairW i j x) + z x := by
    funext x
    unfold screenedPotential removalPotential pairW z
    simp only [Finset.mul_sum]
    have hd (a b : ℝ) : 1/2 * (a/b) = a/2/b := by ring
    simp_rw [hd]
    ring
  rw [he]
  exact (stable_sum fun i => stable_sum fun j => stable_pair hu hs s i j).add
    (stable_regular hu hs s h.measurable h (fun _ => le_rfl))

theorem stable_first (hu : SobolevFermion u) (hs : SupportedInBox u L)
    (s : Spins 5) : Stable u s m₀ :=
  stable_moment hu hs s _ _ _ minRadius_lipschitz.continuous

theorem stable_second (hu : SobolevFermion u) (hs : SupportedInBox u L)
    (s : Spins 5) : Stable u s m₁ :=
  stable_moment hu hs s _ _ _ secondMinRadius_lipschitz.continuous

theorem stable_V (hu : SobolevFermion u) (hs : SupportedInBox u L)
    (s : Spins 5) : Stable u s V :=
  ((stable_screen hu hs s).add (stable_first hu hs s)).add (stable_second hu hs s)

end Limits

def avg (u : FormVector 5) (w : X → ℝ) := ∑ s, ∫ x, rho u s w x

theorem smooth_total (u : FormVector 5) (h : SmoothState u)
    (hi : ∀ s, Integrable (rho u s V)) :
    (-(57233/1000)+77/2) * formMass u ≤
      (∑ i, qBetaScreenedAt 3 (5/2) li5Screen u i) + avg u V := by
  have hv : 77/2 * formMass u - avg u V ≤ ∑ i, reserveAt u i := by
    rw [formMass,avg,Finset.mul_sum,← Finset.sum_sub_distrib]
    simp only [reserveAt]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (i : Fin 5) (s : Spins 5) => ∫ x : X, cost (x i) (gradAt u s i x))]
    exact Finset.sum_le_sum fun s _ => component_lower h s (hi s)
  linarith only [smooth_occupation u h,hv]

theorem compact_total {u : FormVector 5} {L : ℝ} (hu : SobolevFermion u)
    (hs : SupportedInBox u L) :
    (-(57233/1000)+77/2) * formMass u ≤
      (∑ i, qBetaScreenedAt 3 (5/2) li5Screen u i) + avg u V := by
  have hv m := mollifyFermion_sobolev m hu hs
  have hm := (mollifyFermion_strongH1 hu).mass hv hu
  have he (i : Fin 5) :
      Tendsto (fun m => qBetaScreenedAt 3 (5/2) li5Screen (mollifyFermion m u) i)
        atTop (𝓝 (qBetaScreenedAt 3 (5/2) li5Screen u i)) :=
    mollifyFermion_screenedAt_tendsto hu hs 3 (5/2) li5Screen_continuous i
  have ht : Tendsto (fun m => avg (mollifyFermion m u) V) atTop (𝓝 (avg u V)) :=
    tendsto_finsetSum _ fun s _ => (stable_V hu hs s).conv
  refine le_of_tendsto_of_tendsto (hm.const_mul _) ((tendsto_finsetSum _ fun i _ =>
    he i).add ht) (Eventually.of_forall fun m => ?_)
  exact smooth_total _ ⟨hv m,mollifyFermion_smooth m hu,mollifyFermion_compact m hs,
    mollifyFermion_derivative m hu⟩ (fun s => (stable_V hu hs s).seq m)

theorem avg_add {u : FormVector 5} {v w : X → ℝ}
    (hv : ∀ s, Integrable (rho u s v)) (hw : ∀ s, Integrable (rho u s w)) :
    avg u (fun x => v x + w x) = avg u v + avg u w := by
  rw [avg,avg,avg,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_add (hv s) (hw s)]
  exact integral_congr_ae (Eventually.of_forall fun _ => add_mul ..)

attribute [local irreducible] fermionGraph fermionGraphValue graphComponent energy

theorem cut_lower (F : fermionGraph 5) (k : ℕ) :
    (-(57233/1000)+77/2) * ‖fermionGraphValue 5 (cutState F k)‖^2 ≤
      qBetaScreenedSum 3 (5/2) li5Screen (cutState F k) +
      (weightedMass (cutState F k) (screenedPotential 3 (5/2) li5Screen) +
        weightedMass (cutState F k) m₀ + weightedMass (cutState F k) m₁) := by
  let u := graphFormVector (cutState F k)
  have hu := graphFormVector_sobolev (cutState F k)
  have hs : SupportedInBox u (2 * truncationRadius k) := by
    intro s
    filter_upwards [cut_support F k s] with x hx h
    obtain ⟨i,hi⟩ := h
    simp only [u,graphFormVector_value_eq]
    exact (hx (fun h => hi.not_ge (h i))).1
  have he : formMass u = ‖fermionGraphValue 5 (cutState F k)‖^2 := by
    simp only [u,formMass,graphFormVector_value_eq,graph_mass_integral]
  have hw (w : X → ℝ) : avg u w = weightedMass (cutState F k) w := by
    simp only [u,avg,rho,graphFormVector_value_eq,weightedMass]
  have hh := compact_total hu hs
  have hv (s) := stable_screen hu hs s
  have h₀ (s) := stable_first hu hs s
  have h₁ (s) := stable_second hu hs s
  unfold V at hh
  rw [avg_add (fun s => ((hv s).add (h₀ s)).lim) (fun s => (h₁ s).lim),
    avg_add (fun s => (hv s).lim) (fun s => (h₀ s).lim),hw,hw,hw,he] at hh
  exact hh

theorem bounded_screen : ∃ B : ℝ, ∀ r, 0 ≤ r → ‖li5Screen r‖ ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 20)).exists_bound_of_continuousOn
    li5Screen_continuous.continuousOn
  refine ⟨B,fun r hr => ?_⟩
  rcases le_total r 20 with h|h
  · exact hB r ⟨hr,h⟩
  rw [li5Screen_tail r h,← li5Screen_tail 20 le_rfl]
  exact hB _ ⟨by norm_num,le_rfl⟩

end Li5Removal

open Li5Removal RealHamiltonian
attribute [local irreducible] E energy fermionGraph fermionGraphValue graphComponent

theorem li5_cut_margin {e : ℝ} {F : fermionGraph 5} (hF : WeakEigen 3 e F)
    (he : e ≤ energy 3 4) (hU : e ≤ -(374851/50000)) (k : ℕ) :
    191/20000 * ‖fermionGraphValue 5 (cutState F k)‖^2 ≤
      (removalConstant (5/2) 5 + 19844120955/44878228816) * tailMass F k := by
  obtain ⟨_,hB⟩ := bounded_screen
  have hr := screened_weighted_removal (n := 4) (β := 5/2) (by norm_num) (by norm_num)
    hF he hU li5Screen_continuous hB k
  have hl := cut_lower F k
  have h₀ : weightedMass (cutState F k) m₀ ≤ (2407/10000)/(2*(22189/6250)) * tailMass F k :=
    li5_cut_moment_first hF hU k
  have h₁ : weightedMass (cutState F k) Li5Removal.m₁ ≤ (5161/10000)/(2*(126409/200000)) * tailMass F k :=
    li5_cut_moment_second hF hU k
  simp only [Nat.reduceAdd] at hr
  linarith only [hr,hl,h₀,h₁]

theorem real_li5_not_hasEigen :
    ¬ AtomicIonization.RealHamiltonian.HasEigenLeThreshold 3 5 := by
  intro h
  obtain ⟨e,he,F,hn,hF⟩ := normalized_threshold_eigenstate h
  change e ≤ E 3 4 at he
  have hU := he.trans real_li_anion_upper
  rw [E_eq_variational,Nat.cast_ofNat] at he
  rw [Nat.cast_ofNat] at hF
  have hlim := le_of_tendsto_of_tendsto ((cutState_mass_tendsto F hn).const_mul (191/20000))
    ((tailMass_tendsto_zero F).const_mul (removalConstant (5/2) 5 + 19844120955/44878228816))
    (Eventually.of_forall (li5_cut_margin hF he hU))
  norm_num at hlim

end AtomicIonization.Unconditional
end
