module

public import FormalChemResearch.EnzymeCRNT.Equilibrium
public import FormalChemResearch.EnzymeCRNT.Boundary

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT
open Set Filter Topology Chemlib.Kinetics Chemlib.Dynamics
open FormalChem.Dynamics.GlobalAttractor.Persistence

theorem cluster_max_derivative {E : Type} [MetricSpace E] {K : Set E} {u : ℝ → E}
    (hc : IsCompact K) (hu : ∀ t ≥ 0, u t ∈ K) (uc : UniformContinuousOn u (Ici 0))
    {V D : E → ℝ} (cv : Continuous V) (cd : Continuous D)
    (hd : ∀ t > 0, HasDerivAt (V ∘ u) (D (u t)) t)
    {y : E} (hy : MapClusterPt y atTop u)
    (hm : ∀ z, MapClusterPt z atTop u → V z ≤ V y) : 0 ≤ D y := by
  by_contra! h
  obtain ⟨a,ha,ha'⟩ := exists_between h
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt cd continuous_const).mem_nhds ha)
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp uc (ε/2) (half_pos hε)
  let d := δ/2
  have hp : 0 < d := half_pos hδ
  let b := V y - a*d/2
  have hb : V y < b := by unfold b; linarith [mul_neg_of_neg_of_pos ha' hp]
  have ev : ∀ᶠ t in atTop, V (u t) < b := by
    by_contra! hn
    have hf : ∃ᶠ t in atTop, u t ∈ K ∩ {z | b ≤ V z} :=
      (hn.and_eventually (eventually_ge_atTop 0)).mono fun t h => ⟨hu t h.2,h.1⟩
    obtain ⟨z,hz,hl⟩ := (hc.inter_right (isClosed_le continuous_const cv)).exists_mapClusterPt_of_frequently hf
    exact hb.not_ge (le_trans hz.2 (hm z hl))
  have htend : ∀ᶠ t : ℝ in atTop, V (u (t-d)) < b :=
    (tendsto_atTop_add_const_right atTop (-d) tendsto_id).eventually ev
  have near : ∀ᶠ z in 𝓝 y, dist z y < ε/2 ∧ b + a*d < V z :=
    Eventually.and (Metric.ball_mem_nhds y (half_pos hε))
      ((cv.tendsto y).eventually_const_lt (by unfold b; linarith [mul_neg_of_neg_of_pos ha' hp]))
  obtain ⟨t,⟨hty,htv⟩,ht,hl⟩ := ((hy.frequently near).and_eventually
    ((eventually_gt_atTop d).and htend)).exists
  have ht' := sub_pos.mpr ht
  obtain ⟨s,hs,hsl⟩ := exists_hasDerivAt_eq_slope (V ∘ u) (D ∘ u)
    (sub_lt_self t hp) (fun q hq => (hd q (ht'.trans_le hq.1)).continuousAt.continuousWithinAt)
    (fun q hq => hd q (ht'.trans hq.1))
  have hst : dist s t < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]
    unfold d at hs
    linarith [hs.1]
  have hh := hclose s (ht'.le.trans hs.1.le) t (hp.le.trans ht.le) hst
  have hv : D (u s) < a := he (Metric.mem_ball.mpr
    ((dist_triangle _ (u t) _).trans_lt (by linarith)))
  simp only [Function.comp_apply,sub_sub_cancel] at hsl
  rw [hsl,div_lt_iff₀ hp] at hv
  linarith

variable {m r : ℕ} [NeZero m] {σ : Assignment m r} {k : Rates (Fin (m*3))}
  {u : ℝ → Species m r → ℝ} {x y : Species m r → ℝ}

theorem cluster_positive (hk : PosRates k) (hx : IsPos x)
    (sol : IsGlobalForwardSolution ((cycleNetwork σ).massActionVF k) x u)
    (hy : MapClusterPt y atTop u) : (cycleNetwork σ).PosCompatClass x y := by
  classical
  have h := limit_mem_closedCompatClass hk hx sol hy
  have bd := bounded_of_positive_conservation (weight_conserved σ _ _) (weight_positive σ) hk hx sol
  let Z := Finset.univ.filter fun i => y i = 0
  have he (i) : y i = 0 ↔ i ∈ Z := by simp [Z]
  have hs := limit_isSiphon hk hx sol bd hy he
  exact ⟨fun i => lt_of_le_of_ne (h.1 i) fun e =>
    siphon_exclusion (cycle_noCriticalSiphons σ) hx ⟨i,(he i).mp e.symm⟩ hs h
      (fun j => (he j).mpr),h.2⟩
