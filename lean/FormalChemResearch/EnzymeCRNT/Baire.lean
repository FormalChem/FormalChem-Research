module

public import FormalChemResearch.EnzymeCRNT.Lifting

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT
open Filter Set Topology Matrix Chemlib.Dynamics.LaSalle

variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℝ

theorem baire_tail {E : Type} [TopologicalSpace E] [BaireSpace E] {U : Set E}
    (ho : IsOpen U) (hu : U.Nonempty) {K : ℕ → Set E} (hc : ∀ j, IsClosed (K j))
    (hcov : ∀ x ∈ U, ∃ j, x ∈ K j) :
    ∃ j, (U ∩ interior (K j)).Nonempty := by
  let A : Option ℕ → Set E := fun i => i.elim Uᶜ K
  have hA (i) : IsClosed (A i) := by
    cases i
    · exact ho.isClosed_compl
    · exact hc _
  have he : ⋃ i, A i = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases h : x ∈ U
    · obtain ⟨j,hj⟩ := hcov x h
      exact mem_iUnion.mpr ⟨some j,hj⟩
    · exact mem_iUnion.mpr ⟨none,h⟩
  obtain ⟨x,hx,hxi⟩ := (dense_iUnion_interior_of_closed hA he).inter_open_nonempty U ho hu
  obtain ⟨i,hi⟩ := mem_iUnion.mp hxi
  cases i with
  | none => exact (show x ∉ U from interior_subset hi) hx |>.elim
  | some j => exact ⟨j,x,hx,hi⟩

theorem flow_nonconvergence (φ : Flow ℝ (Vec n)) (P : Square n)
    {b : Vec n} {U : Set (Vec n)} (ho : IsOpen U) (hu : U.Nonempty)
    (hv : ∃ v, 0 < quadratic P v)
    {δ : ℝ} (hp : 0 < δ)
    (hd : ∀ x y, (∀ t ≥ (0 : ℝ), φ t x ∈ Metric.closedBall b δ) →
      (∀ t ≥ (0 : ℝ), φ t y ∈ Metric.closedBall b δ) →
      MonotoneOn (fun t => quadratic P (φ t y - φ t x)) (Ici 0)) :
    ∃ x ∈ U, ¬ Tendsto (fun t => φ t x) atTop (𝓝 b) := by
  by_contra! h
  let K := fun j : ℕ => ⋂ t : ℝ, ⋂ (_ : (j : ℝ) ≤ t), φ t ⁻¹' Metric.closedBall b δ
  have hc (j) : IsClosed (K j) :=
    isClosed_iInter fun t => isClosed_iInter fun _ =>
      Metric.isClosed_closedBall.preimage (φ.continuous_toFun t)
  have hcov (x) (hx : x ∈ U) : ∃ j, x ∈ K j := by
    obtain ⟨T,hT⟩ := eventually_atTop.1 ((h x hx).eventually (Metric.closedBall_mem_nhds b hp))
    obtain ⟨j,hj⟩ := exists_nat_ge T
    exact ⟨j,mem_iInter.mpr fun t => mem_iInter.mpr fun ht => hT t (hj.trans ht)⟩
  obtain ⟨j,a,ha,hint⟩ := baire_tail ho hu hc hcov
  let w := φ j a
  let V := φ (-(j : ℝ)) ⁻¹' (U ∩ interior (K j))
  have hw : w ∈ V := by
    change φ (-(j : ℝ)) (φ j a) ∈ U ∩ interior (K j)
    rw [← φ.map_add,neg_add_cancel,φ.map_zero_apply]
    exact ⟨ha,hint⟩
  have hV : IsOpen V := (ho.inter isOpen_interior).preimage (φ.continuous_toFun _)
  have key (z) (hz : z ∈ V) :
      (∀ t ≥ (0 : ℝ), φ t z ∈ Metric.closedBall b δ) ∧
      Tendsto (fun t => φ t z) atTop (𝓝 b) := by
    have he (t : ℝ) : φ (t+j) (φ (-(j : ℝ)) z) = φ t z := by
      rw [← φ.map_add,add_neg_cancel_right]
    constructor
    · intro t ht
      rw [← he]
      exact mem_iInter.mp (mem_iInter.mp (interior_subset hz.2) (t+j)) (le_add_of_nonneg_left ht)
    · have ht := (h _ hz.1).comp (tendsto_atTop_add_const_right atTop (j : ℝ) tendsto_id)
      simpa only [Function.comp_def,id,he] using ht
  obtain ⟨v,hv⟩ := hv
  have near : Tendsto (fun c : ℝ => w + c • v) (𝓝[>] 0) (𝓝 w) := by
    have cc : Continuous (fun c : ℝ => w + c • v) := by fun_prop
    simpa using (cc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  obtain ⟨c,hc,hz⟩ := (eventually_mem_nhdsWithin.and (near.eventually (hV.mem_nhds hw))).exists
  have hc' : 0 < c := hc
  obtain ⟨h₁,l₁⟩ := key w hw
  obtain ⟨h₂,l₂⟩ := key _ hz
  have mono := hd _ _ h₁ h₂
  have lim := (quadratic_continuous P).continuousAt.tendsto.comp (l₂.sub l₁)
  have le := ge_of_tendsto lim (show ∀ᶠ t : ℝ in atTop,
      quadratic P (φ 0 (w+c • v) - φ 0 w) ≤ quadratic P (φ t (w+c • v) - φ t w) from
    (eventually_ge_atTop 0).mono fun _ ht => mono le_rfl ht ht)
  simp only [φ.map_zero_apply,add_sub_cancel_left,quadratic_scale,sub_self] at le
  have hzero : quadratic P 0 = 0 := by simp [quadratic]
  rw [hzero] at le
  exact (mul_pos (sq_pos_of_pos hc') hv).not_ge le
