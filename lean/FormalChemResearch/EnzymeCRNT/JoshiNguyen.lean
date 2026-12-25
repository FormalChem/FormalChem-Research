module

public import FormalChemResearch.EnzymeCRNT.Continuity

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT
open Chemlib.Kinetics Chemlib.Dynamics Chemlib.Dynamics.LaSalle Matrix Set Filter Topology

variable {m r n : ℕ} [NeZero m] {σ : Assignment m r}

theorem finite_perturbation (F : ℝ → ℝ → Vec n → ℝ) (B : Vec n → ℝ)
    (cf : ∀ M, Continuous (fun z : ℝ × Vec n => F M z.1 z.2)) (cb : Continuous B)
    (hb : ∀ v, 0 ≤ B v) (ha : ∀ v, v ≠ 0 → B v = 0 → 0 < F 0 0 v)
    (hs : ∀ M v, F M 0 v = F 0 0 v + M * B v) :
    ∃ M > 0, ∃ ε > 0, ∀ v ∈ Metric.sphere (0 : Vec n) 1, 0 < F M ε v := by
  have ca : Continuous (F 0 0) := (cf 0).comp
    (show Continuous (fun v : Vec n => ((0 : ℝ),v)) by fun_prop)
  obtain ⟨M,hm,hM⟩ := ((positive_on_sphere ca cb hb ha).and (eventually_gt_atTop 0)).exists
  have hi : {(0 : ℝ)} ×ˢ Metric.sphere (0 : Vec n) 1 ⊆
      (fun z : ℝ × Vec n => F M z.1 z.2) ⁻¹' Ioi 0 := by
    rintro ⟨ε,v⟩ ⟨he,hv⟩
    change ε = 0 at he
    subst ε
    exact (hm v hv).trans_eq (hs M v).symm
  obtain ⟨U,V,ho,_,hu,hv,hsub⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) (isOpen_Ioi.preimage (cf M)) hi
  have heU : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ U :=
    mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (hu (mem_singleton _)))
  obtain ⟨ε,hε,he⟩ := (eventually_mem_nhdsWithin.and heU).exists
  exact ⟨M,hM,ε,hε,fun v h => hsub (show (ε,v) ∈ U ×ˢ V from ⟨he,hv h⟩)⟩

theorem Triple.finite_rates (d : Triple σ) (q : Coordinates σ n) :
    ∃ p : KineticChoice m r, p.Positive ∧ Witness (p.J q) (d.formMatrix q) := by
  have cf (M : ℝ) : Continuous (fun z : ℝ × Vec n =>
      d.rate (d.choice M z.1) (q.lift z.2)) := by
    have hc := (d.rate_continuous M).comp
      (show Continuous (fun z : ℝ × Vec n => (z.1,q.lift z.2)) by fun_prop)
    simpa only [Function.comp_def] using hc
  have ha (v : Vec n) (hv : v ≠ 0) (he : d.penalty (q.lift v) = 0) :
      0 < d.rate (d.choice 0 0) (q.lift v) := by
    refine d.kernel_positive (q.mem v) (fun e => hv ?_) he
    rw [← q.left v,e,map_zero]
  obtain ⟨M,hM,ε,hε,hpos⟩ := finite_perturbation
    (fun M ε v => d.rate (d.choice M ε) (q.lift v)) (fun v => d.penalty (q.lift v))
    cf (d.penalty_continuous.comp q.lift.continuous) (fun v => d.penalty_nonneg (q.lift v))
    ha (fun t v => d.split_rate (q.lift v) t)
  have hp := d.choice_positive hM hε
  refine ⟨d.choice M ε,hp,d.symmetric q,quadratic_bound (symPart ((d.choice M ε).J q)
    (d.formMatrix q)) ?_,d.form_direction q⟩
  intro v hn
  have e := hpos (‖v‖⁻¹ • v) (by simp [norm_smul,hn])
  rw [← d.rate_identity q (d.choice M ε) hp,quadratic_scale] at e
  exact pos_of_mul_pos_right e (sq_nonneg _)

theorem hasCycleLyapunovWitness_of_shared (h : Shared σ) :
    ∃ n, ∃ q : Coordinates σ n, ∃ p : KineticChoice m r, p.Positive ∧
      ∃ P, Witness (p.J q) P := by
  obtain ⟨d⟩ := triple_of_shared h
  obtain ⟨n,⟨q⟩⟩ := coordinates_exist σ
  obtain ⟨p,hp,hw⟩ := d.finite_rates q
  exact ⟨n,q,p,hp,_,hw⟩

theorem joshi_nguyen_conjecture_9_1_sufficiency (h : Shared σ) :
    ∃ k b x u, PosRates k ∧ (cycleNetwork σ).IsPosEquilibrium k b ∧
      (cycleNetwork σ).PosCompatClass b x ∧
      IsGlobalForwardSolution ((cycleNetwork σ).massActionVF k) x u ∧
      (∀ t ≥ 0, (cycleNetwork σ).PosCompatClass b (u t)) ∧ ¬ Tendsto u atTop (𝓝 b) := by
  obtain ⟨_,q,p,hp,_,hw⟩ := hasCycleLyapunovWitness_of_shared h
  obtain ⟨x,u,hx,sol,hu,hn⟩ := q.nonconvergent (p.rates_positive σ hp) (p.steady σ hp)
    hw (p.jac_apply q)
  exact ⟨_,_,x,u,p.rates_positive σ hp,p.steady σ hp,hx,sol,hu,hn⟩

theorem joshi_nguyen_conjecture_9_1_iff (σ : Assignment m r) :
    HasNonconvergentTrajectory σ ↔ Shared σ := by
  refine ⟨joshi_nguyen_conjecture_9_1_necessity,fun h => ?_⟩
  obtain ⟨k,b,x,u,hk,hb,hx,sol,hu,hn⟩ := joshi_nguyen_conjecture_9_1_sufficiency h
  exact ⟨k,b,x,u,hk,hb,fun _ h he => (cycle_equilibrium_unique hk hb he h).symm,
    ⟨fun i => (hx.1 i).le,hx.2⟩,sol,fun t ht =>
    ⟨fun i => ((hu t ht).1 i).le,(hu t ht).2⟩,hn⟩
