module

public import FormalChemResearch.EnzymeCRNT.Instability
public import Mathlib.Analysis.ODE.ExistUnique

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT
open Set Metric Filter Topology Chemlib.Dynamics.LaSalle
open scoped NNReal

variable {n : ℕ} {F : Vec n → Vec n}

theorem compact_support_flow {S : Type} [Fintype S] {F : (S → ℝ) → S → ℝ} (hf : ContDiff ℝ 1 F) (hs : HasCompactSupport F) :
    Nonempty (ModelAssumptions F) := by
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hf one_ne_zero
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuous hf.continuous
  let L : ℝ≥0 := ⟨max B 0,le_max_right _ _⟩
  let T (p : ℝ × (S → ℝ)) := |p.1|+1
  have pos (p) : 0 < T p := by unfold T; positivity
  let I (p) := Ioo (-T p) (T p)
  have zero (p) : (0 : ℝ) ∈ I p := ⟨neg_lt_zero.mpr (pos p),pos p⟩
  have center (p : ℝ × (S → ℝ)) : p.1 ∈ I p :=
    abs_lt.mp (lt_add_one _)
  let region (p : ℝ × (S → ℝ)) := I p ×ˢ ball p.2 1
  have localSol (p : ℝ × (S → ℝ)) : ∃ f : ℝ × (S → ℝ) → (S → ℝ),
      ContinuousOn f (region p) ∧ ∀ x ∈ ball p.2 1, f (0,x) = x ∧
      ∀ t ∈ I p, HasDerivAt (fun s => f (s,x)) (F (f (t,x))) t := by
    let a : ℝ≥0 := ⟨L*T p+1, by have := pos p; positivity⟩
    have hp : IsPicardLindelof (fun _ => F)
        (⟨0,Ioo_subset_Icc_self (zero p)⟩ : Icc (-T p) (T p)) p.2 a 1 L K := by
      refine ⟨fun _ _ => hK.lipschitzOnWith, fun _ _ => continuousOn_const,
        fun _ _ y _ => (hB y).trans (le_max_left _ _), ?_⟩
      simp [a]
      change (L : ℝ) * T p ≤ (L : ℝ)*T p+1-1
      linarith
    obtain ⟨f,hf',cf⟩ := hp.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
    refine ⟨f ∘ Prod.swap, cf.comp continuous_swap.continuousOn ?_, fun x hx => ?_⟩
    · exact fun _ h => ⟨ball_subset_closedBall h.2,Ioo_subset_Icc_self h.1⟩
    · obtain ⟨h₀,hd⟩ := hf' x (ball_subset_closedBall hx)
      exact ⟨h₀,fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)⟩
  choose f cf hf' using localSol
  let Φ (p : ℝ × (S → ℝ)) := f p p
  have agree (p) : EqOn Φ (f p) (region p) := by
    rintro q hq
    have h₁ := hf' q q.2 (mem_ball_self zero_lt_one)
    have h₂ := hf' p q.2 hq.2
    let s := min (T q) (T p)
    have he : Ioo (-s) s = I q ∩ I p := by
      ext t
      simp only [I,mem_inter_iff,mem_Ioo,← abs_lt]
      exact lt_min_iff
    have h₀ : (0 : ℝ) ∈ Ioo (-s) s := he.symm ▸ ⟨zero q,zero p⟩
    have ht : q.1 ∈ Ioo (-s) s := he.symm ▸ ⟨center q,hq.1⟩
    exact ODE_solution_unique_of_mem_Ioo (v := fun _ => F) (s := fun _ => univ)
      (f := fun t => f q (t,q.2)) (g := fun t => f p (t,q.2))
      (fun _ _ => hK.lipschitzOnWith) h₀
      (fun t h => ⟨h₁.2 t ((show t ∈ I q ∩ I p by rwa [← he]).1),trivial⟩)
      (fun t h => ⟨h₂.2 t ((show t ∈ I q ∩ I p by rwa [← he]).2),trivial⟩)
      (h₁.1.trans h₂.1.symm) ht
  have nh (p) : region p ∈ 𝓝 p :=
    (isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨center p,mem_ball_self zero_lt_one⟩
  have cont : Continuous Φ := continuous_iff_continuousAt.mpr fun p =>
    ((cf p).continuousAt (nh p)).congr ((agree p).eventuallyEq_of_mem (nh p)).symm
  have init (x) : Φ (0,x) = x := (hf' (0,x) x (mem_ball_self zero_lt_one)).1
  have deriv (x t) : HasDerivAt (fun s => Φ (s,x)) (F (Φ (t,x))) t := by
    apply ((hf' (t,x) x (mem_ball_self zero_lt_one)).2 t (center (t,x))).congr_of_eventuallyEq
    exact ((agree (t,x)).eventuallyEq_of_mem (nh (t,x))).comp_tendsto
      (continuousAt_id.prodMk_nhds continuousAt_const)
  refine ⟨{flow := {toFun := fun t x => Φ (t,x), cont' := cont, map_zero' := init,
                    map_add' := ?_}, solves := deriv}⟩
  intro t s x
  have he := ODE_solution_unique_univ (v := fun _ => F) (s := fun _ => univ)
    (f := fun r => Φ (r+s,x)) (g := fun r => Φ (r,Φ (s,x)))
    (fun _ => hK.lipschitzOnWith)
    (fun r => ⟨(deriv x (r+s)).comp_add_const r s,trivial⟩)
    (fun r => ⟨deriv _ r,trivial⟩) (t₀ := 0) (by simp [init])
  exact congrFun he t

open Chemlib.Dynamics Matrix

theorem exists_nonconvergent_of_lyapunov_clm
    (hf : ContDiff ℝ 1 F) {b : Vec n} {P J : Square n} (hw : Witness J P)
    (hj : ∀ v, fderiv ℝ F b v = J *ᵥ v)
    {U : Set (Vec n)} (ho : IsOpen U) (hb : b ∈ U) (hu : Bornology.IsBounded U)
    (hsol : ∀ x ∈ U, ∃ u, IsGlobalForwardSolution F x u ∧ ∀ t ≥ 0, u t ∈ U) :
    ∃ x ∈ U, ∃ u, IsGlobalForwardSolution F x u ∧ (∀ t ≥ 0, u t ∈ U) ∧
      ¬ Tendsto u atTop (𝓝 b) := by
  obtain ⟨r,hr,hr'⟩ := hu.subset_ball_lt 0 b
  let β : ContDiffBump b := ⟨r,r+1,hr,lt_add_one _⟩
  let G : Vec n → Vec n := (⇑β) • F
  have hg : ContDiff ℝ 1 G := β.contDiff.smul hf
  have hs : HasCompactSupport G := β.hasCompactSupport.smul_right
  have eq (x) (hx : x ∈ U) : G x = F x := by
    change β x • F x = F x
    rw [β.one_of_mem_closedBall (ball_subset_closedBall (hr' hx)),one_smul]
  have ev : G =ᶠ[𝓝 b] F := Eventually.mono (ho.mem_nhds hb) eq
  have jg : ∀ v, fderiv ℝ G b v = J *ᵥ v := by rw [ev.fderiv_eq]; exact hj
  obtain ⟨model⟩ := compact_support_flow hg hs
  obtain ⟨x,hx,hlim⟩ := exists_nonconvergent_of_lyapunov_flow model hg hw jg ho ⟨b,hb⟩
  obtain ⟨u,sol,hmem⟩ := hsol x hx
  refine ⟨x,hx,u,sol,hmem,fun hl => hlim (hl.congr' ?_)⟩
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hg one_ne_zero
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hd (s : ℝ) (h : 0 ≤ s) : HasDerivWithinAt u (G (u s)) (Ici s) s := by
    rw [eq _ (hmem s h)]
    exact (sol.1.2 s h).mono (Ici_subset_Ici.mpr h)
  exact ODE_solution_unique (v := fun _ => G) (fun _ => hK)
    (f := u) (g := fun s => model.flow s x)
    (fun s h => (sol.1.2 s h.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s h => hd s h.1)
    (fun s _ => (model.solves x s).continuousAt.continuousWithinAt)
    (fun s _ => (model.solves x s).hasDerivWithinAt)
    (by simp [sol.apply_zero]) (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)
