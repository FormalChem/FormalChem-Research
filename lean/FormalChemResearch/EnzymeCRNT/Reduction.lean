module

public import FormalChemResearch.EnzymeCRNT.Existence

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT
open Chemlib.Kinetics Chemlib.Dynamics Filter Topology Set Matrix

variable {m r n : ℕ} [NeZero m] {σ : Assignment m r}
  {k : Rates (Fin (m*3))} {b : Species m r → ℝ}

structure Coordinates (σ : Assignment m r) (n : ℕ) where
  lift : Vec n →L[ℝ] (Species m r → ℝ)
  read : (Species m r → ℝ) →L[ℝ] Vec n
  mem : ∀ v, lift v ∈ (cycleNetwork σ).stoichSubspace
  left : ∀ v, read (lift v) = v
  right : ∀ z ∈ (cycleNetwork σ).stoichSubspace, lift (read z) = z

namespace Coordinates

variable (q : Coordinates σ n)

def domain (b : Species m r → ℝ) := {v | IsPos (b + q.lift v)}

def reduced (k : Rates (Fin (m*3))) (b : Species m r → ℝ) (v : Vec n) :=
  q.read ((cycleNetwork σ).massActionVF k (b + q.lift v))

theorem smooth (k : Rates (Fin (m*3))) (b : Species m r → ℝ) :
    ContDiff ℝ 1 (q.reduced k b) := by
  have h : ContDiff ℝ 1 ((cycleNetwork σ).massActionVF k) := by
    apply contDiff_pi.mpr
    intro i
    simp only [ReactionNetwork.massActionVF_apply,monomial]
    fun_prop
  exact q.read.contDiff.comp (h.comp (contDiff_const.add q.lift.contDiff))

theorem domain_open (b : Species m r → ℝ) : IsOpen (q.domain b) := by
  simp only [domain,IsPos,ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
    ((continuous_apply i).comp (continuous_const.add q.lift.continuous))

theorem domain_bounded (b : Species m r → ℝ) : Bornology.IsBounded (q.domain b) := by
  have h := class_bounded (weight_conserved σ _ _) (weight_positive σ) b
  let f := fun z => q.read (z-b)
  have cf : Continuous f := q.read.continuous.comp (continuous_id.sub continuous_const)
  apply (h.isCompact_closure.image cf).isBounded.subset
  intro v hv
  refine ⟨b+q.lift v,subset_closure ⟨fun i => (hv i).le,?_⟩,?_⟩
  · rw [add_sub_cancel_left]; exact q.mem v
  · simp [f,q.left]

theorem reduced_solution (hk : PosRates k) (b : Species m r → ℝ) (v : Vec n)
    (hv : v ∈ q.domain b) :
    ∃ w, IsGlobalForwardSolution (q.reduced k b) v w ∧ ∀ t ≥ 0, w t ∈ q.domain b := by
  obtain ⟨u,sol,hu⟩ := cycle_solution σ hk (show IsPos (b+q.lift v) from hv)
  let w := fun t => q.read (u t-b)
  have lift (t) (ht : 0 ≤ t) : b + q.lift (w t) = u t := by
    have he : u t-b ∈ (cycleNetwork σ).stoichSubspace := by
      rw [← sub_add_sub_cancel (u t) (b+q.lift v) b,add_sub_cancel_left]
      exact Submodule.add_mem _ (hu t ht).2 (q.mem v)
    unfold w
    rw [q.right _ he,add_sub_cancel]
  refine ⟨w,(isGlobalForwardSolution_iff_ici _ _ _).mpr ⟨?_,?_⟩,?_⟩
  · simp [w,sol.apply_zero,q.left]
  · intro t ht
    rw [reduced,lift t ht]
    exact q.read.hasFDerivAt.comp_hasDerivWithinAt t ((sol.1.2 t ht).sub_const b)
  · intro t ht
    change IsPos (b + q.lift (w t))
    rw [lift t ht]
    exact (hu t ht).1

theorem nonconvergent (hk : PosRates k) (hb : (cycleNetwork σ).IsPosEquilibrium k b)
    {J P : Square n} (hw : Witness J P)
    (hj : ∀ v, fderiv ℝ (q.reduced k b) 0 v = J *ᵥ v) :
    ∃ x u, (cycleNetwork σ).PosCompatClass b x ∧
      IsGlobalForwardSolution ((cycleNetwork σ).massActionVF k) x u ∧
      (∀ t ≥ 0, (cycleNetwork σ).PosCompatClass b (u t)) ∧ ¬ Tendsto u atTop (𝓝 b) := by
  have hz : 0 ∈ q.domain b := by simpa [domain] using hb.1
  obtain ⟨v,hv,w,sol,hm,hn⟩ := exists_nonconvergent_of_lyapunov_clm (q.smooth k b)
    hw hj (q.domain_open b) hz (q.domain_bounded b) (q.reduced_solution hk b)
  let u := fun t => b + q.lift (w t)
  have hc (z) (h : z ∈ q.domain b) : (cycleNetwork σ).PosCompatClass b (b+q.lift z) :=
    ⟨h,by rw [add_sub_cancel_left]; exact q.mem z⟩
  refine ⟨_,u,hc v hv,(isGlobalForwardSolution_iff_ici _ _ _).mpr ⟨?_,?_⟩,
    fun t ht => hc _ (hm t ht),fun h => hn ?_⟩
  · simp [u,sol.apply_zero]
  · intro t ht
    have hd := (q.lift.hasFDerivAt.comp_hasDerivWithinAt t (sol.1.2 t ht)).const_add b
    unfold reduced at hd
    rw [q.right ((cycleNetwork σ).massActionVF k (b + q.lift (w t))) (ReactionNetworkSystem.netFlux_mem (ratedCycle σ k hk) _)] at hd
    exact hd
  · have h' := (q.read.continuous.tendsto (b-b)).comp (h.sub_const b)
    simpa [Function.comp_def,u,q.left] using h'

theorem witness_implies_trajectory (hk : PosRates k) (hb : (cycleNetwork σ).IsPosEquilibrium k b)
    {J P : Square n} (hw : Witness J P)
    (hj : ∀ v, fderiv ℝ (q.reduced k b) 0 v = J *ᵥ v) : HasNonconvergentTrajectory σ := by
  obtain ⟨x,u,hx,sol,hu,hn⟩ := q.nonconvergent hk hb hw hj
  exact ⟨k,b,x,u,hk,hb,fun _ h he => (cycle_equilibrium_unique hk hb he h).symm,
    ⟨fun i => (hx.1 i).le,hx.2⟩,sol,fun t ht =>
    ⟨fun i => ((hu t ht).1 i).le,(hu t ht).2⟩,hn⟩
