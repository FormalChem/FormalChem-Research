import Chemlib.Kinetics.Network
import Chemlib.Kinetics.MassAction
import Chemlib.Dynamics.Flow
import Conjectures.EnzymeCRNT.CycleNetwork
import Conjectures.EnzymeCRNT.LyapunovLifting
import Conjectures.EnzymeCRNT.LyapunovInstability

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Conjectures.EnzymeCRNT.JoshiNguyenConj91

open CycleNetwork LyapunovLifting LyapunovInstability MatrixLifting
open scoped Topology

/-- The sufficient direction of Joshi–Nguyen Conjecture 9.1 for a cycle of any length. -/
theorem joshi_nguyen_conjecture_9_1_sufficiency
    (m r : ℕ) (hm : 0 < m) (σ : Fin m → Option (Fin r))
    (hshared : ∃ a : Fin r,
      2 ≤ (Finset.univ.filter fun i => σ i = some a).card ∧
      (Finset.univ.filter fun i => σ i = some a).card < m) :
    ∃ (k : Chemlib.Kinetics.Rates (CycleNetwork.CycleRxn m)),
      Chemlib.Kinetics.PosRates k ∧
      ∃ (xStar : CycleNetwork.CycleSpecies m r → ℝ),
        (CycleNetwork.cycleNetwork m r hm σ).IsPosEquilibrium k xStar ∧
        (∀ y, (CycleNetwork.cycleNetwork m r hm σ).PosCompatClass xStar y →
          (CycleNetwork.cycleNetwork m r hm σ).IsPosEquilibrium k y → y = xStar) ∧
        ∃ (x₀ : CycleNetwork.CycleSpecies m r → ℝ)
          (x : ℝ → CycleNetwork.CycleSpecies m r → ℝ),
          (CycleNetwork.cycleNetwork m r hm σ).PosCompatClass xStar x₀ ∧
          Chemlib.Dynamics.IsGlobalForwardSolution
            ((CycleNetwork.cycleNetwork m r hm σ).massActionVF k) x₀ x ∧
          (∀ t ≥ 0, (CycleNetwork.cycleNetwork m r hm σ).PosCompatClass xStar (x t)) ∧
          ¬ Filter.Tendsto x Filter.atTop (nhds xStar) := by
  obtain ⟨k, xStar, P, hk, hStar, hP, ⟨α, hα, hCoerc⟩, hPos⟩ :=
    hasCycleLyapunovWitness_of_shared m r hm σ hshared
  let J := reducedJacobian hm σ k xStar
  let asCLM := Matrix.toEuclideanCLM (n := RedIdx m) (𝕜 := ℝ)
  let S := substrateTotal xStar
  let T := enzymeTotal σ xStar
  let uStar := projState hm xStar
  let F := reducedVF hm σ k S T
  let Ω := reducedDomain hm σ S T
  let lift := liftState hm σ S T
  have hLift : lift uStar = xStar := liftState_projState hm σ xStar
  have huStar : uStar ∈ Ω := by
    change Chemlib.Kinetics.IsPos (lift uStar)
    rw [hLift]
    exact hStar.1
  have hEq : F uStar = 0 := by
    apply (reducedVF_eq_zero_iff hm σ k S T huStar).2
    change (cycleNetwork m r hm σ).IsPosEquilibrium k (lift uStar)
    rwa [hLift]
  have hAdj (A : Matrix (RedIdx m) (RedIdx m) ℝ) :
      asCLM A.transpose = (asCLM A).adjoint := by
    simpa only [toCLM_eq_toEuclideanCLM] using toCLM_transpose A
  have hSym (x y : ReducedState m) : inner ℝ x (asCLM P y) = inner ℝ (asCLM P x) y := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← hAdj, hP]
  have hQuadratic (y : ReducedState m) :
      inner ℝ y (asCLM (J.transpose * P + P * J) y) =
        2 * inner ℝ y (asCLM P (asCLM J y)) := by
    rw [map_add, map_mul, map_mul, add_apply, inner_add_right,
      mul_apply_eq_comp, mul_apply_eq_comp, hAdj,
      ContinuousLinearMap.adjoint_inner_right, hSym (asCLM J y) y,
      real_inner_comm y (asCLM P (asCLM J y)), two_mul]
  have hCoerc' (y : ReducedState m) :
      α * ‖y‖ ^ 2 ≤ 2 * inner ℝ y (asCLM P (asCLM J y)) := by
    rw [← hQuadratic]
    exact hCoerc y
  obtain ⟨u₀, hu₀, u, hsol, hΩ, hnc⟩ :=
    exists_nonconvergent_of_lyapunov_clm (contDiff_reducedVF hm σ k S T)
      (isOpen_reducedDomain hm σ S T) (isBounded_reducedDomain hm σ S T) huStar hEq
      (show HasFDerivAt F (asCLM J) uStar from hasFDerivAt_reducedVF hm σ k xStar)
      (fun _ hu => exists_global_reduced_solution hm σ k hk S T hu)
      hSym ⟨α, hα, hCoerc'⟩ hPos
  obtain ⟨hsol', _⟩ := liftState_globalForwardSolution hm σ k S T hsol hΩ
  have hClass (v : ReducedState m) (hv : v ∈ Ω) :
      (cycleNetwork m r hm σ).PosCompatClass xStar (lift v) := by
    apply (posCompatClass_iff hm σ ..).2
    exact ⟨hv, substrateTotal_liftState _ _ _ _ _, enzymeTotal_liftState _ _ _ _ _⟩
  refine ⟨k, hk, xStar, hStar, ?_, lift u₀, lift ∘ u, hClass u₀ hu₀, hsol',
    fun t ht => hClass (u t) (hΩ t ht), ?_⟩
  · intro y hy hyEq
    have hUnique := cycleNetwork_existsUnique_posEquilibrium m r hm σ k hk xStar hStar.1
    have href : (cycleNetwork m r hm σ).PosCompatClass xStar xStar :=
      (posCompatClass_iff hm σ ..).2 ⟨hStar.1, rfl, fun _ => rfl⟩
    exact hUnique.unique ⟨hy, hyEq⟩ ⟨href, hStar⟩
  · intro ht
    apply hnc
    apply (tendsto_liftState_iff hm σ S T (uStar := uStar)).1
    rw [show liftState hm σ S T uStar = xStar from hLift]
    exact ht

end Conjectures.EnzymeCRNT.JoshiNguyenConj91
