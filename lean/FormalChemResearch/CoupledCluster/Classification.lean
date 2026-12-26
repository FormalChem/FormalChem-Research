module

public import FormalChemResearch.CoupledCluster.SD.Complete
public import FormalChemResearch.CoupledCluster.SD.ChartBridge
public import FormalChemResearch.CoupledCluster.Witness0
public import FormalChemResearch.CoupledCluster.Witness6

public section
namespace FormalChemResearch.CoupledCluster
open Fibre

variable (K : Type) [Field K] [CharZero K] [IsAlgClosed K]

theorem ccsd_complete_intersection_iff_in_four {d n : ℕ} (hd : 3 ≤ d) (hn : 2*d ≤ n) :
    reducedDim (equations d (n-d) K) + count d (n-d) = variableCount d (n-d) ↔ four d n := by
  refine ⟨ccsd_necessary K hd hn, fun hp => ?_⟩
  have hv : d ≤ n-d := by omega
  have mem : (d,n-d) ∈ ({(3,3),(3,4),(3,5),(4,4)} : Finset (ℕ × ℕ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    unfold four at hp
    omega
  have h := (CCSD.ccsd_complete_intersection_iff_in_four K d (n-d) hd hv).mpr mem
  unfold CCSD.IsCompleteIntersection at h
  have hc : count d (n-d) = CCSD.ccsdEqs d (n-d) := by
    generalize n-d = v at mem ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  rw [CCSD.reduced_dimension, hc, ← Nat.cast_add, h]
  rfl

theorem ccsd_krullDim_iff_in_four {d n : ℕ} (hd : 3 ≤ d) (hn : 2*d ≤ n) :
    reducedDim (equations d (n-d) K) = ↑(variableCount d (n-d) - count d (n-d) : ℕ) ↔
      four d n := by
  have hv : d ≤ n-d := by omega
  have hc : count d (n-d) = CCSD.ccsdEqs d (n-d) := by
    unfold count CCSD.ccsdEqs
    rw [min_eq_left hv]
    refine Finset.sum_bij' (fun i _ => i+3) (fun j _ => j-3) ?_ ?_ ?_ ?_ ?_
    all_goals intros
    all_goals simp_all only [Finset.mem_range, Finset.mem_Icc]
    all_goals omega
  rw [CCSD.reduced_dimension, hc, Nat.cast_inj]
  change CCSD.krullDim _ = CCSD.ccsdVars d (n-d) - _ ↔ _
  rw [CCSD.ccsd_krullDim_iff_in_four K d (n-d) hd hv]
  simp only [CCSD.ciPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, four]
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem fibre_nullity (x : Base) :
    ((z511FiberMatrix x).map (Int.castRingHom K)).rank +
      Module.finrank K ((z511FiberMatrix x).map (Int.castRingHom K)).mulVecLin.ker = 60 := by
  simpa [Matrix.rank, Module.finrank_pi] using
    ((z511FiberMatrix x).map (Int.castRingHom K)).mulVecLin.finrank_range_add_finrank_ker

theorem z511_ccsd_fibre_obstruction :
    ¬ CCSD.IsCompleteIntersection (CCSD.ccsdZeroLocus K 5 6) ∧
    (OnBase Witness0.x ∧ Module.finrank K
      ((z511FiberMatrix Witness0.x).map (Int.castRingHom K)).mulVecLin.ker = 4) ∧
    (OnBase Witness6.x ∧ Module.finrank K
      ((z511FiberMatrix Witness6.x).map (Int.castRingHom K)).mulVecLin.ker = 6) := by
  have h := fibre_nullity K Witness0.x
  have g := fibre_nullity K Witness6.x
  rw [Witness0.rank] at h
  rw [Witness6.rank] at g
  refine ⟨?_, ⟨Witness0.on_base, by omega⟩, Witness6.on_base, by omega⟩
  rw [CCSD.ccsd_complete_intersection_iff_in_four K 5 6 (by decide) (by decide)]
  decide

end FormalChemResearch.CoupledCluster
