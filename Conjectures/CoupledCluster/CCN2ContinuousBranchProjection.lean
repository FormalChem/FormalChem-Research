import Conjectures.CoupledCluster.CCN2ContinuousBranchPacked

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

namespace W4_CoupledCluster.CCN2ContinuousBranch
open CCIntervalNorm CCIntervalNorm.PackedInt CCBeH2N2TensorCert CCRealSlaterCondonBridge

namespace Cert

def trBlock (d : Cert) (u : Fin 6) :=
  sumZ fun i : Idx => if i.val / 9 = u.val then dotZ (d.P i) (fun j => d.small j i) else 0

def Segment (d : Cert) (y : Idx → ℤ) (t : Fin 6 → ℤ) (u : Fin 6) : Prop :=
  d.trBlock u = t u ∧ ∀ i : Idx, i.val / 9 = u.val → d.value (powers Rj) i = y i

instance (d : Cert) (y : Idx → ℤ) (t : Fin 6 → ℤ) (u : Fin 6) :
    Decidable (d.Segment y t u) := by unfold Segment; infer_instance

theorem projection_from_segments (d : Cert) (y : Idx → ℤ) (t : Fin 6 → ℤ)
    (hs : ∀ u, d.Segment y t u)
    (ht : packRow Rj d.tr = sumZ t)
    (hb : ∀ i, packRow Rj (d.B i) = dotZ (d.P i) y) : d.Projection := by
  have h (i : Idx) : ∃ u : Fin 6, i.val / 9 = u.val := ⟨⟨i.val / 9, by omega⟩,rfl⟩
  have hh : d.value (powers Rj) = y := by
    funext i
    obtain ⟨u,hu⟩ := h i
    exact (hs u).2 i hu
  refine ⟨ht.trans ?_, by rw [hh]; exact hb⟩
  have he {n} (f : Fin n → ℤ) : sumZ f = ∑ i, f i := by
    induction n with
    | zero => simp [sumZ]
    | succ n ih =>
      rw [Fin.sum_univ_succ, ← ih]
      exact Fin.foldr_succ ..
  rw [← show d.trBlock = t from funext fun u => (hs u).1]
  simp only [trBlock, jacTrace, he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨u,hu⟩ := h i
  simp [hu, ← Fin.ext_iff]

end Cert

end W4_CoupledCluster.CCN2ContinuousBranch
