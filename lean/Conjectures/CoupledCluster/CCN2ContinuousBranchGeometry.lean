import Conjectures.CoupledCluster.CCN2ContinuousBranchTaylor
import Conjectures.CoupledCluster.CCN2ContinuousBranchData0
import Conjectures.CoupledCluster.CCN2ContinuousBranchData1
import Conjectures.CoupledCluster.CCN2ContinuousBranchData2
import Conjectures.CoupledCluster.CCN2ContinuousBranchData3
import Conjectures.CoupledCluster.CCN2ContinuousBranchData4
import Conjectures.CoupledCluster.CCN2ContinuousBranchData5
import Conjectures.CoupledCluster.CCN2ContinuousBranchData6

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

namespace W4_CoupledCluster.CCN2ContinuousBranch
open CCIntervalNorm CCIntervalNorm.PackedInt CCBeH2N2TensorCert CCRealSlaterCondonBridge

open Metric Set CCLocalTopologyAndBranches

def certificate : Patch → Cert := ![
  cert0, cert1, cert2, cert3, cert4, cert5, cert6, cert7, cert8, cert9,
  cert10, cert11, cert12, cert13, cert14, cert15, cert16, cert17, cert18, cert19]

noncomputable section

def location (d : Cert) : E 51 := WithLp.toLp 2 fun j => (d.c j:ℝ)/1000000000
def center (i : Patch) := location (certificate i)

private theorem sum_eq (f : Idx → ℤ) : sumZ f = ∑ j, f j := by
  suffices h : ∀ {n} (g : Fin n → ℤ), sumZ g = ∑ j, g j from h f
  intro n
  induction n with
  | zero => intro; simp [sumZ]
  | succ n ih =>
    intro g
    rw [Fin.sum_univ_succ, ← ih]
    exact Fin.foldr_succ ..

private theorem dist_le {d e : Cert} {n : ℕ}
    (h : sumZ (fun j => (d.c j - e.c j)^2) ≤ (n:ℤ)^2) :
    dist (location d) (location e) ≤ (n:ℝ)/1000000000 := by
  rw [sum_eq] at h
  have ht : ∑ j, ((d.c j:ℝ) - e.c j)^2 ≤ (n:ℝ)^2 := by exact_mod_cast h
  rw [dist_eq_norm]
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq]
  change ∑ j, ((d.c j:ℝ)/1000000000 - e.c j/1000000000)^2 ≤ _
  simp only [← sub_div, div_pow, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right ht (by norm_num)

private theorem step_bound : ∀ i : Fin 19,
    sumZ (fun j => ((certificate i.castSucc).c j - (certificate i.succ).c j)^2) ≤
      12000000^2 := by decide +kernel

theorem overlap (i : Fin 19) :
    dist (center i.castSucc) (center i.succ) + 2/100 ≤ 7/100 := by
  have h : dist (center i.castSucc) (center i.succ) ≤ (12000000:ℝ)/1000000000 :=
    dist_le (n := 12000000) (step_bound i)
  linarith

theorem point_to_patch : dist (location cert20) (center 5) ≤ 1/100 := by
  apply (dist_le (d := cert20) (e := certificate 5) (n := 10000000)
    (by decide +kernel)).trans
  norm_num

theorem point_to_zero : ‖location cert20‖ ≤ 30/100 := by
  have h : sumZ (fun j => (cert20.c j)^2) ≤ 300000000^2 := by decide +kernel
  rw [sum_eq] at h
  have hi : ∑ j, ((cert20.c j:ℝ))^2 ≤ (300000000:ℝ)^2 := by exact_mod_cast h
  apply le_of_pow_le_pow_left₀ two_ne_zero (by norm_num)
  rw [EuclideanSpace.real_norm_sq_eq]
  change ∑ j, ((cert20.c j:ℝ)/1000000000)^2 ≤ _
  simp only [div_pow, ← Finset.sum_div]
  linarith

theorem subinterval (i : Patch) : Icc (edge i.castSucc) (edge i.succ) ⊆ patch i := by
  intro R h
  exact ⟨lt_of_lt_of_le (sub_lt_self _ (by norm_num)) h.1,
    lt_of_le_of_lt h.2 (lt_add_of_pos_right _ (by norm_num))⟩

theorem chain : ConsecutivePatches patch := by
  have hm : Monotone edge := by
    intro i j h
    unfold edge
    gcongr
    exact h
  intro s i j k hi hk hij hjk
  have h₁ := hm (show j.castSucc ≤ k.castSucc from hjk)
  have h₂ := hm (Fin.succ_le_succ_iff.mpr hij)
  exact ⟨lt_of_le_of_lt (sub_le_sub_right h₁ _) hk.1,
    lt_of_lt_of_le hi.2 (add_le_add_left h₂ _)⟩

theorem cover : Icc (190/100:ℝ) (250/100) ⊆ ⋃ i, patch i := by
  have h := partition_subset_iUnion (N := 19) edge subinterval
  norm_num [edge] at h
  norm_num
  exact h

theorem point_mem : (2068/1000:ℝ) ∈ patch 5 := by
  norm_num [patch,edge]

end

end W4_CoupledCluster.CCN2ContinuousBranch
