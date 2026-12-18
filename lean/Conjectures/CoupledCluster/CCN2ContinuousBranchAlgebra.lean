import Conjectures.CoupledCluster.CCN2ContinuousBranchIdentities

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

namespace W4_CoupledCluster.CCN2ContinuousBranch
open CCIntervalNorm CCIntervalNorm.PackedInt CCBeH2N2TensorCert CCRealSlaterCondonBridge

open CCN2ActiveBridge (step)

private theorem cap51 (f : Idx → ℤ) {M : ℤ} (h : ∀ i, |f i| ≤ M) :
    |∑ i, f i| ≤ 51 * M := by
  simpa only [Idx, Fintype.card_fin, Nat.cast_ofNat] using sum_cap f h

private theorem cap_mul {x y a b : ℤ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg x).trans hx)

private theorem cap_embed {x : Key → ℤ} {M : ℤ} (h : ∀ i, |x i| ≤ M) (a : Idx) :
    |embed x a| ≤ 15*M := by
  unfold embed
  rw [show (15:ℤ) = Fintype.card Key by simp [Key]]
  apply sum_cap
  intro i
  split
  · exact h i
  · rw [abs_zero]; exact (abs_nonneg _).trans (h i)

private theorem src_cap (a : Key) (i : Idx) : |n2ConstBasis a i| ≤ 1 := by
  rw [← (source_ok i a).1]
  exact (source_ok i a).2

private theorem lin_cap (a i k : Idx) : |n2LinBasis a i k| ≤ 4 := by
  rw [← (lin_ok i k a).1]
  exact (lin_ok i k a).2

private theorem quad_cap (a : Key) (i j k : Idx) : |n2QuadBasis a i j k| ≤ 3 := by
  have s : ∀ j k, (step j k).all (fun p => decide (|p.1| ≤ 1)) = true := by decide +kernel
  have hc (q : Idx) : |CCN2ActiveBridge.coupling (n2BasisQuadG_Z a) i q| ≤ 1 := by
    rw [← (coupling_ok i q a).1]
    exact (coupling_ok i q a).2
  have hb (u v : Idx) :
      |if i = u then CCN2ActiveBridge.src (n2BasisQuadG_Z a) v 0 else 0| ≤ 1 := by
    split
    · exact src_cap a v
    · norm_num
  unfold n2QuadBasis CCN2ActiveBridge.coeff
  apply (abs_sub ..).trans
  apply (add_le_add (abs_sub ..) (hb k j)).trans
  suffices h : |(match step j k with
      | none => 0
      | some (z,q) => z * CCN2ActiveBridge.coupling (n2BasisQuadG_Z a) i q)| ≤ 1 by
    exact (add_le_add (add_le_add h (hb j k)) le_rfl).trans (by norm_num)
  specialize s j k
  cases h : step j k with
  | none => norm_num
  | some p =>
    simp [h] at s
    simpa only [one_mul] using cap_mul s (hc p.2)

namespace Cert

variable {d : Cert}

private theorem j_cap (h : d.Basic) (a i k : Idx) : |d.J a i k| ≤ 2299*C := by
  unfold J
  apply (abs_add_le ..).trans
  exact (add_le_add (cap_mul (le_refl |C|) (lin_cap ..))
    (cap_embed (fun r => cap51 _ (fun j => cap_mul (h.1 j) (quad_cap r i j k))) a)).trans
    (by norm_num [C])

private theorem fj_cap (h : d.Basic) (a i : Idx) :
    |d.F a i| ≤ 2*C^2*15 + 51*((C*4+2299*C)*C) := by
  unfold F
  apply (abs_add_le ..).trans
  refine add_le_add ?_ (cap51 _ fun k => cap_mul ?_ (h.1 k))
  · exact (cap_mul (le_refl |2*C^2|) (cap_embed (fun r => src_cap r i) a)).trans
      (by norm_num [C])
  · exact (abs_add_le ..).trans (add_le_add (cap_mul (by norm_num [C]) (lin_cap ..))
      (j_cap h a i k))

private theorem pj_cap (h : d.Basic) (a i k : Idx) :
    |project d.P d.J a i k| ≤ 51*(3000000*(2299*C)) :=
  cap51 _ fun j => cap_mul (h.2.1 i j) (j_cap h a j k)

theorem Algebra.G_eq (h : d.Algebra) : d.G = gram (project d.P d.J) := by
  refine pack2_injective (r := Rj) (by norm_num [Rj]) ?_ (h.2.2.1.trans (d.jacGram_eq h.1))
  intro a b
  exact (abs_sub ..).trans_lt ((add_le_add (h.1.2.2.1 a b)
    (gram_cap _ (pj_cap h.1) a b)).trans_lt (by norm_num [Idx, C, Rj]))

theorem Algebra.H_eq (h : d.Algebra) : d.H = gram (project d.P Q) := by
  refine pack2_injective (r := Rq) (by norm_num [Rq]) ?_ (h.2.2.2.trans (d.quadGram_eq h.1))
  have cap (r : Key) (i : Idx) (p : Idx × Idx) :
      |project d.P Q r i p| ≤ 51*(3000000*3) :=
    cap51 _ fun j => cap_mul (h.1.2.1 i j) (quad_cap r j p.1 p.2)
  intro a b
  exact (abs_sub ..).trans_lt ((add_le_add (h.1.2.2.2.1 a b)
    (gram_cap _ cap a b)).trans_lt (by norm_num [Idx, Rq]))

theorem Algebra.trace_eq (h : d.Algebra) : d.tr = d.traceJ := by
  apply packRow_injective_of_bound (r := Rj) (by norm_num [Rj]) _ (h.2.1.1.trans d.jacTrace_eq)
  intro a
  exact (abs_sub ..).trans_lt ((add_le_add (h.1.2.2.2.2.1 a)
    (cap51 _ fun i => pj_cap h.1 a i i)).trans_lt (by norm_num [Rj,C]))

theorem Algebra.B_eq (h : d.Algebra) (i : Idx) : d.B i = d.projF i := by
  apply packRow_injective_of_bound (r := Rj) (by norm_num [Rj]) _
    ((h.2.1.2 i).trans (d.projF_eq i))
  intro a
  exact (abs_sub ..).trans_lt ((add_le_add (h.1.2.2.2.2.2.1 i a)
    (cap51 _ fun j => cap_mul (h.1.2.1 i j) (fj_cap h.1 a j))).trans_lt (by norm_num [Rj,C]))

end Cert

end W4_CoupledCluster.CCN2ContinuousBranch
