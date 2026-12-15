import Conjectures.CoupledCluster.CCBeH2RHFJacobianModel
import Conjectures.CoupledCluster.CCBeH2RHFDifferential

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 500000
set_option Elab.async false

namespace W4_CoupledCluster.CCBeH2RHFBranch

open CCBeH2Integrals CCBeH2Integrals.Packed CCIntervalNorm CCLocalTopologyAndBranches
open Function Set Metric Matrix
open scoped Matrix.Norms.Elementwise

noncomputable section

namespace Precise

open CCBeH2Integrals.Sym

private theorem coarse_mem {z y r : ℝ} {p : PolyEnv} {e : ℤ}
    (h : |y - p.eval z| ≤ r) (hr : r * D ≤ e) :
    (coarse p e).Mem (coord z) y := by
  intro _
  refine ⟨_,TM.rep_row _ p.coeff,?_⟩
  have hd : (0:ℝ) < D := by norm_num [D]
  have ht := (mul_le_mul_of_nonneg_right h hd.le).trans hr
  rw [← abs_of_pos hd, ← abs_mul, sub_mul, PolyEnv.eval, div_mul_cancel₀ _ hd.ne'] at ht
  exact ht

variable {z : ℝ} (hz : z ∈ neighborhood)
include hz

private theorem contract_mem (p : AO) {f : AO → TM} {g : AO → ℝ}
    (h : ∀ i, (f i).Mem (coord z) (g i)) :
    (contract p f).Mem (coord z) (∑ i, C z 0 i p * g i) := by
  unfold contract
  apply total_mem
  intro i
  split
  · have ht := (frob_entry _ i p).trans (orbital_tube hz (κ := 0) (by norm_num [innerRadius]))
    rw [Matrix.sub_apply] at ht
    have hc : (col i p).Mem (coord z) (C z 0 i p) :=
      coarse_mem (z := z) (p := cEnv i p) ht (by norm_num [D])
    exact TM.mem_mul (coord_bound hz) hc (h i)
  · rename_i he
    rw [C_block _ _ _ _ he,zero_mul]
    exact zero_mem _

private theorem transformedH_mem (p q : AO) :
    (transformedH p q).Mem (coord z) (hBase z p q) := by
  have he : hBase z p q = ∑ j, C z 0 j q * ∑ i, C z 0 i p * beh2SAOCoreH z i j := by
    rw [hBase, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm,Matrix.mul_apply]
    rfl
  rw [he,transformedH]
  apply TM.mem_tighten
  apply contract_mem hz
  intro j
  apply contract_mem hz
  intro i
  exact coarse_mem (Bank.core_sound hz i j).2 (by norm_num [D])

private theorem transformed_mem (hm : Bank.MixedChecks) (p q r s : AO) :
    (transformed p q r s).Mem (coord z) (gBase z p q r s) := by
  have hg (i j k l : AO) : (cg i j k l).Mem (coord z) (beh2SAOERI z i j k l) :=
    coarse_mem (Bank.eri_sound hm hz i j k l).2 (by norm_num [D])
  rw [transformed,Series.memo_eq,id]
  unfold step gBase transform
  apply compact_mem
  apply contract_mem hz
  intro i
  apply contract_mem hz
  intro j
  apply contract_mem hz
  intro k
  apply contract_mem hz
  intro l
  unfold ck kernel
  apply TM.mem_sub (hg i j k l)
  have ht := TM.mem_mul (coord_bound hz) (hg i k l j) (TM.mem_rat (1/2) _)
  rw [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at ht
  simpa only [div_eq_mul_inv,one_mul] using ht

omit hz
namespace Jet

def Valid (x : ℝ) (u : Jet) (f : ℝ → ℝ) :=
  u.val.Mem x (f 0) ∧ ∃ d, HasDerivAt f d 0 ∧ u.slope.Mem x d

variable {x : ℝ} {a b : Jet} {f g : ℝ → ℝ}

theorem valid_fixed {u : TM} {v : ℝ} (h : u.Mem x v) :
    Valid x (fixed u) (fun _ => v) :=
  ⟨h,0,hasDerivAt_const _ _,zero_mem _⟩

theorem valid_add (ha : Valid x a f) (hb : Valid x b g) :
    Valid x (a.add b) (fun t => f t + g t) := by
  obtain ⟨h,d,hd,hs⟩ := ha
  obtain ⟨k,e,he,ht⟩ := hb
  exact ⟨TM.mem_add h k,_,hd.add he,TM.mem_add hs ht⟩

theorem valid_mul (hx : |x| ≤ 1) (ha : Valid x a f) (hb : Valid x b g) :
    Valid x (a.mul b) (fun t => f t * g t) := by
  obtain ⟨h,d,hd,hs⟩ := ha
  obtain ⟨k,e,he,ht⟩ := hb
  exact ⟨TM.mem_mul hx h k,_,hd.fun_mul he,
    TM.mem_add (TM.mem_mul hx hs k) (TM.mem_mul hx h ht)⟩

theorem valid_scale {p : TM} {r : ℝ} (hx : |x| ≤ 1) (ha : Valid x a f) (hb : p.Mem x r) :
    Valid x (a.scale p) (fun t => f t * r) := by
  obtain ⟨h,d,hd,hs⟩ := ha
  exact ⟨TM.mem_mul hx h hb,_,hd.mul_const r,TM.mem_mul hx hs hb⟩

theorem valid_store (ha : Valid x a f) : Valid x a.store f := by
  simp only [store,Series.memo_eq,id]
  exact ⟨TM.mem_tighten ha.1,ha.2⟩

theorem valid_sum {u : AO → Jet} {v : ℝ → AO → ℝ}
    (h : ∀ i, Valid x (u i) (fun t => v t i)) :
    Valid x (sum u) (fun t => ∑ i, v t i) := by
  choose d hd hs using fun i => (h i).2
  refine ⟨?_,∑ i, d i,?_,?_⟩
  · exact total_mem (f := fun i => (u i).val) (g := v 0) fun i => (h i).1
  · exact HasDerivAt.fun_sum (A := fun i t => v t i) (A' := d)
      (u := Finset.univ) (fun i _ => hd i)
  · exact total_mem (f := fun i => (u i).slope) (g := d) hs

private theorem slope_mem (ha : Valid x a f) {d : ℝ} (hd : HasDerivAt f d 0) :
    a.slope.Mem x d := by
  obtain ⟨e, he, hs⟩ := ha.2
  rw [← he.unique hd]
  exact hs

end Jet

private theorem skew_mem (x : ℝ) (b i j : AO) :
    (sModel b i j).Mem x (skew (direction b) i j) := by
  have h : skew (direction b) i j =
      (if (i,j) = rotationPair b then (1:ℝ) else if (j,i) = rotationPair b then -1 else 0) := by
    have hs (v : V) : skew v i j =
        ∑ a : AO, v a * (if (i,j) = rotationPair a then (1:ℝ)
          else if (j,i) = rotationPair a then -1 else 0) := by
      fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_seven, skew, rotationPair]
    rw [hs, Finset.sum_eq_single b]
    · simp [direction]
    · intro a _ ha
      simp [direction,ha]
    · simp
  rw [h,sModel]
  split
  · exact one_mem _
  split
  · simpa [D] using TM.mem_exact x (-(D:ℤ))
  · exact zero_mem _

variable {κ : V} (hk : κ ∈ closedBall (0 : V) outerRadius)
include hk

private theorem y_mem (x : ℝ) (i j : AO) : (yModel i j).Mem x (cayley κ i j) := by
  unfold yModel
  split
  · refine enlarge_mem (y := (1 : Mat) i j) ?_ ?_
    · rw [Matrix.one_apply]; split
      · exact one_mem _
      · exact zero_mem _
    · have hk' : ‖κ‖ ≤ outerRadius := by simpa using hk
      have ht := (frob_entry _ i j).trans ((cayley_error κ).trans
        (mul_le_mul_of_nonneg_left hk' (by norm_num)))
      rw [Matrix.sub_apply] at ht
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans (by norm_num [outerRadius,D])
  · rename_i he
    rw [cayley_block κ i j he]
    exact zero_mem _

include hz
private theorem rotation_valid (b i j : AO) :
    Jet.Valid (coord z) (rotation b i j) (fun t => cayley (line κ (direction b) t) i j) := by
  have hh (k l : AO) : (plusY k l).Mem (coord z) ((1+cayley κ) k l) := by
    rw [Matrix.add_apply]
    apply TM.mem_add _ (y_mem hk _ _ _)
    rw [Matrix.one_apply]; split
    · exact one_mem _
    · exact zero_mem _
  simp only [Jet.Valid,rotation,line_zero]
  refine ⟨y_mem hk _ i j,tangent κ (direction b) i j,?_,?_⟩
  · exact hasDerivAt_pi.mp (hasDerivAt_pi.mp (cayley_deriv κ (direction b)) i) j
  rw [dY,Series.memo_eq,id,tangent,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  have hh' := TM.mem_rat (-1/2) (coord z)
  rw [Rat.cast_div,Rat.cast_neg,Rat.cast_one,Rat.cast_ofNat] at hh'
  apply TM.mem_mul (coord_bound hz) hh'
  apply total_mem
  intro k
  rw [Matrix.mul_apply]
  exact TM.mem_mul (coord_bound hz)
    (total_mem fun l => TM.mem_mul (coord_bound hz) (hh i l) (skew_mem _ b l k)) (hh k j)

private theorem variation_valid (b i j : AO) :
    Jet.Valid (coord z) (variation b i j)
      (fun t => density (cayley (line κ (direction b) t)) i j) := by
  have v (a : Fin 3) := Jet.valid_mul (coord_bound hz)
    (rotation_valid hz hk b i (occupied a)) (rotation_valid hz hk b j (occupied a))
  have h := TM.mem_rat 2 (coord z)
  norm_num at h
  simp only [density,Fin.sum_univ_three,mul_comm (2:ℝ)]
  exact Jet.valid_store (Jet.valid_scale (coord_bound hz)
    (Jet.valid_add (Jet.valid_add (v 0) (v 1)) (v 2)) h)

private theorem field_valid (hm : Bank.MixedChecks) (b i j : AO) :
    Jet.Valid (coord z) (field b i j)
      (fun t => fock (hBase z) (gBase z) (cayley (line κ (direction b) t)) i j) := by
  unfold fock field
  apply Jet.valid_store
  apply Jet.valid_add (Jet.valid_fixed (transformedH_mem hz i j))
  apply Jet.valid_sum
  intro k
  apply Jet.valid_sum
  intro l
  split
  · exact Jet.valid_scale (coord_bound hz) (variation_valid hz hk b k l)
      (transformed_mem hz hm i j k l)
  · rename_i he
    have h (v : V) : density (cayley v) k l = 0 := by
      rw [density,Finset.sum_eq_zero,mul_zero]
      intro a _
      by_cases ha : irrep k = irrep (occupied a)
      · rw [cayley_block v l _ (fun hl => he (ha.trans hl.symm)),mul_zero]
      · rw [cayley_block v k _ ha,zero_mul]
    simp only [h,zero_mul]
    exact Jet.valid_fixed (zero_mem _)

private theorem output_valid (hm : Bank.MixedChecks) (b p q : AO) :
    Jet.Valid (coord z) (output b p q)
      (fun t => fockMO z (C z (line κ (direction b) t)) p q) := by
  unfold output
  simp only [fock_at, Matrix.mul_apply,Matrix.transpose_apply]
  apply Jet.valid_sum
  intro j
  split
  · apply Jet.valid_mul (coord_bound hz) _ (rotation_valid hz hk b j q)
    apply Jet.valid_sum
    intro i
    split
    · exact Jet.valid_mul (coord_bound hz) (rotation_valid hz hk b i p) (field_valid hz hk hm b i j)
    · rename_i he
      simp only [cayley_block _ _ _ he,zero_mul]
      exact Jet.valid_fixed (zero_mem _)
  · rename_i he
    simp only [cayley_block _ _ _ he,mul_zero]
    exact Jet.valid_fixed (zero_mem _)

def jacobian (z : ℝ) (κ : V) : Mat := fun a b =>
  fderiv ℝ (beh2RHFResidual z) κ (direction b) a

omit hz hk in
private theorem projected_deriv {f : V → V} {x : V}
    (h : DifferentiableAt ℝ f x) (v : V) (a : AO) :
    HasDerivAt (fun t => f (line x v t) a) (fderiv ℝ f x v a) 0 := by
  have hl : HasFDerivAt f (fderiv ℝ f x) (line x v 0) := by
    rw [line_zero]
    exact h.hasFDerivAt
  have hv := hl.comp_hasDerivAt 0 (line_deriv x v)
  exact (EuclideanSpace.proj a : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hv

attribute [local irreducible] output fockMO C in
theorem jac_mem (hm : Bank.MixedChecks) (a b : AO) :
    (jac a b).Mem (coord z) (jacobian z κ a b) := by
  have hp := projected_deriv (slice_deriv hz hk) (direction b) a
  change HasDerivAt (fun t => beh2RHFResidual z (line κ (direction b) t) a) (jacobian z κ a b) 0 at hp
  simp only [beh2RHFResidual, WithLp.ofLp_toLp] at hp
  simp only [jac, Series.memo_eq, id]
  exact Jet.slope_mem (output_valid hz hk hm b (rotationPair a).1 (rotationPair a).2) hp

end Precise
end
end W4_CoupledCluster.CCBeH2RHFBranch
