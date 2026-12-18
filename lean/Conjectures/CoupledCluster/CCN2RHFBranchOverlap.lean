import Conjectures.CoupledCluster.CCN2RHFBranchLocal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCBeH2Integrals.Packed
open CCBeH2RHFBranch.Precise (zero_mem)
open Metric Set
noncomputable section

def substitute (x : TM) : List ℤ → TM
  | [] => TM.exact 0
  | a::l => (TM.exact a).add (x.mul (substitute x l))

theorem substMem {x : TM} {u y : ℝ} (hu : |u| ≤ 1) (h : x.Mem u y) (l : List ℤ) :
    (substitute x l).Mem u (TM.value y l / D) := by
  induction l with
  | nil => simpa [substitute,TM.value] using zero_mem u
  | cons a l ih =>
    rw [TM.value,add_div,mul_div_assoc]
    exact TM.mem_add (TM.mem_exact u a) (TM.mem_mul hu h ih)

def shiftTM := TM.var.add (TM.rat (148/77))

private theorem agreeCheck : ∀ b i, bounded
    ((substitute shiftTM (curve 0 b i)).sub (TM.row (curve 1 b i))) 1 1000000000 = true :=
  by decide +kernel

theorem overlap {R : ℝ} (hR : R ∈ subNeighborhood 1) (b : Pair) :
    dist (center 0 b R) (center 1 b R) ≤ 2 * (1/1000000000) := by
  have hx := coordSub_bound hR
  have hu : shiftTM.Mem (coordSub 1 R) (coordSub 0 R) := by
    have he : coordSub 0 R = coordSub 1 R + ((148/77 : ℚ) : ℝ) := by
      norm_num [coordSub,subCenterQ,subHalfQ]
      ring
    rw [he]
    exact TM.mem_add (TM.mem_var _) (TM.mem_rat _ _)
  rw [dist_eq_norm]
  refine norm2 (by norm_num) fun i => ?_
  have h := bounded_sound hx (TM.mem_sub (substMem hx hu _) (TM.mem_row _ _))
    (agreeCheck b i) (by decide)
  rw [Nat.cast_one,Nat.cast_ofNat] at h
  exact h

private theorem tailCheck : ∀ s b i, bounded
    ((TM.row (curve s b i)).sub (TM.row ((curve s b i).take 8))) 3 1000000000 = true :=
  by decide +kernel

theorem ref_bound {s : Pair} {R : ℝ} (hR : R ∈ subNeighborhood s) (b : Pair) :
    dist (center s b R) (reference s b R) ≤ 2*(3/1000000000) := by
  rw [dist_eq_norm]
  refine norm2 (by norm_num) fun i => ?_
  have h := bounded_sound (coordSub_bound hR) (TM.mem_sub (TM.mem_row _ _) (TM.mem_row _ _))
    (tailCheck s b i) (by decide)
  simp only [Nat.cast_ofNat] at h
  exact h

structure Branch (b : Pair) (p u : ℝ → V) : Prop where
  smooth : ContDiffOn ℝ 1 u n2Neighborhood
  zero : ∀ R ∈ n2Neighborhood, residual b p R (u R) = 0
  close : ∀ s, ∀ R ∈ subNeighborhood s, dist (u R) (center s b R) ≤ radius b
  unique : ∀ s, ∀ R ∈ subNeighborhood s, ∀ v, dist v (center s b R) ≤ outer →
    residual b p R v = 0 → v = u R

theorem Branch.reference_close {b : Pair} {p u : ℝ → V} (h : Branch b p u)
    {s : Pair} {R : ℝ} (hR : R ∈ subNeighborhood s) :
    dist (u R) (reference s b R) ≤ 7/1000000000 := by
  linarith only [dist_triangle (u R) (center s b R) (reference s b R), h.close s R hR,
    radius_le b,ref_bound hR b]

theorem Branch.reference_unique {b : Pair} {p u : ℝ → V} (h : Branch b p u)
    {s : Pair} {R : ℝ} (hR : R ∈ subNeighborhood s) {v : V}
    (hv : dist v (reference s b R) ≤ 1/1000) (he : residual b p R v = 0) : v = u R := by
  refine h.unique s R hR v ?_ he
  have ha := ref_bound hR b
  rw [dist_comm] at ha
  unfold outer
  linarith only [dist_triangle v (reference s b R) (center s b R), hv,ha]

end
end W4_CoupledCluster.CCN2RHFBranch
