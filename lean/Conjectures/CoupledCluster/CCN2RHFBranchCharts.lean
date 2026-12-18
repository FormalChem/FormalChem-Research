import Conjectures.CoupledCluster.CCN2RHFBranchLocal
import Conjectures.CoupledCluster.CCN2RHFBranchBounds00
import Conjectures.CoupledCluster.CCN2RHFBranchBounds01
import Conjectures.CoupledCluster.CCN2RHFBranchBounds10
import Conjectures.CoupledCluster.CCN2RHFBranchBounds11

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 14000
namespace W4_CoupledCluster.CCN2RHFBranch
open CCIntervalNorm CCN2Integrals CCBeH2Integrals.Packed
open CCBeH2RHFBranch.Precise (one_mem zero_mem)
open CCLocalTopologyAndBranches
open Metric Set Function Matrix
open scoped Matrix.Norms.Elementwise
noncomputable section

theorem verified (s b i : Pair) : verify s b i none = true ∧
    ∀ j, verify s b i (some j) = true := by
  fin_cases s <;> fin_cases b
  · exact checked00 i
  · exact checked01 i
  · exact checked10 i
  · exact checked11 i

private theorem productMem {s b : Pair} {x : ℝ} (hx : |x| ≤ 1)
    (i : Pair) {t : Pair → TM} {v : V} (h : ∀ j, (t j).Mem x (v j)) :
    (((prec s b i 0).mul (t 0)).add ((prec s b i 1).mul (t 1))).Mem x (pre s b v i) := by
  change TM.Mem _ _ (∑ j, (preZ s b i j : ℝ) / D * v j)
  rw [Fin.sum_univ_two]
  exact TM.mem_add (TM.mem_mul hx (TM.mem_exact x _) (h 0))
    (TM.mem_mul hx (TM.mem_exact x _) (h 1))

variable {s b : Pair} {R : ℝ} {p : ℝ → V}
    (hR : R ∈ subNeighborhood s) (hm : Models s R) (hp : Previous s b R p)

include hR hm hp in
theorem inner : ‖pre s b (shifted s b p R 0)‖ ≤ (1-1/2)*radius b := by
  apply residual_le (b := b)
  intro i
  have hx := coordSub_bound hR
  let m := fun j => ((equation b j).jet s (input s b none) (hint s)).val
  have hh (j : Pair) : (m j).Mem (coordSub s R) (shifted s b p R 0 j) :=
    (Expr.valid (z := fun _ => state b (p R) (center s b R + 0))
      hR hm (variablesZero hp) (hint s) (equation b j)).1
  have hy : (testModel s b i none).Mem (coordSub s R) (-(pre s b (shifted s b p R 0) i)) :=
    TM.mem_neg (productMem (s := s) (b := b) (v := shifted s b p R 0) (t := m) hx i hh)
  have h := bounded_sound (m := acc b) (n := 3*scale) hx hy (verified s b i).1 (by decide)
  rw [abs_neg,Nat.cast_mul,Nat.cast_ofNat] at h
  exact h.trans (le_of_eq (by unfold radius; ring))

private theorem slope_mem {y d : ℝ} {u : Jet} {f : ℝ → ℝ}
    (hu : Jet.Valid y u f) (hd : HasDerivAt f d 0) : u.slope.Mem y d := by
  obtain ⟨e, he, hs⟩ := hu.2
  rw [← he.unique hd]
  exact hs

private theorem projected_deriv {f : V → V} {x : V}
    (hd : DifferentiableAt ℝ f x) (j i : Pair) :
    HasDerivAt (fun t => f (line x j t) i) (fderiv ℝ f x (direction j) i) 0 := by
  have hl : HasFDerivAt f (fderiv ℝ f x) (line x j 0) := by
    rw [line_zero]
    exact hd.hasFDerivAt
  have hv := hl.comp_hasDerivAt 0 (line_deriv x j)
  exact (EuclideanSpace.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hv

attribute [local irreducible] equation center input in
include hR hm hp in
theorem jacMem {x : V} (hx : x ∈ closedBall 0 outer)
    (hd : DifferentiableAt ℝ (shifted s b p R) x) (j i : Pair) :
    ((equation b i).jet s (input s b (some j)) (hint s)).slope.Mem (coordSub s R)
      (fderiv ℝ (shifted s b p R) x (direction j) i) := by
  have ht := projected_deriv hd j i
  have he : (fun t => shifted s b p R (line x j t) i) =
      (fun t => (equation b i).val R (state b (p R) (center s b R + line x j t))) := by
    simp only [shifted, residual, WithLp.ofLp_toLp]
  rw [he] at ht
  exact slope_mem (Expr.valid (z := fun t => state b (p R) (center s b R + line x j t))
    hR hm (variablesDir hp hx j) (hint s) (equation b i)) ht

include hR hm hp in
theorem defectBound {x : V} (hx : x ∈ closedBall 0 outer)
    (hd : DifferentiableAt ℝ (shifted s b p R) x) :
    ‖(1:Op) - (pre s b).comp (fderiv ℝ (shifted s b p R) x)‖ ≤ 1/2 := by
  apply op_le
  intro i j
  have hc := coordSub_bound hR
  let J := fderiv ℝ (shifted s b p R) x
  have hh := productMem (s := s) (b := b) (v := J (direction j))
    (t := fun i => ((equation b i).jet s (input s b (some j)) (hint s)).slope) hc i (jacMem hR hm hp hx hd j)
  have hm' : (testModel s b i (some j)).Mem (coordSub s R)
      (direction j i - pre s b (J (direction j)) i) := by
    unfold testModel
    dsimp only [Option.isSome,ite_true]
    rw [show direction j i = if some j = some i then 1 else 0 by
      simp [direction,eq_comm]]
    split
    · exact TM.mem_sub (one_mem _) hh
    · rw [zero_sub]
      exact TM.mem_neg hh
  have h := bounded_sound (m := 1) (n := 4) hc hm' ((verified s b i).2 j) (by decide)
  rw [Nat.cast_one,Nat.cast_ofNat] at h
  exact h

theorem chart (s b : Pair) (p : ℝ → V)
    (hmod : ∀ R ∈ subNeighborhood s, Models s R)
    (hs : ContDiffOn ℝ 1 p n2Neighborhood)
    (hp : ∀ R ∈ subNeighborhood s, Previous s b R p) :
    ∃ u, CertifiedRootBranch (shifted s b p) (subNeighborhood s) 0 (radius b) outer u := by
  have hopen : IsOpen (n2Neighborhood ×ˢ (univ : Set V)) := isOpen_Ioo.prod isOpen_univ
  have hj : ContDiffOn ℝ 1 (uncurry (shifted s b p)) (n2Neighborhood ×ˢ (univ : Set V)) :=
    joint hs b _ (centerSmooth s b)
  have sub : subNeighborhood s ×ˢ closedBall (0:V) outer ⊆ n2Neighborhood ×ˢ (univ : Set V) :=
    fun _ h => ⟨subNeighborhood_subset s h.1,Set.mem_univ _⟩
  have hd (z : ℝ) (hz : z ∈ subNeighborhood s) (x : V) (hx : x ∈ closedBall 0 outer) :
      DifferentiableAt ℝ (shifted s b p z) x :=
    ((hj.contDiffAt (hopen.mem_nhds (sub (show (z,x) ∈ _ from ⟨hz,hx⟩)))).differentiableAt
      one_ne_zero).comp x (differentiableAt_const z |>.prodMk differentiableAt_id)
  obtain ⟨u,hu,_⟩ := global_C1_branch_of_isolated_roots (radius_lt b) isOpen_Ioo hopen sub hj
    (fun z hz => isolate b (shifted s b p z) (pre s b) (hd z hz)
      (fun x hx => defectBound hz (hmod z hz) (hp z hz) hx (hd z hz x hx))
      (inner hz (hmod z hz) (hp z hz)))
  exact ⟨u, hu⟩

end
end W4_CoupledCluster.CCN2RHFBranch
