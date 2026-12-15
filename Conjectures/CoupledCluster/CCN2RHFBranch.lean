import Conjectures.CoupledCluster.CCN2RHFBranchGlue
import Conjectures.CoupledCluster.CCN2RHFBranchModels
import Conjectures.CoupledCluster.CCN2RHFBranchDensity
import Conjectures.CoupledCluster.CCN2RHFBranchGap
import Conjectures.CoupledCluster.CCN2RHFBranchGap0
import Conjectures.CoupledCluster.CCN2RHFBranchGap1
import Conjectures.CoupledCluster.CCN2ActiveMOEnvelopesModel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCBeH2Integrals.Packed CCLocalTopologyAndBranches
open Set Metric Matrix
open scoped Matrix.Norms.Elementwise
noncomputable section

def scfResidual := residual 1 0

private theorem scfExists : ∃ u, Branch 1 0 u :=
  glue 1 0 (fun _ _ h => models h) contDiffOn_const (fun _ _ _ h => (h rfl).elim)

def uStar : ℝ → V := scfExists.choose
theorem scf_branch : Branch 1 0 uStar := scfExists.choose_spec

def activeResidual := residual 0 uStar

private theorem actExists : ∃ w, Branch 0 uStar w :=
  glue 0 uStar (fun _ _ h => models h) scf_branch.smooth
    (fun s R h _ => scf_branch.close s R h)

def wStar : ℝ → V := actExists.choose
theorem active_branch : Branch 0 uStar wStar := actExists.choose_spec

def coords (R : ℝ) : Pair → V := ![wStar R, uStar R]

theorem coords_smooth (b : Pair) :
    ContDiffOn ℝ 1 (fun R => coords R b) n2Neighborhood := by
  fin_cases b
  · exact active_branch.smooth
  · exact scf_branch.smooth

theorem coords_close {s : Pair} {R : ℝ} (hR : R ∈ subNeighborhood s) (b : Pair) :
    dist (coords R b) (center s b R) ≤ radius b := by
  fin_cases b
  · exact active_branch.close s R hR
  · exact scf_branch.close s R hR

theorem rhf_chart (s : Pair) :
    CertifiedRootBranch (fun R x => scfResidual R (reference s 1 R + x))
      (subNeighborhood s) 0 (7/1000000000) (1/1000) (fun R => uStar R - reference s 1 R) ∧
    ContDiffOn ℝ 1 (fun x : ℝ × V => scfResidual x.1 (reference s 1 x.1 + x.2))
      (subNeighborhood s ×ˢ ball (0:V) (2*(1/1000))) :=
  scf_branch.chart7 contDiffOn_const s

theorem active_chart (s : Pair) :
    CertifiedRootBranch (fun R x => activeResidual R (reference s 0 R + x))
      (subNeighborhood s) 0 (7/1000000000) (1/1000) (fun R => wStar R - reference s 0 R) ∧
    ContDiffOn ℝ 1 (fun x : ℝ × V => activeResidual x.1 (reference s 0 x.1 + x.2))
      (subNeighborhood s ×ˢ ball (0:V) (2*(1/1000))) :=
  active_branch.chart7 scf_branch.smooth s

theorem coords_2068 :
    dist (uStar (2068/1000)) (center 0 1 (2068/1000)) ≤ 3/100000000000 ∧
    dist (wStar (2068/1000)) (center 0 0 (2068/1000)) ≤ 2/10000000000 := by
  have h : (2068/1000:ℝ) ∈ subNeighborhood 0 := by norm_num [subNeighborhood,subCenterQ,subHalfQ]
  exact ⟨(scf_branch.close 0 _ h).trans (by norm_num [radius,acc,scale]),
    (active_branch.close 0 _ h).trans (radius_le _)⟩

def orbital (R : ℝ) (b : Pair) (i : AO) := -frame R b (coords R b) i 2

theorem approx_mem {s : Pair} {R : ℝ} (hR : R ∈ subNeighborhood s) (e : Expr) :
    (approx s e).Mem (coordSub s R) (e.val R (coords R)) := by
  refine (Expr.valid (z := fun _ => coords R)
    (u := fun b i => Jet.fixed (near s b i (acc b))) hR (models hR) ?_ (hint s) e).1
  intro b i
  apply Jet.constant
  apply nearMem
  have h := coords_close hR b
  rw [dist_eq_norm] at h
  simpa [radius] using (PiLp.norm_apply_le (coords R b - center s b R) i).trans h

theorem valSmooth (e : Expr) :
    ContDiffOn ℝ 1 (fun R => e.val R (coords R)) n2Neighborhood :=
  Expr.smooth contDiffOn_id (fun _ h => h) coords_smooth e

theorem phase_eq (R : ℝ) (b : Pair) :
    (phase b).val R (coords R) = orbital R b (sigma b 1) := by
  simp only [phase,Expr.val,sum3,axis_eq,orbital,frame,Matrix.mul_apply,Fin.sum_univ_three,
    submatrix_apply,id_eq]
  ring

theorem orbital_phase {R : ℝ} (hR : R ∈ n2Neighborhood) :
    0 < orbital R 0 1 ∧ orbital R 1 4 < 0 := by
  obtain ⟨s, hs⟩ : ∃ s, R ∈ subNeighborhood s :=
    (neighborhood_cover hR).elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)
  have h (b : Pair) := bounded_sound (m := if b = 1 then 3 else 1) (n := 4)
    (coordSub_bound hs) (TM.mem_sub (approx_mem hs (phase b)) (TM.mem_exact _ (half b)))
    (phase_checked s b) (by decide)
  have a := h 0
  have c := h 1
  rw [phase_eq] at a c
  norm_num [half,sigma,D] at a c
  exact ⟨by linarith [(abs_le.mp a).1], by linarith [(abs_le.mp c).2]⟩

theorem orbital_smooth (b : Pair) (i : AO) :
    ContDiffOn ℝ 1 (fun R => orbital R b i) n2Neighborhood := by
  simp only [orbital,frame,Matrix.mul_apply,submatrix_apply,id_eq]
  apply ContDiffOn.neg
  apply ContDiffOn.sum
  intro j _
  have h := (valSmooth (axis b j)).neg
  simp only [axis_eq,neg_neg] at h
  exact (valSmooth (.x i (sigma b j))).mul h

/-- The first two columns span the complement of the selected orbital.
In B1u they are occupied. In Ag they are the two frozen core orbitals. -/
theorem canonical {R : ℝ} (hR : R ∈ n2Neighborhood) (b i : Pair) :
    ((cayley (coords R b))ᵀ * blockFock R (coords R) b * cayley (coords R b)) i.castSucc 2 = 0 := by
  have h (a : Pair) (p u : ℝ → V) (hu : Branch a p u) :
      (equation a i).val R (state a (p R) (u R)) = 0 :=
    congrArg (fun x : V => x i) (hu.zero R hR)
  rw [← neg_eq_zero,← equation_eq]
  fin_cases b
  · have he : coords R = state 0 (uStar R) (wStar R) := by funext k; fin_cases k <;> rfl
    rw [he]
    exact h 0 _ _ active_branch
  · let z := state 1 ((0 : ℝ → V) R) (uStar R)
    have hv : coords R 1 = z 1 := rfl
    have hf : blockFock R (coords R) 1 = blockFock R z 1 := by
      have hpr (a c : Three) : (projector 1 a c).val R (coords R) =
          (projector 1 a c).val R z := by rw [projector_eq,projector_eq,hv]
      have he (j k : AO) : (field j k).val R (coords R) = (field j k).val R z := by
        have hk (a c d e : AO) : (kernel a c d e).val R (coords R) =
            (kernel a c d e).val R z := rfl
        simp only [field, splitField, sum3, Expr.val, hk, hpr]
      ext j k
      exact he _ _
    have he : (equation 1 i).val R z = 0 := h 1 _ _ scf_branch
    change (equation 1 i).val R (coords R) = 0
    rw [equation_eq, hv, hf, ← equation_eq]
    exact he

/-- In the SAO basis the frozen core removes the selected 3σg and 3σu
columns from the respective filled sigma blocks. -/
theorem frozen_density {R : ℝ} (hR : R ∈ n2Neighborhood) (b : Pair) (i j : Three) :
    frozenBlock R b (coords R b) (sigma b i) (sigma b j) =
      (n2SAOOverlap R)⁻¹ (sigma b i) (sigma b j) -
        orbital R b (sigma b i) * orbital R b (sigma b j) :=
  frozen_complement hR b (coords R b) i j

/-- Each 3σ level lies above the two-dimensional complement. The two
off-diagonal equations alone would not distinguish the top eigenvector. -/
theorem canonical_gap {R : ℝ} (hR : R ∈ n2Neighborhood) (b : Pair) (x y : ℝ) :
    let M := rotatedFock R (coords R) b
    x*(M 0 0*x + M 0 1*y) + y*(M 1 0*x + M 1 1*y) ≤
      (M 2 2 - 1/4)*(x^2 + y^2) := by
  rcases neighborhood_cover hR with hs | hs
  · exact gap_of_check hs _ (approx_mem hs) b (gapCheck0 b) x y
  · exact gap_of_check hs _ (approx_mem hs) b (gapCheck1 b) x y

end
end W4_CoupledCluster.CCN2RHFBranch
