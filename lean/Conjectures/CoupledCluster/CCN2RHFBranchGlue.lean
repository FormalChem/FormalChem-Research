import Conjectures.CoupledCluster.CCN2RHFBranchOverlap
import Conjectures.CoupledCluster.CCN2RHFBranchCharts

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCLocalTopologyAndBranches
open Metric Set
noncomputable section

theorem glue (b : Pair) (p : ℝ → V)
    (hmod : ∀ s, ∀ R ∈ subNeighborhood s, Models s R)
    (hs : ContDiffOn ℝ 1 p n2Neighborhood)
    (hp : ∀ s, ∀ R ∈ subNeighborhood s, Previous s b R p) :
    ∃ u, Branch b p u := by
  classical
  choose f hf using fun s => chart s b p (hmod s) hs (hp s)
  let y := fun (s : Pair) (R : ℝ) => center s b R + f s R
  have nearY (s : Pair) (R : ℝ) (hr : R ∈ subNeighborhood s) :
      dist (y s R) (center s b R) ≤ radius b := by
    simpa [y,dist_eq_norm] using (hf s).mem R hr
  have zeroY (s : Pair) (R : ℝ) (hr : R ∈ subNeighborhood s) :
      residual b p R (y s R) = 0 := (hf s).zero R hr
  have uniqueY (s : Pair) (R : ℝ) (hr : R ∈ subNeighborhood s) (v : V)
      (hd : dist v (center s b R) ≤ outer) (hz : residual b p R v = 0) : v = y s R := by
    have hx : v - center s b R ∈ closedBall 0 outer := by
      simpa only [mem_closedBall,dist_zero_right,dist_eq_norm,sub_zero] using hd
    have he := (hf s).unique R hr _ hx (by simpa only [shifted,add_sub_cancel] using hz)
    exact (show v = center s b R + (v - center s b R) by abel).trans
      (congrArg (center s b R + ·) he)
  have agree (R : ℝ) (hl : R ∈ subNeighborhood 0) (hr : R ∈ subNeighborhood 1) :
      y 0 R = y 1 R := by
    apply uniqueY 1 R hr _ _ (zeroY 0 R hl)
    exact (dist_triangle _ (center 0 b R) _).trans ((add_le_add (nearY 0 R hl)
      (overlap hr b)).trans (by unfold outer; linarith only [radius_le b]))
  let u := fun R => if R ∈ subNeighborhood 0 then y 0 R else y 1 R
  have he (s : Pair) : Set.EqOn u (y s) (subNeighborhood s) := by
    intro R hR
    fin_cases s
    · exact ite_eq_left hR
    · by_cases hl : R ∈ subNeighborhood 0
      · exact (ite_eq_left hl).trans (agree R hl hR)
      · exact ite_eq_right hl
  have smoothY (s : Pair) : ContDiffOn ℝ 1 u (subNeighborhood s) :=
    ((centerSmooth s b).contDiffOn.add (hf s).smooth).congr (he s)
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨s, hs'⟩ : ∃ s, R ∈ subNeighborhood s :=
      (neighborhood_cover hR).elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)
    exact ((smoothY s).contDiffAt (isOpen_Ioo.mem_nhds hs')).contDiffWithinAt
  · intro R hR
    obtain ⟨s, hs'⟩ : ∃ s, R ∈ subNeighborhood s :=
      (neighborhood_cover hR).elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)
    rw [he s hs']
    exact zeroY s R hs'
  · intro s R hR
    rw [he s hR]
    exact nearY s R hR
  · intro s R hR v hd hz
    rw [he s hR]
    exact uniqueY s R hR v hd hz

theorem Branch.chart7 {b : Pair} {p u : ℝ → V} (hs : ContDiffOn ℝ 1 p n2Neighborhood)
    (h : Branch b p u) (s : Pair) :
    CertifiedRootBranch (fun R x => residual b p R (reference s b R + x))
      (subNeighborhood s) 0 (7/1000000000) (1/1000) (fun R => u R - reference s b R) ∧
    ContDiffOn ℝ 1 (fun x : ℝ × V => residual b p x.1 (reference s b x.1 + x.2))
      (subNeighborhood s ×ˢ ball (0:V) (2*(1/1000))) := by
  refine ⟨⟨by norm_num, (h.smooth.mono (subNeighborhood_subset s)).sub
    (refSmooth s b).contDiffOn, ?_, ?_, ?_⟩,
    (joint hs b _ (refSmooth s b)).mono fun x hx => ⟨subNeighborhood_subset s hx.1,mem_univ _⟩⟩
  · intro R hR
    simpa only [mem_closedBall,dist_zero_right,dist_eq_norm,sub_zero] using h.reference_close hR
  · intro R hR
    rw [add_sub_cancel]
    exact h.zero R (subNeighborhood_subset s hR)
  · intro R hR v hv hz
    have hu := h.reference_unique hR (v := reference s b R + v)
      (by simpa [dist_eq_norm] using hv) hz
    rw [← hu,add_sub_cancel_left]

end
end W4_CoupledCluster.CCN2RHFBranch
