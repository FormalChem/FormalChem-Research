module

public import FormalChemResearch.CoupledCluster.FiveVirtual

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster.Ordered.SixVirtual
open MvPolynomial

private def weights : Fin 90 → ℕ :=
  #v[1, 1, 5, 4, 1, 1, 2, 2, 1, 4, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 5, 1, 1, 1, 1, 1, 3, 1, 2, 2, 1, 5, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 2, 1, 3, 4, 1, 4, 1, 1, 5, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 5, 1, 1, 1, 1, 4, 5, 5, 1, 1, 1, 1, 1, 4, 1, 5, 5, 1, 4, 1, 1, 1, 2, 1, 1, 1, 4, 4, 1].get
private def omittedPair : Fin 15 → Pair 6 :=
  #v[mkPair 4 5, mkPair 3 5, mkPair 3 4, mkPair 2 5, mkPair 2 4, mkPair 2 3, mkPair 1 5, mkPair 1 4, mkPair 1 3, mkPair 1 2, mkPair 0 5, mkPair 0 4, mkPair 0 3, mkPair 0 2, mkPair 0 1].get

private def virtualBlock (i : Fin 15) := complementEmb (omittedPair i)
private abbrev holes : Fin 4 ↪o Fin 4 := RelEmbedding.refl _
private def row (i : Fin 15) := (quadOfEmb holes, quadOfEmb (virtualBlock i))
private def left : Fin 15 → Fin 90 := #v[6, 31, 16, 7, 2, 44, 40, 9, 29, 3, 42, 26, 20, 28, 11].get
private def right : Fin 15 → Fin 90 := #v[76, 52, 68, 77, 83, 45, 47, 79, 61, 88, 50, 66, 74, 67, 87].get
private abbrev Split := Fin 3 × Fin 3 × Bool
private def best : Fin 15 → Split :=
  #v[(0,1,true), (2,1,false), (1,1,false), (0,1,true), (0,1,false), (2,0,true), (2,1,true), (0,2,true), (1,0,true), (0,1,false), (2,0,true), (1,1,true), (1,0,false), (1,1,true), (0,2,false)].get

private def factors (i : Fin 15) (t : Split) :=
  quadFactors holes (virtualBlock i) t.1 t.2.1 t.2.2

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private theorem leaders : ∀ i, let p := factors i (best i)
    (excIndex p.1, excIndex p.2) = ((left i).val, (right i).val) := by decide +kernel

private theorem strict : ∀ i t, t ≠ best i →
    let p := factors i t
    weights (excIndexEquiv 4 6 p.1) + weights (excIndexEquiv 4 6 p.2) <
      weights (left i) + weights (right i) := by decide +kernel

theorem z410_complete_intersection_krullDim : CCSD.krullDim (ccdZeroLocus 4 6) = 75 := by
  refine le_antisymm ?_ (expected 4 6)
  let F : Fin 15 → Ordered.Poly 90 := ccdPoly 4 6 ∘ row
  have sub : ccdZeroLocus 4 6 ⊆ zeroLocus ℂ (Ideal.span (Set.range F)) := by
    apply zeroLocus_anti_mono
    exact Ideal.span_mono (Set.range_comp_subset_range _ _)
  apply (CCSD.krullDim_mono sub).trans
  have h := fun i => ccdPoly_leading_split holes (virtualBlock i) weights
    (left i) (right i) (best i) (leaders i) (strict i)
  choose c tail hc split lower using h
  exact Leading.krullDim_zeroLocus_le_of_disjoint_leading weights
    (by decide +kernel) left right (by decide +kernel) (by decide +kernel) F c hc
    (fun i => ⟨tail i, split i, lower i⟩)

end FormalChemResearch.CoupledCluster.Ordered.SixVirtual
