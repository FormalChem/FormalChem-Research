module

public import FormalChemResearch.MoharMedians.Extensions.BoundedPool7
public import FormalChemResearch.MoharMedians.Extensions.BoundedPool11
public import FormalChemResearch.MoharMedians.Extensions.AverageDegree
public import FormalChemResearch.MoharMedians.Extensions.StarBridges
public import FormalChemResearch.MoharMedians.Extensions.CombinedDefect
public import FormalChemResearch.MoharMedians.Extensions.HighTriangle7
public import FormalChemResearch.MoharMedians.Extensions.HighTriangle11
public import FormalChemResearch.MoharMedians.Extensions.Primal7
public import FormalChemResearch.MoharMedians.Extensions.Primal11
public import FormalChemResearch.MoharMedians.Extensions.Quartic78

@[expose] public section

namespace FormalChemResearch.MoharMedians

/-- Theorem 4.3, multiplied by the number of vertices to avoid division.
The incidence obstruction alone suffices for both inequalities. -/
theorem sixth_moment_defects {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 4 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d) (hp : ¬ HasProjectivePlane (d-1)) :
    let q := (d:ℝ)-1
    let b := 1+q+q^2+q^3
    let β := max q ((q/4-1)*(1+d*q)+4)
    (Fintype.card V : ℝ) ≤ ∑ i, sixthQ d (adjacencyEigenvalue G i) ∧
      SixthCombined G d (2*q*b) β :=
  ⟨Laplacian.sixth_trace_lower G hd hdeg hp, Laplacian.sixth_combined G hd hdeg hp⟩

end FormalChemResearch.MoharMedians

namespace FormalChemResearch.MoharMedians.Extensions
open FormalChemResearch.MoharMedians
open scoped Classical

/-- Both rational measures match the actual spectrum of the same connected
quartic graph. The zero-based index 9 is the unique atom at four. -/
theorem quartic78_matching_measures (upper : Bool) :
    ∃ x w : Fin 10 → ℚ,
      (∀ i, 0 < w i ∧ -4 < x i ∧ x i ≤ 4) ∧
      (∀ k : Fin 9, ((∑ i, w i * (x i) ^ k.val : ℚ) : ℝ) =
        (∑ i, adjacencyEigenvalue quartic78 i ^ k.val) / 78) ∧
      (∀ i, x i = 4 ↔ i = 9) ∧ w 9 = 1/78 ∧
      (1/2 : ℚ) < ∑ i, if degreeEightTail upper (x i) then w i else 0 := by
  obtain ⟨x,w,hs,hm,hx,hw,ht⟩ := degreeEight_moment_matching_tail_obstruction upper
  refine ⟨x,w,hs,fun k => ?_,hx,hw,?_⟩
  · rw [hm,quartic78_moments]
  exact ht

end FormalChemResearch.MoharMedians.Extensions
