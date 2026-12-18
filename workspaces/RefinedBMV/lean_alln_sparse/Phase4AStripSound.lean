import BivariateTailSound
import Phase4AStripCharges

namespace RefinedBMV.AllNCubic.Interior
open Finset
noncomputable section
namespace Phase4AChargeRow

private def mass (r : Phase4AChargeRow) (j : Fin r.controls) (i : Fin r.costs.length) :=
  r.digit r.costs[i.val].1 j.val

private def ratioNum (r : Phase4AChargeRow) (i : Fin r.costs.length) := r.costs[i.val].2

def fromControls (r : Phase4AChargeRow) (p : Axis) (axis : Fin r.costs.length → Axis)
    (ψ : Fin r.controls → ℝ → ℝ) : StripData (Fin r.controls) (Fin r.costs.length) where
  anchors := univ
  assigned _ := univ
  anchor _ := p
  negative _ i := axis i
  anchorWeight j e := ψ j e * r.digit r.leader j.val
  magnitude j i e := ψ j e * r.mass j i
  ratio _ i := (r.ratioNum i : ℝ) / 2^96
  charge j i := ((r.mass j i : ℝ)*r.ratioNum i) / (2^96*(r.digit r.leader j.val:ℝ))

private theorem total_sum (r : Phase4AChargeRow) (j : Fin r.controls) :
    ∑ i : Fin r.costs.length, r.mass j i*r.ratioNum i = r.total j.val := by
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map r.costs (fun p => r.digit p.1 j.val*p.2))

set_option maxRecDepth 8192 in
/-- Each Bernstein control gets its own copy of the anchor. The charge
fractions are constant on epsilon, including where the basis function vanishes. -/
theorem checks_of_controls (r : Phase4AChargeRow) (ok : r.check = true)
    (N shift : Nat) (p : Axis) (a : Fin r.costs.length → Axis) (ψ : Fin r.controls → ℝ → ℝ)
    (basis : ∀ j e, 0 < e → e ≤ 1/(N:ℝ) → 0 ≤ ψ j e)
    (pos : 0 ≤ p.base shift-(1/(N:ℝ))*((p.step:ℝ)+p.degree))
    (ratios : ∀ i, AxisComparison r.cutoff (a i) p shift (1/N) ((r.ratioNum i:ℝ)/2^96)) :
    StripChecks (r.fromControls p a ψ) N shift r.cutoff := by
  have capacity (j : Fin r.controls) : (r.total j.val : ℝ) < 2^96*(r.digit r.leader j.val:ℝ) := by
    exact_mod_cast (r.sound ok j.val j.isLt)
  have leader (j : Fin r.controls) : (0:ℝ) < r.digit r.leader j.val := by
    have h := (Nat.cast_nonneg (r.total j.val) (α := ℝ)).trans_lt (capacity j)
    exact pos_of_mul_pos_right h (by positivity)
  refine ⟨fun _ _ i _ => ratios i,?_,?_,?_⟩
  · intro j _
    change (∑ i, ((r.mass j i:ℝ)*r.ratioNum i)/(2^96*(r.digit r.leader j.val:ℝ))) < 1
    rw [← sum_div,div_lt_iff₀ (mul_pos (by positivity) (leader j)),one_mul]
    simpa only [← Nat.cast_mul,← Nat.cast_sum,total_sum] using
      (show (∑ i : Fin r.costs.length, ((r.mass j i*r.ratioNum i:Nat):ℝ)) < _ by
        rw [← Nat.cast_sum,total_sum]; exact capacity j)
  · intro e he hN j _ i _
    change 0 ≤ ψ j e*(r.mass j i:ℝ) ∧ ψ j e*r.mass j i*((r.ratioNum i:ℝ)/2^96) ≤
      ((r.mass j i:ℝ)*r.ratioNum i)/(2^96*(r.digit r.leader j.val:ℝ))*(ψ j e*r.digit r.leader j.val)
    refine ⟨mul_nonneg (basis j e he hN) (Nat.cast_nonneg _),le_of_eq ?_⟩
    field_simp [(leader j).ne']
  · intro j _
    exact ⟨pos,fun e he hN => mul_nonneg (basis j e he hN) (Nat.cast_nonneg _)⟩

end Phase4AChargeRow
end
end RefinedBMV.AllNCubic.Interior
