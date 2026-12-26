module

public import FormalChemResearch.PerdewSunFx.ProfileReplay

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Partition Minorant
set_option maxHeartbeats 1400000

private theorem profile_leaf {a : ℕ} {c : Cell} (ha : located a = true)
    (hc : atProfile a = some c) : Leaf (inverse a) 3 c.asBox := by
  let i := address a / 50 % 24
  let j := address a % 25
  have hi : i < radial.length := by rw [chart_grid.1]; exact Nat.mod_lt _ (by decide)
  have hj : j < angle.length := by rw [chart_grid.2.1]; exact Nat.mod_lt _ (by decide)
  have e : j + (if inverse a then 25 else 0) = address a % 50 := by
    unfold j inverse
    split <;> simp_all only [decide_eq_true_eq] <;> omega
  have h₀ : (origin a).asBox = root radial[i] angle[j] := by
    change (Cell.mk ((radial[i]?).getD (0,0)).1 ((radial[i]?).getD (0,0)).2
      ((angle[j]?).getD (0,0)).1 ((angle[j]?).getD (0,0)).2).asBox = _
    rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj]
    rfl
  simp only [located] at ha
  split at ha
  · contradiction
  · rename_i t ht
    refine ⟨i,j,radial[i],angle[j],t,List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj,?_,?_⟩
    · rw [codeAt,e]
      exact ht
    · rw [← h₀]
      exact follow_sound ha hc

private theorem fits_header {i p : ℕ} (hp : candidates[i]? = some p)
    (inv : Bool) (l h u v : ℕ) :
    fits (header i) inv l h u v = fits p inv l h u v := by
  simp only [fits,lowerTest,(header_bounds hp).1,(header_bounds hp).2]

/-- The profile index, both selected coefficients, the decoded leaf and
the physical domain are tied together for every accepted address. -/
theorem profile_domains {a : ℕ} (ha : a ∈ addresses) :
    ∃ c p q, atProfile a = some c ∧ Leaf (inverse a) 3 c.asBox ∧
      candidates[first a]? = some p ∧ candidates[second a]? = some q ∧
      ∀ r u : ℝ, inside c.asBox r u → r ∈ Set.Ico 0 1 → 0 < u →
        let w := if inverse a then u⁻¹ else u
        (1+r)/w ≤ Reciprocal.node lastKnot → Credit r w (coveredValue r w p q) := by
  obtain ⟨loc,p,q,hp,hq,_,_⟩ := profile_pairs ha
  have h := List.all_eq_true.mp domains_checked a ha
  rw [profileCheck] at h
  split at h
  · contradiction
  · rename_i c he
    simp only [Bool.and_eq_true,decide_eq_true_eq,fits_header hp,fits_header hq] at h
    refine ⟨c,p,q,he,profile_leaf loc he,hp,hq,?_⟩
    intro r u hi hr hu w hcap
    simp only [inside,Cell.asBox,root,div_le_iff₀ (show (0:ℝ)<2^40 by positivity),
      le_div_iff₀ (show (0:ℝ)<2^40 by positivity)] at hi
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hi
    apply Credit.pair ha hp hq
    · apply fits_sound h.1.2 (by linarith [hr.1]) hu _ _ h₃ h₄ hcap
      · push_cast; linarith only [h₁]
      · push_cast; linarith only [h₂]
    · refine fits_sound h.2 (by linarith [hr.2]) hu ?_ ?_ h₃ h₄ ?_
      · rw [Nat.cast_sub h.1.1.2,Nat.cast_pow,Nat.cast_ofNat]
        linarith only [h₂]
      · rw [Nat.cast_sub h.1.1.1,Nat.cast_pow,Nat.cast_ofNat]
        linarith only [h₁]
      · have hw : 0 < w := by unfold w; split <;> positivity
        exact (div_le_div_of_nonneg_right (by linarith [hr.1] : 1-r ≤ 1+r) hw.le).trans hcap

end FormalChemResearch.PerdewSunFx.D128
