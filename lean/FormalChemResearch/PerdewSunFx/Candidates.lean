module

public import FormalChemResearch.PerdewSunFx.LeafSoundness
public import FormalChemResearch.PerdewSunFx.Addresses
public import FormalChemResearch.PerdewSunFx.Leaves.Group0
public import FormalChemResearch.PerdewSunFx.Leaves.Group1
public import FormalChemResearch.PerdewSunFx.Leaves.Group2
public import FormalChemResearch.PerdewSunFx.Leaves.Group3
public import FormalChemResearch.PerdewSunFx.Leaves.Group4
public import FormalChemResearch.PerdewSunFx.Leaves.Group5
public import FormalChemResearch.PerdewSunFx.Leaves.Group6
public import FormalChemResearch.PerdewSunFx.Leaves.Group7
public import FormalChemResearch.PerdewSunFx.Leaves.Group8
public import FormalChemResearch.PerdewSunFx.Leaves.Group9
public import FormalChemResearch.PerdewSunFx.Leaves.Group10
public import FormalChemResearch.PerdewSunFx.Leaves.Group11
public import FormalChemResearch.PerdewSunFx.Leaves.Group12
public import FormalChemResearch.PerdewSunFx.Leaves.Group13

public section
namespace FormalChemResearch.PerdewSunFx.D128
open Minorant Reciprocal

@[expose] def candidates : List ℕ :=
  candidates0 ++ candidates1 ++ candidates2 ++ candidates3 ++
  candidates4 ++ candidates5 ++ candidates6 ++ candidates7 ++
  candidates8 ++ candidates9 ++ candidates10 ++ candidates11 ++ candidates12 ++ candidates13

theorem candidates_checked : candidates.length = 3384 ∧ candidates.all accepted = true := by
  simp only [candidates,List.length_append,List.all_append,
    accepted0.1,accepted1.1,accepted2.1,accepted3.1,accepted4.1,accepted5.1,accepted6.1,accepted7.1,
    accepted8.1,accepted9.1,accepted10.1,accepted11.1,accepted12.1,accepted13.1,
    accepted0.2,accepted1.2,accepted2.2,accepted3.2,accepted4.2,accepted5.2,accepted6.2,accepted7.2,
    accepted8.2,accepted9.2,accepted10.2,accepted11.2,accepted12.2,accepted13.2]
  decide

theorem candidates_lower (w : ℕ) (hw : w ∈ candidates) (x : ℝ)
    (hz : (unpack w).l < x * 10^9) (hr : x * 10^9 ≤ (unpack w).r) :
    evaluate (unpack w) (x*10^9) / 10^36 ≤ chart tailCap lastKnot panels x :=
  chart_lower w (List.all_eq_true.mp candidates_checked.2 w hw) x hz hr

@[expose] def validMinorant (w : ℕ) : Prop :=
  ∀ x : ℝ, (unpack w).l < x * 10^9 → x * 10^9 ≤ (unpack w).r →
    evaluate (unpack w) (x*10^9) / 10^36 ≤ chart tailCap lastKnot panels x

theorem profile_pairs {a : ℕ} (ha : a ∈ addresses) :
    located a = true ∧ ∃ p q, candidates[first a]? = some p ∧ candidates[second a]? = some q ∧
      validMinorant p ∧ validMinorant q := by
  obtain ⟨hi,hj,h⟩ := address_valid ha
  rw [← candidates_checked.1] at hi hj
  refine ⟨h, candidates[first a], candidates[second a], List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, ?_, ?_⟩
  · exact candidates_lower _ (List.getElem_mem hi)
  · exact candidates_lower _ (List.getElem_mem hj)

end FormalChemResearch.PerdewSunFx.D128
