import Phase4ATerms
import FactoredSeriesSound

namespace RefinedBMV.AllNCubic.Interior.ChartIdentity
open Finset
noncomputable section

private theorem zeroSector_sum (chart : Bool) (f : Term → ℝ) :
    (∑ i, f (phase4aZeroTerm chart i)) =
    (phase4aGroups.map fun g =>
      ((if chart then g.chart else g.raw).map fun a => f (g.term a)).sum).sum := by
  rw [← List.sum_ofFn]
  change (List.ofFn fun i : Fin (phase4aZeroSector chart).length =>
    (fun ga : Phase4AGroup × Phase4AAtom => f (ga.1.term ga.2)) ((phase4aZeroSector chart)[i.val])).sum = _
  rw [List.ofFn_getElem_eq_map (phase4aZeroSector chart) (fun ga : Phase4AGroup × Phase4AAtom => f (ga.1.term ga.2))]
  unfold phase4aZeroSector
  generalize phase4aGroups = gs
  induction gs with
  | nil => simp
  | cons g gs ih => simp [List.flatMap_cons,List.map_append,List.sum_append,List.map_map,Function.comp_def,ih] at *

private theorem addCases_sum {n m : Nat} (a : Fin n → Term) (b : Fin m → Term) (f : Term → ℝ) :
    (∑ i, f (Fin.addCases (motive := fun _ => Term) a b i)) = (∑ i, f (a i)) + ∑ j, f (b j) := by
  rw [Fin.sum_univ_add]
  simp

theorem value_eq (e β q : ℝ) (he : 0 < e) :
    (∑ i, (phase4aTerm i).value e β q) = ∑ j, (phase4aQChartTerm j).value e β q := by
  let f (t : Term) := t.value e β q
  change (∑ i, f (phase4aTerm i)) = ∑ j, f (phase4aQChartTerm j)
  let raw : Fin 10459 → Term := fun i => phase4aZeroTerm false (i.cast phase4aZeroSize_false.symm)
  let chart : Fin 7474 → Term := fun i => phase4aZeroTerm true (i.cast phase4aZeroSize_true.symm)
  change (∑ i : Fin (139273+10459), f (Fin.addCases (motive := fun _ => Term) phase4aCommon raw i)) =
    ∑ i : Fin (139273+7474), f (Fin.addCases (motive := fun _ => Term) phase4aCommon chart i)
  rw [addCases_sum phase4aCommon raw f,addCases_sum phase4aCommon chart f]
  apply congrArg (fun z : ℝ => (∑ i, f (phase4aCommon i)) + z)
  have sector (flag : Bool) {n : Nat} (hs : n = (phase4aZeroSector flag).length) :
      (∑ i : Fin n, f (phase4aZeroTerm flag (i.cast hs))) =
      (phase4aGroups.map fun g => ((if flag then g.chart else g.raw).map fun a => f (g.term a)).sum).sum :=
    (Fin.sum_congr' (fun i => f (phase4aZeroTerm flag i)) hs).trans (zeroSector_sum flag f)
  refine (sector false phase4aZeroSize_false.symm).trans (Eq.trans ?_ (sector true phase4aZeroSize_true.symm).symm)
  apply congrArg List.sum
  apply List.map_congr_left
  intro g hg
  exact g.checked_value (List.all_eq_true.mp phase4aGroups_ok g hg) e β q he

theorem coeff_eq (e : ℝ) (he : 0 < e) (A B K L : ℕ) :
    coeff univ phase4aTerm A B K L e = coeff univ phase4aQChartTerm A B K L e := by
  have h := sparse_represents univ phase4aTerm A B he
  simp_rw [value_eq e _ _ he] at h
  have eq := congrFun (congrFun (represents_unique h (sparse_represents univ phase4aQChartTerm A B he)) K) L
  change coeff univ phase4aTerm A B K L e / _ =
    coeff univ phase4aQChartTerm A B K L e / _ at eq
  exact (div_left_inj' (by positivity)).mp eq

end
end RefinedBMV.AllNCubic.Interior.ChartIdentity
