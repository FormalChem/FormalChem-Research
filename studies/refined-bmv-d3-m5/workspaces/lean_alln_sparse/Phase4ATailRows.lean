import Phase4AStripLower
import Phase4AStripAtlasCore
import Phase4AStripAtoms
import Phase4AQChartIdentity
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip
open Finset Phase4ARatio
noncomputable section

def toAxis (a : NumericAxis) : Axis := ⟨a.rate,a.step,a.degree⟩

private theorem tuple_eq {a b : NumericAxis} (h : same a b=true) : a=b := by
  obtain ⟨m,u,d⟩ := of_decide_eq_true h
  cases a; cases b; congr

def coverAxis (r : Phase4AChargeRow) (i : Fin r.costs.length) := toAxis (rowAxis r i.val)

theorem checked_ratios (atlas : VerifiedBank) (r : Phase4AChargeRow) (ids : Array Nat)
    (s : Nat) (p : NumericAxis) (h : coversRow atlas r ids s p = true)
    (i : Fin r.costs.length) : AxisComparison r.cutoff (coverAxis r i) (toAxis p) s (1/22)
      ((r.costs[i.val].2:ℝ)/2^96) := by
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i.val (List.mem_range.mpr i.isLt)
  obtain ⟨hk,hs,ha,hp,hr⟩ := of_decide_eq_true ok
  let w := atlas.get (ids[i.val]?.getD 0)
  have legal := atlas.valid (ids[i.val]?.getD 0)
  change check w.useRaised w.k w.s w.a w.p ((w.numerator:ℚ)/2^96) = true at legal
  have ha' : w.a = encode (coverAxis r i) := tuple_eq ha
  have hp' : w.p = encode (toAxis p) := tuple_eq hp
  have hr' : w.numerator=r.costs[i.val].2 := by simpa [List.getElem?_eq_getElem i.isLt] using hr
  have proof := Phase4ARatio.sound (a := coverAxis r i) (p := toAxis p) (useRaised := w.useRaised)
    (r := (r.costs[i.val].2:ℚ)/2^96) (by
      simpa only [show w.k = r.cutoff from hk,show w.s=s from hs,ha',hp',hr'] using legal)
  simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat] using proof

theorem beta_row (K : Nat) (r : Phase4AChargeRow) (cut : r.cutoff=phase4aLcut K)
    (psi : Fin r.controls → ℝ → ℝ) (a : Fin r.costs.length → Axis) (p : Axis)
    (check : StripChecks (r.fromControls p a psi) 22 4 r.cutoff)
    (lower : ∀ l ≥ r.cutoff, ∀ e, InRange 22 e →
      (r.fromControls p a psi).lower 4 l e ≤ coeff univ (fun i => (qChartAtom i).term) 20 4 K l e)
    (e : ℝ) (he : InRange 22 e) (l : Nat) (hl : phase4aLcut K ≤ l) :
    0 ≤ coeff univ phase4aTerm 20 4 K l e := by
  rw [ChartIdentity.coeff_eq e he.1]
  apply beta_strip_tail (r.fromControls p a psi) 22 4 K phase4aLcut
    (fun k l e => coeff univ phase4aQChartTerm 20 4 k l e) (cut ▸ check) _ l hl e he.1 he.2
  intro j hj x hx hx'
  simpa only [qChartAtom_term] using lower j (cut.symm ▸ hj) x ⟨hx,hx'⟩

theorem gap_row (L : Nat) (r : Phase4AChargeRow) (cut : r.cutoff=phase4aKcut L)
    (psi : Fin r.controls → ℝ → ℝ) (a : Fin r.costs.length → Axis) (p : Axis)
    (words : Phase4ACheckedWords)
    (check : StripChecks (r.fromControls p a psi) 22 20 r.cutoff)
    (lower : ∀ k ≥ r.cutoff, ∀ e, InRange 22 e →
      (r.fromControls p a psi).lower 20 k e ≤ coeff univ (fun i => (sourceAtom i).term) 20 4 k L e)
    (e : ℝ) (he : InRange 22 e) (k : Nat) (hk : phase4aKcut L ≤ k) :
    0 ≤ coeff univ phase4aTerm 20 4 k L e := by
  apply q_strip_tail (r.fromControls p a psi) 22 20 L phase4aKcut
    (fun k l e => coeff univ phase4aTerm 20 4 k l e) (cut ▸ check) _ k hk e he.1 he.2
  intro j hj x hx hx'
  simpa only [sourceAtom_term words] using lower j (cut.symm ▸ hj) x ⟨hx,hx'⟩

end
end RefinedBMV.AllNCubic.Interior.Phase4AStrip
