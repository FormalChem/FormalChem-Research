import Phase4ABetaComplete
import Phase4AGapComplete
import Phase4AQChartIdentity
import Phase4AIdentitySlices
import Phase4AQChartRunSound
import Phase4ARepresentation
import Phase4ALowVanish
import Phase4ARectangle
import Phase4AIndexedReceipts

namespace RefinedBMV.AllNCubic.Interior
open Finset
noncomputable section

theorem phase4a_qChart (e β q : ℝ) (he : 0 < e) :
    (∑ i, (phase4aTerm i).value e β q) = ∑ j, (phase4aQChartTerm j).value e β q :=
  ChartIdentity.value_eq e β q he

theorem phase4a_qChart_coeff (e : ℝ) (he : 0 < e) (A B K L : ℕ) :
    coeff univ phase4aTerm A B K L e = coeff univ phase4aQChartTerm A B K L e :=
  ChartIdentity.coeff_eq e he A B K L

theorem phase4a_represents : ∀ e (he : InRange 22 e), ∀ β q, 0 < β → 0 < q →
    (5184 : ℝ) * uniformInteriorSquare e he.1 β q = ∑ i, (phase4aTerm i).value e β q :=
  fun e he β q _ _ => Phase4AKronecker.checked_representation e β q he.1

theorem phase4a_vanish : ∀ e, InRange 22 e → ∀ K L, K < 18 ∨ L < 5 ∨ K + L < 31 →
    coeff univ phase4aTerm 20 4 K L e = 0 :=
  LowOrders.checked_vanish

theorem phase4a_rectangle : ∀ e, InRange 22 e → ∀ K ≥ 392, ∀ L ≥ 53,
    0 ≤ coeff univ phase4aTerm 20 4 K L e :=
  phase4a_rectangle_coeff RectangleLedger.indexedReceiptChecks phase4a_raw_words_match

theorem phase4a_qStrip : ∀ e, InRange 22 e → ∀ L ≥ 5, L < 53 → ∀ K ≥ phase4aKcut L,
    0 ≤ coeff univ phase4aTerm 20 4 K L e :=
  fun e he L hmin hmax => Phase4AStrip.Gap.checked_gap L hmin hmax e he

theorem phase4a_betaStrip : ∀ e, InRange 22 e → ∀ K ≥ 18, K < 392 → ∀ L ≥ phase4aLcut K,
    0 ≤ coeff univ phase4aTerm 20 4 K L e :=
  fun e he K hmin hmax => Phase4AStrip.Beta.checked_beta K hmin hmax e he

end
end RefinedBMV.AllNCubic.Interior
