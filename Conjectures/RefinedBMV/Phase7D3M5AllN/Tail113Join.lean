import Tail113Facts
namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
theorem from_twenty
    (h0 : Stripe fmt recd exceptY table[0]!.2)
    (h1 : Stripe fmt recd exceptY table[1]!.2)
    (h2 : Stripe fmt recd exceptY table[2]!.2)
    (h3 : Stripe fmt recd exceptY table[3]!.2)
    (h4 : Stripe fmt recd exceptY table[4]!.2)
    (h5 : Stripe fmt recd exceptY table[5]!.2)
    (h6 : Stripe fmt recd exceptY table[6]!.2)
    (h7 : Stripe fmt recd exceptY table[7]!.2)
    (h8 : Stripe fmt recd exceptY table[8]!.2)
    (h9 : Stripe fmt recd exceptY table[9]!.2)
    (h10 : Stripe fmt recd exceptY table[10]!.2)
    (h11 : Stripe fmt recd exceptY table[11]!.2)
    (h12 : Stripe fmt recd exceptY table[12]!.2)
    (h13 : Stripe fmt recd exceptY table[13]!.2)
    (h14 : Stripe fmt recd exceptY table[14]!.2)
    (h15 : Stripe fmt recd exceptY table[15]!.2)
    (h16 : Stripe fmt recd exceptY table[16]!.2)
    (h17 : Stripe fmt recd exceptY table[17]!.2)
    (h18 : Stripe fmt recd exceptY table[18]!.2)
    (h19 : Stripe fmt recd exceptY table[19]!.2)
    : ∀ m ∈ table, Stripe fmt recd exceptY m.2 := by
  apply all_stripes
  intro i hi
  interval_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19

theorem direct_of_stripes (stripes : ∀ m ∈ table, Stripe fmt recd exceptY m.2) {i j : ℕ} (hi : i < recd.xs.length) (hj : j < recd.ys.length)
    (hl : 4 ≤ i) (hn : ¬flagged exceptY i j)
    {M a b c : ℝ} (hM : 0 ≤ M) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ residual (recd.xs.map (rateValue M)) (recd.ys.map (rateValue M))
      (atomList (source .c102 .r113 (51+M) a b c)) recd.moves M a b c i j := by
  have hw := size_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  exact regular_nonneg (q:=.c102) (k:=.r113) row_eq hw.2 grid_ok moves_ok stripes hi hj hl hn hM ha hb hc

end RefinedBMV.Phase7H.Newton.Sweep.R113
