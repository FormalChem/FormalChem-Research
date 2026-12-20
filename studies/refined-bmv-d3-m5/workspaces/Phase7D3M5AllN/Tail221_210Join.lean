import Tail221_210Facts

namespace RefinedBMV.Phase7H.Newton.Sweep.R221_210

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem join_rows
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
  have ht : table.length = 20 := by decide +kernel
  intro m hm
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
  rw [← he,← getElem!_pos table i hi]
  rw [ht] at hi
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

end RefinedBMV.Phase7H.Newton.Sweep.R221_210
