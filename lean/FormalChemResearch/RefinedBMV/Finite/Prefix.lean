module

public import FormalChemResearch.RefinedBMV.Finite.Prefix0
public import FormalChemResearch.RefinedBMV.Finite.Prefix1
public import FormalChemResearch.RefinedBMV.Finite.Prefix2
public import FormalChemResearch.RefinedBMV.Finite.Prefix3

public section
namespace FormalChemResearch.RefinedBMV.Finite

theorem fixed_prefix (n : ℕ) (hn : 3 ≤ n) (hN : n ≤ 50)
    (q : Fin 7) (hq : q < 4) (i : Fin 6) : Clearing.ClearedBound n q i := by
  fin_cases q <;> norm_num at hq
  · exact prefix0 n hn hN i
  · exact prefix1 n hn hN i
  · exact prefix2 n hn hN i
  · exact prefix3 n hn hN i

end FormalChemResearch.RefinedBMV.Finite
