module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.Common
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.CollapsedData

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 512000000
set_option Elab.async false

open Set LJKernelIV LJMod36AtomicCert LJMod36Spectral LJMod36Operators
namespace LJBoxCerts

-- Prove the two inequalities separately so the kernel can release the
-- temporary arithmetic expressions for one before checking the other.
theorem ofSides {err : ℚ} {r : RI}
    (hr : (admissible r && admissible (midpointBox r) &&
      checkSide 1 err r (evalSlackJetBox collapsedBox 16 6 r).1
        (evalSlackJetBox collapsedBox 16 0 (midpointBox r)).1.1) = true)
    (hh : checkSide 1 err r (evalSlackJetBox collapsedBox 16 6 r).2
      (evalSlackJetBox collapsedBox 16 0 (midpointBox r)).2.1 = true) :
    checkHalfCellBox collapsedBox 16 1 err r 6 = true := by
  have ha := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hr).1).1
  exact Bool.and_eq_true_iff.mpr ⟨ha, Bool.or_eq_true_iff.mpr
    (.inl (Bool.and_eq_true_iff.mpr ⟨hr, hh⟩))⟩


end LJBoxCerts
