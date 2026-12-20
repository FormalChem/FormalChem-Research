import PerdewSunSchurPSD6Cert.M1IntCore
set_option autoImplicit false

namespace PerdewSunSchurPSD6Cert.M1IntCore

abbrev MatrixZ := List (List Int)

def square (w : Nat) (m : MatrixZ) : Bool :=
  decide (m.length = w) && m.all (fun r => decide (r.length = w))

def certified (w : Nat) (T b a : MatrixZ) : Bool :=
  decide (0 < w) && square w T && square w b && square w a && panelOK b T T a w

theorem dimensions {w : Nat} {T b a : MatrixZ} (h : certified w T b a = true) :
    0 < w ∧ square w T = true ∧ square w b = true ∧ square w a = true ∧
    allNonnegT b = true ∧ recon b T T w = a := by
  simp only [certified, panelOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2.1,h.2.2⟩

end PerdewSunSchurPSD6Cert.M1IntCore
