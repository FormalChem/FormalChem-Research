module

public import FormalChemResearch.Morse8GlobalMin.Full.Critical

@[expose] public section


/-! Generators of the D₂d action on the exact critical configuration. -/

namespace Morse8

def improper : Equiv.Perm (Fin 8) where
  toFun := ![3,2,0,1,6,4,7,5]
  invFun := ![2,3,1,0,5,7,4,6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def reflection : Equiv.Perm (Fin 8) where
  toFun := ![1,0,2,3,4,6,5,7]
  invFun := ![1,0,2,3,4,6,5,7]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

theorem critical_symmetry (i : Fin 8) :
    criticalPoint (improper i) =
      ![-criticalPoint i 1,criticalPoint i 0,-criticalPoint i 2] ∧
    criticalPoint (reflection i) =
      ![-criticalPoint i 0,criticalPoint i 1,criticalPoint i 2] := by
  fin_cases i <;> simp [criticalPoint,model,improper,reflection]

theorem generator_relations :
    improper^4 = 1 ∧ improper^2 ≠ 1 ∧ reflection^2 = 1 ∧
    reflection * improper * reflection = improper⁻¹ ∧
    (∀ k : Fin 4, reflection ≠ improper^k.val) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · ext i; fin_cases i <;> rfl
  · intro h; exact (by decide +kernel : (improper^2) 0 ≠ (1 : Equiv.Perm (Fin 8)) 0)
      (congrArg (fun p : Equiv.Perm (Fin 8) => p 0) h)
  · ext i; fin_cases i <;> rfl
  · ext i; fin_cases i <;> rfl
  · intro k h
    have he := congrArg (fun p : Equiv.Perm (Fin 8) => p 0) h
    have hf := congrArg (fun p : Equiv.Perm (Fin 8) => p 2) h
    fin_cases k <;> simp [improper,reflection,pow_succ] at he hf

end Morse8
