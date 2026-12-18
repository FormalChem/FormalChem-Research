import AllNCubicMaster
import Lean

open RefinedBMV RefinedBMV.AllNCubic RefinedBMV.AllNCubic.Interior

-- Explicit comparison types for verify_axioms.sh --statement-module.
namespace MasterSpec
noncomputable section

theorem lcut : phase4aLcut = phase4aBoxLcut := phase4a_lcut_eq
theorem kcut : phase4aKcut = phase4aBoxKcut := phase4a_kcut_eq

theorem cubic : ∀ (n : ℕ), 1 ≤ n → ∀ (d : ℕ),
    ConjectureE d n 3 ∧ ConjectureL d n 3 ∧ ConjectureL d 3 n :=
  refinedBMV_all_n_cubic_unconditional

theorem cubicE : ∀ (n d : ℕ), 1 ≤ n → ConjectureE d n 3 := conjectureE_all_n_allDim_cubic
theorem cubicL : ∀ (n d : ℕ), 1 ≤ n → ConjectureL d n 3 := conjectureL_all_n_allDim_cubic
theorem cubicLSwap : ∀ (m d : ℕ), 1 ≤ m → ConjectureL d 3 m := conjectureL_all_m_allDim_cubic

-- The repository auditor accepts only theorems. Check the definition here.
example : InteriorTaylorCertificate 22 20 4 := phase4aCertificate

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let name := ``phase4aCertificate
  let some idx := env.getModuleIdxFor? name | throwError "missing certificate origin"
  unless env.header.moduleNames[idx.toNat]! == `AllNCubicMaster do
    throwError "wrong certificate origin"
  let .defnInfo _ ← getConstInfo name | throwError "expected a certificate definition"
  for dep in ← collectAxioms name do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do
      throwError "unexpected certificate dependency {dep}"
  logInfo "phase4aCertificate: definition/origin/type checks passed"

#print axioms RefinedBMV.AllNCubic.phase4aCertificate

end
end MasterSpec
