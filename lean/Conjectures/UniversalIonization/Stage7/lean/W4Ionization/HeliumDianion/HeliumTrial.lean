import Mathlib

namespace W4Ionization.HeliumDianion

private abbrev Term := ℕ × ℕ × ℕ × ℚ
private abbrev Polynomial := List Term

private def alpha : ℚ := 9 / 5

private def trial : Polynomial :=
  [(0, 0, 0, 1), (0, 0, 1, 3221 / 10000), (0, 0, 2, -271 / 5000),
   (1, 0, 0, -491 / 5000), (1, 0, 1, 101 / 2500), (0, 2, 0, 1329 / 10000),
   (2, 0, 0, 133 / 10000), (0, 2, 1, -23 / 5000)]

private def scale (c : ℚ) (p : Polynomial) : Polynomial :=
  p.map fun (i, j, k, v) => (i, j, k, c * v)

private def multiply (p q : Polynomial) : Polynomial :=
  p.flatMap fun (i, j, k, a) =>
    q.map fun (i', j', k', b) => (i + i', j + j', k + k', a * b)

private def differentiate (axis : Fin 3) (p : Polynomial) : Polynomial :=
  p.filterMap fun (i, j, k, a) =>
    match axis with
    | 0 => if i = 0 then none else some (i - 1, j, k, i * a)
    | 1 => if j = 0 then none else some (i, j - 1, k, j * a)
    | 2 => if k = 0 then none else some (i, j, k - 1, k * a)

private def integrate (p : Polynomial) : ℚ :=
  (p.map fun (i, j, k, a) =>
    if j % 2 = 1 then 0 else
      a * (2 * (i + j + k + 2).factorial : ℚ) /
        ((j + 1 : ℚ) * (j + k + 2) * (2 * alpha) ^ (i + j + k + 3))).sum

private def jacobian : Polynomial := [(2, 0, 1, 1), (0, 2, 1, -1)]
private def potentialTimesJacobian : Polynomial :=
  [(1, 0, 1, -8), (2, 0, 0, 1), (0, 2, 0, -1)]
private def suCross : Polynomial := [(1, 0, 2, 2), (1, 2, 0, -2)]
private def tuCross : Polynomial := [(2, 1, 0, 2), (0, 1, 2, -2)]

private def trialNorm : ℚ := integrate (multiply jacobian (multiply trial trial))

private def trialForm : ℚ :=
  let ps := differentiate 0 trial ++ scale (-alpha) trial
  let pt := differentiate 1 trial
  let pu := differentiate 2 trial
  integrate (multiply jacobian (multiply ps ps ++ multiply pt pt ++ multiply pu pu) ++
    multiply suCross (multiply ps pu) ++ multiply tuCross (multiply pt pu) ++
    multiply potentialTimesJacobian (multiply trial trial))

/-- Exact Hylleraas Rayleigh quotient for the polynomial times exp(-9s/5). -/
noncomputable def heTrialEnergy : ℝ := ((trialForm / trialNorm : ℚ) : ℝ)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem he_trial_norm_pos : 0 < trialNorm := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem he_trial_energy_exact :
    heTrialEnergy = -(247101313344273 / 85106498713900 : ℝ) := by
  have h : trialForm / trialNorm = -(247101313344273 / 85106498713900 : ℚ) := by
    decide +kernel
  simp [heTrialEnergy, h]

theorem he_trial_energy_lt : heTrialEnergy ≤ -(2903 / 1000 : ℝ) := by
  rw [he_trial_energy_exact]
  norm_num

end W4Ionization.HeliumDianion
