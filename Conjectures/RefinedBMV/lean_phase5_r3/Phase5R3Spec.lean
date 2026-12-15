import Phase5R3Master
import Interfaces
import Energy
import Spectral
import Quadratic
import CompositionMoments

/-! # Track 5B R3 statement module

Explicit `theorem` restatements of every exported declaration from the shared
R3 modules, for `./scripts/verify_axioms.sh --statement-module`. Each statement
below is written out in full (never `def … : Prop`), with binder order matching
the certified declaration exactly, so the auditor's `isDefEq` check binds it to
the kernel type.

Every theorem below is closed by the named source declaration; the module
contains no placeholder proof term of any kind. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace RefinedBMV.Phase5R3.Spec

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

/-! ## Interfaces -/

theorem localE_of_bound {d n m : ℕ} (h : RefinedBMV.Phase5R3.LocalBound d n m) :
    RefinedBMV.Phase5R3.LocalE d n m :=
  RefinedBMV.Phase5R3.localE_of_bound h

/-! ## Energy -/

theorem energy_zero {d : ℕ} (m : ℕ) (K B : Matrix (Fin d) (Fin d) ℂ) (h : B.IsHermitian) :
    RefinedBMV.Phase5R3.energy m K B h = 0 ↔ Commute K B :=
  RefinedBMV.Phase5R3.energy_zero m K B h

theorem strict_centered {d m : ℕ} {H K B : Matrix (Fin d) (Fin d) ℂ} {c r : ℝ}
    (hm : 3 ≤ m) (hc : RefinedBMV.Phase5R3.centered m H K c r) (h : B.IsHermitian)
    (hne : ¬ Commute H B) :
    0 < Real.exp c * r^2 * RefinedBMV.Phase5R3.energy m K B h / (8 * m * ((m : ℝ)+1)) :=
  RefinedBMV.Phase5R3.strict_centered hm hc h hne

/-! ## Spectral -/

theorem ball_iff {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (h : H.IsHermitian) (c r : ℝ)
    (hr : 0 ≤ r) :
    ‖H - c • (1 : Matrix (Fin d) (Fin d) ℂ)‖ ≤ r ↔ ∀ i, |h.eigenvalues i - c| ≤ r :=
  RefinedBMV.Phase5R3.ball_iff H h c r hr

theorem spectral_window {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (h : H.IsHermitian)
    (r : ℝ) (hr : 0 < r) :
    Metric.diam (spectrum ℝ H) ≤ 2*r ↔
    ∃ (K : Matrix (Fin d) (Fin d) ℂ) (c : ℝ),
      K.IsHermitian ∧ ‖K‖ ≤ 1 ∧ H = c • (1 : Matrix (Fin d) (Fin d) ℂ) + r • K :=
  RefinedBMV.Phase5R3.spectral_window H h r hr

/-! ## Quadratic -/

theorem Dm_lower (m : ℕ) (hm : 3 ≤ m) (a b : ℝ)
    (h : (0 ≤ a ∧ 0 ≤ b) ∨ Even m) :
    (a-b)^2 * max |a| |b| ^ (m-2) ≤ 2 * RefinedBMV.Phase5R3.Dm m a b :=
  RefinedBMV.Phase5R3.Dm_lower m hm a b h

/-! ## CompositionMoments -/

theorem card_compositions (n m : ℕ) (hm : 1 ≤ m) :
    (RefinedBMV.Phase5R3.Mirror.compositions n m).card =
      Nat.choose (n + m - 1) (m - 1) :=
  RefinedBMV.Phase5R3.card_compositions n m hm

theorem kappaKernel_perm (n m : ℕ) (x : Fin m → ℝ) (e : Equiv.Perm (Fin m)) :
    RefinedBMV.Phase5R3.Mirror.kappaKernel n m (x ∘ e) =
      RefinedBMV.Phase5R3.Mirror.kappaKernel n m x :=
  RefinedBMV.Phase5R3.kappaKernel_perm n m x e

theorem deltaKernel_perm (n m : ℕ) (x : Fin m → ℝ) (e : Equiv.Perm (Fin m)) :
    RefinedBMV.Phase5R3.Mirror.deltaKernel n m (x ∘ e) =
      RefinedBMV.Phase5R3.Mirror.deltaKernel n m x :=
  RefinedBMV.Phase5R3.deltaKernel_perm n m x e

open NormedSpace

example (d n m : ℕ) : RefinedBMV.ConjectureE d n m =
    (∀ A B : Mat d, A.PosSemidef → B.PosSemidef →
      (((A ^ ((n : ℝ) / m) * B) ^ m).trace).re ≤ (RefinedBMV.wordAvg n m A B).re) := rfl

example (d n m : ℕ) : RefinedBMV.ConjectureL d n m =
    (∀ α β : Mat d, α.IsHermitian → β.IsHermitian →
      (exp ((n : ℂ) • α + (m : ℂ) • β)).trace.re ≤
        (RefinedBMV.wordAvg n m (exp α) (exp β)).re) := rfl

theorem localBound_all_m (d n m : ℕ) (hm : 3 ≤ m) (hn : 1 ≤ n) :
    ∀ (A B K : Mat d) (c r : ℝ), A.PosDef → ∀ h : shape m B,
      centered m ((n : ℝ) • CFC.log A) K c r →
      Real.exp c * r^2 * energy m K B h.1 / (8 * m * ((m : ℝ)+1)) ≤
        (RefinedBMV.wordAvg n m A B).re - (((A ^ ((n : ℝ) / m) * B) ^ m).trace).re :=
  RefinedBMV.Phase5R3.localBound_all_m d n m hm hn

theorem localE_all_m (d n m : ℕ) (hm : 3 ≤ m) (hn : 1 ≤ n) :
    ∀ A B : Mat d, A.PosDef → B.PosSemidef → window m ((n : ℝ) • CFC.log A) →
      (((A ^ ((n : ℝ) / m) * B) ^ m).trace).re ≤ (RefinedBMV.wordAvg n m A B).re :=
  RefinedBMV.Phase5R3.localE_all_m d n m hm hn

theorem localL_all_m (d n m : ℕ) (hm : 3 ≤ m) (hn : 1 ≤ n) :
    ∀ α β : Mat d, α.IsHermitian → β.IsHermitian → window m ((n : ℝ) • α) →
      (exp ((n : ℂ) • α + (m : ℂ) • β)).trace.re ≤
        (RefinedBMV.wordAvg n m (exp α) (exp β)).re :=
  RefinedBMV.Phase5R3.localL_all_m d n m hm hn

theorem localC_all_m (d m : ℕ) (hm : 3 ≤ m) :
    ∀ (H B K : Mat d) (c r : ℝ), H.IsHermitian → ∀ h : shape m B,
      centered m H K c r →
      Real.exp c * r^2 * energy m K B h.1 / (8 * m * ((m : ℝ)+1)) ≤
        iteratedDeriv m (fun t : ℝ => (exp (H + t • B)).trace.re) 0 -
          (((exp ((m : ℝ)⁻¹ • H) * B) ^ m).trace).re :=
  RefinedBMV.Phase5R3.localC_all_m d m hm

theorem target_r3_all_m :
    ∀ d m : ℕ, 3 ≤ m → LocalC d m ∧
      ∀ n : ℕ, 1 ≤ n → LocalBound d n m ∧ LocalE d n m ∧ LocalL d n m :=
  RefinedBMV.Phase5R3.target_r3_all_m

theorem strict_finite {d n m : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n)
    (A B : Mat d) (hA : A.PosDef) (hB : shape m B)
    (hw : window m ((n : ℝ) • CFC.log A)) (hne : ¬ Commute ((n : ℝ) • CFC.log A) B) :
    (((A ^ ((n : ℝ) / m) * B) ^ m).trace).re < (RefinedBMV.wordAvg n m A B).re :=
  RefinedBMV.Phase5R3.strict_finite hm hn A B hA hB hw hne

theorem strict_continuum {d m : ℕ} (hm : 3 ≤ m)
    (H B : Mat d) (hH : H.IsHermitian) (hB : shape m B)
    (hw : window m H) (hne : ¬ Commute H B) :
    0 < iteratedDeriv m (fun t : ℝ => (exp (H + t • B)).trace.re) 0 -
      (((exp ((m : ℝ)⁻¹ • H) * B) ^ m).trace).re :=
  RefinedBMV.Phase5R3.strict_continuum hm H B hH hB hw hne

theorem trace_derivative {d : ℕ} (m : ℕ) (H B : Mat d) :
    iteratedDeriv m (fun t : ℝ => (exp (H + (t : ℂ) • B)).trace.re) 0 =
      ∑' k, (RefinedBMV.wordAvg k m H B).re / k.factorial :=
  RefinedBMV.Phase5R3.trace_derivative m H B

theorem zero_radius {d n m : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) (c : ℝ) (B : Mat d) :
    defect n m (exp ((n : ℝ)⁻¹ • c • (1 : Mat d))) B = 0 ∧
      continuousDefect m (c • (1 : Mat d)) B = 0 :=
  RefinedBMV.Phase5R3.zero_radius hm hn c B

end
end RefinedBMV.Phase5R3.Spec
