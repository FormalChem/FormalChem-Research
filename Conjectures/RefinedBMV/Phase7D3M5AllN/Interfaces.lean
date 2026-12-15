import FrozenMirror

/-! # Track 5B R3 interfaces

Narrow-import restatement of the R3 (all-order `m ≥ 3` dimension-free local
refined BMV) interface from `phase5_design/PHASE5_DESIGN.md` §3.2, together with
the three prototype lemmas audited in `probes_5b/Interfaces.lean`.

The `energy` definition carries the precedence fix required by design review:
`(max |b i| |b j|) ^ (m - 2)`, *not* `max |b i| |b j| ^ (m - 2)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV.Phase5R3

open Matrix NormedSpace
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open RefinedBMV.Phase5R3.Mirror
noncomputable section

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
variable {d n m : ℕ}

def radius (m : ℕ) : ℝ :=
  1 / (559872 * 4^(m-2) * (m : ℝ)^2 * ((m : ℝ)^2 - 1))

def shape (m : ℕ) (B : Mat d) : Prop :=
  B.IsHermitian ∧ (Even m ∨ B.PosSemidef)

/-- The R3 energy functional. The exponent binds to the whole `max`, as the
design-review correction requires. -/
def energy (m : ℕ) (K B : Mat d) (h : B.IsHermitian) : ℝ :=
  let b := h.eigenvalues
  let X := Unitary.conjStarAlgAut ℂ _ (star h.eigenvectorUnitary) K
  ∑ i, ∑ j, ‖X i j‖^2 * (b j - b i)^2 * (max |b i| |b j|) ^ (m - 2)

def centered (m : ℕ) (H K : Mat d) (c r : ℝ) : Prop :=
  K.IsHermitian ∧ ‖K‖ ≤ 1 ∧ 0 ≤ r ∧ r ≤ radius m ∧ H = c • (1 : Mat d) + r • K

def window (m : ℕ) (H : Mat d) : Prop :=
  ∃ K c r, centered m H K c r

def defect (n m : ℕ) (A B : Mat d) : ℝ :=
  (wordAvg n m A B).re - (((A ^ ((n : ℝ) / m) * B) ^ m).trace).re

def coeff (m : ℕ) (H B : Mat d) : ℝ :=
  iteratedDeriv m (fun t : ℝ => (exp (H + t • B)).trace.re) 0

def continuousDefect (m : ℕ) (H B : Mat d) : ℝ :=
  coeff m H B - (((exp ((m : ℝ)⁻¹ • H) * B) ^ m).trace).re

def LocalBound (d n m : ℕ) : Prop :=
  ∀ (A B K : Mat d) (c r : ℝ), A.PosDef → ∀ h : shape m B,
    centered m ((n : ℝ) • CFC.log A) K c r →
    Real.exp c * r^2 * energy m K B h.1 / (8 * m * ((m : ℝ)+1)) ≤ defect n m A B

def LocalC (d m : ℕ) : Prop :=
  ∀ (H B K : Mat d) (c r : ℝ), H.IsHermitian → ∀ h : shape m B,
    centered m H K c r →
    Real.exp c * r^2 * energy m K B h.1 / (8 * m * ((m : ℝ)+1)) ≤ continuousDefect m H B

def LocalE (d n m : ℕ) : Prop :=
  ∀ A B : Mat d, A.PosDef → B.PosSemidef → window m ((n : ℝ) • CFC.log A) →
    (((A ^ ((n : ℝ) / m) * B) ^ m).trace).re ≤ (wordAvg n m A B).re

def LocalL (d n m : ℕ) : Prop :=
  ∀ α β : Mat d, α.IsHermitian → β.IsHermitian → window m ((n : ℝ) • α) →
    ((exp ((n : ℂ) • α + (m : ℂ) • β)).trace).re ≤
      (wordAvg n m (exp α) (exp β)).re

def TargetR3 : Prop :=
  ∀ d m : ℕ, 3 ≤ m → LocalC d m ∧
    ∀ n : ℕ, 1 ≤ n → LocalBound d n m ∧ LocalE d n m ∧ LocalL d n m

/-! ## Prototype lemmas on the corrected interfaces -/

theorem localE_of_bound (h : LocalBound d n m) : LocalE d n m := by
  rintro A B hA hB ⟨K,c,r,hc⟩
  have hb := h A B K c r hA ⟨hB.1, Or.inr hB⟩ hc
  apply sub_nonneg.mp
  refine le_trans ?_ hb
  have he : 0 ≤ energy m K B hB.1 := by
    unfold energy
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  positivity

end
end RefinedBMV.Phase5R3
