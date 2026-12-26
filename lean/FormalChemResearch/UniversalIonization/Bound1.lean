module

public import FormalChemResearch.UniversalIonization.Radial
public import FormalChemResearch.UniversalIonization.Data1

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace UniversalIonization.Certificate
open MeasureTheory

theorem valid1 : Valid data1 := by
  constructor <;> norm_num [data1, amplitude, moment]

theorem positive1 : ∀ p ∈ data1.modes, 0 ≤ p.1 := by
  norm_num [data1, List.mem_cons, forall_eq_or_imp]

theorem witness1 (u : ℝ) (hu : 0 ≤ u) : 0 ≤ witness data1 u :=
  check_sound valid1 checked1 le_rfl (by simpa using hu)

theorem kernel1 (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hi : ∀ t, Integrable (fun x => kernel data1 (t-x)) μ)
    (hj : Integrable (fun t => ∫ x, kernel data1 (t-x) ∂μ) μ) :
    0 ≤ ∫ t, ∫ x, kernel data1 (t-x) ∂μ ∂μ :=
  kernel_nonneg μ witness1 positive1 hi hj

theorem radial1 {ι : Type*} [Fintype ι] (r p : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hp : ∀ i, 0 ≤ p i) :
    data1.κ * (∑ i, p i) * (∑ i, p i*r i^2) ≤
      ∑ i, ∑ j, p i*p j*((r i^3+r j^3)/(2*max (r i) (r j)^1)) :=
  radial_bound r p hr hp positive1 valid1.k1 (k := 1) (by norm_num [data1]) witness1

end UniversalIonization.Certificate
