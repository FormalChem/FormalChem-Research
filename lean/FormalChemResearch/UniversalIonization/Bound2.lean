module

public import FormalChemResearch.UniversalIonization.Radial
public import FormalChemResearch.UniversalIonization.Data2

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace UniversalIonization.Certificate
open MeasureTheory

theorem checked2 : check data2 0 knots2 = true := by
  have h := join part2_0_ok (
    join part2_1_ok (
    join part2_2_ok (
    join part2_3_ok (
    join part2_4_ok (
    join part2_5_ok (
    join part2_6_ok (
    join part2_7_ok (
    join part2_8_ok (
    join part2_9_ok (
    join part2_10_ok (
    join part2_11_ok (
    join part2_12_ok (
    join part2_13_ok (
    join part2_14_ok (
    join part2_15_ok (
    (show check data2 (3/1) [] = true by decide +kernel)))))))))))))))))
  simpa only [knots2, List.append_assoc] using h

theorem valid2 : Valid data2 := by
  constructor <;> norm_num [data2, amplitude, moment]

theorem positive2 : ∀ p ∈ data2.modes, 0 ≤ p.1 := by
  norm_num [data2, List.mem_cons, forall_eq_or_imp]

theorem witness2 (u : ℝ) (hu : 0 ≤ u) : 0 ≤ witness data2 u :=
  check_sound valid2 checked2 le_rfl (by simpa using hu)

theorem kernel2 (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hi : ∀ t, Integrable (fun x => kernel data2 (t-x)) μ)
    (hj : Integrable (fun t => ∫ x, kernel data2 (t-x) ∂μ) μ) :
    0 ≤ ∫ t, ∫ x, kernel data2 (t-x) ∂μ ∂μ :=
  kernel_nonneg μ witness2 positive2 hi hj

theorem radial2 {ι : Type*} [Fintype ι] (r p : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hp : ∀ i, 0 ≤ p i) :
    data2.κ * (∑ i, p i) * (∑ i, p i*r i^2) ≤
      ∑ i, ∑ j, p i*p j*((r i^3+r j^3)/(2*max (r i) (r j)^1)) :=
  radial_bound r p hr hp positive2 valid2.k1 (k := 1) (by norm_num [data2]) witness2

end UniversalIonization.Certificate
