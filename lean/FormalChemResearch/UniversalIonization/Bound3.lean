module

public import FormalChemResearch.UniversalIonization.Radial
public import FormalChemResearch.UniversalIonization.Data3

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace UniversalIonization.Certificate
open MeasureTheory

theorem checked3 : check data3 0 knots3 = true := by
  have h := join part3_0_ok (
    join part3_1_ok (
    join part3_2_ok (
    join part3_3_ok (
    join part3_4_ok (
    join part3_5_ok (
    join part3_6_ok (
    join part3_7_ok (
    join part3_8_ok (
    join part3_9_ok (
    join part3_10_ok (
    join part3_11_ok (
    join part3_12_ok (
    join part3_13_ok (
    join part3_14_ok (
    join part3_15_ok (
    join part3_16_ok (
    join part3_17_ok (
    join part3_18_ok (
    (show check data3 (3/1) [] = true by decide +kernel))))))))))))))))))))
  simpa only [knots3, List.append_assoc] using h

theorem valid3 : Valid data3 := by
  constructor <;> norm_num [data3, amplitude, moment]

theorem positive3 : ∀ p ∈ data3.modes, 0 ≤ p.1 := by
  norm_num [data3, List.mem_cons, forall_eq_or_imp]

theorem witness3 (u : ℝ) (hu : 0 ≤ u) : 0 ≤ witness data3 u :=
  check_sound valid3 checked3 le_rfl (by simpa using hu)

theorem kernel3 (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hi : ∀ t, Integrable (fun x => kernel data3 (t-x)) μ)
    (hj : Integrable (fun t => ∫ x, kernel data3 (t-x) ∂μ) μ) :
    0 ≤ ∫ t, ∫ x, kernel data3 (t-x) ∂μ ∂μ :=
  kernel_nonneg μ witness3 positive3 hi hj

theorem radial3 {ι : Type*} [Fintype ι] (r p : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hp : ∀ i, 0 ≤ p i) :
    data3.κ * (∑ i, p i) * (∑ i, p i*r i^2) ≤
      ∑ i, ∑ j, p i*p j*((r i^4+r j^4)/(2*max (r i) (r j)^2)) :=
  radial_bound r p hr hp positive3 valid3.k1 (k := 2) (by norm_num [data3]) witness3

end UniversalIonization.Certificate
