module

public import FormalChemResearch.PerdewSunFx.Family

public section
namespace FormalChemResearch.PerdewSunFx.Sub120

open MeasureTheory Set Envelope
open scoped ENNReal

structure Band where
  start : ℕ
  stop : ℕ
  height : ℤ

abbrev FilterRow := ℕ × List Band

@[expose] def data : List FilterRow := [
  (26274, [
    ⟨5,100,15⟩,
    ⟨6,100,9⟩,
    ⟨6,90,36⟩,
    ⟨6,81,67⟩,
    ⟨7,81,11⟩,
    ⟨7,72,108⟩,
    ⟨8,72,38⟩,
    ⟨8,64,9⟩,
    ⟨8,60,79⟩,
    ⟨9,60,115⟩,
    ⟨9,54,40⟩,
    ⟨10,54,58⟩,
    ⟨10,49,32⟩,
    ⟨10,45,66⟩,
    ⟨12,45,76⟩,
    ⟨12,42,41⟩,
    ⟨12,40,4⟩,
    ⟨12,36,60⟩,
    ⟨14,36,38⟩,
    ⟨14,32,42⟩,
    ⟨14,27,22⟩,
    ⟨15,27,13⟩,
    ⟨16,27,26⟩,
    ⟨16,24,14⟩,
    ⟨18,24,5⟩,
    ⟨3,5,-82⟩]),
  (12210, [
    ⟨8,14,43⟩,
    ⟨72,100,64⟩,
    ⟨8,12,17⟩,
    ⟨72,90,38⟩,
    ⟨9,12,14⟩,
    ⟨81,90,37⟩,
    ⟨5,8,-3⟩,
    ⟨14,72,-3⟩,
    ⟨5,7,-18⟩,
    ⟨16,72,-2⟩,
    ⟨18,72,-15⟩,
    ⟨20,72,-9⟩,
    ⟨21,72,-145⟩,
    ⟨24,64,-113⟩,
    ⟨27,64,-13⟩,
    ⟨30,64,-67⟩,
    ⟨32,64,-101⟩,
    ⟨36,64,-46⟩,
    ⟨36,60,-157⟩,
    ⟨36,54,-103⟩,
    ⟨40,54,-132⟩,
    ⟨42,54,-97⟩,
    ⟨42,45,-21⟩]),
  (22436, [
    ⟨5,100,15⟩,
    ⟨5,10,16⟩,
    ⟨12,90,3⟩,
    ⟨6,10,4⟩,
    ⟨14,90,2⟩,
    ⟨6,9,48⟩,
    ⟨14,72,14⟩,
    ⟨14,64,101⟩,
    ⟨14,60,2⟩,
    ⟨14,54,4⟩,
    ⟨15,54,75⟩,
    ⟨16,54,89⟩,
    ⟨16,49,60⟩,
    ⟨18,49,137⟩,
    ⟨18,45,81⟩,
    ⟨20,45,29⟩,
    ⟨20,42,108⟩,
    ⟨20,40,12⟩,
    ⟨21,40,77⟩,
    ⟨21,36,13⟩,
    ⟨24,36,185⟩,
    ⟨24,32,17⟩,
    ⟨3,5,-18⟩]),
  (15304, [
    ⟨5,8,18⟩,
    ⟨12,100,5⟩,
    ⟨6,8,12⟩,
    ⟨16,100,42⟩,
    ⟨18,100,19⟩,
    ⟨18,90,129⟩,
    ⟨20,90,47⟩,
    ⟨20,81,40⟩,
    ⟨21,81,79⟩,
    ⟨24,81,68⟩,
    ⟨27,81,4⟩,
    ⟨30,81,1⟩,
    ⟨30,32,4⟩,
    ⟨36,81,45⟩,
    ⟨40,81,70⟩,
    ⟨42,81,10⟩,
    ⟨42,72,15⟩,
    ⟨45,72,200⟩,
    ⟨49,72,88⟩,
    ⟨49,64,11⟩,
    ⟨54,64,93⟩,
    ⟨60,64,58⟩,
    ⟨8,12,-20⟩,
    ⟨9,12,-3⟩,
    ⟨9,10,-28⟩]),
  (16271, [
    ⟨7,14,1⟩,
    ⟨16,20,1⟩,
    ⟨8,14,54⟩,
    ⟨18,20,7⟩,
    ⟨8,12,11⟩,
    ⟨9,12,29⟩,
    ⟨5,7,-27⟩,
    ⟨14,16,-1⟩,
    ⟨20,100,-1⟩,
    ⟨15,16,-1⟩,
    ⟨21,100,-17⟩,
    ⟨24,100,-50⟩,
    ⟨24,90,-120⟩,
    ⟨27,90,-29⟩,
    ⟨27,81,-113⟩,
    ⟨27,72,-96⟩,
    ⟨27,64,-92⟩,
    ⟨30,64,-37⟩,
    ⟨30,60,-87⟩,
    ⟨30,54,-73⟩,
    ⟨32,54,-96⟩,
    ⟨32,49,-75⟩,
    ⟨36,49,-4⟩,
    ⟨36,45,-108⟩,
    ⟨36,42,-4⟩,
    ⟨36,40,-22⟩])]

theorem data_valid : data.length = 5 ∧
    (data.all fun r => r.2.all fun b => decide (3 ≤ b.start ∧ b.start < b.stop ∧ b.stop ≤ 100)) =
    true := by decide +kernel

noncomputable section

@[expose] def step : List Band → Window
  | [] => ⟨fun _ => 0, 0, measurable_const, rfl, by simp, integrable_zero _ _ _⟩
  | b :: bs =>
    let w := step bs
    let s := Ioc (b.start:ℝ) b.stop
    let f := s.indicator (fun _ => (b.height:ℝ))
    { f := fun x => f x + w.f x
      bound := |(b.height:ℝ)| + w.bound
      measurable := (measurable_const.indicator measurableSet_Ioc).add w.measurable
      zero := by simp [f,s,w.zero]
      bounded := fun x => (abs_add_le _ _).trans (add_le_add
        (by by_cases h : x ∈ s <;> simp [f,h]) (w.bounded x))
      integrable := Integrable.add ((integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const measure_Ioc_lt_top.ne)) w.integrable }

@[expose] def G := superpose (fun r : FilterRow => step r.2) Prod.fst (2^33) data

theorem correction_positive : PositiveCorrection price G :=
  superpose_positive _ _ _ _ (by unfold price; positivity)

theorem correction_symmetric (x y : ℝ) : G x y = G y x :=
  superpose_symm _ _ _ _ x y

theorem exchange_of_control_inequality
    (h : ∀ x y, 0 < x → x ≤ y → x^3*y^3*(1 - x - y + G y x) ≤
      x^6*curve (0,657925) knots x + y^6*curve (0,657925) knots y) :
    ExchangeBound (ENNReal.ofReal coefficient) :=
  exchange_of_chart G correction_symmetric correction_positive h

end
end FormalChemResearch.PerdewSunFx.Sub120
