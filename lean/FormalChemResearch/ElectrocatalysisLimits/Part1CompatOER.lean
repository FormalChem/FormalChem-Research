module
/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Part I: exact compatibility of the general `m`-step Christiansen representation
with the four-step OER spanning-tree baseline.
-/

public import FormalChemResearch.ElectrocatalysisLimits.Common

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits

open Chemlib.Electrochemistry
open scoped BigOperators Fin.NatCast

noncomputable section

/-! ## §1. Four-step OER spanning-tree baseline -/

/-- Four-step OER spanning-tree weight deleting edges `i, i+1, i+2, i+3` in turn. -/
def oerTreeWeight (u v : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  u (i + 1) * u (i + 2) * u (i + 3) +
  v i * u (i + 2) * u (i + 3) +
  v i * v (i + 1) * u (i + 3) +
  v i * v (i + 1) * v (i + 2)

/-- Four-step OER spanning-tree denominator. -/
def oerDenom (u v : Fin 4 → ℝ) : ℝ := ∑ i, oerTreeWeight u v i

/-- Four-step OER net cycle flux. -/
def oerNetFlux (u v : Fin 4 → ℝ) : ℝ := ((∏ i, u i) - ∏ i, v i) / oerDenom u v

/-- Butler–Volmer parameters of the four-step OER cycle. -/
structure OERBVParams where
  a : Fin 4 → ℝ
  b : Fin 4 → ℝ
  α : Fin 4 → ℝ
  f : ℝ
  a_pos : ∀ i, 0 < a i
  b_pos : ∀ i, 0 < b i
  f_pos : 0 < f

/-- Four-step OER net flux with Butler–Volmer rates. -/
def oerNetFluxBV (p : OERBVParams) (η : ℝ) : ℝ :=
  oerNetFlux (fun i => bvForward (p.a i) (p.α i) p.f η)
    (fun i => bvReverse (p.b i) (p.α i) p.f η)

/-! ## §2. Compatibility theorems -/

theorem christiansenWeight_mul_prod_eq_oerTreeWeight {kp km : Fin 4 → ℝ}
    (hp : ∀ i, 0 < kp i) (j : Fin 4) :
    christiansenWeight kp km j * (∏ i, kp i) = oerTreeWeight kp km j := by
  unfold christiansenWeight oerTreeWeight
  rw [← Equiv.sum_comp (Equiv.addLeft j) (fun i => christiansenTerm kp km i j),
    ← Equiv.prod_comp (Equiv.addLeft j) kp]
  let pathProd (d : ℕ) : ℝ :=
    ∏ r : Fin d, km (j + (r.val : Fin 4)) / kp (j + (r.val : Fin 4))
  have hterm (d : Fin 4) :
      christiansenTerm kp km (j + d) j = (kp (j + d))⁻¹ * pathProd d.val := by
    unfold christiansenTerm pathProd
    rw [cyclicDist_add]
  simp only [Equiv.coe_addLeft, hterm, Fin.sum_univ_four, Fin.prod_univ_four, add_zero,
    Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
  simp only [pathProd, Fin.prod_univ_zero, Fin.prod_univ_one, Fin.prod_univ_two,
    Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero, mul_one]
  field_simp [(hp j).ne', (hp (j + 1)).ne', (hp (j + 2)).ne', (hp (j + 3)).ne']

/-- Theorem I.C3: Christiansen denominator equals the four-step OER denominator. -/
theorem christiansenDenom_mul_prod_eq_oerDenom {kp km : Fin 4 → ℝ}
    (hp : ∀ i, 0 < kp i) (_hm : ∀ i, 0 < km i) :
    christiansenDenom kp km * (∏ i, kp i) = oerDenom kp km := by
  unfold christiansenDenom oerDenom
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j _ => christiansenWeight_mul_prod_eq_oerTreeWeight hp j)

/-- Theorem I.C3: unicyclic net flux equals the four-step OER net flux. -/
theorem unicyclicNetFlux_eq_oerNetFlux {kp km : Fin 4 → ℝ}
    (hp : ∀ i, 0 < kp i) (hm : ∀ i, 0 < km i) :
    unicyclicNetFlux kp km = oerNetFlux kp km := by
  have hprod : (∏ i, kp i) ≠ 0 := (Finset.prod_pos (fun i _ => hp i)).ne'
  have hnum : 1 - (∏ i, km i / kp i) = ((∏ i, kp i) - ∏ i, km i) / ∏ i, kp i := by
    rw [Finset.prod_div_distrib, sub_div, div_self hprod]
  unfold unicyclicNetFlux oerNetFlux
  rw [hnum, div_div, mul_comm (∏ i, kp i),
    christiansenDenom_mul_prod_eq_oerDenom hp hm]

namespace UnicyclicECatParams

/-- Embed four-step parameters into the Butler–Volmer OER baseline. -/
def toOERBVParams (p : UnicyclicECatParams 4) : OERBVParams where
  a := p.k0Fwd
  b := p.k0Rev
  α := p.α
  f := p.f
  a_pos := p.k0Fwd_pos
  b_pos := p.k0Rev_pos
  f_pos := p.f_pos

/-- Theorem I.C3: the unicyclic flux of a unit-electron four-step mechanism agrees with
the OER Butler–Volmer flux. -/
theorem flux_eq_oerNetFluxBV (p : UnicyclicECatParams 4) (hn : ∀ i, p.n i = 1) (η : ℝ) :
    p.flux η = oerNetFluxBV p.toOERBVParams η := by
  rw [flux, unicyclicNetFlux_eq_oerNetFlux (p.kFwd_pos η) (p.kRev_pos η)]
  simp only [oerNetFluxBV, toOERBVParams]
  congr 1
  · funext i
    simp only [kFwd, hn, one_mul]
  · funext i
    simp only [kRev, hn, one_mul]

end UnicyclicECatParams

end

end FormalChemResearch.ElectrocatalysisLimits
