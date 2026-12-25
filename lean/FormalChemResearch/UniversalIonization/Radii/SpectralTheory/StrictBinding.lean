module

public import Mathlib
public import FormalChemResearch.UniversalIonization.Radii.FormDomain.H1EnergyLimit
public import FormalChemResearch.UniversalIonization.Radii.SpectralTheory.BindingCut

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/- Selected declarations from openai/math @ 231fff3d84657fd4e36282e32c099d048bbe6b68, lean/OAI/Analysis/CoulombRadii/SpectralTheory/StrictBinding.lean (Apache-2.0). Imports narrowed. -/




namespace OAI

section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
namespace Coulomb
lemma binding_cost_tendsto (n Z:ℕ) :
    Tendsto (fun j:ℕ => 3*(n:ℝ)*(radialCutCoefficient/((j:ℝ)+1))^2+(n:ℝ)*((Z:ℝ)/((j:ℝ)+1))) atTop (𝓝 0) := by
  have h:=tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
  simpa only [mul_zero,zero_pow (by decide : 2≠0),zero_add,mul_one_div] using
    ((h.const_mul radialCutCoefficient).pow 2 |>.const_mul (3*(n:ℝ))).add ((h.const_mul (Z:ℝ)).const_mul (n:ℝ))

lemma strictly_bound_sequence_tight (Z:ℕ) (hZ:1 ≤ Z) {n:ℕ} (hn:0<n)
    (u:ℕ → H1Vector n) (ha:∀ k,Antisymmetric (u k)) (hm:∀ k,mass (u k)=1)
    (E P:ℝ) (hE:(E:EReal) ≤ sectorFormBottom (atom Z hZ) n)
    (hP:(P:EReal) ≤ sectorFormBottom (atom Z hZ) (n-1)) (hgap:E<P)
    (hlim:Tendsto (fun k => form (atom Z hZ) (u k)) atTop (𝓝 E)) :
    ∀ ε:ℝ,0<ε → ∃ A:Set (Configuration n),∃ hA:MeasurableSet A,volume A≠(⊤:ℝ≥0∞) ∧
      ∀ᶠ k in atTop,∀ s,‖cutL2 Aᶜ hA.compl ((u k).valueL2 s)‖≤ε := by
  intro ε hε
  have hh:0<(P-E)*ε^2/2 := by positivity
  obtain ⟨j,hj⟩:=((binding_cost_tendsto n Z).eventually (gt_mem_nhds hh)).exists
  let r:ℝ:=(j:ℝ)+1
  have hr:0<r := by dsimp [r]; positivity
  refine ⟨configurationBox n r,configurationBox_measurable n r,configurationBox_finite n hr,?_⟩
  filter_upwards [hlim.eventually (gt_mem_nhds (show E<E+(P-E)*ε^2/2 by linarith))] with k hk s
  have H:=binding_loss_bound Z hZ hn (u k) (ha k) hr E P hE hP
  rw [hm k,mul_one,mul_one] at H
  have hc:=binding_loss_controls_cut (u k) hr s
  have hdiff:mass (u k)-mass (bindingLocalized (u k) hr (fun _ => 1)) ≤ ε^2 := by
    rw [hm k]
    dsimp [r] at H
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) hε.le).mp (hc.trans hdiff)

lemma atom_strict_binding_attained (Z:ℕ) (hZ:1 ≤ Z) {n:ℕ} (hn:0<n)
    (hstrict:sectorFormBottom (atom Z hZ) n < sectorFormBottom (atom Z hZ) (n-1)) :
    ∃ u:H1Vector n,Antisymmetric u ∧ mass u=1 ∧
      (form (atom Z hZ) u:EReal)=sectorFormBottom (atom Z hZ) n := by
  let E:ℝ:=(sectorFormBottom (atom Z hZ) n).toReal
  let P:ℝ:=(sectorFormBottom (atom Z hZ) (n-1)).toReal
  have hE:(E:EReal)=sectorFormBottom (atom Z hZ) n:=atom_sectorFormBottom_real Z hZ n
  have hP:(P:EReal)=sectorFormBottom (atom Z hZ) (n-1):=atom_sectorFormBottom_real Z hZ (n-1)
  have hgap:E<P := EReal.coe_lt_coe_iff.mp (by rwa [hE,hP])
  obtain ⟨u,ha,hm,hk,hlim⟩:=atom_minimizing_sequence Z hZ n E hE
  obtain ⟨v,hvm,hvk,φ,hφ,hv,hw⟩:=h1_bounded_tight_compact u _ hm hk
    (strictly_bound_sequence_tight Z hZ hn u ha hm E P hE.le hP.le hgap hlim)
  have hva:Antisymmetric v := antisymmetric_strong_limit (fun k => u (φ k)) v (fun k => ha (φ k)) hv
  have hupper:=form_strong_weak_limit_le (atom Z hZ) (fun k => u (φ k)) v hv hw _ (fun k => hk (φ k)) E (hlim.comp hφ.tendsto_atTop)
  have hlower:=atom_normalized_form_ge_bottom Z hZ v hva hvm E hE.le
  refine ⟨v,hva,hvm,?_⟩
  rw [le_antisymm hupper hlower,hE]
end Coulomb
end

end
section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators Classical ContDiff
noncomputable section
namespace NeutralAtom
end NeutralAtom
end

end

end OAI
