module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7RemoveCross
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7ExchangeForm
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7ContractCost
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Eta

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom RealHamiltonian HeSpatial
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000

attribute [local irreducible] qZ q3Z E h1Z Vcost Tφ Cpair Cnorm Ucost reserve

/-- The same test orbital controls both interaction channels and the contraction. -/
theorem tri_square (φ : Wave) (u : H1) (h : Good φ) (hu : Represents u φ)
    (η : TriH) (f : OrbH) (g : Orb) (hr : remOrth 2 u η)
    (hf : perpZ 2 (v1 f)) (hg : perpZ 2 g) (hw : wt g) :
    h1Z 2 f - Vcost (residualZ 2 φ) (v1 f) / 2 +
      4 * Tφ 2 φ * (⟪g,v1 f⟫_ℂ).re - Ucost 1 2 φ g +
      (-(9269/3200 : ℝ) - E 2 2) * ‖v3 η‖^2 ≤ qZ 2 (addUp u f + η) := by
  obtain ⟨v,hv⟩ := h.1.coreBound
  have hc : CoreBound 2 u φ := (represents_unique hv.2.2.2 hu) ▸ hv
  obtain ⟨r,he⟩ := kernel_regular hu (v1 f)
  have hx := remove_cross_two hc h.1 (f := f) hr hf hg hw
  rw [loss,Nat.cast_ofNat] at hx
  rw [qZ_add,exchange_form 2 (by decide) hc f r he,Nat.cast_ofNat]
  linarith only [hx,contract_cost φ h f r g he,eta_reserve hc h.2.1 hr]

end
end AtomicIonization.Unconditional
