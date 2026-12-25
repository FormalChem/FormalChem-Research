module

public import FormalChemResearch.EnzymeCRNT.Conservation

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT
open Chemlib.Kinetics Chemlib.Kinetics.EquilibriumFromKinetics
open Chemlib.Biochemistry.HaldaneRelationReversibleKinetics
open FormalChem.Biochemistry.QSSA
open FormalChem.Kinetics.EnzymeInhibition (active_complex_eq)

-- Isolated module with no inhibitor and no product, at a stationary complex concentration.
theorem stationary_turnover (p : MMParams) {s e c : ℝ} (hs : 0 ≤ s)
    (ht : e + c = p.e0) (he : p.k1 * s * e = (p.km1 + p.k2) * c) :
    p.k2 * c = reversibleRate (microscopicVf p.k2 p.e0) (microscopicVr p.km1 p.e0)
      (microscopicKs p.k1 p.km1 p.k2) 1 s 0 := by
  have hk := p.hk1
  have hK := p.K_M_pos
  have hb : e * s = p.K_M * c := by
    unfold MMParams.K_M
    field_simp
    linear_combination he
  have h := active_complex_eq p (c := ⟨e,c,0,0⟩)
    ⟨by simpa using ht, hb, by simp, by simp⟩ hs le_rfl le_rfl
  change p.k2 * c = reversibleRate (p.k2*p.e0) _ p.K_M 1 s 0
  simp at h
  rw [h]
  simp [reversibleRate]
  field_simp

-- Only binding and release share opposite endpoints. A positive catalytic flux
-- prevents the binding pair from being in detailed balance at a steady complex.
theorem turnover_excludes_balance {m r : ℕ} [NeZero m] (σ : Assignment m r)
    (i : Fin m) (k : Fin (m*3) → RatePair) {x : Species m r → ℝ} (hx : IsPos x)
    {J : ℝ} (hj : 0 < J)
    (h : DetailedBalance.forwardFlux (cycleNetwork σ) k x (channel i 0) =
      DetailedBalance.reverseFlux (cycleNetwork σ) k x (channel i 0) + J) :
    Chemlib.Thermodynamics.ChemicalPotential.reactionQuotientNatRatio x
      (endpoint σ (i,1)) (endpoint σ (i,0)) ≠ equilibriumConstant (k (channel i 0)) := by
  intro e
  have he := (detailed_balance_iff_quotient (k (channel i 0))
    (endpoint σ (i,0)) (endpoint σ (i,1)) hx).mpr e
  unfold DetailedBalance.forwardFlux DetailedBalance.reverseFlux at h
  norm_num [source_eq,target_eq] at h
  linarith
