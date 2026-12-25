module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Overlap
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7RemoveGap
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7SectorIdentity

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom RealHamiltonian HeSpatial
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000

attribute [local irreducible] P₃ Q₃ occ occN pairH free3 reserve qZ E

private theorem removed_mass {η : TriH} (ha : alt η) :
    (∑ i, ‖v3 (Q₃ 2 i η)‖^2) =
      3 * ‖v3 η‖^2 - (‖v3 (occ 2 1 η)‖^2 + 2 * ‖v3 (occ 2 2 η)‖^2) := by
  have he (i : Fin 3) : ‖v3 (Q₃ 2 i η)‖^2 = ‖v3 η‖^2 - ‖v3 (P₃ 2 i η)‖^2 := by
    obtain ⟨_,hs,ho⟩ := tri_project 2 (by decide) i η
    have hm := congrArg (fun w => ‖v3 w‖^2) hs
    rw [v3_add,norm_add_sq (𝕜 := ℂ),ho,map_zero] at hm
    linarith only [hm]
  simp only [he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,occ_mass_proj 2 (by decide),(occ_mass_split 2 (by decide) ha).2]

/-- Relative to one occupied orbital, the empty sector gains 5/48 and the
doubly occupied sector loses 53/48. -/
private theorem sector_correction {φ : Wave} {u : H1} (h : CoreBound 2 u φ)
    {η : TriH} (hr : remOrth 2 u η) :
    reserve 2 η + (-(67/24 : ℝ) - E 2 2) * ‖v3 η‖^2 +
      5/48 * ‖v3 (occ 2 0 η)‖^2 - 53/48 * ‖v3 (occ 2 2 η)‖^2 ≤ qZ 2 η := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => remove_gap h hr i)
  rw [← Finset.mul_sum,removed_mass hr.1] at hs
  have he := remove_identity_Z 2 (by decide) η hr.1
  conv_rhs at he => rw [Fin.sum_univ_three]
  have h0 := free_sector_two hr.1 0
  have h1 := free_sector_two hr.1 1
  have h2 := free_sector_two hr.1 2
  norm_num [show (2:Fin 3).val = 2 from rfl] at he h0 h1 h2
  linarith only [hs,he,h0,h1,h2,(occ_mass_split 2 (by decide) hr.1).1]

theorem eta_reserve {φ : Wave} {u : H1} (h : CoreBound 2 u φ)
    (ht : heProjectedOccupancy φ < 19 / 400) {η : TriH} (hr : remOrth 2 u η) :
    reserve 2 η + (-(9269/3200 : ℝ) - E 2 2) * ‖v3 η‖^2 ≤ qZ 2 η := by
  linarith only [sector_correction h hr,eta_overlap_two h ht hr,sq_nonneg ‖v3 (occ 2 0 η)‖]

end
end AtomicIonization.Unconditional
