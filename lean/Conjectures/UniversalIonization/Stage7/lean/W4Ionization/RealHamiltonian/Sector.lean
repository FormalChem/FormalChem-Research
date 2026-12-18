import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Atom
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Forms
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Core.OAI.Analysis.CoulombIonization.FormDomain.LipschitzResidualBase
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Core.OAI.Analysis.CoulombIonization.Variational.DiffuseSeed
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Core.OAI.Analysis.CoulombRadii.SpectralTheory.SectorFormBottom
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Core.OAI.Analysis.CoulombRadii.Variational.PhysicalBridge

namespace W4Ionization.RealHamiltonian

open OAI OAI.CoulombAtom MeasureTheory
open scoped InnerProductSpace

attribute [local irreducible] H E energy formEnergy fermionGraph fermionGraphValue
  coulombFormOperator graphFormVector

theorem real_hvz_mono (Z N : ℕ) (_hN : 1 ≤ N) : E Z N ≤ E Z (N - 1) := by
  simp only [E_eq_variational]
  exact quantum_energy_antitone (Nat.cast_nonneg Z) (Nat.sub_le ..)

theorem inner_real_smul_self {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (u : X) (e : ℝ) : (⟪u, (e : ℂ) • u⟫_ℂ).re = e * ‖u‖ ^ 2 := by
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
  change ((e : ℂ) * (‖u‖ : ℂ) ^ 2).re = e * ‖u‖ ^ 2
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem eigenvalue_ge_E {Z N : ℕ} {e : ℝ} {u : fermionSpace N} (hu : u ≠ 0)
    (he : (u, (e : ℂ) • u) ∈ (H Z N).graph) : E Z N ≤ e := by
  obtain ⟨F, hv, hF⟩ := (H_graph Z N u ((e : ℂ) • u)).mp he
  have h := graphForm_lower (Nat.cast_nonneg Z) F
  rw [hF F, hv] at h
  have hl := h.trans_eq (inner_real_smul_self u e)
  exact (E_eq_variational Z N).le.trans (le_of_mul_le_mul_right hl (sq_pos_of_pos (norm_pos_iff.mpr hu)))

set_option maxHeartbeats 600000 in
private theorem graph_of_minimizer (Z N : ℕ) (ψ : FormVector N) (hd : FormAdmissible ψ)
    (hmin : formEnergy Z ψ = E Z N) :
    ∃ F : fermionGraph N, (∀ s, (graphFormVector F).value s =ᵐ[volume] ψ.value s) ∧
      ‖fermionGraphValue N F‖ ^ 2 = 1 ∧
      (fermionGraphValue N F, (E Z N : ℂ) • fermionGraphValue N F) ∈ (H Z N).graph := by
  let F := admissibleGraph ψ hd
  have hn := admissibleGraph_norm ψ hd
  have hF : formEnergy Z (graphFormVector F) = energy Z N :=
    (formEnergy_congr_ae Z _ ψ (graphFormVector_admissibleGraph_value ψ hd)
      (graphFormVector_admissibleGraph_gradient ψ hd)).trans (hmin.trans (E_eq_variational ..))
  refine ⟨F, graphFormVector_admissibleGraph_value ψ hd, hn,
    (H_graph Z N (fermionGraphValue N F) ((E Z N : ℂ) • fermionGraphValue N F)).mpr ⟨F, rfl, ?_⟩⟩
  intro G
  calc
    _ = (energy Z N : ℂ) * ⟪fermionGraphValue N G, fermionGraphValue N F⟫_ℂ :=
      quantum_ground_form_equation (Nat.cast_nonneg Z) F hn hF G
    _ = (E Z N : ℂ) * ⟪fermionGraphValue N G, fermionGraphValue N F⟫_ℂ :=
      congrArg (fun r : ℝ => (r : ℂ) * ⟪fermionGraphValue N G, fermionGraphValue N F⟫_ℂ)
        (E_eq_variational Z N).symm
    _ = _ := (inner_smul_right (fermionGraphValue N G) (fermionGraphValue N F) (E Z N : ℂ)).symm

theorem E_eq_sectorFormBottom (Z N : ℕ) (hZ : 1 ≤ Z) :
    (E Z N : EReal) = Coulomb.sectorFormBottom (Coulomb.atom Z hZ) N := by
  apply le_antisymm
  · apply le_sInf
    rintro e ⟨u, ha, hm, rfl⟩
    let ψ : FormVector N := ⟨NeutralAtom.fromH1Wave u, NeutralAtom.fromH1Gradient u⟩
    have hd : FormAdmissible ψ := (admissible_iff ψ).mpr
      ⟨NeutralAtom.fromH1_domain u ha, (NeutralAtom.fromH1_mass u).trans hm⟩
    apply EReal.coe_le_coe_iff.mpr
    rw [← NeutralAtom.fromH1_energy Z hZ u, E_eq_variational]
    exact (energy_le_form (Nat.cast_nonneg Z) hd).trans_eq (formEnergy_eq_neutral Z ψ hd)
  · by_contra! h
    obtain ⟨r, hr, hbot⟩ := EReal.exists_between_coe_real h
    have hδ := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr)
    obtain ⟨F, hn, he⟩ := quantum_sector_near_minimizer (Z : ℝ) N hδ
    rw [← E_eq_variational Z N, add_comm (E Z N), sub_add_cancel] at he
    let ψ := graphFormVector F
    have hd : FormAdmissible ψ := graphFormVector_admissible F hn
    obtain ⟨domain, hm⟩ := (admissible_iff ψ).mp hd
    let u := NeutralAtom.asH1 ψ.value ψ.gradient domain.2.1 domain.2.2.1 domain.2.2.2.1
    have hu : Coulomb.form (Coulomb.atom Z hZ) u = formEnergy Z ψ :=
      (NeutralAtom.asH1_energy Z hZ ..).trans (formEnergy_eq_neutral Z ψ hd).symm
    have hb : Coulomb.sectorFormBottom (Coulomb.atom Z hZ) N ≤ (formEnergy Z ψ : EReal) :=
      sInf_le ⟨u, NeutralAtom.asH1_antisymmetric domain,
        (NeutralAtom.asH1_mass ..).trans hm, congrArg _ hu.symm⟩
    exact (not_lt_of_ge (hbot.le.trans hb)) (EReal.coe_lt_coe_iff.mpr he)

theorem graph_of_sector_minimizer (Z N : ℕ) (hZ : 1 ≤ Z)
    (u : Coulomb.H1Vector N) (ha : Coulomb.Antisymmetric u) (hm : Coulomb.mass u = 1)
    (hmin : (Coulomb.form (Coulomb.atom Z hZ) u : EReal) =
      Coulomb.sectorFormBottom (Coulomb.atom Z hZ) N) :
    ∃ F : fermionGraph N,
      (∀ s, (graphFormVector F).value s =ᵐ[volume] NeutralAtom.fromH1Wave u s) ∧
      ‖fermionGraphValue N F‖ ^ 2 = 1 ∧
      (fermionGraphValue N F, (E Z N : ℂ) • fermionGraphValue N F) ∈ (H Z N).graph := by
  let ψ : FormVector N := ⟨NeutralAtom.fromH1Wave u, NeutralAtom.fromH1Gradient u⟩
  have hd : FormAdmissible ψ := (admissible_iff ψ).mpr
    ⟨NeutralAtom.fromH1_domain u ha, (NeutralAtom.fromH1_mass u).trans hm⟩
  have he : formEnergy Z ψ = E Z N := (formEnergy_eq_neutral Z ψ hd).trans
    ((NeutralAtom.fromH1_energy Z hZ u).trans
      (EReal.coe_eq_coe_iff.mp (hmin.trans (E_eq_sectorFormBottom Z N hZ).symm)))
  exact graph_of_minimizer Z N ψ hd he

end W4Ionization.RealHamiltonian
