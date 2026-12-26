module

public import FormalChemResearch.UniversalIonization.Hamiltonian.Hydrogenic
public import FormalChemResearch.UniversalIonization.Hamiltonian.Binding
public import FormalChemResearch.UniversalIonization.Hamiltonian.Lieb

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.RealHamiltonian

open OAI.CoulombAtom MeasureTheory
noncomputable section
set_option maxHeartbeats 800000

def singlet (s : Spins 2) : ℝ := ((s 1).val : ℝ) - (s 0).val

private lemma singlet_perm (p : Equiv.Perm (Fin 2)) (s : Spins 2) :
    singlet (s ∘ p) = (p.sign : ℤ) * singlet s := by
  have h : p 0 ≠ p 1 := p.injective.ne (by decide)
  have hp : p = 1 ∨ p = Equiv.swap 0 1 := by
    by_cases e : p 0 = 0
    · left
      ext i
      fin_cases i <;> simp <;> omega
    · right
      ext i
      fin_cases i <;> simp <;> omega
  rcases hp with rfl | rfl
  · simp
  · simp [singlet, Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide)]

/-- The relative Coulomb term is bounded using the first electron's
gradient alone. This gives a rational estimate without angular integration. -/
theorem real_helium_singlet_trial :
    ∃ (ψ : FormVector 2) (k : ℝ) (hd : FormAdmissible ψ), 0 < k ∧
      (∀ s x, ψ.value s x = ↑(k * (((s 1).val : ℝ) - (s 0).val) *
        Real.exp (-(3/2) * ∑ i, ‖x i‖))) ∧
      ‖fermionGraphValue 2 (admissibleGraph ψ hd)‖ ^ 2 = 1 ∧
      formEnergy 2 ψ ≤ -(9/4 : ℝ) := by
  obtain ⟨ψ, k, hd, hk, hv, hg, hn⟩ :=
    exponential_trial (b := 3/2) (by norm_num) singlet singlet_perm
      ⟨fun i => i, by norm_num [singlet]⟩
  let P : Configuration 2 →L[ℝ] Space :=
    (ContinuousLinearMap.proj (0 : Fin 2) : Configuration 2 →L[ℝ] Space) -
      (ContinuousLinearMap.proj (1 : Fin 2) : Configuration 2 →L[ℝ] Space)
  have hp (a : Fin 3) : P (direction 0 a) = EuclideanSpace.single a 1 := by
    simp [P, direction]
  have hu (s : Spins 2) :
      (∫ x, ‖ψ.value s x‖ ^ 2 / ‖x 0 - x 1‖) ≤
        3/2 * ∫ x, ‖ψ.value s x‖ ^ 2 := by
    have h := linear_coulomb_bound P (direction 0) hp (Z := 3/2) (by norm_num)
      (hd.1 s) (hd.2.1 s 0) (hd.2.2.1 s 0)
    rw [hg] at h
    simp only [P, sub_apply, ContinuousLinearMap.proj_apply] at h
    linarith
  have hm := hd.2.2.2.2.1
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun s _ => hu s)
  rw [← Finset.mul_sum, hm] at hsum
  refine ⟨ψ, k, hd, hk, hv, admissibleGraph_norm ψ hd, ?_⟩
  norm_num [formEnergy, Fin.sum_univ_two, hg, hn, Finset.sum_add_distrib,
    ← Finset.mul_sum, hm]
  linarith

theorem real_helium_singlet_upper : E 2 2 ≤ -(9/4 : ℝ) := by
  obtain ⟨ψ, _, hd, _, _, _, hu⟩ := real_helium_singlet_trial
  rw [E_eq_variational]
  exact (energy_le_form (Nat.cast_nonneg 2) hd).trans (by norm_num; exact hu)

theorem real_helium_neutral_binds : E 2 2 < E 2 1 := by
  rw [real_he_plus_energy]
  exact real_helium_singlet_upper.trans_lt (by norm_num)

theorem real_helium_ground_state_exists : HasEigenLeThreshold 2 2 :=
  real_eigen_of_lt_threshold 2 (by decide) 2 (by decide) real_helium_neutral_binds

theorem real_helium_ground_state_graph :
    ∃ u : fermionSpace 2, ‖u‖ ^ 2 = 1 ∧ (u, (E 2 2 : ℂ) • u) ∈ (H 2 2).graph := by
  obtain ⟨_, F, _, _, _, hn, hg, _⟩ :=
    strict_binding_ground_state 2 (by decide) 2 (by decide) real_helium_neutral_binds
  exact ⟨fermionGraphValue 2 F, hn, hg⟩

structure HeliumFoundation : Prop where
  hvz_mono : ∀ N : ℕ, 2 ≤ N → E 2 N ≤ E 2 (N - 1)
  eigen_of_lt_threshold : ∀ N : ℕ, 2 ≤ N → E 2 N < E 2 (N - 1) → HasEigenLeThreshold 2 N
  lieb_maximal_charge : ∀ N : ℕ, HasEigenLeThreshold 2 N → N ≤ 4
  hydrogenic : E 2 1 = -2
  singlet_upper : E 2 2 ≤ -(9/4 : ℝ)

theorem real_helium_foundation : HeliumFoundation where
  hvz_mono N h := real_hvz_mono 2 N (by omega)
  eigen_of_lt_threshold N h := real_eigen_of_lt_threshold 2 (by decide) N (by omega)
  lieb_maximal_charge N h := by
    by_contra! hn
    exact (real_lieb_bound 2 N (by decide) (by norm_num; omega)).2 h
  hydrogenic := real_he_plus_energy
  singlet_upper := real_helium_singlet_upper

end
end AtomicIonization.RealHamiltonian
