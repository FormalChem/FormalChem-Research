module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7TriForm

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 750000

def orderSpin (s : Spins 3) : Equiv.Perm (Fin 3) :=
  if s 0 = s 1 then 1 else if s 0 = s 2 then Equiv.swap 1 2 else Equiv.swap 0 2

theorem orderSpin_like (s : Spins 3) :
    (s ∘ (orderSpin s).symm) 0 = (s ∘ (orderSpin s).symm) 1 := by
  unfold orderSpin
  split_ifs with h k
  · exact h
  · simpa [show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide] using k
  · have ht : s 2 = s 1 := by omega
    simpa [show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide] using ht

def ordered (s : Spins 3) : TriH → TriH := triPerm (orderSpin s)

theorem ordered_alt (F : fermionGraph 3) (s : Spins 3) : alt (ordered s (F.val s)) := by
  let π := orderSpin s
  let t := s ∘ π.symm
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have he : t ∘ τ = t := by
    have ht : t 0 = t 1 := orderSpin_like s
    funext i
    fin_cases i <;> simp [τ,ht, show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide]
  have ha := (graphFormVector_sobolev F).2.2.2
  have ht := ha τ t
  rw [he, show Equiv.Perm.sign τ = -1 from Equiv.Perm.sign_swap (by decide)] at ht
  have hp := ha π t
  rw [show t ∘ π = s by funext i; simp [t]] at hp
  let c := ((Equiv.Perm.sign π : ℤ) : ℂ)
  have hv : ∀ᵐ x, v3 (ordered s (F.val s)) x = c * v3 (F.val t) x := by
    filter_upwards [triPerm_ae π (F.val s),hp] with x hx hy
    exact hx.trans hy
  filter_upwards [hv, (permuteConfiguration_preserving τ).quasiMeasurePreserving.ae hv,ht]
    with x hx hy hz
  rw [permuteConfiguration_apply] at hy
  change v3 (F.val t) (x ∘ τ) = ((((-1 : ℤˣ) : ℤ) : ℂ) * v3 (F.val t) x) at hz
  change v3 (ordered s (F.val s)) (x ∘ τ) = _
  rw [hy,hx,hz]
  simp

theorem spin_components (Z : ℕ) (F : fermionGraph 3) :
    (∀ s, alt (ordered s (F.val s))) ∧
    (∑ s, qZ Z (ordered s (F.val s))) =
      formEnergy (Z : ℝ) (graphFormVector F) - E Z 2 * ‖fermionGraphValue 3 F‖^2 ∧
    (∑ s, ‖v3 (ordered s (F.val s))‖^2) = ‖fermionGraphValue 3 F‖^2 := by
  have hm : (∑ s, ‖v3 (F.val s)‖^2) = ‖fermionGraphValue 3 F‖^2 :=
    (graphValue_norm_sq F).symm
  refine ⟨ordered_alt F, ?_, by simp only [ordered,triPerm_norm,hm]⟩
  have hd (s i a) : ‖triGrad i a (F.val s)‖^2 = ∫ x,
      ‖(graphFormVector F).gradient s i a x‖^2 := lp_norm_sq _
  simp only [ordered, triPerm_qZ]
  simp only [qZ_eq, triNuc_sq, triPair_sq, hd, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, hm]
  rfl

theorem spin_shift_lower (Z : ℕ) (b : ℝ)
    (h : ∀ u : TriH, alt u → b * ‖v3 u‖ ^ 2 ≤ qZ Z u) (F : fermionGraph 3) :
    (E Z 2 + b) * ‖fermionGraphValue 3 F‖ ^ 2 ≤ formEnergy (Z : ℝ) (graphFormVector F) := by
  obtain ⟨ha,he,hm⟩ := spin_components Z F
  have hl := Finset.sum_le_sum (s := Finset.univ) fun s _ => h _ (ha s)
  rw [← Finset.mul_sum, hm, he] at hl
  rw [add_mul,add_comm]
  exact le_sub_iff_add_le.mp hl

end
end AtomicIonization.Unconditional
