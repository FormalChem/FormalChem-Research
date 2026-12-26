module

public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5Interpolation
public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5BartaForm
public import FormalChemResearch.UniversalIonization.LithiumDianion.LiGe6
public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5Riccati

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.LithiumDianion

theorem li5_radial_segment_screen (cert : RiccatiCert) (hc : RiccatiCertValid cert)
    (l u : ℚ × ℚ) (hp : (l,u) ∈ riccatiSegments cert) (h0 : 0 ≤ l.1) (hlu : l.1 < u.1)
    (r : ℝ) (hl : (l.1:ℝ) ≤ r) (hu : r ≤ u.1) :
    li5Screen r = (li5ScreenRat l.1:ℝ) +
      ((li5ScreenRat u.1:ℝ)-(li5ScreenRat l.1:ℝ))/((u.1:ℝ)-l.1)*(r-l.1) :=
  li5Screen_segment_eq l.1 u.1 h0 hlu (hc.2.1 _ hp).1 r hl hu

theorem li5_radial_tail_screen (cert : RiccatiCert) (hc : RiccatiCertValid cert)
    (r : ℝ) (hr : (endRadius cert:ℝ) ≤ r) :
    (li5ScreenRat (endRadius cert):ℝ) ≤ li5Screen r := by
  have he : (11/2:ℚ) ≤ endRadius cert := hc.1.2.2.2.2.1
  rw [li5Screen_cast]
  have hh := (Rat.cast_le (K := ℝ)).mpr he
  push_cast at hh
  exact li5Screen_tail_mono hh hr

/-- Analytic interface for the spin-1/2 lithium atom. Standard HVZ, Pauli,
    and unscreened Sturm comparisons are inherited from the constant-screen model.
    The Li⁻ variational bound and the two exterior localization gaps are separate
    numerical inputs. The removal inequality uses the screened scalar form and
    the remaining angular kinetic energy with θ=1/2 at fixed ordered radii. -/
structure LithiumSpectralModel extends LiGe6Model where
  eigen_of_strict : ∀ N, 2 ≤ N → E N < E (N-1) → HasEigenLeThreshold N
  li_anion_upper : E 4 ≤ -374851/50000
  /-- Bottom of the exterior Dirichlet problem where the j-th ordered radius exceeds b. -/
  exterior : ℕ → ℝ → ℝ
  /-- Regional localization and IMS estimates at the two selected radii. -/
  exterior_gap : ∀ i, (-374851/50000 : ℝ) + li5D i ≤ exterior (i.val+1) (li5B i)
  screenedIndex : ℚ → ℝ → ENat
  screened_sturm : ∀ c : RiccatiCert, RiccatiCertValid c →
    screenedIndex c.ell c.tau ≤ (c.cuts.length : ENat)
  weighted_removal : ∀ U G s0 s1 s2 p ell : ℚ,
    E 4 ≤ U → (∀ i, (U:ℝ) + li5D i ≤ exterior (i.val+1) (li5B i)) →
    (0 ≤ ell ∧ ell*(ell+1) ≤ 2*(1-li5Theta)) →
    s0 ≤ s1 → s1 ≤ min s2 p →
    screenedIndex 0 s0 ≤ 0 → screenedIndex 0 s1 ≤ 1 →
    screenedIndex 0 s2 ≤ 2 → screenedIndex ell p ≤ 0 →
    (∀ r : Index → ℝ, Monotone r → (∀ i, 0 ≤ r i) → AngularFibreBound r G) →
    HasEigenLeThreshold 5 → (2*s0+2*s1+min s2 p+G:ℚ) ≤ li5Beta*U

instance : Coe LithiumSpectralModel LiGe6Model := ⟨LithiumSpectralModel.toLiGe6Model⟩

/-- A consistency witness for the interface. It has a strict energy drop at one
    electron and a threshold eigenstate there. Physical realization of the
    analytic inputs is separate from inhabitation of the abstract interface. -/
theorem LithiumSpectralModel.nonempty_witness : Nonempty LithiumSpectralModel := by
  let E : ℕ → ℝ := fun n => if n=0 then 0 else -8
  refine ⟨{ E := E, HasEigenLeThreshold := (· = 1),
            radialNegIndex := fun _ _ _ => 0, screenedExteriorEnergy := fun _ _ _ _ => 0,
            hvz_mono := ?_, rayleigh_ritz_1s2_2s2_2p := ?_, radial_index_mono_ell := ?_,
            riccati_supersolution := ?_, quadratic_removal_constant_screen := ?_,
            quadratic_removal_empty_core_moment := ?_, fluorine_exterior_pauli := ?_,
            rayleigh_ritz_lithium := ?_, eigen_of_strict := ?_, li_anion_upper := ?_,
            exterior := fun _ _ => 0, exterior_gap := ?_, screenedIndex := fun _ _ => 0,
            screened_sturm := ?_, weighted_removal := ?_ }⟩
  · intro n hn; simp [E, show n ≠ 0 by omega, show n-1 ≠ 0 by omega]
  · intro _ h; omega
  · intros; exact le_rfl
  · intros; exact bot_le
  · intro n _ _ _ _ _ _ hn; intros
    simp [E, show n ≠ 0 by omega, show n-1 ≠ 0 by omega]; omega
  · intro n _ _ _ _ _ _ _ _ _ _ _ hn; intros
    simp [E, show n ≠ 0 by omega, show n-1 ≠ 0 by omega]; omega
  · intro h; omega
  · change (-8:ℝ) ≤ liTrialEnergy
    exact_mod_cast (show (-8:ℚ) ≤ liTrialEnergy by rw [li_trial_energy_exact]; norm_num)
  · intro n hn; simp [E, show n ≠ 0 by omega, show n-1 ≠ 0 by omega]
  · norm_num [E]
  · intro i; fin_cases i <;> norm_num [li5D]
  · intros; exact bot_le
  · intros; contradiction

end AtomicIonization.LithiumDianion
