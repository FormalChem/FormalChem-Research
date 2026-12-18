import AllNCubicMasterGlue
import Phase4ASparse
import Phase4ABox

namespace RefinedBMV.AllNCubic
open Interior

-- Both lookups use the same zero extension outside their finite tables.
theorem phase4a_lcut_eq : phase4aLcut = phase4aBoxLcut := by
  have table : ∀ j : Fin 374, phase4aLcut (18 + j.val) = phase4aBoxLcut (18 + j.val) := by
    decide +kernel
  funext i
  by_cases hi : 18 ≤ i ∧ i < 392
  · simpa only [Nat.add_sub_of_le hi.1] using table ⟨i - 18, by omega⟩
  · rfl

theorem phase4a_kcut_eq : phase4aKcut = phase4aBoxKcut := by
  have table : ∀ j : Fin 48, phase4aKcut (5 + j.val) = phase4aBoxKcut (5 + j.val) := by
    decide +kernel
  funext i
  by_cases hi : 5 ≤ i ∧ i < 53
  · simpa only [Nat.add_sub_of_le hi.1] using table ⟨i - 5, by omega⟩
  · rfl

noncomputable def phase4aCertificate : InteriorTaylorCertificate 22 20 4 where
  count := phase4aCount
  term := phase4aTerm
  scale := fun _ _ _ => (5184 : ℝ)
  scale_pos := by intros; norm_num
  represents := phase4a_represents
  kmin := 18
  lmin := 5
  tmin := 31
  K₀ := 392
  L₀ := 53
  lcut := phase4aLcut
  kcut := phase4aKcut
  vanish := phase4a_vanish
  rectangle := phase4a_rectangle
  betaStrip := phase4a_betaStrip
  qStrip := phase4a_qStrip
  box := by
    intro e he K L hbox
    rw [phase4a_lcut_eq, phase4a_kcut_eq] at hbox
    exact phase4a_box_nonneg phase4aTerm phase4a_represents e he K L hbox

theorem refinedBMV_all_n_cubic_unconditional :
    ∀ (n : ℕ), 1 ≤ n → ∀ (d : ℕ),
      ConjectureE d n 3 ∧ ConjectureL d n 3 ∧ ConjectureL d 3 n :=
  all_n_of_taylor_certificate 22 20 4 (by decide) (fun n h1 h2 => by omega) phase4aCertificate

theorem conjectureE_all_n_allDim_cubic (n d : ℕ) (hn : 1 ≤ n) : ConjectureE d n 3 :=
  (refinedBMV_all_n_cubic_unconditional n hn d).1

theorem conjectureL_all_n_allDim_cubic (n d : ℕ) (hn : 1 ≤ n) : ConjectureL d n 3 :=
  (refinedBMV_all_n_cubic_unconditional n hn d).2.1

theorem conjectureL_all_m_allDim_cubic (m d : ℕ) (hm : 1 ≤ m) : ConjectureL d 3 m :=
  (refinedBMV_all_n_cubic_unconditional m hm d).2.2

end RefinedBMV.AllNCubic
