module

public import FormalChemResearch.UniversalIonization.Spectral.RealSecondPeriodMain
public import FormalChemResearch.UniversalIonization.SecondPeriod.Beryllium

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open RealHamiltonian SecondPeriod SecondPeriod.Beryllium
open BeIonization.RiccatiData

attribute [local irreducible] screenedIndex E

theorem beryllium_occupation :
    OccupationBounds (screenedIndex (4:ℕ) (fun _ => 0)) (1/2) (mkRat (-2) 5)
      [mkRat (-102) 25, mkRat (-81) 100] [] := by
  refine ⟨?_, ?_, ?_⟩
  · exact s_bounds (by decide +kernel) (by decide +kernel)
      (certified (cert := atFour certS0) validS0)
      (certified (cert := atFour certS1) validS1)
      (certified (cert := atFour certS2) validS2)
  · exact ⟨by simp, certified (cert := atFour certP0) validP0, by simp, by simp⟩
  · intro ell hell
    exact higher_channels (cert := atFour certP0) validP0 rfl ell (by change 1 ≤ ell; omega)

theorem real_beryllium_ionization_bound_le_6 (N : ℕ) (hn : 7 ≤ N) :
    E 4 N = E 4 (N-1) ∧ ¬ HasEigenLeThreshold 4 N := by
  refine real_constant_screen_nonbinding (by decide) (by decide) 7 (by decide)
    Beryllium.trial (1/2) (-(289/20)) (mkRat (-2) 5) [mkRat (-102) 25,mkRat (-81) 100] [] (4/7)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) Beryllium.upper
    (by decide +kernel) beryllium_occupation ?_ (by norm_num [show mkRat (-2) 5 = -2/5 by decide +kernel]) ?_ N hn
  · intro n h x hd
    have he := BeIonization.HomogeneousBe7.constant_screen_ge_seven n h x hd
    norm_num at he ⊢
    exact he
  · norm_num [occupationLower, show mkRat (-2) 5 = -2/5 by decide +kernel,
      show mkRat (-102) 25 = -102/25 by decide +kernel, show mkRat (-81) 100 = -81/100 by decide +kernel]

end AtomicIonization.Unconditional
