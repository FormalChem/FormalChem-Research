import Phase4AHorner
import Phase4AMassSound
import Phase4APackedSound

namespace RefinedBMV.AllNCubic.Interior.Phase4AHorner
open MvPolynomial Phase4AKronecker

noncomputable def poly (t : Phase4AHorner) : Poly := t.eval X

theorem mass_poly (t : Phase4AHorner) : mass t.poly ≤ (t.weight:ℤ) := by
  induction t with
  | constant c =>
    change mass (C c : Poly) ≤ _
    simpa [weight] using (mass_monomial (0 : Fin 5 →₀ Nat) c).le
  | shift j n lo hi hl hh =>
    change mass (lo.poly+X j^n*hi.poly) ≤ _
    have hx : mass (X j^n : Poly) = 1 := by
      rw [X_pow_eq_monomial]
      simpa using mass_monomial (Finsupp.single j n) (1:ℤ)
    calc
      _ ≤ mass lo.poly + mass (X j^n*hi.poly) := mass_add_le _ _
      _ ≤ mass lo.poly + mass (X j^n:Poly)*mass hi.poly := add_le_add le_rfl (mass_mul_le ..)
      _ ≤ _ := by simpa [weight,hx] using add_le_add hl hh

theorem degree_poly (t : Phase4AHorner) (i : Fin 5) : t.poly.degreeOf i ≤ t.extent i := by
  induction t with
  | constant c =>
    change degreeOf i (C c : Poly) ≤ 0
    rw [degreeOf_C]
  | shift j n lo hi hl hh =>
    change (lo.poly+X j^n*hi.poly).degreeOf i ≤ max _ _
    apply (degreeOf_add_le ..).trans
    apply max_le_max hl
    apply (degreeOf_mul_le ..).trans
    have h := degreeOf_pow_le i (X j : Poly) n
    by_cases eq : i=j
    · subst j; simp [degreeOf_X] at h ⊢; omega
    · simp [degreeOf_X,eq,Ne.symm eq] at h ⊢; omega

end RefinedBMV.AllNCubic.Interior.Phase4AHorner
