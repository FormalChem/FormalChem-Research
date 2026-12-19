import Stage8N2Sharp.N2SharpExchange
import PerdewSunSchurPSD.M1AllDensityMaster

open PerdewSunSchurPSD MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace Stage8N2Sharp

def UnitDensity (f : Space → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ Integrable f ∧ (∫ x, f x) = 1 ∧ Integrable fun x => f x^(4/3:ℝ)

def densityMoment (f : Space → ℝ) := ∫ x, f x^(4/3:ℝ)
def hartreeEnergy (f : Space → ℝ) := coulombPair f f

def oneSet : Set ℝ := {r | ∃ f, UnitDensity f ∧ r = hartreeEnergy f / densityMoment f}

def twoSet : Set ℝ := {r | ∃ γ : FiniteRankRDM 2, γ.occ = (fun _ => 1) ∧
  (∀ i, MemLp (γ.φ i) 2 volume) ∧ (Integrable fun x => density γ x^(4/3:ℝ)) ∧
  r = exchangeMagnitude γ / densityMoment (density γ)}

def C1 : ℝ := sSup oneSet
def C2 : ℝ := sSup twoSet

theorem UnitDensity.pos {f : Space → ℝ} (h : UnitDensity f) : 0 < densityMoment f :=
  moment_pos _ h.1 (by rw [h.2.2.1]; norm_num) h.2.2.2

theorem UnitDensity.energy {f : Space → ℝ} (h : UnitDensity f) : HasCoulombEnergy f :=
  schur_hartree_of_moment _ h.1 h.2.1 h.2.2.2

theorem pairMoment_pos (γ : FiniteRankRDM 2) (ho : γ.occ = fun _ => 1)
    (hi : Integrable fun x => density γ x^(4/3:ℝ)) : 0 < densityMoment (density γ) := by
  refine moment_pos _ (density_nonneg γ) ?_ hi
  have he : density γ = fun x => orbitalDensity γ 0 x + orbitalDensity γ 1 x := by
    ext x
    simp [density,ho,Fin.sum_univ_two,orbitalDensity]
  rw [he,integral_add (orbitalDensity_integrable γ 0) (orbitalDensity_integrable γ 1)]
  norm_num [integral_orbitalDensity]

theorem two_bounded : BddAbove twoSet := by
  refine ⟨1267/1000,?_⟩
  rintro _ ⟨γ,ho,_,hi,rfl⟩
  exact (div_le_iff₀ (pairMoment_pos γ ho hi)).mpr
    (m1_scalar_explicit_all_density_bound_of_integrable γ hi)

def normalize (f : Space → ℝ) (x : Space) := (∫ y, f y)⁻¹ * f x

private theorem normalize_pow {f : Space → ℝ} (hn : ∀ x, 0 ≤ f x) (hm : 0 < ∫ x, f x) :
    (fun x => normalize f x^(4/3:ℝ)) = (fun x => ((∫ x, f x)⁻¹)^(4/3:ℝ)*f x^(4/3:ℝ)) := by
  funext x
  exact Real.mul_rpow (inv_nonneg.mpr hm.le) (hn x)

theorem normalize_unit {f : Space → ℝ} (hn : ∀ x, 0 ≤ f x) (hi : Integrable f)
    (hm : 0 < ∫ x, f x) (hI : Integrable fun x => f x^(4/3:ℝ)) : UnitDensity (normalize f) := by
  refine ⟨fun x => mul_nonneg (inv_nonneg.mpr hm.le) (hn x), hi.const_mul _,?_,?_⟩
  · unfold normalize
    rw [integral_const_mul,inv_mul_cancel₀ hm.ne']
  · rw [normalize_pow hn hm]
    exact hI.const_mul _

theorem normalize_moment {f : Space → ℝ} (hn : ∀ x, 0 ≤ f x) (hm : 0 < ∫ x, f x) :
    densityMoment (normalize f) = ((∫ x, f x)⁻¹)^(4/3:ℝ)*densityMoment f := by
  unfold densityMoment
  rw [normalize_pow hn hm,integral_const_mul]

theorem normalize_energy (f : Space → ℝ) :
    hartreeEnergy (normalize f) = ((∫ x, f x)⁻¹)^2*hartreeEnergy f := by
  unfold normalize hartreeEnergy coulombPair
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun z => by dsimp; ring

def pairRDM (ψ : Fin 2 → Space → ℂ) (hψ : ∀ i, MemLp (ψ i) 2 volume)
    (ho : ∀ i j, (∫ x, conj (ψ i x) * ψ j x) = if i = j then 1 else 0) : FiniteRankRDM 2 where
  occ := fun _ => 1
  occ_bounds := fun _ => ⟨zero_le_one,le_rfl⟩
  φ := ψ
  overlap_integrable i j := (hψ i).star.integrable_mul (hψ j)
  orthonormal := ho

end Stage8N2Sharp
