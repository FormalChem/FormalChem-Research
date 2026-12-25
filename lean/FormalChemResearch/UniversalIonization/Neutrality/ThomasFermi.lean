module

public import FormalChem.QuantumChemistry.ThomasFermi.Energy
public import FormalChemResearch.UniversalIonization.Neutrality.Bridge

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Screening.Coherent
open MeasureTheory Universal OAI.CoulombAtom RealHamiltonian SublinearCoulomb
open scoped Real
noncomputable section
set_option maxHeartbeats 1200000

def phi (Z : ℕ) (ρ : Position → ℝ) (x : Position) :=
  (Z:ℝ)/‖x‖ - potential (fromDensity ρ) x
def kineticTF (ρ : Position → ℝ) := tfKinetic * ∫ x, ρ x ^ ((5:ℝ)/3)
def attractionTF (Z : ℕ) (ρ : Position → ℝ) := (Z:ℝ) * ∫ x, ρ x / ‖x‖
def directTF (ρ : Position → ℝ) := cross (fromDensity ρ) (fromDensity ρ) / 2
def phaseIntegral (Z : ℕ) (ρ : Position → ℝ) :=
  ∫ x, (phi Z ρ x)^2 * √(phi Z ρ x)

variable {Z : ℕ} {ρ : Position → ℝ}

theorem kineticTF_eq : kineticTF ρ = FormalChem.QuantumChemistry.ThomasFermi.kinetic ρ := rfl

theorem attractionTF_eq :
    -attractionTF Z ρ = FormalChem.QuantumChemistry.CoordinateScaling.nuclear Z ρ := by
  unfold attractionTF FormalChem.QuantumChemistry.CoordinateScaling.nuclear
    FormalChem.QuantumChemistry.CoordinateScaling.external
  rw [← integral_const_mul, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem tf_point {v q : ℝ} (he : q = tfDensity * v * √v) :
    0 ≤ q ∧ 5/3*tfKinetic*q^((5:ℝ)/3) = q*v := by
  rcases le_or_gt v 0 with h|h
  · rw [Real.sqrt_eq_zero_of_nonpos h,mul_zero] at he
    simp [he,Real.zero_rpow (by norm_num : (5:ℝ)/3 ≠ 0)]
  have hp : 0 < q := by rw [he]; unfold tfDensity; positivity
  have hq : q^2 = 8/(9*Real.pi^4)*v^3 := by
    rw [he,tfDensity,mul_pow,mul_pow,Real.sq_sqrt h.le,div_pow,mul_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  refine ⟨hp.le,?_⟩
  unfold tfKinetic
  apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
  simp only [mul_pow,← Real.rpow_mul_natCast (by positivity : 0 ≤ 3*Real.pi^2),
    ← Real.rpow_mul_natCast hp.le]
  norm_num
  rw [show q^5 = q^3*q^2 by ring,hq]
  field_simp
  ring

theorem density_cap (he : ∀ x, ρ x = tfDensity * phi Z ρ x * √(phi Z ρ x)) :
    (∀ y, 0 ≤ ρ y) ∧ ∀ᵐ y ∂volume, ρ y ≤ tfDensity * (Z/‖y‖) * √(Z/‖y‖) := by
  refine ⟨fun y => (tf_point (he y)).1,ae_of_all _ fun y => ?_⟩
  rw [he y]
  rcases le_or_gt (phi Z ρ y) 0 with h|h
  · rw [Real.sqrt_eq_zero_of_nonpos h,mul_zero]
    unfold tfDensity
    positivity
  have hh : phi Z ρ y ≤ Z/‖y‖ := sub_le_self _ (potential_nonneg _ _)
  unfold tfDensity
  gcongr

theorem direct_identity (ha : TFAdmissible Z ρ) (hp : ∀ y, 0 ≤ ρ y) :
    tfFunctional Z ρ = kineticTF ρ - attractionTF Z ρ + directTF ρ := by
  unfold tfFunctional kineticTF attractionTF directTF cross
  rw [(fromDensity_pair ha.2.1 hp (fun p => 1/‖p.1-p.2‖)).2]
  simp only [mul_one_div,directIntegrand]
  ring

-- No virial or Euler equations are extracted from mere admissibility.
-- The local equation yields Euler and the phase integral. The scaling
-- identity is the only global variational relation used here.
theorem tf_virial (ha : TFAdmissible Z ρ)
    (hr : radialize (fromDensity ρ) = fromDensity ρ)
    (he : ∀ x, ρ x = tfDensity * phi Z ρ x * √(phi Z ρ x))
    (hv : 2 * kineticTF ρ = attractionTF Z ρ - directTF ρ) :
    Virial (kineticTF ρ) (attractionTF Z ρ) (directTF ρ)
      (∫ y, ρ y * phi Z ρ y) (tfFunctional Z ρ) (phaseIntegral Z ρ) := by
  have hp := (density_cap he).1
  have hi := ha.2.1
  have := fromDensity_finite hi hp
  have hn := ha.2.2.2.2.1
  have ht : Integrable (fun y => 1/‖y‖) (fromDensity ρ) := by
    rw [fromDensity_int hi hp]
    simpa only [mul_one_div] using hn
  have hb := radial_bound (μ := fromDensity ρ) (withDensity_absolutelyContinuous _ _) ht
  rw [hr] at hb
  have hj := (fromDensity_int hi hp (potential (fromDensity ρ))).mp (potential_integrable hb)
  refine ⟨hv,?_,?_,direct_identity ha hp,?_⟩
  · rw [kineticTF,← mul_assoc,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => (tf_point (he y)).2)
  · rw [directTF,cross_potential hb,fromDensity_integral hi hp,attractionTF,
      ← integral_const_mul,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
      ← integral_sub (hn.const_mul (Z:ℝ)) hj]
    exact integral_congr_ae (ae_of_all _ fun y => by unfold phi; ring)
  · rw [phaseIntegral,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    exact (congrArg (· * phi Z ρ y) (he y)).trans (by ring)

theorem tf_screening (ρ : ℕ → Position → ℝ) (e : ℕ → ℝ)
    (had : ∀ Z : ℕ, TFAdmissible Z (ρ Z))
    (hr : ∀ Z, radialize (fromDensity (ρ Z)) = fromDensity (ρ Z))
    (he : ∀ Z y, ρ Z y = tfDensity * phi Z (ρ Z) y * √(phi Z (ρ Z) y))
    (tail : ∀ Z : ℕ, 1 ≤ Z → ∀ u : ℝ, 0 < u →
      Z - 4*Adaptive.sommerfeld/u^3 ≤ cumulative (fromDensity (ρ Z)) u)
    (fieldCost : ∀ u : ℝ, 0 < u → ∀ x : Position, 4*u < ‖x‖ →
      (∫ y, ‖fderiv ℝ (screen u x) y‖^2) ≤ 32/3*Real.pi*u)
    (trace : ∀ Z : ℕ, 1 ≤ Z → Adaptive.FrameLower Z (fromDensity (ρ Z)) (e Z)) :
    ScreeningInput Configuration E HasEigenLeThreshold e (fun Z => directTF (ρ Z)) := by
  have hp Z := (density_cap (he Z)).1
  have : ∀ Z, IsFiniteMeasure (fromDensity (ρ Z)) := fun Z => fromDensity_finite (had Z).2.1 (hp Z)
  refine Adaptive.screening_input (fun Z => fromDensity (ρ Z)) e ?_ ?_ (fun Z _ => hr Z)
    tail fieldCost trace
  · exact fun Z _ => ⟨ρ Z,⟨hp Z,(had Z).2.1,(had Z).2.2.2.2.1⟩,rfl,(density_cap (he Z)).2⟩
  intro Z _
  have hh := fromDensity_integral (had Z).2.1 (hp Z) (fun _ => 1)
  simpa only [integral_const,smul_eq_mul,mul_one,(had Z).2.2.1] using hh

end
end AtomicIonization.Unconditional.Screening.Coherent
