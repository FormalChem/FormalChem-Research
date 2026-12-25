module

public import Chemlib.QuantumChemistry.Operators.HamiltonianClass
public import Chemlib.QuantumChemistry.Operators.KatoRellich
public import Chemlib.QuantumChemistry.VariationalPrinciple
public import FormalChem.QuantumChemistry.HohenbergKohnAndHuckel.HohenbergKohn
public import FormalChemResearch.CoulombHKVRep.Certificate.Star
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Finite Hohenberg–Kohn bridge on `Chemlib` and `FormalChem` primitives

A Hermitian matrix on `Fin n` defines a `Chemlib` densely defined symmetric observable and a
`Chemlib.QuantumChemistry.Operators.QuantumHamiltonianSystem` with ground energy given by the
finite-dimensional variational principle. Relative boundedness of a second Hermitian matrix
triggers the `Chemlib` Kato–Rellich shift criterion, and the `FormalChem` finite lattice
Hohenberg–Kohn theorems are restated for the gauge-fixed finite model. The seven-mode star
certificate is then fed into the upstream Hohenberg–Kohn first and second theorems.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace BigOperators
open Matrix

namespace FormalChemResearch.CoulombHKVRep.Model.FiniteHK

open FormalChem.QuantumChemistry.HohenbergKohnAndHuckel
open FormalChemResearch.CoulombHKVRep.Certificate.Star

/-! ### `Chemlib` symmetric-operator and Hamiltonian-system instances -/

section FiniteOperator

variable {n : ℕ}

/-- A Hermitian matrix acts on the full Euclidean space as a densely defined symmetric
observable. -/
def denseOp (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian) :
    Chemlib.QuantumChemistry.Operators.DenselyDefinedSymmetricOp (EuclideanSpace ℂ (Fin n)) where
  domain := ⊤
  dense := by simp
  op :=
    { toFun := fun x => H.toEuclideanLin x.val
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
  symmetric := fun x y =>
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) x.val y.val

/-- The graph of a finite-dimensional operator on the full domain is closed. -/
theorem denseOp_isClosedOp (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian) :
    (denseOp H hH).IsClosedOp := by
  unfold Chemlib.QuantumChemistry.Operators.DenselyDefinedSymmetricOp.IsClosedOp
  have hset : Set.range (fun x : (denseOp H hH).domain =>
      ((x : EuclideanSpace ℂ (Fin n)),
        (denseOp H hH).op x)) =
      {p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) |
        p.2 = H.toEuclideanLin p.1} := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      rfl
    · intro hp
      refine ⟨⟨p.1, Submodule.mem_top⟩, ?_⟩
      exact Prod.ext rfl hp.symm
  rw [hset]
  exact isClosed_eq continuous_snd
    ((LinearMap.toContinuousLinearMap H.toEuclideanLin).continuous.comp continuous_fst)

/-- The continuous linear map associated with a finite Hermitian matrix. -/
def denseOpCLM (H : Matrix (Fin n) (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap H.toEuclideanLin

/-- A Hermitian matrix gives a `Chemlib` quantum Hamiltonian system whose ground energy is
the variational infimum and whose quadratic form bound is the Rayleigh bound. -/
@[instance_reducible]
def finiteSystem [Nonempty (Fin n)] (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian) :
    Chemlib.QuantumChemistry.Operators.QuantumHamiltonianSystem Unit (EuclideanSpace ℂ (Fin n)) where
  op _ := denseOp H hH
  groundEnergy _ := Chemlib.QuantumChemistry.VariationalPrinciple.groundEnergy H hH
  lowerBound := by
    intro q x
    by_cases hx : (x : EuclideanSpace ℂ (Fin n)) = 0
    · simp [hx]
    · have h := Chemlib.QuantumChemistry.VariationalPrinciple.rayleigh_ge_groundEnergy H hH
        x.val hx
      rw [Chemlib.QuantumChemistry.VariationalPrinciple.rayleigh] at h
      have h' := (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hx) 2)).mp h
      have hsym := (denseOp H hH).symmetric x x
      rw [hsym]
      have hop : (denseOp H hH).op x =
          H.toEuclideanLin (x : EuclideanSpace ℂ (Fin n)) := rfl
      rw [hop]
      simpa [Chemlib.QuantumChemistry.VariationalPrinciple.hermOp] using h'

/-! ### Relative boundedness and Kato–Rellich -/

private lemma denseOp_apply (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian)
    (x : (denseOp H hH).domain) :
    (denseOp H hH).op x = denseOpCLM H x.val := by
  rfl

/-- A bounded Hermitian matrix is relatively bounded with slope zero and intercept equal to
its operator norm. -/
private lemma denseOp_isRelativelyBounded (H₁ H₂ : Matrix (Fin n) (Fin n) ℂ)
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) :
    (denseOp H₁ h₁).IsRelativelyBounded (denseOp H₂ h₂) 0 ‖denseOpCLM H₂‖ := by
  refine ⟨le_top, le_rfl, zero_lt_one, norm_nonneg _, fun x => ?_⟩
  have hxval : ((Submodule.inclusion (show (denseOp H₁ h₁).domain ≤ (denseOp H₂ h₂).domain
      from le_top) x) : EuclideanSpace ℂ (Fin n)) = (x : EuclideanSpace ℂ (Fin n)) := rfl
  rw [denseOp_apply, hxval, denseOp_apply]
  calc
    ‖denseOpCLM H₂ (x : EuclideanSpace ℂ (Fin n))‖
        ≤ ‖denseOpCLM H₂‖ * ‖(x : EuclideanSpace ℂ (Fin n))‖ :=
          (denseOpCLM H₂).le_opNorm _
    _ = 0 * ‖denseOpCLM H₁ (x : EuclideanSpace ℂ (Fin n))‖ +
          ‖denseOpCLM H₂‖ * ‖(x : EuclideanSpace ℂ (Fin n))‖ := by ring

/-- On the finite-dimensional full domain, injectivity of the nonreal shift implies
surjectivity. -/
private lemma denseOp_shift_surjective (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) :
    Function.Surjective ((denseOp H hH).shift z) := by
  have hinj := (denseOp H hH).shift_injective hz
  have hdim : Module.finrank ℂ (denseOp H hH).domain =
      Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
    change Module.finrank ℂ (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin n))) = _
    simp
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj

/-- The `Chemlib` Kato–Rellich shift criterion specialized to two finite Hermitian
Hamiltonians: adding a bounded Hermitian perturbation preserves surjectivity of the nonreal
shifts above the perturbation norm. -/
theorem finite_kato_rellich (H₁ H₂ : Matrix (Fin n) (Fin n) ℂ)
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) {μ : ℝ}
    (hμ : ‖denseOpCLM H₂‖ < μ) :
    let T := (denseOp H₁ h₁).perturb (denseOp H₂ h₂)
      (show (denseOp H₁ h₁).domain ≤ (denseOp H₂ h₂).domain from le_top)
    Function.Surjective (T.shift (μ * Complex.I)) ∧
      Function.Surjective (T.shift (-(μ * Complex.I))) := by
  intro T
  have hrel := denseOp_isRelativelyBounded H₁ H₂ h₁ h₂
  have hμ' : ‖denseOpCLM H₂‖ / (1 - 0) < μ := by simpa using hμ
  have hμpos : 0 < μ := lt_of_le_of_lt (norm_nonneg _) hμ
  have hplus : (μ * Complex.I).im ≠ 0 := by
    rw [show (μ * Complex.I).im = μ by simp [Complex.mul_im]]
    exact hμpos.ne'
  have hminus : (-(μ * Complex.I)).im ≠ 0 := by
    rw [show (-(μ * Complex.I)).im = -μ by simp [Complex.mul_im]]
    exact neg_ne_zero.mpr hμpos.ne' 
  exact Chemlib.QuantumChemistry.Operators.DenselyDefinedSymmetricOp.kato_rellich hrel hμ'
    (denseOp_shift_surjective H₁ h₁ hplus) (denseOp_shift_surjective H₁ h₁ hminus)

end FiniteOperator

/-! ### Upstream finite Hohenberg–Kohn theorems -/

/-- The first Hohenberg–Kohn theorem: equal full-support ground densities determine the
potential difference up to the ground-energy shift. -/
theorem hk_first_potential_bridge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℂ} (hT : T.IsHermitian)
    {v v' : ι → ℝ} {ψ ψ' : ι → ℂ} {E E' : ℝ}
    (hψ : Hermitian.IsGroundState T v ψ E) (hψ' : Hermitian.IsGroundState T v' ψ' E')
    (hρ : ∀ i, Hermitian.density ψ i = Hermitian.density ψ' i)
    (hsupp : ∀ i, ψ' i ≠ 0) :
    ∀ i, v i - v' i = E - E' :=
  Hermitian.hk_first_potential hT hψ hψ' hρ hsupp

/-- The second Hohenberg–Kohn theorem (Levy–Lieb variational principle) for finite lattice
systems. -/
theorem hk_second_bridge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℂ} {v : ι → ℝ} {ψ : ι → ℂ} {E : ℝ}
    (hψ : Hermitian.IsGroundState T v ψ E) (ρ : ι → ℝ) (hρsum : ∑ i, ρ i = 1)
    (hρne : ∃ φ : ι → ℂ, ∀ i, Hermitian.density φ i = ρ i) :
    E ≤ Hermitian.levyLieb T ρ + ∑ i, v i * ρ i ∧
      Hermitian.levyLieb T (Hermitian.density ψ) + ∑ i, v i * Hermitian.density ψ i = E :=
  Hermitian.hk_second hψ ρ hρsum hρne

/-- The zero-component counterexample: a vanishing amplitude leaves the potential at that
site undetermined by the ground density. -/
theorem hk_counterexample_bridge :
    let D := Matrix.diagonal (![0, 1] : Fin 2 → ℂ)
    let x := (![1, 0] : Fin 2 → ℂ)
    D.IsHermitian ∧ Hermitian.IsGroundState D (fun _ => 0) x 0 ∧
      Hermitian.IsGroundState D ![0, 5] x 0 ∧
      ¬∃ c : ℝ, ∀ i, (fun _ => 0 : Fin 2 → ℝ) i - (![0, 5] : Fin 2 → ℝ) i = c :=
  Hermitian.hk_counterexample ℂ

/-! ### Seven-mode star into the upstream Hohenberg–Kohn theorems -/

private lemma star_isHermitian :
    (H_coul_7.map (Rat.castHom ℂ)).IsHermitian := by
  ext i j
  have hcast (q : ℚ) : (Rat.castHom ℂ) q = ((q : ℝ) : ℂ) := by
    push_cast
    rfl
  have hsymm : H_coul_7 j i = H_coul_7 i j := by
    simp only [H_coul_7]
    by_cases h : i = j
    · subst h
      rfl
    · have h' : j ≠ i := Ne.symm h
      simp [h, h', or_comm]
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply]
  rw [hcast, hcast, hsymm, Complex.star_def, Complex.conj_ofReal]

private lemma star_density_pos (i : Fin 7) : 0 < Hermitian.density psiGroundC i := by
  have hpsi : psiGroundC i ≠ 0 := by
    fin_cases i <;> simp [psiGroundC, psiGround, groundStar]
  have hd : Hermitian.density psiGroundC i = ‖psiGroundC i‖ ^ 2 := rfl
  rw [hd]
  exact pow_pos (norm_pos_iff.mpr hpsi) 2

/-- First Hohenberg–Kohn theorem for the seven-mode star: any potential whose ground state
has the star ground density differs from the zero potential by a constant. -/
theorem star_hk_first_potential (v' : Fin 7 → ℝ) (ψ' : Fin 7 → ℂ) (E' : ℝ)
    (hψ' : Hermitian.IsGroundState (H_coul_7.map (Rat.castHom ℂ)) v' ψ' E')
    (hρ : ∀ i, Hermitian.density ψ' i = Hermitian.density psiGroundC i) :
    ∀ i, 0 - v' i = -1 - E' := by
  have hsupp : ∀ i, ψ' i ≠ 0 := by
    intro i hi
    have h := hρ i
    have hzero : Hermitian.density ψ' i = 0 := by simp [Hermitian.density, hi]
    have hpos := star_density_pos i
    linarith
  exact Hermitian.hk_first_potential star_isHermitian H_coul_7_groundState hψ'
    (fun i => (hρ i).symm) hsupp

/-- Second Hohenberg–Kohn theorem for the seven-mode star: the Levy–Lieb functional attains
the star ground energy `-1`. -/
theorem star_hk_second (ρ : Fin 7 → ℝ) (hρsum : ∑ i, ρ i = 1)
    (hρne : ∃ φ : Fin 7 → ℂ, ∀ i, Hermitian.density φ i = ρ i) :
    (-1 : ℝ) ≤ Hermitian.levyLieb (H_coul_7.map (Rat.castHom ℂ)) ρ ∧
      Hermitian.levyLieb (H_coul_7.map (Rat.castHom ℂ))
        (fun i => Hermitian.density psiGroundC i) = -1 := by
  have h := Hermitian.hk_second (T := H_coul_7.map (Rat.castHom ℂ)) (v := fun _ => 0)
    (ψ := psiGroundC) (E := -1) H_coul_7_groundState ρ hρsum hρne
  simpa using h

end FormalChemResearch.CoulombHKVRep.Model.FiniteHK
