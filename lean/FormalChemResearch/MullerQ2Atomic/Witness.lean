module

public import FormalChemResearch.MullerQ2Atomic.Reduction
public import FormalChemResearch.MullerQ2Atomic.Helium

@[expose] public section
noncomputable section
namespace FormalChemResearch.MullerQ2Atomic

private def pairSpectrum (a b : ℝ) : Spectrum where
  State := Bool
  energy i := if i then a else b
  bottom := min a b
  glb := by
    constructor
    · rintro _ ⟨i,rfl⟩
      cases i <;> simp
    · intro x h
      exact le_min (h ⟨true,rfl⟩) (h ⟨false,rfl⟩)

private def zeroModes : Modes := ⟨0,0,0,0,0⟩

private def noDefect (Z : ℝ) : Defect Z 0 := by
  refine ⟨0,0,0,0,0,0,0,0,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,0,0,0,?_,?_,?_,?_⟩ <;> simp

private def flat (Z : ℝ) : Localized Z (common Z) zeroModes :=
  ⟨0, le_rfl, noDefect Z, common Z, 0,0,0,0,
   by simp [Modes.virtual, zeroModes], by simp [zeroModes], 0,0,0,0,0,0,
   by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

private def sample : Excitations :=
  ⟨-15.4794923960300251777626221892937627898636189524688271186,
   -0.4264935282506942779249742814123519514350719544933235705,1,1,1,0.4⟩

private def synthetic (Z : ℝ) : NeonContinuumModel Z where
  density := pairSpectrum (common Z) (common Z)
  exactStates := pairSpectrum (common Z + quotient Z 45 sample) (common Z)
  modes := zeroModes
  trialData := sample
  average _ := common Z
  averaging := by simp [pairSpectrum]
  localize _ _ := flat Z
  norm_nonneg := by norm_num [Excitations.normSq,sample]
  W := 45
  kinetic _ := 0
  interactions i j := if i = j then 0 else 1
  shifted := by norm_num [Excitations.normSq,Excitations.cost,sample]
  diagonal := by simp
  coulomb := by intros; split <;> norm_num [Excitations.normSq,sample]
  pair := by
    have h (i j : Fin 10) : (if i = j then (0:ℝ) else 1) = 1 - (if i = j then 1 else 0) := by
      split <;> simp
    simp_rw [h, Finset.sum_sub_distrib]
    norm_num
  trial := true
  rayleigh := rfl

/-- Consistency only. Neither Boolean spectrum models Coulomb dynamics. -/
theorem neon_continuum_model_nonvacuous (Z : ℝ) :
    ∃ M : NeonContinuumModel Z, Regions M.modes ∧ Hylleraas M.trialData := by
  refine ⟨synthetic Z, ?_, ?_⟩
  · change Regions zeroModes
    constructor <;> norm_num [zeroModes]
  · change Hylleraas sample
    constructor <;> norm_num [sample]

private def zeroCoherent (Z : ℝ) : Coherent Z 0 0 where
  x := 0
  k := 0
  kinetic := le_rfl
  diag := 0
  off := 0
  exchange := 0
  block := by norm_num
  residual := by simp
  hardy := by norm_num
  expansion := by norm_num

private def syntheticHeLike (Z : ℝ) : HeLike Z where
  hf := pairSpectrum 0 0
  exactStates := pairSpectrum
    ((-(2 * (dipole / 6) * dipole)) / (1 + (dipole / 6 / Z) ^ 2)) 0
  chf := pairSpectrum 0 0
  power _ := pairSpectrum 0 0
  reference := 0
  coherent _ x := by
    cases x <;> exact zeroCoherent Z
  trial := true
  pair hz :=
    { coupling := dipole
      excitation := 0
      distance := by
        have hZ : 0 < Z := by linarith
        linarith [div_pos (by norm_num : (0 : ℝ) < 8) hZ]
      diagonal := by norm_num
      rayleigh := by simp [pairSpectrum] }
  chfDet x := ⟨x, rfl⟩
  chfTail _ x hx := by
    exfalso
    cases x <;> simp [pairSpectrum] at hx
  powerTail _ _ _ _ x hx := by
    exfalso
    cases x <;> simp [pairSpectrum] at hx

/-- Consistency only: synthetic `HeLike` witness proving non-vacuity of the power-functional
and CHF lower-bound hypotheses for every `Z : ℝ`. -/
theorem heLike_nonvacuous (Z : ℝ) : Nonempty (HeLike Z) :=
  ⟨syntheticHeLike Z⟩

end FormalChemResearch.MullerQ2Atomic
