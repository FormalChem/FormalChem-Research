module

public import FormalChemResearch.MullerQ2Atomic.Orbitals

@[expose] public section
noncomputable section
namespace FormalChemResearch.MullerQ2Atomic

def certified : ℝ :=
  16210634797420223845659242421051492128862955704803961 /
  2500000000000000000000000000000000000000000000000000000

def upperOffset : ℝ := -15.9059859242807194556875964707061147412986909069621506891
def lowerOffset : ℝ := upperOffset + 2 * certified

structure Modes where
  singles : ℝ
  galerkin : ℝ
  residual : ℝ
  middle : ℝ
  tail : ℝ

def Modes.virtual (m : Modes) := m.galerkin - m.residual - (m.middle + m.tail)

/-- External directed intervals. The joint receipt is sharper than adding
the two separately rounded bounds. -/
structure Regions (m : Modes) : Prop where
  single : -15.480107222981985510604110240613466553607544119554445822 ≤ m.singles
  first : -0.4093618856950128371322770960285301807026049679846815527 ≤ m.galerkin
  correction : m.residual ≤ 0.0013303805799589898264838984484047349272416195705598295
  second : m.middle ≤ 0.0021724783107980932027979753389299977166415572756998439
  joint : m.middle + m.tail ≤ 0.0022179271858259390481978416788720783582098352886203161

theorem Regions.offset {m : Modes} (h : Regions m) :
    lowerOffset ≤ m.singles + m.virtual := by
  unfold lowerOffset upperOffset certified Modes.virtual
  linarith [h.single, h.first, h.correction, h.joint]

theorem region_three_constant :
    (8*3*(45/2) : ℝ)/(3*(2-1/101)^2*100^3) = 10201/224450000 := by norm_num

structure Excitations where
  a₁ : ℝ
  a₂ : ℝ
  n₁ : ℝ
  n₂ : ℝ
  d₁ : ℝ
  d₂ : ℝ

def Excitations.normSq (x : Excitations) := x.n₁ + x.n₂
def Excitations.cost (x : Excitations) := x.d₁ + x.d₂

structure Hylleraas (x : Excitations) : Prop where
  single : x.a₁ ∈ Set.Icc (-15.4794923960300251777626221892937627898636189524688271187)
    (-15.4794923960300251777626221892937627898636189524688271186)
  double : x.a₂ ∈ Set.Icc (-0.4264935282506942779249742814123519514350719544933235706)
    (-0.4264935282506942779249742814123519514350719544933235705)
  norm₁ : x.n₁ ≤ 177.8851722328785401492188079184445496524508917474523593068
  norm₂ : x.n₂ ≤ 1.2968940014580949015171083414928141104223352657140899182
  cost₁ : x.d₁ ≤ 15.4794923960299147779731071367967651275323060490916033104
  cost₂ : x.d₂ ≤ 0.4264935282506938227547712556396696755803282118940597595

theorem Hylleraas.bounds {x : Excitations} (h : Hylleraas x) :
    x.a₁ + x.a₂ ≤ upperOffset ∧ x.normSq ≤ 179.1821 ∧ x.cost ≤ 15.906 := by
  unfold upperOffset Excitations.normSq Excitations.cost
  exact ⟨by linarith [h.single.2,h.double.2], by linarith [h.norm₁,h.norm₂],
    by linarith [h.cost₁,h.cost₂]⟩

theorem threshold_minimal :
    6050037002 ≤ certified * 933035176847 ∧ certified * 933035176846 < 6050037002 := by
  norm_num [certified]

theorem certified_positive : 0.00648425391896808 < certified := by norm_num [certified]

end FormalChemResearch.MullerQ2Atomic
