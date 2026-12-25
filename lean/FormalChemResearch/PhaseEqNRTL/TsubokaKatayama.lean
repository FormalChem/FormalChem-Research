module

public import FormalChemResearch.PhaseEqNRTL.WilsonStability
public import FormalChemResearch.PhaseEqNRTL.Coexistence

@[expose] public section
noncomputable section
namespace PhaseEqThermo
open Chemlib.Thermodynamics.ActivityCoefficients Chemlib.Thermodynamics.IdealSolutionMixing
open Set Filter
open scoped Topology
variable {n : ℕ} {x v : Amounts n} {τ G : Matrix (Fin n) (Fin n) ℝ}

variable {A : Matrix (Fin n) (Fin n) ℝ}

def meanVolume (v z : Amounts n) := ∑ i, moleFraction z i * v i
def tkWilsonGmix (A : Matrix (Fin n) (Fin n) ℝ) (v z : Amounts n) :=
  wilsonGmix A z + ∑ i, z i * Real.log (meanVolume v z / v i)

def tkWilsonChemPot (A : Matrix (Fin n) (Fin n) ℝ) (v z : Amounts n) (i : Fin n) :=
  wilsonChemPot A z i + Real.log (meanVolume v z / v i) + v i / meanVolume v z - 1

theorem tkWilsonGmix_homogeneous {c : ℝ} (hc : 0 < c) :
    tkWilsonGmix A v (c • x) = c * tkWilsonGmix A v x := by
  have scale : meanVolume v (c • x) = meanVolume v x := by
    simp [meanVolume,moleFraction,← Finset.mul_sum,mul_div_mul_left _ _ hc.ne']
  rw [tkWilsonGmix,scale,wilson_scale hc]
  simp [tkWilsonGmix,mul_add,Finset.mul_sum,mul_assoc]

theorem mean_const {c : ℝ} (h : ∀ i, v i = c) (hx : x ∈ OpenSimplex n) :
    meanVolume v x = c := by
  simp [meanVolume,moleFraction,show ∑ i, x i = 1 from hx.2,h,← Finset.sum_mul]

theorem tkWilsonGmix_equal_volumes {c : ℝ} (hc : 0 < c) (h : ∀ i, v i = c)
    (hx : x ∈ OpenSimplex n) : tkWilsonGmix A v x = wilsonGmix A x := by
  simp [tkWilsonGmix, mean_const h hx, h, hc.ne']

theorem tkWilsonGmix_strictConvexOn_equal_volumes {c : ℝ} (hc : 0 < c) (h : ∀ i, v i = c)
    (ha : ∀ i j, 0 < A i j) : StrictConvexOn ℝ (OpenSimplex n) (tkWilsonGmix A v) := by
  refine ⟨convex_openSimplex n,?_⟩
  intro u hu w hw ne r s hr hs e
  rw [tkWilsonGmix_equal_volumes hc h hu,tkWilsonGmix_equal_volumes hc h hw,
    tkWilsonGmix_equal_volumes hc h (convex_openSimplex n hu hw hr.le hs.le e)]
  exact (wilsonGmix_strictConvexOn_openSimplex ha).2 hu hw ne hr hs e

theorem tkWilson_no_phase_split_equal_volumes {c : ℝ} (hc : 0 < c) (h : ∀ i, v i = c)
    (ha : ∀ i j, 0 < A i j) {k : ℕ} {a : Amounts k} {p : Fin k → Amounts n} :
    ¬ IsPhaseSplit (tkWilsonGmix A v) k a p x :=
  StrictConvexOn_no_phase_split (tkWilsonGmix_strictConvexOn_equal_volumes hc h ha)

theorem tkWilson_no_common_tangent_equal_volumes {c : ℝ} (hc : 0 < c) (h : ∀ i, v i = c)
    (ha : ∀ i j, 0 < A i j) {y : Amounts n} :
    ¬ IsCommonTangentEquilibrium (tkWilsonChemPot A v) x y := by
  intro eq
  apply eq.distinct
  apply wilson_chemPot_injective ha eq.left eq.right
  ext i
  simpa [tkWilsonChemPot,mean_const h eq.left,mean_const h eq.right,h,hc.ne'] using eq.contact i

def binaryComposition (u : ℝ) : Amounts 2 := fun i => if i = 0 then u else 1-u

theorem binary_mem {u : ℝ} (hu : u ∈ Ioo 0 1) : binaryComposition u ∈ OpenSimplex 2 := by
  refine ⟨fun i => ?_,?_⟩
  · unfold binaryComposition; split
    · exact hu.1
    · exact sub_pos.mpr hu.2
  · change ∑ i, binaryComposition u i = 1
    simp [Fin.sum_univ_two,binaryComposition]

abbrev tkBinaryLambda := symmetricTable 2 1 (1/64)
def tkBinaryVolumes : Amounts 2 := fun i => if i = 0 then 1 else 8
abbrev tkEnergy := tkWilsonGmix tkBinaryLambda tkBinaryVolumes
abbrev tkMu := tkWilsonChemPot tkBinaryLambda tkBinaryVolumes
def tkProfile (u : ℝ) := tkEnergy (binaryComposition u)

def leftSum (u : ℝ) := (1 + 63*u)/64
def rightSum (u : ℝ) := (64 - 63*u)/64
def volume (u : ℝ) := 8-7*u

theorem sums_pos {u : ℝ} (hu : u ∈ Icc 0 1) :
    0 < leftSum u ∧ 0 < rightSum u ∧ 0 < volume u := by
  unfold leftSum rightSum volume
  constructor <;> try constructor
  all_goals linarith [hu.1,hu.2]

theorem tk_formula (u : ℝ) : tkProfile u =
    u * Real.log (u / leftSum u) + (1-u) * Real.log ((1-u)/rightSum u) +
    (u * Real.log (volume u) + (1-u) * Real.log (volume u / 8)) := by
  have h : u+(1-u) = 1 := by ring
  simp [tkProfile,tkEnergy,tkWilsonGmix,wilsonGmix,fraction,wilsonDenom,columnMoment,
    meanVolume,moleFraction,tkBinaryLambda,symmetricTable,tkBinaryVolumes,binaryComposition,
    Fin.sum_univ_two,h,leftSum,rightSum,volume]
  ring_nf

def productAt (u : ℝ) (a b : ℕ) :=
  (u / leftSum u * volume u)^a * ((1-u) / rightSum u * (volume u / 8))^b

theorem tk_product {u : ℝ} (hu : u ∈ Ioo 0 1) (a b : ℕ)
    (ha : 4*u = a) (hb : 4*(1-u) = b) :
    4 * tkProfile u = Real.log (productAt u a b) := by
  obtain ⟨l,r,v⟩ := sums_pos (Ioo_subset_Icc_self hu)
  have pos := hu.1
  have neg := sub_pos.mpr hu.2
  rw [tk_formula,productAt,Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),← ha,← hb]
  ring

theorem tkWilson_binary_midpoint_violation :
    tkProfile (1/4) + tkProfile (3/4) < 2 * tkProfile (1/2) := by
  suffices 4 * tkProfile (1/4) + 4 * tkProfile (3/4) <
      4 * tkProfile (1/2) + 4 * tkProfile (1/2) by linarith
  rw [tk_product (by constructor <;> norm_num) 1 3 (by norm_num) (by norm_num),
    tk_product (by constructor <;> norm_num) 3 1 (by norm_num) (by norm_num),
    tk_product (by constructor <;> norm_num) 2 2 (by norm_num) (by norm_num)]
  unfold productAt leftSum rightSum volume
  rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
  apply Real.log_lt_log <;> norm_num

theorem tkWilson_binary_not_convex : ¬ ConvexOn ℝ (OpenSimplex 2) tkEnergy := by
  intro h
  have eq : (1/2:ℝ) • binaryComposition (1/4) + (1/2:ℝ) • binaryComposition (3/4) =
      binaryComposition (1/2) := by ext i; fin_cases i <;> norm_num [binaryComposition]
  have le := h.2 (binary_mem (u := 1/4) (by constructor <;> norm_num))
    (binary_mem (u := 3/4) (by constructor <;> norm_num))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [eq,smul_eq_mul,smul_eq_mul] at le
  have lt := tkWilson_binary_midpoint_violation
  unfold tkProfile at lt
  linarith
