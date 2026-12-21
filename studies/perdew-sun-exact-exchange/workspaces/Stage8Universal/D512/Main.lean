import Stage8Universal.D512.Core.AllProfiles
import Stage8Universal.D512.Analytic.ProfileCertificate
import Stage8Universal.D512.Core.AllBases
import Stage8Universal.D512.Analytic.BasicTree
import Stage8Universal.D512.Analytic.PackedTree
import Stage8Universal.D512.Core.GridValues
import Stage8Universal.D512.Analytic.VerifiedAxes
import Stage8Universal.D512.Analytic.Simple
import Stage8Universal.D512.Core.SimpleD512
import Stage8Universal.D512.Analytic.Decode
import Stage8Universal.D512.Analytic.BasisBound
import Stage8Universal.D512.Analytic.PreL1All
import Stage8Universal.D512.Analytic.MassBound
import Stage8Universal.D512.Core.PackedBLink
import Stage8Universal.D512.Core.Partition
import Stage8Universal.D512.Core.Params
import Stage8Universal.D512.Core.AssembleGram
import Stage8Universal.D512.Core.GramLines
import Stage8Universal.Analytic.RootBound
import Stage8Universal.Analytic.LeafBound
import Stage8Universal.Analytic.Expansion
import Stage8Universal.Analytic.Laurent
import Stage8Universal.Analytic.Transfer
import Stage8Universal.Analytic.Thresholds

noncomputable section
namespace Stage8Universal.D512
open Stage8Universal.Core Profile MeasureTheory
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def denominator := energyDen weightDen
def numerator := denominator + energy factors
def M : ℝ := (numerator : ℝ) / denominator
def I : ℝ := objective T M pieces
def limit : ℝ := 1091839549855 / 10^12
def α : ℝ := 2*limit/3
def C := cost α I

theorem profile : ordered T numerator denominator 0 pieces = true := by
  rw [numerator, norm_eq]
  exact profile_ok

theorem tail_mass :
    M = 93216452235131922193661162089103544904160722364454899683305560022660264438679 /
      4000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [M, numerator, norm_eq]
  norm_num [denominator, energyDen, weightDen, D512.norm, D512.norm0, D512.norm1, D512.norm2, D512.norm3, D512.norm4, D512.norm5]

theorem objective_value :
    I = 158932547520184230722097442538576934821442011336582282028803154117272014757508264438679 /
      5178691263993307996403868595453728000000000000000000000000000000000000000000000000000000 := by
  rw [I, objective, mass_eq, tail_mass]
  norm_num [massDen, node, T, U, V, integralNum]

theorem integral_xg : (∫ x in Set.Ioi (0:ℝ), x * g M pieces x) = I :=
  g_integral M (by norm_num [T]) profile

theorem C_pos : 0 < C := by
  unfold C cost α limit
  rw [objective_value]
  positivity

theorem C_lt : C < 1091839549855 / 10^12 := by
  apply cost_lt (by norm_num [limit])
  · rw [objective_value]; positivity
  · rw [objective_value]; norm_num [limit]

theorem spin_lt : spin C < 866593625011 / 10^12 := by
  apply Stage8Universal.spin_lt
  exact lt_trans ((Odd.strictMono_pow (show Odd 3 by decide)) C_lt) (by norm_num)

theorem Fx_lt : enhancement C < 1173357712963 / 10^12 := by
  apply enhancement_lt C_pos.le
  apply lt_trans (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
    ((Odd.strictMono_pow (show Odd 3 by decide)) C_lt) (by norm_num : (0:ℝ) < 32))
    (by norm_num : (0:ℝ) < 3141592653589794 / 10^15))
  norm_num

def DomainInequality : Prop := ChartsHold (Laguerre.G weightDen factors) M pieces T

theorem exchange_of_charts (hc : DomainInequality) : ExchangeBound C :=
  transfer (by norm_num [α,limit]) (by norm_num [T])
    (by norm_num [denominator, energyDen, weightDen])
    (by rw [numerator, norm_eq]; norm_num [D512.norm, denominator, energyDen, weightDen]) profile
    (Laguerre.reduction α weightDen (by norm_num [α,limit]) factors T pieces
      (by norm_num [weightDen]) hc)

theorem gram_exact {i j : ℕ} (hi : i < 512) (hj : j < 512) :
    gramEntry 1344 i j ((List.range 512).map fun l => gramLine 1344 l (packedFactors 1344 factors)) =
      Laguerre.rawGram i (j+3) factors * (-2:ℤ)^(i+j) :=
  Laguerre.gram_no_carry hi hj shape.2.1 ranges (by decide +kernel)
    (by rw [shape.1]; decide +kernel)

theorem gramLines_eq :
    (List.range 512).map (fun i => gramLine 1344 i (packedFactors 1344 factors)) = gramLines := by
  rw [← packedB_eq]
  exact gramLines_map

theorem kernel_eq :
    Laguerre.G weightDen factors = Laguerre.seriesKernel 512 1344 weightDen gramLines := by
  rw [← gramLines_eq]
  exact Laguerre.G_series shape.2.1 ranges (by decide +kernel)
    (by rw [shape.1]; decide +kernel) weightDen

theorem exchange_of_series_charts
    (h : ChartsHold (Laguerre.seriesKernel 512 1344 weightDen gramLines) M pieces T) :
    ExchangeBound C := by
  apply exchange_of_charts
  unfold DomainInequality
  rwa [kernel_eq]

theorem exchange_of_matrix (Ctab : ℕ → ℕ → ℤ)
    (htab : ∀ j < 514, ∀ k < 1026, Ctab j (k+1) =
      matrixEntry 512 3328 weightDen j (shiftPacked 512 1344 3328 (k+1) gramLines 1023))
    (hc : ChartsHold (matrixUpper 512 Ctab) M pieces T) : ExchangeBound C := by
  have hs : ∀ i < 512, ∀ j < 512, gramEntry 1344 i j gramLines = gramEntry 1344 j i gramLines := by
    rw [← gramLines_eq]
    exact Laguerre.gram_symmetric shape.2.1 ranges (by decide +kernel)
      (by rw [shape.1]; decide +kernel)
  have e := matrixUpper_congr (d := 512) (a := Ctab)
    (b := fun j k => matrixEntry 512 3328 weightDen j (shiftPacked 512 1344 3328 k gramLines 1023)) htab
  rw [e] at hc
  intro N γ
  exact exchange_of_series_charts (charts_of_matrix (width := 3328) gramLines hs
    (by norm_num [weightDen]) (by decide +kernel) hc) γ

theorem contraction_budget :
    ((512:ℝ)+2)*(2*512+2)/2^56 +
      Laguerre.contractionError 512 Ctab
        (Laguerre.axisError 60 35883151) (Laguerre.axisError 60 9372) ≤ 220/2^44 := by
  rw [Laguerre.contractionError, coefficientMass_eq]
  norm_num [Laguerre.axisError]

theorem exchange_of_table_charts
    (hc : ChartsHold (matrixUpper 512 Ctab) M pieces T) : ExchangeBound C := by
  intro N γ
  exact exchange_of_matrix Ctab Ctab_eq_cached hc γ

theorem F_x : enhancement C < 1173357712963 / 10^12 := Fx_lt

namespace Basis

theorem gridValues_eq :
    (List.range 96).map (fun i => (List.range 194).map (gridTable i)) = gridValues := by
  rw [show List.range 96 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] by decide +kernel]
  simp only [gridValues, List.map_cons, List.map_nil,
    g0_eq, g1_eq, g2_eq, g3_eq, g4_eq, g5_eq, g6_eq, g7_eq,
    g8_eq, g9_eq, g10_eq, g11_eq, g12_eq, g13_eq, g14_eq, g15_eq,
    g16_eq, g17_eq, g18_eq, g19_eq, g20_eq, g21_eq, g22_eq, g23_eq,
    g24_eq, g25_eq, g26_eq, g27_eq, g28_eq, g29_eq, g30_eq, g31_eq,
    g32_eq, g33_eq, g34_eq, g35_eq, g36_eq, g37_eq, g38_eq, g39_eq,
    g40_eq, g41_eq, g42_eq, g43_eq, g44_eq, g45_eq, g46_eq, g47_eq,
    g48_eq, g49_eq, g50_eq, g51_eq, g52_eq, g53_eq, g54_eq, g55_eq,
    g56_eq, g57_eq, g58_eq, g59_eq, g60_eq, g61_eq, g62_eq, g63_eq,
    g64_eq, g65_eq, g66_eq, g67_eq, g68_eq, g69_eq, g70_eq, g71_eq,
    g72_eq, g73_eq, g74_eq, g75_eq, g76_eq, g77_eq, g78_eq, g79_eq,
    g80_eq, g81_eq, g82_eq, g83_eq, g84_eq, g85_eq, g86_eq, g87_eq,
    g88_eq, g89_eq, g90_eq, g91_eq, g92_eq, g93_eq, g94_eq, g95_eq]

end Basis

open Stage8Universal.Bernstein

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem roots_eq_boxes : Core.roots radialGrid angleGrid = boxes := by rfl

/-- Data required at one root of the fixed D512 partition. -/
def RootEvidence (z : Box) (t : Tree) : Prop :=
  ∃ a b m g : Table,
    Radial 512 60 35883151 z a ∧ Angular 512 60 9372 z b ∧
    Precontracted 512 60 Ctab b m ∧ Contracted 512 60 a m g ∧
    CheckedTree M pieces T 60 t z (Rows.base 60 220 z g)

theorem charts_of_roots (h : ∀ p ∈ boxes.zip trees, RootEvidence p.1 p.2) :
    ChartsHold (matrixUpper 512 Ctab) M pieces T := by
  refine charts_of_partition (n := 60) (err := 220) (xs := radialGrid) (ys := angleGrid)
    partition.1 partition.2.1 (by rw [roots_eq_boxes]; exact partition.2.2) ?_
  intro p hp
  rw [roots_eq_boxes] at hp
  obtain ⟨a,b,m,g,ha,hb,hm,hg,ht⟩ := h p hp
  rw [Rows.base_eq] at ht
  refine ⟨g,kernel_upper ha hb hm hg ?_,?_⟩
  · exact_mod_cast contraction_budget
  · exact checked_leaves (by norm_num [T])
      (by norm_num [denominator,energyDen,weightDen]) profile ht

theorem exchange_of_roots (h : ∀ p ∈ boxes.zip trees, RootEvidence p.1 p.2) :
    ExchangeBound C :=
  exchange_of_table_charts (charts_of_roots h)

open Basis.AxisCheck

/-- The two input encodings, their approximation and range bounds, and
    the lower bounds on the prescribed leaves suffice. Matrix products
    are derived from the checked integer rows. -/
def CertifiedBox (z : Box) (t : Tree) : Prop :=
  ∃ (i j : ℕ) (a b : Table),
    j < 194 ∧
    Basis.xrow i = Basis.front a ∧ Basis.yrow j = Basis.back 1026 b ∧
    Radial 512 60 35883151 z a ∧ Angular 512 60 9372 z b ∧
    (∀ k < 514, ∀ p < 61, |a k p| ≤ (2^60 + 1 : ℤ)) ∧
    (∀ k < 1026, ∀ p < 61, |b k p| ≤ (2^60 + 1 : ℤ)) ∧
    (∀ k < 514, ∀ p < 61, |Basis.intermediate b k p| ≤ (2^61 : ℤ)) ∧
    CheckedTree M pieces T 60 t z
      (Rows.base 60 220 z (Basis.readGrid (Basis.gridTable i j)))

theorem certified_root {z : Box} {t : Tree} (h : CertifiedBox z t) : RootEvidence z t := by
  obtain ⟨i,j,a,b,hj,hx,hy,hr,hu,ha,hb,hm,ht⟩ := h
  have hmid := all_angular_mid j hj
  have hmL1 := Basis.angular_hmL1 hj hb hm hy hmid
  obtain ⟨h₁,h₂⟩ := Basis.decode_contractions i j a b hx hy ha hb hm hmL1 hmid
  exact ⟨a,b,Basis.intermediate b,Basis.readGrid (Basis.gridTable i j),hr,hu,h₁,h₂,ht⟩

theorem exchange_of_certified_boxes (h : ∀ p ∈ boxes.zip trees, CertifiedBox p.1 p.2) :
    ExchangeBound C :=
  exchange_of_roots fun p hp => certified_root (h p hp)

theorem cachedGrid_eq {i j : ℕ} (hi : i < 96) (hj : j < 194) :
    cachedGrid i j = Basis.gridTable i j := by
  unfold cachedGrid
  rw [← Basis.gridValues_eq, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some, List.getElem?_map, List.getElem?_range hj]
  rfl

def TreeCertificate (i j : ℕ) :=
  CheckedTree M pieces T 60 (treeAt i j) (boxAt i j)
    (Rows.base 60 220 (boxAt i j) (Basis.readGrid (cachedGrid i j)))

theorem certified_of_tree {i j : ℕ} (hi : i < 96) (hj : j < 194)
    (hx : RadialCertificate i) (hy : AngularCertificate j) (ht : TreeCertificate i j) :
    CertifiedBox (boxAt i j) (treeAt i j) := by
  obtain ⟨a,ha,ba,hr⟩ := hx
  obtain ⟨b,hb,bb,bm,hu⟩ := hy
  unfold TreeCertificate at ht
  rw [cachedGrid_eq hi hj] at ht
  exact ⟨i,j,a,b,hj,ha,hb,hr _ rfl,hu _ rfl rfl,ba,bb,bm,ht⟩

theorem certified_packed {i j x : ℕ} {credit : Method → Box → ℕ}
    (hi : i < 96) (hj : j < 194)
    (hx : Bisect.Models x (Rows.base 60 220 (boxAt i j) (Basis.readGrid (cachedGrid i j))))
    (hv : Bisect.verify credit (treeAt i j) (boxAt i j) x = true)
    (hc : Credits M pieces T credit (treeAt i j) (boxAt i j)) :
    CertifiedBox (boxAt i j) (treeAt i j) :=
  certified_of_tree hi hj (all_radial i hi) (all_angular j hj) (packed_tree hx hv hc)

theorem simple_tree {i j : ℕ} (hi : i < 96)
    (hj : j ∈ simpleRows[i]?.getD []) : TreeCertificate i j := by
  have row := List.all_eq_true.mp simpleRows_ok i (List.mem_range.mpr hi)
  have test := List.all_eq_true.mp row j hj
  rw [simpleCheck,Bool.and_eq_true] at test
  exact Simple.simple_sound test.1 test.2 M pieces T

theorem simple_box {i j : ℕ} (hi : i < 96) (hj : j < 194)
    (h : j ∈ simpleRows[i]?.getD []) : CertifiedBox (boxAt i j) (treeAt i j) :=
  certified_of_tree hi hj (all_radial i hi) (all_angular j hj) (simple_tree hi h)

theorem certified_of_remaining
    (h : ∀ i < 96, ∀ j < 194, j ∉ simpleRows[i]?.getD [] → TreeCertificate i j) :
    ∀ p ∈ boxes.zip trees, CertifiedBox p.1 p.2 := by
  intro p hp
  obtain ⟨i,hi,j,hj,rfl⟩ := zip_index hp
  by_cases hmem : j ∈ simpleRows[i]?.getD []
  · exact simple_box hi hj hmem
  · exact certified_of_tree hi hj (all_radial i hi) (all_angular j hj) (h i hi j hj hmem)

def ProfileCertificate (i j : ℕ) :=
  ProfileLeaves M (treeAt i j) (boxAt i j)
    (Rows.base 60 220 (boxAt i j) (Basis.readGrid (cachedGrid i j)))

theorem certified_of_profiles
    (h : ∀ i < 96, ∀ j < 194, ProfileCertificate i j) :
    ∀ p ∈ boxes.zip trees, CertifiedBox p.1 p.2 := by
  apply certified_of_remaining
  intro i hi j hj hj'
  obtain hs | ⟨x,hx,hb⟩ := prepared_all i hi j hj
  · exact (hj' hs).elim
  have hm := initial_sound hx
  rw [input_eq] at hm
  exact basic_sound profile hm hb (h i hi j hj)

theorem exchange_of_profiles
    (h : ∀ i < 96, ∀ j < 194, ProfileCertificate i j) : ExchangeBound C :=
  exchange_of_certified_boxes (certified_of_profiles h)

theorem all_certified_boxes : ∀ p ∈ boxes.zip trees, CertifiedBox p.1 p.2 := by
  apply certified_of_remaining
  intro i hi j hj hn
  obtain h | ⟨x,⟨hx,hb⟩,hp⟩ := Candidate.ready_all i hi j hj
  · exact (hn h).elim
  have hm := initial_sound hx
  rw [input_eq] at hm
  exact basic_sound profile hm hb (Candidate.plan_sound M profile hm hp)

theorem exchange : ExchangeBound C :=
  exchange_of_certified_boxes all_certified_boxes

open PerdewSunSchurPSD Stage7C
open scoped ENNReal InnerProductSpace

theorem finiteRank_exchange {N : ℕ} (γ : FiniteRankRDM N) :
    extendedExchangeMagnitude γ ≤ ENNReal.ofReal C * extendedDensityMoment γ :=
  exchange γ

theorem countable_extended_exchange (γ : CountableRankRDM) :
    countableExtendedExchangeMagnitude γ ≤ ENNReal.ofReal C * countableExtendedDensityMoment γ :=
  ExchangeBound.countableRank exchange C_pos γ

theorem traceClass_exchange (δ : TraceClassRDM)
    (hi : Integrable fun x => countableDensityReal δ.toCountableRankRDM x ^ (4/3:ℝ)) :
    countableExchangeMagnitude δ.toCountableRankRDM ≤
      C * ∫ x, countableDensityReal δ.toCountableRankRDM x ^ (4/3:ℝ) ∧
    2 * countableExchangeMagnitude δ.toCountableRankRDM ≤
      spin C * ∫ x, (2 * countableDensityReal δ.toCountableRankRDM x) ^ (4/3:ℝ) :=
  ExchangeBound.traceClass exchange C_pos δ hi

theorem compact_operator_exchange (S : OrbitalL2 →L[ℂ] OrbitalL2)
    (hk : IsCompactOperator S) (h0 : 0 ≤ S) (h1 : S ≤ 1) :
    ∃ (γ : CountableRankRDM) (b : HilbertBasis ℕ ℂ OrbitalL2),
      SpectralRepresentation S γ b ∧
      countableExtendedExchangeMagnitude γ ≤ ENNReal.ofReal C * countableExtendedDensityMoment γ ∧
      2 * countableExtendedExchangeMagnitude γ ≤ ENNReal.ofReal (spin C) *
        ∫⁻ x, (2 * countableDensity γ x) ^ (4/3:ℝ) :=
  ExchangeBound.compact_operator exchange C_pos S hk h0 h1

theorem unpolarized_exchange (γ : CountableRankRDM) :
    2 * countableExtendedExchangeMagnitude γ ≤ ENNReal.ofReal (spin C) *
      ∫⁻ x, (2 * countableDensity γ x) ^ (4/3:ℝ) :=
  ExchangeBound.unpolarized exchange C_pos γ

theorem enhancement_factor : enhancement C < 1173357712963 / 10^12 := Fx_lt

end Stage8Universal.D512
