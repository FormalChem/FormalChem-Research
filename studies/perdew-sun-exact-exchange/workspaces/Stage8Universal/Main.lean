import Stage8Universal.Core.AllProfiles
import Stage8Universal.Analytic.ProfileCertificate
import Stage8Universal.Core.AllBases
import Stage8Universal.Analytic.BasicTree
import Stage8Universal.Analytic.PackedTree
import Stage8Universal.Core.GridValues
import Stage8Universal.Analytic.VerifiedAxes
import Stage8Universal.Analytic.Simple
import Stage8Universal.Core.SimpleD128
import Stage8Universal.Analytic.Decode
import Stage8Universal.Analytic.BasisBound
import Stage8Universal.Core.RootsD128_0
import Stage8Universal.Core.RootsD128_1
import Stage8Universal.Core.RootsD128_2
import Stage8Universal.Core.RootsD128_3
import Stage8Universal.Core.RootsD128_4
import Stage8Universal.Core.RootsD128_5
import Stage8Universal.Core.RootsD128_6
import Stage8Universal.Core.RootsD128_7
import Stage8Universal.Analytic.RootBound
import Stage8Universal.Analytic.LeafBound
import Stage8Universal.Core.PartitionD128
import Stage8Universal.Core.ParamsD128
import Stage8Universal.Analytic.Expansion
import Stage8Universal.Analytic.Laurent
import Stage8Universal.Core.AssembleGramD128
import Stage8Universal.Core.GramLinesD128
import Stage8Universal.Core.BoundsD128

noncomputable section
namespace Stage8Universal.D128
open Stage8Universal.Core Profile MeasureTheory
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def denominator := energyDen weightDen
def numerator := denominator + energy factors
def M : ℝ := (numerator : ℝ) / denominator
def I : ℝ := objective T M pieces
def limit : ℝ := 1091996806736 / 10^12
def α : ℝ := 2*limit/3
def C := cost α I

theorem profile : ordered T numerator denominator 0 pieces = true := by
  rw [numerator, norm_eq]
  exact profile_ok

theorem tail_mass :
    M = 18054287158858199455091950658998567338376669907897700424997238954231885855289 /
      10000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [M, numerator, norm_eq]
  norm_num [denominator, energyDen, weightDen, D128.norm]

theorem objective_value :
    I = 92386718761648374148161934645975818091596870430003036285888205810646514666215657565867 /
      3009047745340935249813614881613340000000000000000000000000000000000000000000000000000000 := by
  rw [I, objective, mass_eq, tail_mass]
  norm_num [massDen, node, T, U, V, integralNum]

theorem integral_xg : (∫ x in Set.Ioi (0:ℝ), x * g M pieces x) = I :=
  g_integral M (by norm_num [T]) profile

theorem C_pos : 0 < C := by
  unfold C cost α limit
  rw [objective_value]
  positivity

theorem C_lt : C < 1091996806736 / 10^12 := by
  apply cost_lt (by norm_num [limit])
  · rw [objective_value]; positivity
  · rw [objective_value]; norm_num [limit]

theorem spin_lt : spin C < 866718439880 / 10^12 := by
  apply Stage8Universal.spin_lt
  exact lt_trans ((Odd.strictMono_pow (show Odd 3 by decide)) C_lt) (by norm_num)

theorem Fx_lt : enhancement C < 1173526710847 / 10^12 := by
  apply enhancement_lt C_pos.le
  apply lt_trans (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
    ((Odd.strictMono_pow (show Odd 3 by decide)) C_lt) (by norm_num : (0:ℝ) < 32))
    (by norm_num : (0:ℝ) < 3141592653589794 / 10^15))
  norm_num

def DomainInequality : Prop := ChartsHold (Laguerre.G weightDen factors) M pieces T

theorem exchange_of_charts (hc : DomainInequality) : ExchangeBound C :=
  transfer (by norm_num [α,limit]) (by norm_num [T])
    (by norm_num [denominator, energyDen, weightDen])
    (by rw [numerator, norm_eq]; norm_num [D128.norm, denominator, energyDen, weightDen]) profile
    (Laguerre.reduction α weightDen (by norm_num [α,limit]) factors T pieces
      (by norm_num [weightDen]) hc)

theorem gram_exact {i j : ℕ} (hi : i < 128) (hj : j < 128) :
    gramEntry 576 i j ((List.range 128).map fun l => gramLine 576 l (packedFactors 576 factors)) =
      Laguerre.rawGram i (j+3) factors * (-2:ℤ)^(i+j) :=
  Laguerre.gram_no_carry hi hj shape.2.1 ranges (by decide +kernel)
    (by rw [shape.1]; decide +kernel)

theorem kernel_eq :
    Laguerre.G weightDen factors = Laguerre.seriesKernel 128 576 weightDen gramLines := by
  rw [← gramLines_eq]
  exact Laguerre.G_series shape.2.1 ranges (by decide +kernel)
    (by rw [shape.1]; decide +kernel) weightDen

theorem exchange_of_series_charts
    (h : ChartsHold (Laguerre.seriesKernel 128 576 weightDen gramLines) M pieces T) :
    ExchangeBound C := by
  apply exchange_of_charts
  unfold DomainInequality
  rwa [kernel_eq]

theorem exchange_of_matrix (Ctab : ℕ → ℕ → ℤ)
    (htab : ∀ j < 130, ∀ k < 258, Ctab j (k+1) =
      matrixEntry 128 1024 weightDen j (shiftPacked 128 576 1024 (k+1) gramLines 255))
    (hc : ChartsHold (matrixUpper 128 Ctab) M pieces T) : ExchangeBound C := by
  have hs : ∀ i < 128, ∀ j < 128, gramEntry 576 i j gramLines = gramEntry 576 j i gramLines := by
    rw [← gramLines_eq]
    exact Laguerre.gram_symmetric shape.2.1 ranges (by decide +kernel)
      (by rw [shape.1]; decide +kernel)
  have e := matrixUpper_congr (d := 128) (a := Ctab)
    (b := fun j k => matrixEntry 128 1024 weightDen j (shiftPacked 128 576 1024 k gramLines 255)) htab
  rw [e] at hc
  intro N γ
  exact exchange_of_series_charts (charts_of_matrix (width := 1024) gramLines hs
    (by norm_num [weightDen]) (by decide +kernel) hc) γ


theorem coefficient_bound : ∀ j < 130, ∀ k < 258, |Ctab j (k+1)| ≤ 10*2^56 := by
  intro j hj k hk
  rw [← Int.natCast_natAbs]
  exact_mod_cast Ctab_bound j hj k hk

/-- Error budget at the two proposed basis residual bounds. -/
theorem contraction_budget :
    ((128:ℝ)+2)*(2*128+2)/2^56 +
      Laguerre.contractionError 128 Ctab
        (Laguerre.axisError 60 2101268) (Laguerre.axisError 60 7836) ≤ 220/2^44 := by
  apply Laguerre.budget coefficient_bound
  norm_num [Laguerre.axisError]

theorem exchange_of_table_charts
    (hc : ChartsHold (matrixUpper 128 Ctab) M pieces T) : ExchangeBound C := by
  intro N γ
  exact exchange_of_matrix Ctab Ctab_eq hc γ

theorem F_x : enhancement C < 1173526710847 / 10^12 := Fx_lt

namespace Basis

theorem gridValues_eq :
    (List.range 24).map (fun i => (List.range 50).map (gridTable i)) = gridValues := by
  rw [show List.range 24 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] by decide +kernel]
  simp only [gridValues, List.map_cons, List.map_nil,
    g0_eq, g1_eq, g2_eq, g3_eq, g4_eq, g5_eq,
    g6_eq, g7_eq, g8_eq, g9_eq, g10_eq, g11_eq,
    g12_eq, g13_eq, g14_eq, g15_eq, g16_eq, g17_eq,
    g18_eq, g19_eq, g20_eq, g21_eq, g22_eq, g23_eq]

end Basis

open Bernstein

/-- Data required at one root of the fixed D128 partition. -/
def RootEvidence (z : Box) (t : Tree) : Prop :=
  ∃ a b m g : Table,
    Radial 128 60 2101268 z a ∧ Angular 128 60 7836 z b ∧
    Precontracted 128 60 Ctab b m ∧ Contracted 128 60 a m g ∧
    CheckedTree M pieces T 60 t z (Rows.base 60 220 z g)

theorem charts_of_roots (h : ∀ p ∈ boxes.zip trees, RootEvidence p.1 p.2) :
    ChartsHold (matrixUpper 128 Ctab) M pieces T := by
  refine charts_of_partition (n := 60) (err := 220) partition.1 partition.2.1 partition.2.2 ?_
  intro p hp
  obtain ⟨a,b,m,g,ha,hb,hm,hg,ht⟩ := h p hp
  rw [Rows.base_eq] at ht
  refine ⟨g,kernel_upper ha hb hm hg ?_,?_⟩
  · exact_mod_cast contraction_budget
  · exact checked_leaves (by norm_num [T])
      (by norm_num [denominator,energyDen,weightDen]) profile ht

theorem exchange_of_roots (h : ∀ p ∈ boxes.zip trees, RootEvidence p.1 p.2) :
    ExchangeBound C :=
  exchange_of_table_charts (charts_of_roots h)

/-- The two input encodings, their approximation and range bounds, and
    the lower bounds on the prescribed leaves suffice. Matrix products
    are derived from the checked integer rows. -/
def CertifiedBox (z : Box) (t : Tree) : Prop :=
  ∃ (i j : ℕ) (a b : Table),
    Basis.xrow i = Basis.front a ∧ Basis.yrow j = Basis.back 258 b ∧
    Radial 128 60 2101268 z a ∧ Angular 128 60 7836 z b ∧
    (∀ k < 130, ∀ p < 61, |a k p| ≤ 2^59) ∧
    (∀ k < 258, ∀ p < 61, |b k p| ≤ 2^59) ∧
    (∀ k < 130, ∀ p < 61, |Basis.intermediate b k p| ≤ 2^58) ∧
    CheckedTree M pieces T 60 t z
      (Rows.base 60 220 z (Basis.readGrid (Basis.gridTable i j)))

theorem certified_root {z : Box} {t : Tree} (h : CertifiedBox z t) : RootEvidence z t := by
  obtain ⟨i,j,a,b,hx,hy,hr,hu,ha,hb,hm,ht⟩ := h
  obtain ⟨h₁,h₂⟩ := Basis.decode_contractions i j a b hx hy ha hb hm
  exact ⟨a,b,Basis.intermediate b,Basis.readGrid (Basis.gridTable i j),hr,hu,h₁,h₂,ht⟩

theorem exchange_of_certified_boxes (h : ∀ p ∈ boxes.zip trees, CertifiedBox p.1 p.2) :
    ExchangeBound C :=
  exchange_of_roots fun p hp => certified_root (h p hp)

open Basis.AxisCheck

theorem cachedGrid_eq {i j : ℕ} (hi : i < 24) (hj : j < 50) :
    cachedGrid i j = Basis.gridTable i j := by
  unfold cachedGrid
  rw [← Basis.gridValues_eq, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some, List.getElem?_map, List.getElem?_range hj]
  rfl

def TreeCertificate (i j : ℕ) :=
  CheckedTree M pieces T 60 (treeAt i j) (boxAt i j)
    (Rows.base 60 220 (boxAt i j) (Basis.readGrid (cachedGrid i j)))

theorem certified_of_tree {i j : ℕ} (hi : i < 24) (hj : j < 50)
    (hx : RadialCertificate i) (hy : AngularCertificate j) (ht : TreeCertificate i j) :
    CertifiedBox (boxAt i j) (treeAt i j) := by
  obtain ⟨a,ha,ba,hr⟩ := hx
  obtain ⟨b,hb,bb,bm,hu⟩ := hy
  unfold TreeCertificate at ht
  rw [cachedGrid_eq hi hj] at ht
  exact ⟨i,j,a,b,ha,hb,hr _ rfl,hu _ rfl rfl,ba,bb,bm,ht⟩

theorem certified_packed {i j x : ℕ} {credit : Method → Box → ℕ}
    (hi : i < 24) (hj : j < 50)
    (hx : Bisect.Models x (Rows.base 60 220 (boxAt i j) (Basis.readGrid (cachedGrid i j))))
    (hv : Bisect.verify credit (treeAt i j) (boxAt i j) x = true)
    (hc : Credits M pieces T credit (treeAt i j) (boxAt i j)) :
    CertifiedBox (boxAt i j) (treeAt i j) :=
  certified_of_tree hi hj (all_radial i hi) (all_angular j hj) (packed_tree hx hv hc)

theorem simple_tree {i j : ℕ} (hi : i < 24)
    (hj : j ∈ simpleRows[i]?.getD []) : TreeCertificate i j := by
  have row := List.all_eq_true.mp simpleRows_ok i (List.mem_range.mpr hi)
  have test := List.all_eq_true.mp row j hj
  rw [simpleCheck,Bool.and_eq_true] at test
  exact Simple.simple_sound test.1 test.2 M pieces T

theorem simple_box {i j : ℕ} (hi : i < 24) (hj : j < 50)
    (h : j ∈ simpleRows[i]?.getD []) : CertifiedBox (boxAt i j) (treeAt i j) :=
  certified_of_tree hi hj (all_radial i hi) (all_angular j hj) (simple_tree hi h)

theorem certified_of_remaining
    (h : ∀ i < 24, ∀ j < 50, j ∉ simpleRows[i]?.getD [] → TreeCertificate i j) :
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
    (h : ∀ i < 24, ∀ j < 50, ProfileCertificate i j) :
    ∀ p ∈ boxes.zip trees, CertifiedBox p.1 p.2 := by
  apply certified_of_remaining
  intro i hi j hj hj'
  obtain hs | ⟨x,hx,hb⟩ := prepared_all i hi j hj
  · exact (hj' hs).elim
  have hm := initial_sound hx
  rw [input_eq] at hm
  exact basic_sound profile hm hb (h i hi j hj)

theorem exchange_of_profiles
    (h : ∀ i < 24, ∀ j < 50, ProfileCertificate i j) : ExchangeBound C :=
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

theorem enhancement_factor : enhancement C < 1173526710847 / 10^12 := Fx_lt

end Stage8Universal.D128
