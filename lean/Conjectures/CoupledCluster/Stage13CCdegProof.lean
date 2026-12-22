import Conjectures.CoupledCluster.Stage10Closure.CCGeneralClassificationComplete
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Quadratic graph multidegrees for CCD

The chart, function field, saturation and power series calculations are algebraic.
The last section explicitly separates the geometric input from these calculations.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open W4_CoupledCluster.CCResolventDegree W4_CoupledCluster.CCGlobalCIAndExcess

namespace W4_CoupledCluster.Stage13CCdegProof
noncomputable section

section Ideals

variable {A : Type*} [CommRing A] {m : ℕ} {ι : Type*}

/-- The coordinate with index zero contributes the square. -/
def baseIdeal (z : Fin (m+1) → A) (γ : ι → A) : Ideal A :=
  Ideal.span (Set.range (fun i => z 0 * z i) ∪ Set.range γ)

def centerIdeal (z₀ : A) (γ : ι → A) : Ideal A :=
  Ideal.span (insert z₀ (Set.range γ))

/-- Equality on every standard chart, including the zeroth chart. -/
theorem baseIdeal_map_away (z : Fin (m+1) → A) (γ : ι → A) (i : Fin (m+1)) :
    (baseIdeal z γ).map (algebraMap A (Localization.Away (z i))) =
    (centerIdeal (z 0) γ).map (algebraMap A (Localization.Away (z i))) := by
  let φ := algebraMap A (Localization.Away (z i))
  apply le_antisymm
  · apply Ideal.map_mono
    apply Ideal.span_le.mpr
    rintro _ (⟨j, rfl⟩ | h)
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ h)
  · apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro x (rfl | h)
    · change φ (z 0) ∈ (baseIdeal z γ).map φ
      have hu : IsUnit (φ (z i)) := IsLocalization.Away.algebraMap_isUnit _
      apply (Ideal.unit_mul_mem_iff_mem _ hu).mp
      rw [mul_comm, ← map_mul]
      exact Ideal.mem_map_of_mem φ (Ideal.subset_span (Or.inl ⟨i, rfl⟩))
    · exact Ideal.mem_map_of_mem φ (Ideal.subset_span (Or.inr h))

theorem regular_pow_mem_iff (I : Ideal A) {z₀ : A} (h : IsSMulRegular (A ⧸ I) z₀)
    (f : A) (k : ℕ) : z₀ ^ k * f ∈ I ↔ f ∈ I := by
  refine ⟨fun hf => ?_, I.mul_mem_left _⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply h.pow k
  change z₀ ^ k • Ideal.Quotient.mk I f = z₀ ^ k • (0 : A ⧸ I)
  rw [smul_zero, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hf

def quadricIdeal (z₀ : A) (P y : ι → A) : Ideal A :=
  Ideal.span (Set.range fun j => P j - z₀ * y j)

/-- Adding the hyperplane equation eliminates the homogenizing terms
scheme-theoretically, as needed for the height comparison. -/
theorem center_quadric_eq (z₀ : A) (P y : ι → A) :
    centerIdeal z₀ (fun j => P j - z₀ * y j) = centerIdeal z₀ P := by
  have hz (q : ι → A) : z₀ ∈ centerIdeal z₀ q := Ideal.subset_span (Set.mem_insert _ _)
  have hq (q : ι → A) (j : ι) : q j ∈ centerIdeal z₀ q :=
    Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  apply le_antisymm <;> apply Ideal.span_le.mpr <;> rintro _ (rfl | ⟨j, rfl⟩)
  · exact hz _
  · exact Ideal.sub_mem _ (hq P j) (Ideal.mul_mem_right _ _ (hz P))
  · exact hz _
  · have h := Ideal.add_mem _ (hq (fun j => P j - z₀ * y j) j)
      (Ideal.mul_mem_right (y j) _ (hz _))
    simp only [sub_add_cancel] at h
    exact h

/-- The projective saturation step for the homogenized graph equations. -/
theorem quadric_saturation (z₀ : A) (P y : ι → A)
    (h : IsSMulRegular (A ⧸ quadricIdeal z₀ P y) z₀) :
    {f : A | ∃ k : ℕ, z₀ ^ k * f ∈ quadricIdeal z₀ P y} =
      (quadricIdeal z₀ P y : Set A) := by
  ext f
  exact ⟨fun ⟨k, hk⟩ => (regular_pow_mem_iff _ h f k).mp hk,
    fun hf => ⟨0, (regular_pow_mem_iff _ h f 0).mpr hf⟩⟩

end Ideals

section Chart

variable {K L : Type*} [Field K] [Field L] {m : ℕ} {ι : Type*}

/-- Dehomogenized image coordinates for arbitrary last homogeneous coordinates. -/
def imageChart (z : Fin (m+1) → L) (γ : ι → L) : Fin m ⊕ ι → L :=
  Sum.elim (fun i => z 0 * z i.succ / z 0 ^ 2) (fun j => γ j / z 0 ^ 2)

theorem chart_inverse (z : Fin (m+1) → L) (γ : ι → L) (hz : z 0 ≠ 0) :
    (fun i => imageChart z γ (.inl i)) = fun i => z i.succ / z 0 := by
  funext i
  change z 0 * z i.succ / z 0 ^ 2 = _
  field_simp

/-- Over the generic point of the affine chart, the first block already
generates the full source field. The last coordinates can be arbitrary. -/
theorem image_field_eq_top [Algebra K L] (z : Fin (m+1) → L) (γ : ι → L) (hz : z 0 ≠ 0)
    (hgen : IntermediateField.adjoin K (Set.range fun i : Fin m => z i.succ / z 0) = ⊤) :
    IntermediateField.adjoin K (Set.range (imageChart z γ)) = ⊤ := by
  apply top_unique
  rw [← hgen, IntermediateField.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  exact IntermediateField.subset_adjoin K _ ⟨.inl i, congrFun (chart_inverse z γ hz) i⟩

abbrev ChartField (K : Type*) [Field K] (m : ℕ) := FractionRing (MvPolynomial (Fin m) K)

def genericPoint (K : Type*) [Field K] (m : ℕ) : Fin (m+1) → ChartField K m :=
  Fin.cons 1 fun i => algebraMap (MvPolynomial (Fin m) K) (ChartField K m) (MvPolynomial.X i)

/-- The extension degree on the image is one, even for arbitrary extra
rational functions evaluated on the chart. -/
theorem map_degree_one (γ : ι → ChartField K m) :
    Module.finrank (IntermediateField.adjoin K
      (Set.range (imageChart (genericPoint K m) γ))) (ChartField K m) = 1 := by
  apply IntermediateField.finrank_eq_one_iff_eq_top.mpr
  apply image_field_eq_top _ _ (by simp [genericPoint])
  simp only [genericPoint, Fin.cons_succ, Fin.cons_zero, div_one]
  let φ := IsScalarTower.toAlgHom K (MvPolynomial (Fin m) K) (ChartField K m)
  have he : MvPolynomial.aeval (fun i => φ (MvPolynomial.X i)) = φ := by
    ext i
    rw [MvPolynomial.aeval_X]
  apply top_unique
  intro x _
  obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin m) K) x
  apply (IntermediateField.mem_adjoin_range_iff K _ x).mpr
  refine ⟨a, b, ?_⟩
  change x = MvPolynomial.aeval (fun i => φ (MvPolynomial.X i)) a /
    MvPolynomial.aeval (fun i => φ (MvPolynomial.X i)) b
  rw [he]
  exact hab.symm

end Chart

section Segre
open scoped PowerSeries
open PowerSeries

def linearInv : ℤ⟦X⟧ := PowerSeries.mk fun j => (-1 : ℤ)^j
def doubleH : ℤ⟦X⟧ := 1 + C 2 * X

theorem linearInv_mul : linearInv * (1 + X) = 1 := by
  ext n
  rw [mul_add, mul_one, map_add]
  cases n with
  | zero => simp [linearInv, coeff_mk]
  | succ n => simp [linearInv, coeff_mk, PowerSeries.coeff_one, pow_succ]

theorem doubleH_unit : IsUnit doubleH := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  simp [doubleH]

def segre (s : ℕ) : ℤ⟦X⟧ := PowerSeries.mk (completeIntersectionSegre s)

private theorem segre_explicit (s : ℕ) :
    segre s = linearInv * (↑(doubleH_unit.unit⁻¹ ^ s : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) *
      C ((2 : ℤ)^s) * X^(s+1) := by
  ext j
  rw [segre, coeff_mk]
  rfl

/-- Cancelling the quadratic factors in the integral power series ring. -/
theorem segre_cancel (s : ℕ) :
    segre s * doubleH^s = linearInv * C ((2 : ℤ)^s) * X^(s+1) := by
  have h : (↑(doubleH_unit.unit⁻¹ ^ s : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) * doubleH^s = 1 := by
    conv_lhs => rhs; rw [← doubleH_unit.unit_spec]
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul,
      ← mul_pow, inv_mul_cancel, one_pow, Units.val_one]
  rw [segre_explicit, mul_right_comm, mul_right_comm _ (C _), mul_assoc linearInv, h, mul_one]

theorem segre_denominator (s : ℕ) :
    segre s * ((1 + X) * doubleH^s) = C ((2 : ℤ)^s) * X^(s+1) := by
  rw [mul_comm (1 + X), ← mul_assoc, segre_cancel, mul_right_comm, mul_right_comm _ (C _),
    linearInv_mul, one_mul]

theorem segre_unique {s : ℕ} {S : ℤ⟦X⟧}
    (h : S * ((1 + X) * doubleH^s) = C ((2 : ℤ)^s) * X^(s+1)) : S = segre s := by
  have hu : IsUnit ((1 + X) * doubleH^s) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    simp [doubleH]
  exact hu.mul_left_inj.mp (h.trans (segre_denominator s).symm)

theorem segre_vanish {s j : ℕ} (hj : j ≤ s) : completeIntersectionSegre s j = 0 := by
  rw [← coeff_mk j (completeIntersectionSegre s)]
  rw [← show segre s = PowerSeries.mk (completeIntersectionSegre s) from rfl,
    segre_explicit, coeff_mul_X_pow', ite_eq_right (by omega)]

/-- When i < s the expression with truncated subtraction still gives the
correct coefficient (both series vanish in this degree). -/
theorem correction_coeff (s i : ℕ) :
    coeff i (segre s * doubleH^i) =
      coeff i (linearInv * C ((2 : ℤ)^s) * X^(s+1) * doubleH^(i-s)) := by
  by_cases h : s ≤ i
  · rw [← segre_cancel, mul_assoc, ← pow_add, Nat.add_sub_of_le h]
  · rw [segre_explicit, mul_right_comm _ (X^_), coeff_mul_X_pow', ite_eq_right (by omega),
      mul_right_comm _ (X^_), coeff_mul_X_pow', ite_eq_right (by omega)]

theorem correction_value (s i : ℕ) :
    coeff i (linearInv * C ((2 : ℤ)^s) * X^(s+1) * doubleH^(i-s)) =
      2^i - 2^min i s := by
  rw [← correction_coeff, ← sub_sub_cancel (2^i : ℤ) (coeff i _)]
  have h : fultonDelta (completeIntersectionSegre s) i =
      2^i - coeff i (segre s * doubleH^i) := fultonDelta_coeff _ _
  rw [← h, fultonDelta_complete_intersection]

end Segre

section Intersection

/-- The normalized moments of the exceptional divisor. The zeroth moment
is the degree of the hyperplane class, not a Segre coefficient. -/
def push (s : ℕ) : ℕ → ℤ
  | 0 => 1
  | j+1 => (-1)^j * completeIntersectionSegre s (j+1)

theorem signed_push (s j : ℕ) :
    (-1 : ℤ)^j * push s j = (if j = 0 then 1 else 0) - completeIntersectionSegre s j := by
  cases j with
  | zero => simp [push, segre_vanish (Nat.zero_le s)]
  | succ j =>
    simp only [push, Nat.succ_ne_zero, ite_false, zero_sub, pow_succ]
    rw [show ∀ a : ℤ, (-1 : ℤ)^j * -1 * ((-1 : ℤ)^j * a) =
      -(((-1 : ℤ)^j * (-1 : ℤ)^j) * a) by intro a; ring, ← mul_pow]
    simp

def binomialDegree (p : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (i+1), (i.choose j : ℤ) * 2^(i-j) * ((-1)^j * p j)

theorem binomialDegree_eq_fulton (s i : ℕ) :
    binomialDegree (push s) i = fultonDelta (completeIntersectionSegre s) i := by
  unfold binomialDegree fultonDelta
  simp_rw [signed_push, mul_sub]
  rw [Finset.sum_sub_distrib]
  simp

theorem binomialDegree_tail (s i : ℕ) :
    binomialDegree (push s) i = 2^i - ∑ j ∈ Finset.Icc (s+1) i,
      (i.choose j : ℤ) * 2^(i-j) * completeIntersectionSegre s j := by
  rw [binomialDegree_eq_fulton, fultonDelta]
  congr 1
  symm
  apply Finset.sum_subset
  · exact fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
  · intro j hj hn
    simp only [Finset.mem_range, Finset.mem_Icc] at hj hn
    rw [segre_vanish (by omega : j ≤ s), mul_zero]

variable {A : Type*} [CommRing A]

/-- Binomial expansion in any commutative intersection ring, for any
additive top-degree evaluation. No sign convention is built into the map. -/
theorem expand_intersection (D : A →+ ℤ) (H E : A) {m i : ℕ} (hi : i ≤ m) :
    D (H^(m-i) * (2*H-E)^i) =
      binomialDegree (fun j => D (E^j * H^(m-j))) i := by
  rw [sub_eq_neg_add, add_pow, Finset.mul_sum, map_sum, binomialDegree]
  apply Finset.sum_congr rfl
  intro j hj
  have hji := Finset.mem_range.mp hj
  have heq : H^(m-i) * ((-E)^j * (2 * H)^(i-j) * (↑(i.choose j) : A)) =
      ((i.choose j : ℤ) * 2^(i-j) * (-1)^j) • (E^j * H^(m-j)) := by
    rw [zsmul_eq_mul, show m-j = m-i+(i-j) by omega, pow_add, neg_eq_neg_one_mul,
      mul_pow, mul_pow]
    push_cast
    ring
  rw [heq, map_zsmul, zsmul_eq_mul, Int.cast_id, mul_assoc _ ((-1 : ℤ)^j)]

theorem multidegree (s i : ℕ) : binomialDegree (push s) i = 2^min i s := by
  rw [binomialDegree_eq_fulton, fultonDelta_complete_intersection]

theorem multidegree_coeff (s i : ℕ) :
    binomialDegree (push s) i = 2^i - PowerSeries.coeff i
      (linearInv * PowerSeries.C ((2 : ℤ)^s) * PowerSeries.X^(s+1) * doubleH^(i-s)) := by
  rw [correction_value, sub_sub_cancel, multidegree]

def graphSum (m s : ℕ) : ℤ := ∑ i ∈ Finset.range (m+1), binomialDegree (push s) i

theorem graphSum_ci {m s : ℕ} (h : s ≤ m) :
    graphSum m s = ((m-s+2 : ℕ) : ℤ) * 2^s - 1 := by
  simp only [graphSum, binomialDegree_eq_fulton, fultonDelta_complete_intersection_sum s m h]

theorem graphSum_empty {m s : ℕ} (h : m ≤ s) :
    graphSum m s = 2^(m+1) - 1 := by
  have he : graphSum m s = graphSum m m := by
    apply Finset.sum_congr rfl
    intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [multidegree, multidegree, min_eq_left him, min_eq_left (him.trans h)]
  rw [he, graphSum_ci le_rfl, Nat.sub_self, pow_succ]
  push_cast
  ring

theorem sum_powers_two (m : ℕ) :
    ∑ i ∈ Finset.range (m+1), (2 : ℤ)^i = 2^(m+1) - 1 := by
  rw [← graphSum_empty (m := m) le_rfl]
  apply Finset.sum_congr rfl
  intro i hi
  rw [multidegree, min_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

theorem graphSum_zero (m : ℕ) : graphSum m 0 = (m : ℤ) + 1 := by
  rw [graphSum_ci (Nat.zero_le m), Nat.sub_zero]
  push_cast
  ring

end Intersection

section Geometry

open scoped PowerSeries
open W4_CoupledCluster.CCZ412KrullTools

variable {m s : ℕ}

/-- General quadrics have a regular center or no projective common zero
on the hyperplane at infinity. These conditions suffice in place of genericity. -/
def CenterCondition (γ : Fin s → Poly (m+1)) : Prop :=
  if s < m then IsRegularSeq (Fin.cons (MvPolynomial.X 0) γ)
  else ∀ x : Fin (m+1) → ℂ, x 0 = 0 → (∀ j, MvPolynomial.eval x (γ j) = 0) → x = 0

def genericValues (γ : Fin s → Poly (m+1)) (j : Fin s) : ChartField ℂ m :=
  MvPolynomial.aeval (genericPoint ℂ m) (γ j)

/-- Geometric inputs to the graph degree, with the multidegree sum convention.
D evaluates top intersections on the blowup. The Segre equation is used
only through degree m, so for an empty center all positive moments vanish. -/
structure IntersectionModel (m s : ℕ) (degree : ℤ) (A : Type) [CommRing A] where
  H : A
  E : A
  D : A →+ ℤ
  normalized : D (H^m) = 1
  S : ℤ⟦X⟧
  normal_bundle : s < m → S * ((1 + PowerSeries.X) * doubleH^s) =
    PowerSeries.C ((2 : ℤ)^s) * PowerSeries.X^(s+1)
  exceptional : ∀ j : ℕ, j+1 ≤ m →
    D (E^(j+1) * H^(m-(j+1))) =
      if s < m then (-1)^j * PowerSeries.coeff (j+1) S else 0
  graph : degree = ∑ i ∈ Finset.range (m+1), D (H^(m-i) * (2*H-E)^i)

/-- Fulton/Aluffi input for the specified map. The conclusion supplies
intersection data, without any evaluation of the mixed powers. -/
def FultonBridge (γ : Fin s → Poly (m+1)) (degree : ℤ) : Prop :=
  (∀ j, (γ j).IsHomogeneous 2) → CenterCondition γ →
  (∀ i : Fin (m+1),
    (baseIdeal MvPolynomial.X γ).map
        (algebraMap _ (Localization.Away (MvPolynomial.X i : Poly (m+1)))) =
    (centerIdeal (MvPolynomial.X 0) γ).map
        (algebraMap _ (Localization.Away (MvPolynomial.X i : Poly (m+1))))) →
  Module.finrank (IntermediateField.adjoin ℂ
    (Set.range (imageChart (genericPoint ℂ m) (genericValues γ)))) (ChartField ℂ m) = 1 →
  ∃ (A : Type) (_ : CommRing A), Nonempty (IntersectionModel m s degree A)

variable {A : Type} [CommRing A] {degree : ℤ}

theorem IntersectionModel.moment (M : IntersectionModel m s degree A) (j : ℕ) (hj : j ≤ m) :
    M.D (M.E^j * M.H^(m-j)) = push s j := by
  cases j with
  | zero => simp [push, M.normalized]
  | succ j =>
    rw [M.exceptional j hj, push]
    split
    · next h => rw [segre_unique (M.normal_bundle h), segre, PowerSeries.coeff_mk]
    · rw [segre_vanish (by omega : j+1 ≤ s), mul_zero]

theorem IntersectionModel.mixed (M : IntersectionModel m s degree A) {i : ℕ} (hi : i ≤ m) :
    M.D (M.H^(m-i) * (2*M.H-M.E)^i) = binomialDegree (push s) i := by
  rw [expand_intersection _ _ _ hi]
  apply Finset.sum_congr rfl
  intro j hj
  dsimp only
  rw [M.moment j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hi)]

theorem IntersectionModel.multidegree (M : IntersectionModel m s degree A)
    {i : ℕ} (hi : i ≤ m) :
    M.D (M.H^(m-i) * (2*M.H-M.E)^i) = 2^min i s :=
  (M.mixed hi).trans (Stage13CCdegProof.multidegree s i)

theorem graph_degree (γ : Fin s → Poly (m+1)) (hq : ∀ j, (γ j).IsHomogeneous 2)
    (hc : CenterCondition γ) (hf : FultonBridge γ degree) : degree = graphSum m s := by
  obtain ⟨A, inst, ⟨M⟩⟩ := hf hq hc (baseIdeal_map_away _ _) (map_degree_one _)
  rw [M.graph]
  exact Finset.sum_congr rfl fun i hi => M.mixed (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

theorem conjecture_4_2 (γ : Fin s → Poly (m+1)) (hq : ∀ j, (γ j).IsHomogeneous 2)
    (hc : CenterCondition γ) (hf : FultonBridge γ degree) :
    degree = if s < m then ((m-s+2 : ℕ) : ℤ) * 2^s - 1 else 2^(m+1) - 1 := by
  rw [graph_degree γ hq hc hf]
  split
  · exact graphSum_ci (by omega)
  · exact graphSum_empty (by omega)

end Geometry

section CCD

open W4_CoupledCluster.CCZ412KrullTools
open W4_CoupledCluster.CCZ412CoordBridge (krullDim)
open W4_CoupledCluster.CCGeneralCCDBreakdown
open W4_CoupledCluster.CCGeneralClassificationComplete
open MvPolynomial

variable {m s : ℕ}

/-- Adjoin the homogenizing variable in the first slot. -/
def liftQuadrics (P : Fin s → Poly m) (j : Fin s) : Poly (m+1) :=
  rename Fin.succ (P j)

abbrev GraphRing (m s : ℕ) := MvPolynomial (Fin (m+1) ⊕ Fin s) ℂ

def graphIdeal (P : Fin s → Poly m) : Ideal (GraphRing m s) :=
  quadricIdeal (X (.inl 0)) (fun j => rename Sum.inl (liftQuadrics P j)) (fun j => X (.inr j))

def ProjectivelySaturated (P : Fin s → Poly m) : Prop :=
  {f : GraphRing m s | ∃ k : ℕ, X (.inl 0) ^ k * f ∈ graphIdeal P} =
    (graphIdeal P : Set (GraphRing m s))

theorem projective_bridge (P : Fin s → Poly m)
    (h : IsSMulRegular (GraphRing m s ⧸ graphIdeal P) (X (.inl 0) : GraphRing m s)) :
    ProjectivelySaturated P :=
  quadric_saturation (X (.inl 0) : GraphRing m s)
    (fun j => rename Sum.inl (liftQuadrics P j)) (fun j => X (.inr j)) h

/-- The dimension-to-regularity implications needed from the
Nullstellensatz, height theory and Cohen–Macaulayness. -/
def RegularityBridge (P : Fin s → Poly m) : Prop :=
  s < m → (∀ j, (P j).IsHomogeneous 2) →
  krullDim m (zeroLocus ℂ (Ideal.span (Set.range P))) = m-s →
  IsRegularSeq (Fin.cons (X 0) (liftQuadrics P)) ∧
  IsSMulRegular (GraphRing m s ⧸ graphIdeal P) (X (.inl 0) : GraphRing m s)

/-- Identification of the CC solution count with the graph degree is
separate from the intersection calculation. -/
structure CCGeometry (P : Fin s → Poly m) (ccDegree : ℤ) where
  regularity : RegularityBridge P
  graphDegree : ℤ
  fulton : FultonBridge (liftQuadrics P) graphDegree
  cc_eq_graph : ProjectivelySaturated P → ccDegree = graphDegree

theorem cc_of_dimension (P : Fin s → Poly m) (hs : s < m)
    (hq : ∀ j, (P j).IsHomogeneous 2)
    (hd : krullDim m (zeroLocus ℂ (Ideal.span (Set.range P))) = m-s)
    {d : ℤ} (G : CCGeometry P d) :
    ProjectivelySaturated P ∧ d = graphSum m s := by
  obtain ⟨hr, hz⟩ := G.regularity hs hq hd
  have hsat := projective_bridge P hz
  have hc : CenterCondition (liftQuadrics P) := by
    rw [CenterCondition, ite_eq_left hs]
    exact hr
  exact ⟨hsat, (G.cc_eq_graph hsat).trans (graph_degree _ (fun j =>
    (hq j).rename_isHomogeneous) hc G.fulton)⟩

/-- Four electrons and v virtual orbitals, with the Stage 10 indexing. -/
def ccdFamily (v : ℕ) (j : Fin (ccdQuads 4 v)) : Poly (ccdVars 4 v) :=
  ccdPoly 4 v ((Fintype.equivFinOfCardEq (card_quadExc 4 v)).symm j)

theorem ccdFamily_locus (v : ℕ) :
    zeroLocus ℂ (Ideal.span (Set.range (ccdFamily v))) = ccdZeroLocus 4 v := by
  rw [ccdZeroLocus_eq_zeroLocus]
  have hr : Set.range (ccdFamily v) = Set.range (ccdPoly 4 v) := by
    let e := Fintype.equivFinOfCardEq (card_quadExc 4 v)
    exact e.symm.surjective.range_comp (ccdPoly 4 v)
  rw [hr]
  rfl

theorem four_electron_dimension {v : ℕ} (hv : 4 ≤ v) (hv' : v ≤ 8) :
    krullDim (ccdVars 4 v) (zeroLocus ℂ (Ideal.span (Set.range (ccdFamily v)))) =
      ccdVars 4 v - ccdQuads 4 v := by
  rw [ccdFamily_locus, ccd_complete_intersection_iff_in_six 4 v le_rfl hv]
  interval_cases v <;> decide

theorem four_electron_lt {v : ℕ} (hv : 4 ≤ v) (hv' : v ≤ 8) :
    ccdQuads 4 v < ccdVars 4 v := by
  interval_cases v <;> decide

def ccdSum (n : ℕ) := graphSum (ccdVars 4 (n-4)) (ccdQuads 4 (n-4))

theorem ccdSum_formula {n : ℕ} (hn : 8 ≤ n) (hn' : n ≤ 12) :
    ccdSum n = ((ccdVars 4 (n-4) - ccdQuads 4 (n-4) + 2 : ℕ) : ℤ) *
      2^ccdQuads 4 (n-4) - 1 :=
  graphSum_ci (four_electron_lt (v := n-4) (by omega) (by omega)).le

theorem ccdSum_exact :
    ccdSum 8 = 73 ∧ ccdSum 9 = 1823 ∧ ccdSum 10 = 2523135 ∧
    ccdSum 11 = 3195455668223 ∧ ccdSum 12 = 118059162071741130342399 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [ccdSum_formula (by decide) (by decide)] <;> decide

theorem conjecture_4_3 {n : ℕ} (hn : 8 ≤ n) (hn' : n ≤ 12)
    {d : ℤ} (G : CCGeometry (ccdFamily (n-4)) d) :
    ProjectivelySaturated (ccdFamily (n-4)) ∧ d = ccdSum n := by
  have hv : 4 ≤ n-4 := by omega
  have hv' : n-4 ≤ 8 := by omega
  exact cc_of_dimension _ (four_electron_lt hv hv')
    (fun j => (ccdQuad_isHomogeneous_two ℂ 4 (n-4) _).rename_isHomogeneous)
    (four_electron_dimension hv hv') G

theorem conjecture_4_3_exact (d : ℕ → ℤ)
    (G : ∀ n, 8 ≤ n → n ≤ 12 → CCGeometry (ccdFamily (n-4)) (d n)) :
    d 8 = 73 ∧ d 9 = 1823 ∧ d 10 = 2523135 ∧
    d 11 = 3195455668223 ∧ d 12 = 118059162071741130342399 := by
  have he (n : ℕ) (l : 8 ≤ n) (u : n ≤ 12) := (conjecture_4_3 l u (G n l u)).2
  rw [he 8 (by decide) (by decide), he 9 (by decide) (by decide),
      he 10 (by decide) (by decide), he 11 (by decide) (by decide), he 12 (by decide) (by decide)]
  exact ccdSum_exact

end CCD
end
end W4_CoupledCluster.Stage13CCdegProof
