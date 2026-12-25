module

public import FormalChemResearch.CoupledCluster.Projective
public import FormalChemResearch.CoupledCluster.Segre
public import FormalChemResearch.CoupledCluster.Truncation

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster.Projective
open Ordered
variable {K L : Type*} [Field K] [Field L] {m s : ℕ} {ι : Type*}

def imageChart (z : Fin (m+1) → L) (γ : ι → L) : Fin m ⊕ ι → L :=
  fun a => Sum.elim (fun i => z 0 * z i.succ / z 0 ^ 2) (fun j => γ j / z 0 ^ 2) a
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
  Fin.cons 1 (fun i => algebraMap (MvPolynomial (Fin m) K) _ (MvPolynomial.X i))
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

variable {A : Type} [CommRing A]

def binomialDegree (p : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (i+1), (Nat.choose i j : ℤ) * 2^(i-j) * ((-1)^j * p j)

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

open PowerSeries
theorem normal_formula (s : ℕ) :
    Segre.sigma s * ((1 + X) * Segre.line ^ s) = C ((2 : ℤ)^s) * X^(s+1) := by
  have ha : Segre.simple * (1 + X) = 1 := invOfUnit_mul _ _ (by simp)
  have hb : invOfUnit Segre.line 1 * Segre.line = 1 := invOfUnit_mul _ _ (by simp [Segre.line])
  calc
    _ = X * (Segre.simple * (1+X)) *
        (2 * X * (invOfUnit Segre.line 1 * Segre.line))^s := by
          unfold Segre.sigma
          simp only [mul_pow]
          ring
    _ = _ := by rw [ha, hb, mul_one, mul_one, map_pow, map_ofNat, mul_pow, pow_succ]; ring

structure IntersectionModel (m s : ℕ) (degree : ℤ) (A : Type) [CommRing A] where
  H : A
  E : A
  D : A →+ ℤ
  normalized : D (H^m) = 1
  S : PowerSeries ℤ
  normal : s < m → S * ((1 + X) * Segre.line ^ s) = C ((2 : ℤ)^s) * X^(s+1)
  exceptional : ∀ j, j+1 ≤ m → D (E^(j+1) * H^(m-(j+1))) =
    if s < m then (-1)^j * coeff (j+1) S else 0
  total : degree = ∑ i ∈ Finset.range (m+1), D (H^(m-i) * (2*H-E)^i)

variable {degree : ℤ}

theorem IntersectionModel.mixed (M : IntersectionModel m s degree A)
    (h : s < m) {i : ℕ} (hi : i ≤ m) :
    M.D (M.H^(m-i) * (2*M.H-M.E)^i) = Segre.delta (Segre.sigma s) i := by
  have hn : M.S = Segre.sigma s := by
    have ne : (1 + (X : PowerSeries ℤ)) * Segre.line^s ≠ 0 := by
      intro hz
      have := congrArg constantCoeff hz
      simp [Segre.line] at this
    exact mul_right_cancel₀ ne ((M.normal h).trans (normal_formula s).symm)
  rw [expand_intersection _ _ _ hi, binomialDegree, Segre.delta]
  have moment (j : ℕ) (hj : j ≤ m) :
      (-1:ℤ)^j * M.D (M.E^j * M.H^(m-j)) =
      (if j = 0 then 1 else 0) - coeff j (Segre.sigma s) := by
    cases j with
    | zero => simp [M.normalized, Segre.sigma]
    | succ j =>
      rw [M.exceptional j hj, ite_eq_left h, hn, pow_succ, ite_eq_right (Nat.succ_ne_zero _),
        zero_sub]
      rw [show ∀ x : ℤ, (-1 : ℤ)^j * -1 * ((-1 : ℤ)^j * x) =
        -(((-1 : ℤ)^j * (-1 : ℤ)^j) * x) by intro x; ring, ← mul_pow]
      simp
  trans ∑ j ∈ Finset.range (i+1), (i.choose j : ℤ) * 2^(i-j) *
    ((if j = 0 then 1 else 0) - coeff j (Segre.sigma s))
  · exact Finset.sum_congr rfl fun j hj => congrArg (_ * ·)
      (moment j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hi))
  · simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    simp

def CenterCondition (γ : Fin s → Ordered.Poly (m+1)) : Prop :=
  if s < m then IsRegularSeq (Fin.cons (MvPolynomial.X 0) γ)
  else ∀ x : Fin (m+1) → ℂ, x 0 = 0 → (∀ i, MvPolynomial.eval x (γ i) = 0) → x = 0

def FultonBridge (γ : Fin s → Ordered.Poly (m+1)) (degree : ℤ) : Prop :=
  (∀ i, (γ i).IsHomogeneous 2) → CenterCondition γ →
  (∀ i : Fin (m+1), (baseIdeal MvPolynomial.X γ).map
       (algebraMap _ (Localization.Away (MvPolynomial.X i : Ordered.Poly (m+1)))) =
    (centerIdeal (MvPolynomial.X 0) γ).map
       (algebraMap _ (Localization.Away (MvPolynomial.X i : Ordered.Poly (m+1))))) →
  Module.finrank (IntermediateField.adjoin ℂ (Set.range (imageChart (genericPoint ℂ m)
    (fun i => MvPolynomial.aeval (genericPoint ℂ m) (γ i))))) (ChartField ℂ m) = 1 →
  ∃ (R : Type) (_ : CommRing R), Nonempty (IntersectionModel m s degree R)

theorem count_of_graph (P : Fin s → Ordered.Poly m) (hs : s < m)
    (hq : ∀ i, (P i).IsHomogeneous 2)
    (hd : CCSD.krullDim (MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range P))) = m-s)
    (hr : RegularityBridge P) (hf : FultonBridge (liftQuadrics P) degree)
    (n : ℤ) (he : ProjectivelySaturated P → n = degree) :
    ProjectivelySaturated P ∧ n = ((m : ℤ)-s+2)*2^s-1 := by
  obtain ⟨hc,hz⟩ := hr hs hq hd
  have sat := projective_bridge P hz
  have hc' : CenterCondition (liftQuadrics P) := by
    rw [CenterCondition, ite_eq_left hs]
    exact hc
  obtain ⟨R,inst,⟨M⟩⟩ := hf (fun i => (hq i).rename_isHomogeneous) hc'
    (baseIdeal_map_away _ _) (map_degree_one _)
  refine ⟨sat, ?_⟩
  rw [he sat, M.total, ← Segre.total hs.le]
  exact Finset.sum_congr rfl fun _ hi => M.mixed hs (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

end FormalChemResearch.CoupledCluster.Projective
