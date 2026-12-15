import Conjectures.CoupledCluster.CCMajorant
import Conjectures.CoupledCluster.CCFoldBifurcation
import Conjectures.CoupledCluster.CCResolventDegree

/-! # Rational majorant, fold and integer CCD smoothness certificates -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace W4_CoupledCluster.CCModelInstances

open CCMajorant CCFoldBifurcation CCResolventDegree
open scoped Matrix

noncomputable section

theorem rs_fails_of_quarter_lt (m : QuarticMajorant) (h₂ : 0 < m.M₂)
    (hβ : 1 / (4 * m.M₂) < m.β₀) : ∀ R : ℝ, 0 < R → m.rsMargin R < m.β₀ := by
  intro R hR
  have h₃ := mul_nonneg (div_nonneg m.hM₃ (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg R)
  have h₄ := mul_nonneg (div_nonneg m.hM₄ (by norm_num : (0 : ℝ) ≤ 6)) (pow_nonneg hR.le 3)
  have hd : m.M₂ * R ≤ m.psiDeriv R := by
    unfold QuarticMajorant.psiDeriv
    linarith only [h₃, h₄]
  apply lt_of_le_of_lt _ hβ
  calc
    m.rsMargin R ≤ (1 - m.M₂ * R) * R := mul_le_mul_of_nonneg_right (sub_le_sub_left hd 1) hR.le
    _ ≤ 1 / (4 * m.M₂) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [sq_nonneg (2 * m.M₂ * R - 1)]

/-! The four coefficients are given in units of 1/10000. The last two
majorants use the preceding solution as center. -/

private def decimalMajorant (b m₂ m₃ m₄ : ℕ) (h₂ : 0 < m₂) : QuarticMajorant where
  β₀ := b / 10000
  M₂ := m₂ / 10000
  M₃ := m₃ / 10000
  M₄ := m₄ / 10000
  hβ₀ := by positivity
  hM₂ := by positivity
  hM₃ := by positivity
  hM₄ := by positivity
  hM_pos := by positivity

/-- Strict RS failure together with the B1 minimum and its two rational radius bounds. -/
def BenchmarkCertificate (m : QuarticMajorant) (r₁ r₂ : ℝ) : Prop :=
  (∀ R : ℝ, 0 < R → m.rsMargin R < m.β₀) ∧ m.phi m.rStar < 0 ∧
    ∃ rMin rMax, m.AnnulusRoots rMin rMax ∧ rMin < r₁ ∧ r₂ < rMax

private theorem benchmark_of_witnesses (m : QuarticMajorant) (r₁ r₂ : ℝ)
    (h₂ : 0 < m.M₂) (hβ : 1 / (4 * m.M₂) < m.β₀)
    (h₁ : 0 ≤ r₁) (h₁₂ : r₁ < r₂)
    (hp₁ : m.phi r₁ < 0) (hd₁ : m.psiDeriv r₁ < 1) (hp₂ : m.phi r₂ < 0) :
    BenchmarkCertificate m r₁ r₂ :=
  ⟨rs_fails_of_quarter_lt m h₂ hβ, m.annulus_bounds_of_witnesses h₁ h₁₂ hp₁ hd₁ hp₂⟩

def h4_rect_r30 : QuarticMajorant := decimalMajorant 3225 11635 0 0 (by decide)

theorem h4_rect_r30_certificate :
    BenchmarkCertificate h4_rect_r30 (431 / 1000) (1288 / 1000) := by
  apply benchmark_of_witnesses <;>
    norm_num [h4_rect_r30, decimalMajorant, QuarticMajorant.phi, QuarticMajorant.psi,
      QuarticMajorant.psiDeriv]

def h4_rect_r28 : QuarticMajorant := decimalMajorant 3420 13655 0 0 (by decide)

theorem h4_rect_r28_certificate :
    BenchmarkCertificate h4_rect_r28 (545 / 1000) (920 / 1000) := by
  apply benchmark_of_witnesses <;>
    norm_num [h4_rect_r28, decimalMajorant, QuarticMajorant.phi, QuarticMajorant.psi,
      QuarticMajorant.psiDeriv]

def h4_oblique_hy35 : QuarticMajorant := decimalMajorant 2101 17288 24098 19514 (by decide)

theorem h4_oblique_hy35_certificate :
    BenchmarkCertificate h4_oblique_hy35 (299 / 1000) (560 / 1000) := by
  apply benchmark_of_witnesses <;>
    norm_num [h4_oblique_hy35, decimalMajorant, QuarticMajorant.phi, QuarticMajorant.psi,
      QuarticMajorant.psiDeriv]

def beh2_z262 : QuarticMajorant := decimalMajorant 2081 12988 9733 3982 (by decide)

theorem beh2_z262_certificate :
    BenchmarkCertificate beh2_z262 (253 / 1000) (953 / 1000) := by
  apply benchmark_of_witnesses <;>
    norm_num [beh2_z262, decimalMajorant, QuarticMajorant.phi, QuarticMajorant.psi,
      QuarticMajorant.psiDeriv]

def beh2_z265 : QuarticMajorant := decimalMajorant 2353 14259 10522 4068 (by decide)

theorem beh2_z265_certificate :
    BenchmarkCertificate beh2_z265 (310 / 1000) (820 / 1000) := by
  apply benchmark_of_witnesses <;>
    norm_num [beh2_z265, decimalMajorant, QuarticMajorant.phi, QuarticMajorant.psi,
      QuarticMajorant.psiDeriv]

def n2_r2068 : QuarticMajorant := decimalMajorant 2828 14581 0 0 (by decide)

theorem n2_r2068_certificate :
    BenchmarkCertificate n2_r2068 (399 / 1000) (972 / 1000) := by
  apply benchmark_of_witnesses <;>
    norm_num [n2_r2068, decimalMajorant, QuarticMajorant.phi, QuarticMajorant.psi,
      QuarticMajorant.psiDeriv]

def beh2_tube_z285 : QuarticMajorant := decimalMajorant 1248 27122 16883 5079 (by decide)

theorem beh2_tube_z285_certificate :
    BenchmarkCertificate beh2_tube_z285 (162 / 1000) (499 / 1000) := by
  apply benchmark_of_witnesses <;>
    norm_num [beh2_tube_z285, decimalMajorant, QuarticMajorant.phi, QuarticMajorant.psi,
      QuarticMajorant.psiDeriv]

def beh2_tube_z2965 : QuarticMajorant := decimalMajorant 1232 27785 14739 4642 (by decide)

theorem beh2_tube_z2965_certificate :
    BenchmarkCertificate beh2_tube_z2965 (160 / 1000) (495 / 1000) := by
  apply benchmark_of_witnesses <;>
    norm_num [beh2_tube_z2965, decimalMajorant, QuarticMajorant.phi, QuarticMajorant.psi,
      QuarticMajorant.psiDeriv]

/-! ## Two-pair symmetric branch -/

def twoPairModel (Δ : ℝ) : TwoPairParams := ⟨Δ, 0, 1 / 5, 6 / 5⟩

def twoPairSubMajorant : QuarticMajorant :=
  symMajorant (twoPairModel (9 / 10)) (by norm_num [twoPairModel])
    (by norm_num [twoPairModel]) (by norm_num [twoPairModel])

theorem twoPair_subcritical_certificate :
    let p := twoPairModel (9 / 10)
    let m := twoPairSubMajorant
    0 < discSym p ∧ (∀ R > 0, m.rsMargin R < m.β₀) ∧ m.phi m.rStar < 0 ∧
      m.AnnulusRoots |xPhys p| |xSpur p| ∧
      ∀ rMin rMax, m.AnnulusRoots rMin rMax → rMin = |xPhys p| ∧ rMax = |xSpur p| := by
  dsimp only
  have hd : 0 < discSym (twoPairModel (9 / 10)) := by norm_num [discSym, twoPairModel]
  refine ⟨hd, rs_fails_of_quarter_lt _ ?_ ?_, ?_, zero_slack_radii_exact _ _ _ _ hd⟩
  · norm_num [twoPairSubMajorant, symMajorant, twoPairModel]
  · norm_num [twoPairSubMajorant, symMajorant, twoPairModel]
  · apply twoPairSubMajorant.phi_rStar_lt_zero_of_witness
    exact ⟨1 / 2, by norm_num, by norm_num [twoPairSubMajorant, QuarticMajorant.phi,
      QuarticMajorant.psi, symMajorant, twoPairModel]⟩

/-- The second subcritical parameter set has two rational diagonal roots. -/
theorem twoPair_rational_roots_certificate :
    let p : TwoPairParams := ⟨3 / 5, 0, 1 / 5, 4 / 5⟩
    let m := symMajorant p (by norm_num) (by norm_num) (by norm_num)
    discSym p = 1 / 25 ∧ xPhys p = -1 / 2 ∧ xSpur p = -1 ∧
      (∀ R > 0, m.rsMargin R < m.β₀) ∧ m.phi m.rStar < 0 ∧
      m.AnnulusRoots (1 / 2) 1 := by
  dsimp only
  let p : TwoPairParams := ⟨3 / 5, 0, 1 / 5, 4 / 5⟩
  have hd : discSym p = 1 / 25 := by norm_num [discSym, p]
  have hp : xPhys p = -1 / 2 := by norm_num [xPhys, hd, p, Real.sqrt_div]
  have hs : xSpur p = -1 := by norm_num [xSpur, hd, p, Real.sqrt_div]
  refine ⟨hd, hp, hs, rs_fails_of_quarter_lt _ ?_ ?_, ?_, ?_⟩
  · norm_num [symMajorant]
  · norm_num [symMajorant]
  · apply QuarticMajorant.phi_rStar_lt_zero_of_witness
    exact ⟨3 / 4, by norm_num, by norm_num [QuarticMajorant.phi, QuarticMajorant.psi, symMajorant]⟩
  · have H := (zero_slack_radii_exact p (by norm_num [p]) (by norm_num [p])
      (by norm_num [p]) (by rw [hd]; norm_num)).1
    norm_num [hp, hs] at H
    exact H

theorem twoPair_fold_certificate :
    let p := twoPairModel (4 / 5)
    discSym p = 0 ∧ f₁ p (-1 / 2) (-1 / 2) = 0 ∧ f₂ p (-1 / 2) (-1 / 2) = 0 ∧
      twoPairJacDet p (-1 / 2) (-1 / 2) = 0 := by
  norm_num [twoPairModel, discSym, f₁, f₂, twoPairJacDet]

theorem twoPair_supercritical_certificate :
    let p := twoPairModel (3 / 5)
    discSym p < 0 ∧
      (∀ x : ℝ, f₁ p x x = 4 / 5 * (x + 3 / 8) ^ 2 + 7 / 80) ∧
      (hermiteMat2 (4 / 5) (3 / 5) (1 / 5)).det < 0 ∧
      (∀ x : ℝ, f₁ p x x ≠ 0) ∧ ∃ z : ℂ, z.im ≠ 0 ∧ z ≠ starRingEnd ℂ z ∧
        f₁C p z z = 0 ∧ f₂C p z z = 0 ∧
        f₁C p (starRingEnd ℂ z) (starRingEnd ℂ z) = 0 ∧
        f₂C p (starRingEnd ℂ z) (starRingEnd ℂ z) = 0 := by
  dsimp only
  have hd : discSym (twoPairModel (3 / 5)) < 0 := by norm_num [discSym, twoPairModel]
  refine ⟨hd, ?_, ?_, twoPair_supercritical_complex_conjugate_pair _
    (by norm_num [twoPairModel]) hd⟩
  · intro x
    dsimp [f₁, twoPairModel]
    ring
  · rw [hermiteMat2_det _ _ _ (by norm_num)]
    norm_num

/-! ## Full rank at the integer witness on Z(5,10) -/

theorem z510_predicted_degree :
    (ccdVars 5 5 - ccdQuads 5 5 + 2) * 2 ^ (ccdQuads 5 5) - 1 = 2583691263 := by decide

/-- Lexicographic rank of a two-element subset of `Fin 5`. -/
private def pairIndex (p : Pair 5) : ℕ :=
  let i := p.val.1.val
  i * (9 - i) / 2 + p.val.2.val - i - 1

private theorem pairIndex_lt : ∀ p : Pair 5, pairIndex p < 10 := by decide

/-- Integer amplitudes in the excitation ordering of `z510_lean_witness.json`. -/
def t510Z (e : DoubleExc 5 5) : ℤ :=
  let row : Vector ℤ 10 := match e.1.val.1.val, e.1.val.2.val with
    | 0, 1 => #v[0, 0, 0, 2, 0, 0, 0, 0, 0, -2]
    | 0, 2 => #v[-2, 0, -1, -4, 1, 1, -4, 0, 0, 0]
    | 0, 3 => #v[0, -2, 0, -2, 0, 0, 0, -5, 2, 0]
    | 0, 4 => #v[0, -1, 0, 0, 7, 0, 0, -9, 0, 2]
    | 1, 2 => #v[0, -1, 0, 0, -1, -1, 1, 1, 0, 1]
    | 1, 3 => #v[1, 1, 1, 0, 0, 0, 0, 1, 0, 1]
    | 1, 4 => #v[0, 0, 0, -1, -1, -1, -1, 1, 1, 1]
    | _, _ => Vector.replicate 10 0
  row[pairIndex e.2]'(pairIndex_lt e.2)

def t510 (e : DoubleExc 5 5) : ℚ := t510Z e

private def pairAt (i : Fin 10) : Pair 5 :=
  let pair (a b : Fin 5) (h : a < b := by decide) : Pair 5 := ⟨(a,b),h⟩
  ![pair 0 1, pair 0 2, pair 0 3, pair 0 4, pair 1 2,
    pair 1 3, pair 1 4, pair 2 3, pair 2 4, pair 3 4] i

/-- Excitation at each of the 25 pivot columns, in witness order. -/
def z510Pivot (k : Fin 25) : DoubleExc 5 5 :=
  let columns : Vector (Fin 100) 25 := #v[
    10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80]
  let j := columns[k]
  (pairAt (j.divNat (m := 10) (n := 10)), pairAt (j.modNat (m := 10) (n := 10)))

/-- Quadruples in lexicographic order omit orbital 4, 3, 2, 1, 0 respectively. -/
private def skip (i : Fin 5) : Fin 4 ↪o Fin 5 := Fin.succAboveOrderEmb i.rev

private def quadAt (i : Fin 5) : Quad4 5 :=
  ⟨Finset.univ.map (skip i).toEmbedding, by simp⟩

private theorem quadAt_sorted (i : Fin 5) :
    (quadAt i).val.orderEmbOfFin (quadAt i).property = skip i :=
  (Finset.orderEmbOfFin_unique' _ fun j => Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩).symm

private def quadEquiv : Fin 5 ≃ Quad4 5 :=
  Equiv.ofBijective quadAt ((Fintype.bijective_iff_injective_and_card _).2
    ⟨by change ∀ ⦃i j : Fin 5⦄, quadAt i = quadAt j → i = j; decide,
      by rw [card_quad4, Fintype.card_fin]; decide⟩)

private def rowEquiv : Fin 25 ≃ QuadExc 5 5 :=
  finProdFinEquiv.symm.trans (quadEquiv.prodCongr quadEquiv)

private def bEntry (k j : Fin 25) : ℤ :=
  let rows : Vector (Vector ℤ 25) 25 := #v[
    #v[350, -350, 700, 0, 0, -700, 700, -700, 0, 350, 1400, 0, -350, -700, 0, 154, -1008, -238, -854, -112, 2632, -924, 1554, 0, 0],
    #v[-350, 350, -350, 350, 0, 700, -350, 350, -350, 0, -1050, 0, 350, 700, 0, -154, 1008, 238, 854, 112, -2632, 924, -854, 700, 0],
    #v[0, 0, 350, 350, 0, -350, 350, -350, -350, 350, 350, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 700, 700, 0],
    #v[350, -350, 700, 350, -350, -700, 700, -1050, -350, 700, 1050, 0, 0, 0, -350, -126, 252, -378, 126, 28, -308, 56, 1274, 700, 0],
    #v[-350, 350, -350, 0, 350, 700, -700, 700, 0, -350, -700, 0, 0, 0, 350, 126, -252, 378, -126, -28, 308, -56, -574, 0, 0],
    #v[0, 0, 350, 0, 350, -350, 350, -350, 0, 0, 700, 0, -350, -700, 350, 140, -630, 70, -490, -70, 1820, -840, 840, 0, 0],
    #v[0, -350, 350, 350, -350, 0, 350, -700, -700, 700, 0, 0, 350, 700, -350, -140, 630, -70, 490, 70, -1120, 140, 560, 700, 0],
    #v[0, 0, 0, 350, -350, 350, 0, -350, -700, 350, -350, 0, 350, 700, -350, -280, 1260, -140, 980, 140, -2940, 980, -280, 700, 0],
    #v[350, 0, 350, 0, 0, -700, 700, -700, 0, 350, 1050, 0, -350, -700, 0, -126, 252, -378, 126, 28, -308, 56, 574, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 350, -350, 350, 0, -350, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[-350, 0, 0, 350, -350, 700, -350, 0, -700, 350, -1050, 350, 350, 1050, 0, -140, 630, -70, 490, 70, -1820, 840, -140, 700, 0],
    #v[-350, 0, 0, 350, -350, 700, -350, 0, -700, 350, -1050, 0, 700, 1050, -350, -140, 630, -70, 490, 70, -1820, 840, -140, 700, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -350, 350, 350, -350, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[-350, 0, 0, 350, -350, 700, -350, 0, -700, 350, -700, 0, 350, 700, 0, -140, 630, -70, 490, 70, -1820, 840, -140, 700, 0],
    #v[-350, 0, 0, 350, -350, 700, -350, 0, -700, 350, -700, 0, 350, 700, -350, -140, 630, -70, 490, 70, -1820, 840, -140, 700, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -175, 0, 0, 0, 0, 0, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -81, 162, -18, 131, 18, -648, 36, -81, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -11, -153, -158, -114, -17, 262, -34, -11, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -18, 36, -4, 68, 4, -144, 8, -18, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -63, 126, -189, 63, 14, -504, 378, -63, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 77, -504, -294, -427, -56, 966, -112, 427, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -14, 28, -42, 14, 42, -112, 84, -14, 0, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -88, 351, 136, 313, 39, -1054, 78, -88, 350, 0],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 66, -307, 73, -191, -73, 528, -496, 416, 350, -350],
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -70, 315, -35, 245, 35, -560, 70, -70, 0, 0]]
  rows[k][j]

/-- Scaled inverse of the pivot minor, indexed by actual quadruple excitations. -/
def B510Z : Matrix (Fin 25) (QuadExc 5 5) ℤ :=
  Matrix.of fun k β => bEntry k (rowEquiv.symm β)

/-- Rational right inverse for the 25 pivot columns of the actual Jacobian. -/
def B510 : Matrix (Fin 25) (QuadExc 5 5) ℚ :=
  (-350 : ℚ)⁻¹ • B510Z.map (Int.castRingHom ℚ)

private def splitPair (H : Fin 4 ↪o Fin 5) (a : Fin 3) (second : Bool) : Pair 5 :=
  let pair (i j : Fin 4) (h : i < j := by decide) : Pair 4 := ⟨(i,j),h⟩
  let p := if second then ![pair 2 3, pair 1 3, pair 1 2] a
    else ![pair 0 1, pair 0 2, pair 0 3] a
  ⟨(H p.val.1, H p.val.2), H.strictMono p.property⟩

private def threeSum {S : Type*} [AddCommGroup S] (f : Fin 3 → S) : S := f 0 + f 1 + f 2

private theorem threeSum_eq {S : Type*} [AddCommGroup S] (f : Fin 3 → S) :
    threeSum f = ∑ i, f i := (Fin.sum_univ_three f).symm

/-- Apply an additive expression to the eighteen signed quadratic monomials.
Choosing the product gives the quadric, choosing its differential gives a Jacobian entry. -/
private def quadSum {S : Type*} [AddCommGroup S]
    (H V : Fin 4 ↪o Fin 5) (term : DoubleExc 5 5 → DoubleExc 5 5 → S) : S :=
  threeSum fun a => threeSum fun b =>
    let h := splitPair H a false
    let h' := splitPair H a true
    let p := splitPair V b false
    let p' := splitPair V b true
    let z := term (h,p) (h',p') + term (h,p') (h',p)
    if decide (a = 1) ^^ decide (b = 1) then -z else z

private theorem map_quadSum {S T : Type*} [AddCommGroup S] [AddCommGroup T]
    (f : S →+ T) (H V : Fin 4 ↪o Fin 5) (term : DoubleExc 5 5 → DoubleExc 5 5 → S) :
    f (quadSum H V term) = quadSum H V (fun i j => f (term i j)) := by
  simp [quadSum, threeSum_eq, apply_ite f]

private theorem ccdQuad_eq (α : QuadExc 5 5) :
    ccdQuad ℚ 5 5 α = quadSum (α.1.val.orderEmbOfFin α.1.property)
      (α.2.val.orderEmbOfFin α.2.property) (fun u v => MvPolynomial.X u * MvPolynomial.X v) := by
  simp only [quadSum, threeSum_eq]
  rfl

private abbrev holeRow (i : Fin 25) : Fin 5 := i.divNat (m := 5) (n := 5)
private abbrev virtualRow (i : Fin 25) : Fin 5 := i.modNat (m := 5) (n := 5)

private theorem ccdQuad_at (i : Fin 25) :
    ccdQuad ℚ 5 5 (rowEquiv i) = quadSum (skip (holeRow i)) (skip (virtualRow i))
      (fun u v => MvPolynomial.X u * MvPolynomial.X v) := by
  rw [ccdQuad_eq]
  change quadSum ((quadAt (holeRow i)).val.orderEmbOfFin _)
    ((quadAt (virtualRow i)).val.orderEmbOfFin _) _ = _
  rw [quadAt_sorted, quadAt_sorted]

private def evalZ (i : Fin 25) : ℤ :=
  quadSum (skip (holeRow i)) (skip (virtualRow i)) (fun u v => t510Z u * t510Z v)

private def derivTermZ (e u v : DoubleExc 5 5) : ℤ :=
  (if u = e then t510Z v else 0) + (if v = e then t510Z u else 0)

private def jacZ (i : Fin 25) (e : DoubleExc 5 5) : ℤ :=
  quadSum (skip (holeRow i)) (skip (virtualRow i)) (derivTermZ e)

private theorem eq_cast_quadSum {S : Type*} [AddCommGroup S]
    (f : S →+ ℚ) (H V : Fin 4 ↪o Fin 5) (term : DoubleExc 5 5 → DoubleExc 5 5 → S)
    (z : DoubleExc 5 5 → DoubleExc 5 5 → ℤ)
    (h : ∀ u v, f (term u v) = (z u v : ℚ)) :
    f (quadSum H V term) = ((quadSum H V z : ℤ) : ℚ) := by
  calc
    f _ = _ := map_quadSum f H V term
    _ = quadSum H V (fun u v => (Int.castAddHom ℚ) (z u v)) := by simp only [h, Int.coe_castAddHom]
    _ = _ := (map_quadSum (Int.castAddHom ℚ) H V z).symm

private theorem eval_at (i : Fin 25) :
    MvPolynomial.eval t510 (ccdQuad ℚ 5 5 (rowEquiv i)) = (evalZ i : ℚ) := by
  rw [ccdQuad_at]
  refine eq_cast_quadSum (MvPolynomial.eval t510).toAddMonoidHom
    (skip (holeRow i)) (skip (virtualRow i)) (fun u v => MvPolynomial.X u * MvPolynomial.X v)
    (fun u v => t510Z u * t510Z v) ?_
  intro u v
  change MvPolynomial.eval t510 (MvPolynomial.X u * MvPolynomial.X v) = _
  simp [t510]

private theorem jac_at (i : Fin 25) (e : DoubleExc 5 5) :
    ccdJacobian ℚ 5 5 t510 (rowEquiv i) e = (jacZ i e : ℚ) := by
  change MvPolynomial.eval t510 (MvPolynomial.pderiv e _) = _
  rw [ccdQuad_at]
  refine eq_cast_quadSum ((MvPolynomial.eval t510).toAddMonoidHom.comp
    (MvPolynomial.pderiv e).toLinearMap.toAddMonoidHom) (skip (holeRow i)) (skip (virtualRow i))
    (fun u v => MvPolynomial.X u * MvPolynomial.X v) (derivTermZ e) ?_
  intro u v
  change MvPolynomial.eval t510 (MvPolynomial.pderiv e (MvPolynomial.X u * MvPolynomial.X v)) = _
  by_cases hu : u = e <;> by_cases hv : v = e <;>
    simp [derivTermZ, t510, hu, hv]

set_option maxRecDepth 8192 in
private theorem evalZ_zero : ∀ i : Fin 25, evalZ i = 0 := by decide +kernel

theorem z510_witness_on_variety (α : QuadExc 5 5) :
    MvPolynomial.eval t510 (ccdQuad ℚ 5 5 α) = 0 := by
  obtain ⟨i, rfl⟩ := rowEquiv.surjective α
  rw [eval_at, evalZ_zero, Int.cast_zero]

/-- The pivot minor has only 102 nonzero entries. Storing its rows sparsely
lets the kernel verify the product using only those entries. -/
private def minorRow (i : Fin 25) : List (Fin 25 × ℤ) :=
  let rows : Vector (List (Fin 25 × ℤ)) 25 := #v[
    [(0, -1), (4, -1), (5, 1), (7, -1), (9, 1), (10, 1), (11, -1), (14, 1)],
    [(6, 1), (8, -1), (10, -1), (12, -1), (19, 2)],
    [(0, -1), (6, 1), (9, 1), (11, -1), (12, -1), (15, -2), (20, 2)],
    [(1, -1), (3, -1), (8, 1), (10, 1), (12, 1), (16, -2), (22, 2)],
    [(4, -1), (6, -1), (13, 1), (19, -2)],
    [(0, -1), (1, -1), (2, 1)],
    [(0, -1), (1, -1), (3, 1), (4, 1)],
    [(0, -1), (2, -1), (3, 1), (5, 1), (24, -2)],
    [(1, -1), (2, 1), (3, -1), (7, 1)],
    [(4, -1), (5, 1), (6, -1), (7, 1), (8, -1)],
    [(9, -1), (10, -1), (11, 1)],
    [(9, -1), (10, -1), (12, 1), (13, 1)],
    [(9, -1), (11, -1), (12, 1), (14, 1)],
    [(10, -1), (11, 1), (12, -1)],
    [(13, -1), (14, 1)],
    [(15, -9), (17, 7), (20, 1), (24, 5)],
    [(18, 7), (21, 1), (24, -2)],
    [(15, 2)],
    [(16, 2), (18, -9)],
    [(19, 2), (21, -9)],
    [(15, 1), (16, 1), (17, -1), (24, -1)],
    [(15, 1), (16, 1), (18, -1), (19, -1)],
    [(15, 1), (17, 1), (18, -1), (20, -1), (24, -1)],
    [(16, 1), (17, -1), (18, 1), (22, -1)],
    [(19, 1), (20, -1), (21, 1), (22, -1), (23, 1)]]
  rows[i]

private def rowAction (r : List (Fin 25 × ℤ)) (v : Fin 25 → ℤ) : ℤ :=
  (r.map fun p => p.2 * v p.1).sum

private def minorEntry (i k : Fin 25) : ℤ :=
  rowAction (minorRow i) (fun l => if l = k then 1 else 0)

private theorem sum_rowAction (r : List (Fin 25 × ℤ)) (v : Fin 25 → ℤ) :
    ∑ k : Fin 25, rowAction r (fun l => if l = k then 1 else 0) * v k = rowAction r v := by
  induction r with
  | nil => simp [rowAction]
  | cons p r ih =>
    simpa [rowAction, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul] using
      congrArg (p.2 * v p.1 + ·) ih

set_option maxRecDepth 8192 in
private theorem minorEntry_correct : ∀ i k : Fin 25, jacZ i (z510Pivot k) = minorEntry i k := by
  decide +kernel

private theorem sparse_product : ∀ i j : Fin 25,
    rowAction (minorRow i) (fun k => bEntry k j) = if i = j then -350 else 0 := by decide +kernel

private theorem scaled_inverse_entries (i j : Fin 25) :
    ∑ k : Fin 25, minorEntry i k * bEntry k j = if i = j then -350 else 0 :=
  (sum_rowAction (minorRow i) (fun k => bEntry k j)).trans (sparse_product i j)

private def pivotInclusion : Matrix (DoubleExc 5 5) (Fin 25) ℚ :=
  Matrix.of fun e k => if e = z510Pivot k then 1 else 0

private theorem pivot_column (α : QuadExc 5 5) (k : Fin 25) :
    (ccdJacobian ℚ 5 5 t510 * pivotInclusion) α k = ccdJacobian ℚ 5 5 t510 α (z510Pivot k) := by
  simp [Matrix.mul_apply, pivotInclusion, mul_ite]

private theorem scaled_inverse :
    ccdJacobian ℚ 5 5 t510 * pivotInclusion * B510Z.map (Int.castRingHom ℚ) =
      (-350 : ℚ) • (1 : Matrix (QuadExc 5 5) (QuadExc 5 5) ℚ) := by
  ext α β
  obtain ⟨i, rfl⟩ := rowEquiv.surjective α
  obtain ⟨j, rfl⟩ := rowEquiv.surjective β
  rw [Matrix.mul_apply]
  simp only [pivot_column, jac_at, minorEntry_correct, Matrix.map_apply, B510Z, Matrix.of_apply,
    Equiv.symm_apply_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  have h := congrArg (Int.castRingHom ℚ) (scaled_inverse_entries i j)
  simpa [apply_ite, mul_ite] using h

private theorem pivot_submatrix :
    ccdJacobian ℚ 5 5 t510 * pivotInclusion = (ccdJacobian ℚ 5 5 t510).submatrix id z510Pivot :=
  Matrix.ext pivot_column

theorem z510_pivot_right_inverse :
    (ccdJacobian ℚ 5 5 t510).submatrix id z510Pivot * B510 = 1 := by
  rw [← pivot_submatrix, B510, Matrix.mul_smul, scaled_inverse, smul_smul]
  norm_num

theorem z510_jacobian_full_rank :
    Function.Surjective (ccdJacobian ℚ 5 5 t510).mulVecLin ∧
      Module.finrank ℚ (LinearMap.range (ccdJacobian ℚ 5 5 t510).mulVecLin) = 25 := by
  let J := ccdJacobian ℚ 5 5 t510
  let B := pivotInclusion * B510
  have hJB : J * B = 1 := by
    change ccdJacobian ℚ 5 5 t510 * (pivotInclusion * B510) = 1
    rw [← Matrix.mul_assoc, pivot_submatrix, z510_pivot_right_inverse]
  have hsurj : Function.Surjective J.mulVecLin := by
    intro y
    exact ⟨B *ᵥ y, by change J *ᵥ (B *ᵥ y) = y; rw [Matrix.mulVec_mulVec, hJB, Matrix.one_mulVec]⟩
  refine ⟨hsurj, ?_⟩
  change Module.finrank ℚ (LinearMap.range J.mulVecLin) = 25
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, card_quadExc]
  decide

end

end W4_CoupledCluster.CCModelInstances
