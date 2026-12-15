import FactoredSeriesSound
import InteriorForm
import Mathlib.Analysis.Analytic.IsolatedZeros

namespace RefinedBMV.AllNCubic.Interior
open Finset Filter
open scoped Topology
noncomputable section

def boxG (e : ℝ) (he : 0 < e) (β q : ℝ) : ℝ :=
  36 * interiorZ4 e he β q * (boundaryH e he).val β

def boxH (e : ℝ) (he : 0 < e) (β q : ℝ) : ℝ :=
  4 * (boundaryH e he).val (β+q) * (boundaryH e he).val β

def boxP (e : ℝ) (he : 0 < e) (β q : ℝ) : ℝ := 72 * interiorP e he β q

def boxQ (e q : ℝ) : ℝ := (gapL e q)^4

theorem box_factors_identity (e : ℝ) (he : 0 < e) (β q : ℝ) :
    boxG e he β q ^ 2 * boxH e he β q - boxP e he β q ^ 2 * boxQ e q =
      5184 * uniformInteriorSquare e he β q := by
  unfold boxG boxH boxP boxQ uniformInteriorSquare
  ring

private theorem scalarSeriesAt {a : ℕ → ℝ} {F : ℝ → ℝ}
    (h : ∀ x, HasSum (fun i => a i*x^i) (F x)) :
    HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℝ a) 0 := by
  refine ⟨1, ?_, by norm_num, ?_⟩
  · apply (FormalMultilinearSeries.ofScalars ℝ a).le_radius_of_summable (r := 1)
    simpa [FormalMultilinearSeries.ofScalars_norm] using (h 1).summable.norm
  · intro y _
    simpa [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,mul_comm] using h y

private theorem scalarUniqueFromRight {a b : ℕ → ℝ} {F G : ℝ → ℝ}
    (ha : ∀ x, HasSum (fun i => a i*x^i) (F x))
    (hb : ∀ x, HasSum (fun i => b i*x^i) (G x))
    (heq : ∀ x, 0 < x → F x = G x) : a = b := by
  have pa := scalarSeriesAt ha
  have pb := scalarSeriesAt hb
  have h : ∀ᶠ x in 𝓝[>] (0:ℝ), F x = G x := mem_of_superset self_mem_nhdsWithin heq
  apply FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ
  exact pa.eq_formalMultilinearSeries_of_eventually pb
    ((pa.analyticAt.frequently_eq_iff_eventually_eq pb.analyticAt).mp
      (h.frequently.filter_mono (nhdsGT_le_nhdsNE 0)))

theorem box_represents_unique {a b : ℕ → ℕ → ℝ} {F G : ℝ → ℝ → ℝ}
    (ha : Represents a F) (hb : Represents b G)
    (heq : ∀ β q, 0 < β → 0 < q → F β q = G β q) : a = b := by
  let row (c : ℕ → ℕ → ℝ) (i : ℕ) (q : ℝ) := ∑' j, c i j*q^j
  have outer {c : ℕ → ℕ → ℝ} {f : ℝ → ℝ → ℝ} (hc : Represents c f) (q β : ℝ) :
      HasSum (fun i => row c i q*β^i) (f β q) := by
    obtain ⟨u,hu,hU⟩ := hc β q
    simpa only [row,fun i => (hu i).tsum_eq] using hU
  have inner {c : ℕ → ℕ → ℝ} {f : ℝ → ℝ → ℝ} (hc : Represents c f) (i : ℕ) (q : ℝ) :
      HasSum (fun j => c i j*q^j) (row c i q) := by
    obtain ⟨_,hu,_⟩ := hc 0 q
    exact (hu i).summable.hasSum
  funext i
  apply scalarUniqueFromRight (inner ha i) (inner hb i)
  intro q hq
  exact congrFun (scalarUniqueFromRight (outer ha q) (outer hb q) (fun β hb => heq β q hb hq)) i

theorem box_coeff_of_represents {count : ℕ} (term : Fin count → Term)
    (hrep : ∀ e (he : InRange 22 e), ∀ β q, 0 < β → 0 < q →
      (5184 : ℝ)*uniformInteriorSquare e he.1 β q = ∑ i, (term i).value e β q)
    {e : ℝ} (he : InRange 22 e) {a : ℕ → ℕ → ℝ}
    (ha : Represents a (fun β q => Real.exp (20*β+4*q) *
      (boxG e he.1 β q ^ 2 * boxH e he.1 β q - boxP e he.1 β q ^ 2 * boxQ e q)))
    (K L : ℕ) : coeff univ term 20 4 K L e = (K.factorial:ℝ)*L.factorial*a K L := by
  have h := box_represents_unique (sparse_represents univ term 20 4 he.1) ha (by
    intro β q hβ hq
    rw [box_factors_identity, hrep e he β q hβ hq]
    norm_num)
  have hc := congrFun (congrFun h K) L
  change coeff univ term 20 4 K L e / ((K.factorial:ℝ)*L.factorial) = _ at hc
  exact (div_eq_iff (by positivity)).mp hc |>.trans (mul_comm ..)

end
end RefinedBMV.AllNCubic.Interior
