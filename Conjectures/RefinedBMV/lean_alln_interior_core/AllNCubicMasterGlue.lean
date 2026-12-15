import AllNCubicBoundary
import AllNCubicFiniteFrontier
import BivariateTailSound
import FactoredSeriesSound

namespace RefinedBMV.AllNCubic.Interior
open Finset
noncomputable section

/-- Physical normalization and the five disjoint-or-overlapping coefficient
checks. The positive scale permits denominator clearing on the physical chart. -/
structure InteriorTaylorCertificate (N A B : ℕ) where
  count : ℕ
  term : Fin count → Term
  scale : ℝ → ℝ → ℝ → ℝ
  scale_pos : ∀ e, InRange N e → ∀ β q, 0 < β → 0 < q → 0 < scale e β q
  represents : ∀ e (he : InRange N e), ∀ β q, 0 < β → 0 < q →
    scale e β q * uniformInteriorSquare e he.1 β q = ∑ i, (term i).value e β q
  kmin : ℕ
  lmin : ℕ
  tmin : ℕ
  K₀ : ℕ
  L₀ : ℕ
  lcut : ℕ → ℕ
  kcut : ℕ → ℕ
  vanish : ∀ e, InRange N e → ∀ K L, K < kmin ∨ L < lmin ∨ K+L < tmin →
    coeff univ term A B K L e = 0
  rectangle : ∀ e, InRange N e → ∀ K ≥ K₀, ∀ L ≥ L₀, 0 ≤ coeff univ term A B K L e
  betaStrip : ∀ e, InRange N e → ∀ K ≥ kmin, K < K₀ → ∀ L ≥ lcut K, 0 ≤ coeff univ term A B K L e
  qStrip : ∀ e, InRange N e → ∀ L ≥ lmin, L < L₀ → ∀ K ≥ kcut L, 0 ≤ coeff univ term A B K L e
  box : ∀ e, InRange N e → ∀ K L, finiteBox kmin lmin tmin K₀ L₀ lcut kcut K L →
    0 ≤ coeff univ term A B K L e

theorem interior_of_certificate {N A B : ℕ} (cert : InteriorTaylorCertificate N A B)
    {e : ℝ} (he : InRange N e) {β q : ℝ} (hb : 0 < β) (hq : 0 < q) :
    0 ≤ uniformInteriorSquare e he.1 β q := by
  have h := partition_coverage _ _ _ _ _ _ _ _ (cert.vanish e he) (cert.rectangle e he)
    (cert.betaStrip e he) (cert.qStrip e he) (cert.box e he)
  apply nonneg_of_mul_nonneg_right (a := cert.scale e β q) _ (cert.scale_pos e he β q hb hq)
  rw [cert.represents e he β q hb hq]
  exact entire_nonneg univ cert.term A B he.1 hb.le hq.le h

theorem all_n_of_taylor_certificate (N A B : ℕ) (hN : 22 ≤ N)
    (middle : ∀ n, 22 ≤ n → n < N → ∀ d, ConjectureE d n 3 ∧ ConjectureL d n 3 ∧ ConjectureL d 3 n)
    (cert : InteriorTaylorCertificate N A B) :
    ∀ n : ℕ, 1 ≤ n → ∀ d : ℕ, ConjectureE d n 3 ∧ ConjectureL d n 3 ∧ ConjectureL d 3 n := by
  intro n hn d
  by_cases small : n ≤ 21
  · exact ⟨AllNCubicFinite.conjectureE_allDim_m3_le_21 n d hn small,
      AllNCubicFinite.conjectureL_allDim_m3_le_21 n d hn small,
      AllNCubicFinite.conjectureL_allDim_3_n_le_21 n d hn small⟩
  by_cases below : n < N
  · exact middle n (by omega) below d
  apply trace_comparisons_of_uniform_interior n d hn
  intro β q hb hq
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN' : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  apply interior_of_certificate cert _ hb hq
  exact ⟨inv_pos.mpr hn', by rw [one_div]; exact inv_anti₀ hN' (by exact_mod_cast Nat.le_of_not_gt below)⟩

end
end RefinedBMV.AllNCubic.Interior
