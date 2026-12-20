import Stage7CClosure.TraceClass
import Stage8Universal.Analytic.BochnerPositivity
import Stage8Universal.Analytic.Charts
import Stage8Universal.Analytic.Thresholds

noncomputable section
namespace Stage8Universal
open MeasureTheory PerdewSunSchurPSD Stage7C Profile
open scoped ENNReal InnerProductSpace
set_option maxHeartbeats 1000000

/-- Analytic conditions on a finite Fourier expansion and its two chart restrictions. -/
structure Reduction (α M : ℝ) (T : ℕ) (ps : List Core.Piece) where
  rank : ℕ
  rows : Fin rank → FourierRow
  G : ℝ → ℝ → ℝ
  symm : ∀ a b r, gram rows a b r = gram rows b a r
  scale : ∀ a b r s, 0 < s → gram rows (s*a) (s*b) (r/s) = s * gram rows a b r
  slice : ∀ θ u, 0 < θ → θ ≤ 1 → 0 < u →
    gram rows 1 θ u = G (α*u) (α*(θ*u)) / (2*u)
  bound : ∀ y x, 0 < x → x ≤ y → 1 + G y x ≤ M
  charts : ChartsHold G M ps T

def majorant (α M : ℝ) (ps : List Core.Piece) (u : ℝ) := g M ps (α*u)/(2*u)

theorem scaled_integral {T m d : ℕ} {ps : List Core.Piece} {α : ℝ} (hα : 0 < α)
    (M : ℝ) (hT : 0 < T) (ho : Core.ordered T m d 0 ps = true) :
    (∫ u in Set.Ioi (0:ℝ), u^2 * majorant α M ps u) = objective T M ps / (2*α^2) := by
  have e := integral_comp_mul_left_Ioi (fun x => x*g M ps x) 0 hα
  rw [mul_zero, smul_eq_mul, g_integral M hT ho] at e
  rw [show objective T M ps / (2*α^2) = (α⁻¹ * objective T M ps) / (2*α) by field_simp,
    ← e, ← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hu' : 0 < u := hu
  unfold majorant
  dsimp only
  field_simp

def ExchangeBound (c : ℝ) : Prop := ∀ {N : ℕ} (γ : FiniteRankRDM N),
  extendedExchangeMagnitude γ ≤ ENNReal.ofReal c * extendedDensityMoment γ

theorem transfer {T m d : ℕ} {ps : List Core.Piece} {α : ℝ}
    (hα : 0 < α) (hT : 0 < T) (hd : 0 < d) (hm : 0 < m)
    (ho : Core.ordered T m d 0 ps = true)
    (r : Reduction α ((m:ℝ)/d) T ps) :
    ExchangeBound (cost α (objective T ((m:ℝ)/d) ps)) := by
  let M : ℝ := m / (d:ℝ)
  have hi := scaled_integral hα M hT ho
  have hp : 0 < objective T M ps := by
    have hn : 0 < node T := by simpa using node_lt hT
    unfold objective M
    positivity
  have hcost : 0 < cost α (objective T M ps) := by unfold cost; positivity
  intro N γ
  by_cases hρ : Integrable (fun x => density γ x ^ (4/3:ℝ))
  · have hv := gram_exchange r.rows γ hρ
    have eq : cost α (objective T ((m:ℝ)/d) ps) = α + 4*Real.pi*
        ∫ u in Set.Ioi (0:ℝ), u^2 * majorant α M ps u := by
      rw [hi]
      unfold M cost
      ring
    rw [eq]
    refine m1_all_density_master_bound_ennreal γ hα _ _ r.symm r.scale (fun _ => hv.1) hv.2
      (fun u hu => div_nonneg (Profile.nonneg hT hd ho (mul_nonneg hα.le hu)) (by positivity))
      ?_ ?_
    · by_contra hn
      rw [integral_undef hn] at hi
      exact (ne_of_lt (by positivity : 0 < objective T M ps / (2*α^2))) hi
    · intro θ hθ u hu
      obtain ⟨hl,hr⟩ := hθ
      have hp' := all_pairs hT hd ho r.bound r.charts (show 0 < α*(θ*u) by positivity)
        (show α*(θ*u) ≤ α*u from mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hu.le hr) hα.le)
      unfold Profile.residual at hp'
      rw [r.slice θ u hl hr hu]
      unfold majorant M
      field_simp
      apply le_of_mul_le_mul_left _ (show 0 < α^6*u^6 by positivity)
      simp only [mul_assoc, mul_left_comm, mul_comm] at hp' ⊢
      linarith only [hp']
  · have htop : extendedDensityMoment γ = ⊤ := by
      by_contra hn
      exact hρ ((lintegral_ofReal_ne_top_iff_integrable
        ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 4/3)).comp_aestronglyMeasurable
          (density_integrable γ).aestronglyMeasurable)
        (.of_forall fun x => Real.rpow_nonneg (density_nonneg γ x) _)).mp hn)
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcost).ne']
    exact le_top

namespace ExchangeBound
variable {c : ℝ} (h : ExchangeBound c) (hc : 0 < c)
include h hc

theorem countableRank (γ : CountableRankRDM) :
    countableExtendedExchangeMagnitude γ ≤ ENNReal.ofReal c * countableExtendedDensityMoment γ :=
  countable_extended_exchange_of_finiteRank hc h γ

theorem unpolarized (γ : CountableRankRDM) :
    2 * countableExtendedExchangeMagnitude γ ≤ ENNReal.ofReal (spin c) *
      ∫⁻ x, (2 * countableDensity γ x) ^ (4/3:ℝ) :=
  countable_extended_unpolarized_of_finiteRank hc h γ

theorem traceClass (δ : TraceClassRDM)
    (hi : Integrable fun x => countableDensityReal δ.toCountableRankRDM x ^ (4/3:ℝ)) :
    countableExchangeMagnitude δ.toCountableRankRDM ≤
      c * ∫ x, countableDensityReal δ.toCountableRankRDM x ^ (4/3:ℝ) ∧
    2 * countableExchangeMagnitude δ.toCountableRankRDM ≤
      spin c * ∫ x, (2 * countableDensityReal δ.toCountableRankRDM x) ^ (4/3:ℝ) :=
  ⟨traceClass_exchange_of_finiteRank hc h δ hi, traceClass_unpolarized_of_finiteRank hc h δ hi⟩

theorem compact_operator (T : OrbitalL2 →L[ℂ] OrbitalL2)
    (hk : IsCompactOperator T) (h0 : 0 ≤ T) (h1 : T ≤ 1) :
    ∃ (γ : CountableRankRDM) (b : HilbertBasis ℕ ℂ OrbitalL2),
      SpectralRepresentation T γ b ∧
      countableExtendedExchangeMagnitude γ ≤ ENNReal.ofReal c * countableExtendedDensityMoment γ ∧
      2 * countableExtendedExchangeMagnitude γ ≤ ENNReal.ofReal (spin c) *
        ∫⁻ x, (2 * countableDensity γ x) ^ (4/3:ℝ) := by
  obtain ⟨γ,b,hs⟩ := exists_countableRankRDM_of_compact T hk h0 h1
  exact ⟨γ,b,hs,h.countableRank hc γ,h.unpolarized hc γ⟩

end ExchangeBound
end Stage8Universal
