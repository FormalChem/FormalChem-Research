import Stage7CClosure.Unconditional
import Stage7CClosure.TraceClass

noncomputable section
namespace Stage7C
open MeasureTheory PerdewSunSchurPSD
open scoped InnerProductSpace

theorem C_pos : 0 < C := by
  unfold C
  positivity

/-- Unconditional single-spin exact-exchange bound for every countable-rank 1-RDM
with Pauli occupations `0 ≤ occ n ≤ 1`, in extended-real form with no integrability
or finite-trace assumption. -/
theorem countable_extended_exchange_unconditional (γ : CountableRankRDM) :
    countableExtendedExchangeMagnitude γ ≤
      ENNReal.ofReal C * countableExtendedDensityMoment γ :=
  countable_extended_exchange_of_finiteRank C_pos
    (fun δ => extended_exchange_unconditional δ) γ

/-- Unconditional spin-unpolarized exact-exchange bound for every countable-rank 1-RDM
in extended-real form, establishing `C / 2^(1/3) < 0.867` (`F_x < 1.174`). -/
theorem countable_extended_unpolarized_unconditional (γ : CountableRankRDM) :
    2 * countableExtendedExchangeMagnitude γ ≤
      ENNReal.ofReal (C / 2 ^ (1 / 3 : ℝ)) *
        ∫⁻ x, (2 * countableDensity γ x) ^ (4 / 3 : ℝ) :=
  countable_extended_unpolarized_of_finiteRank C_pos
    (fun δ => extended_exchange_unconditional δ) γ

/-- Unconditional single-spin Bochner-integral exact-exchange bound for every
countable-rank 1-RDM with a.e. finite density and integrable `ρ^(4/3)`. -/
theorem countable_exchange_unconditional (γ : CountableRankRDM)
    (hγ : ∀ᵐ x, countableDensity γ x < ⊤)
    (hρ : Integrable fun x => countableDensityReal γ x ^ (4 / 3 : ℝ)) :
    countableExchangeMagnitude γ ≤
      C * ∫ x, countableDensityReal γ x ^ (4 / 3 : ℝ) :=
  countable_exchange_of_finiteRank C_pos
    (fun δ => extended_exchange_unconditional δ) γ hγ hρ

/-- Unconditional spin-unpolarized Bochner-integral exact-exchange bound for every
countable-rank 1-RDM with a.e. finite density and integrable `ρ^(4/3)`. -/
theorem countable_unpolarized_unconditional (γ : CountableRankRDM)
    (hγ : ∀ᵐ x, countableDensity γ x < ⊤)
    (hρ : Integrable fun x => countableDensityReal γ x ^ (4 / 3 : ℝ)) :
    2 * countableExchangeMagnitude γ ≤ C / 2 ^ (1 / 3 : ℝ) *
      ∫ x, (2 * countableDensityReal γ x) ^ (4 / 3 : ℝ) :=
  countable_unpolarized_of_finiteRank C_pos
    (fun δ => extended_exchange_unconditional δ) γ hγ hρ

/-- Unconditional single-spin exact-exchange bound for every trace-class 1-RDM
(`∑' n, occ n < ∞`) with integrable `ρ^(4/3)`. -/
theorem traceClass_exchange_unconditional (δ : TraceClassRDM)
    (hδ : Integrable fun x => countableDensityReal δ.toCountableRankRDM x ^ (4 / 3 : ℝ)) :
    countableExchangeMagnitude δ.toCountableRankRDM ≤
      C * ∫ x, countableDensityReal δ.toCountableRankRDM x ^ (4 / 3 : ℝ) :=
  traceClass_exchange_of_finiteRank C_pos
    (fun γ => extended_exchange_unconditional γ) δ hδ

/-- Unconditional spin-unpolarized exact-exchange bound for every trace-class 1-RDM
(`∑' n, occ n < ∞`) with integrable `ρ^(4/3)`. -/
theorem traceClass_unpolarized_unconditional (δ : TraceClassRDM)
    (hδ : Integrable fun x => countableDensityReal δ.toCountableRankRDM x ^ (4 / 3 : ℝ)) :
    2 * countableExchangeMagnitude δ.toCountableRankRDM ≤ C / 2 ^ (1 / 3 : ℝ) *
      ∫ x, (2 * countableDensityReal δ.toCountableRankRDM x) ^ (4 / 3 : ℝ) :=
  traceClass_unpolarized_of_finiteRank C_pos
    (fun γ => extended_exchange_unconditional γ) δ hδ

/-- Unconditional operator-level spectral theorem + exact-exchange bound for every
compact positive self-adjoint operator `0 ≤ T ≤ 1` on `L²(ℝ³, ℂ)`. -/
theorem compact_operator_exchange_unconditional (T : OrbitalL2 →L[ℂ] OrbitalL2)
    (hk : IsCompactOperator T) (h0 : 0 ≤ T) (h1 : T ≤ 1) :
    ∃ (γ : CountableRankRDM) (b : HilbertBasis ℕ ℂ OrbitalL2),
      SpectralRepresentation T γ b ∧
      countableExtendedExchangeMagnitude γ ≤
        ENNReal.ofReal C * countableExtendedDensityMoment γ ∧
      2 * countableExtendedExchangeMagnitude γ ≤
        ENNReal.ofReal (C / 2 ^ (1 / 3 : ℝ)) *
          ∫⁻ x, (2 * countableDensity γ x) ^ (4 / 3 : ℝ) := by
  obtain ⟨γ, b, hspec⟩ := exists_countableRankRDM_of_compact T hk h0 h1
  exact ⟨γ, b, hspec,
    countable_extended_exchange_unconditional γ,
    countable_extended_unpolarized_unconditional γ⟩

/-- Unconditional operator-level spectral theorem + exact-exchange bound for every
trace-class positive self-adjoint operator `0 ≤ T ≤ 1` on `L²(ℝ³, ℂ)`. -/
theorem traceClass_operator_exchange_unconditional (T : OrbitalL2 →L[ℂ] OrbitalL2)
    (hk : IsCompactOperator T) (h0 : 0 ≤ T) (h1 : T ≤ 1)
    (htrace : ∀ b : HilbertBasis ℕ ℂ OrbitalL2, Summable fun n => (⟪b n, T (b n)⟫_ℂ).re) :
    ∃ (δ : TraceClassRDM) (b : HilbertBasis ℕ ℂ OrbitalL2),
      SpectralRepresentation T δ.toCountableRankRDM b ∧
      countableExtendedExchangeMagnitude δ.toCountableRankRDM ≤
        ENNReal.ofReal C * countableExtendedDensityMoment δ.toCountableRankRDM ∧
      (Integrable (fun x => countableDensityReal δ.toCountableRankRDM x ^ (4 / 3 : ℝ)) →
        countableExchangeMagnitude δ.toCountableRankRDM ≤
          C * ∫ x, countableDensityReal δ.toCountableRankRDM x ^ (4 / 3 : ℝ) ∧
        2 * countableExchangeMagnitude δ.toCountableRankRDM ≤ C / 2 ^ (1 / 3 : ℝ) *
          ∫ x, (2 * countableDensityReal δ.toCountableRankRDM x) ^ (4 / 3 : ℝ)) := by
  obtain ⟨δ, b, hspec⟩ := exists_traceClassRDM_of_compact T hk h0 h1 htrace
  exact ⟨δ, b, hspec,
    countable_extended_exchange_unconditional δ.toCountableRankRDM,
    fun hδ => ⟨traceClass_exchange_unconditional δ hδ,
      traceClass_unpolarized_unconditional δ hδ⟩⟩

end Stage7C
