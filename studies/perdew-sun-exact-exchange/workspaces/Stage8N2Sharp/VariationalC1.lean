import Stage8N2Sharp.Truncation

open PerdewSunSchurPSD MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace Stage8N2Sharp

theorem one_bounded : BddAbove oneSet := by
  refine ⟨C2,?_⟩
  rintro _ ⟨_,h,rfl⟩
  exact ratio_le_C2 h

theorem laneEmden_C1 : LaneEmdenBound C1 := by
  intro f hn hi hm _ hI
  have hu : UnitDensity f := ⟨hn,hi,hm,hI⟩
  exact (div_le_iff₀ hu.pos).mp (le_csSup one_bounded
    (show hartreeEnergy f / densityMoment f ∈ oneSet from ⟨f,hu,rfl⟩))

theorem rank2_sharp (γ : FiniteRankRDM 2) (ho : γ.occ = fun _ => 1)
    (hI : Integrable fun x => density γ x^(4/3:ℝ)) :
    exchangeMagnitude γ ≤ C1 * densityMoment (density γ) :=
  rank2_exchange_le γ ho hI laneEmden_C1

def pairDensity (ψ : Fin 2 → Space → ℂ) (x : Space) := ‖ψ 0 x‖^2 + ‖ψ 1 x‖^2

def negExchange (ψ : Fin 2 → Space → ℂ) :=
  ∫ x, ∫ y, coulombHalf x y * ‖ψ 0 x * conj (ψ 0 y) + ψ 1 x * conj (ψ 1 y)‖^2

theorem C2_as_pairs :
    C2 = sSup {r : ℝ | ∃ ψ : Fin 2 → Space → ℂ, (∀ i, MemLp (ψ i) 2 volume) ∧
      (∀ i j, (∫ x, conj (ψ i x)*ψ j x) = if i = j then 1 else 0) ∧
      (Integrable fun x => pairDensity ψ x^(4/3:ℝ)) ∧
      r = negExchange ψ / densityMoment (pairDensity ψ)} := by
  unfold C2
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨γ,ho,hψ,hi,rfl⟩
    have e : density γ = pairDensity γ.φ := by ext; simp [density,ho,Fin.sum_univ_two,pairDensity]
    refine ⟨γ.φ,hψ,γ.orthonormal,by rwa [← e],?_⟩
    simp [exchangeMagnitude,exchangeHole,gamma,ho,Fin.sum_univ_two,negExchange,e]
  · rintro ⟨ψ,hψ,ho,hi,rfl⟩
    have e : density (pairRDM ψ hψ ho) = pairDensity ψ := by
      ext; simp [density,pairDensity,pairRDM,Fin.sum_univ_two]
    refine ⟨pairRDM ψ hψ ho,rfl,hψ,by rwa [e],?_⟩
    rw [e]
    simp [exchangeMagnitude,exchangeHole,gamma,pairRDM,Fin.sum_univ_two,negExchange]

theorem complex_pair_le (ψ : Fin 2 → Space → ℂ) (hψ : ∀ i, MemLp (ψ i) 2 volume)
    (ho : ∀ i j, (∫ x, conj (ψ i x)*ψ j x) = if i = j then 1 else 0)
    (hI : Integrable fun x => pairDensity ψ x^(4/3:ℝ)) {C : ℝ} (hc : LaneEmdenBound C) :
    negExchange ψ ≤ C * densityMoment (pairDensity ψ) := by
  have hd : density (pairRDM ψ hψ ho) = pairDensity ψ := by
    ext x
    simp [density,pairDensity,pairRDM,Fin.sum_univ_two]
  have h := rank2_exchange_le (pairRDM ψ hψ ho) rfl (by rwa [hd]) hc
  rw [hd] at h
  simpa [exchangeMagnitude,exchangeHole,gamma,pairRDM,Fin.sum_univ_two,
    negExchange,densityMoment] using h

theorem complex_pair_sharp (ψ : Fin 2 → Space → ℂ) (hψ : ∀ i, MemLp (ψ i) 2 volume)
    (ho : ∀ i j, (∫ x, conj (ψ i x)*ψ j x) = if i = j then 1 else 0)
    (hI : Integrable fun x => pairDensity ψ x^(4/3:ℝ)) :
    negExchange ψ ≤ C1 * densityMoment (pairDensity ψ) :=
  complex_pair_le ψ hψ ho hI laneEmden_C1

private theorem nonempty : oneSet.Nonempty ∧ twoSet.Nonempty := by
  let s := Metric.ball (0:Space) 1
  let f := s.indicator (fun _ => (1:ℝ))
  have hs : MeasurableSet s := Metric.isOpen_ball.measurableSet
  have hn (x) : 0 ≤ f x := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hm : 0 < ∫ x, f x := by
    unfold f
    rw [integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hi : Integrable f := Integrable.of_integral_ne_zero hm.ne'
  have hI : Integrable fun x => f x^(4/3:ℝ) := by
    apply hi.congr
    refine .of_forall fun x => ?_
    by_cases h : x ∈ s <;> simp [f,h,Real.zero_rpow (by norm_num : (4/3:ℝ) ≠ 0)]
  have hu := normalize_unit hn hi hm hI
  refine ⟨⟨_,_,hu,rfl⟩,⟨_,compact_ratio hu one_pos ?_⟩⟩
  intro x hx
  by_contra! h
  have hx' : x ∉ s := by simpa [s] using h.le
  simp [normalize,f,hx'] at hx

theorem C1_le_C2 : C1 ≤ C2 := by
  apply csSup_le nonempty.1
  rintro _ ⟨_,hu,rfl⟩
  exact ratio_le_C2 hu

theorem C2_le_C1 : C2 ≤ C1 := by
  apply csSup_le nonempty.2
  rintro _ ⟨γ,ho,_,hi,rfl⟩
  exact (div_le_iff₀ (pairMoment_pos γ ho hi)).mpr (rank2_sharp γ ho hi)

theorem C2_eq_C1 : C2 = C1 := le_antisymm C2_le_C1 C1_le_C2

theorem unpolarized (f : Space → ℝ) (hu : UnitDensity f) :
    2 * hartreeEnergy f ≤ C1 / 2^(1/3:ℝ) * densityMoment (fun x => 2*f x) := by
  have h := laneEmden_C1 _ hu.1 hu.2.1 hu.2.2.1 hu.energy hu.2.2.2
  have e : densityMoment (fun x => 2*f x) = 2^(4/3:ℝ) * densityMoment f := by
    unfold densityMoment
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => Real.mul_rpow (by norm_num) (hu.1 x))
  rw [e,show (4/3:ℝ) = 1/3+1 by norm_num,Real.rpow_add (by norm_num : (0:ℝ) < 2),
    Real.rpow_one]
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold densityMoment
  field_simp

theorem doubly_occupied (ψ : Space → ℂ) (hψ : MemLp ψ 2 volume)
    (hm : (∫ x, ‖ψ x‖^2) = 1) (hi : Integrable fun x => (‖ψ x‖^2)^(4/3:ℝ)) :
    2 * hartreeEnergy (fun x => ‖ψ x‖^2) ≤
      C1 / 2^(1/3:ℝ) * densityMoment (fun x => 2*‖ψ x‖^2) :=
  unpolarized _ ⟨fun _ => sq_nonneg _,(memLp_two_iff_integrable_sq_norm hψ.aestronglyMeasurable).mp hψ,hm,hi⟩

theorem spin_exchange (ψ : Space → ℂ) (hψ : MemLp ψ 2 volume)
    (hm : (∫ x, ‖ψ x‖^2) = 1) (hi : Integrable fun x => (‖ψ x‖^2)^(4/3:ℝ)) :
    (∫ x, ∫ y, coulombHalf x y * (2 * ‖ψ x * conj (ψ y)‖^2)) ≤
      C1 / 2^(1/3:ℝ) * densityMoment (fun x => 2*‖ψ x‖^2) := by
  have hd := schur_hartree_of_moment (fun x => ‖ψ x‖^2) (fun _ => sq_nonneg _)
    ((memLp_two_iff_integrable_sq_norm hψ.aestronglyMeasurable).mp hψ) hi
  refine le_trans (le_of_eq ?_) (doubly_occupied ψ hψ hm hi)
  unfold hartreeEnergy coulombPair
  rw [Measure.volume_eq_prod,integral_prod _ hd,← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  simp [mul_pow]
  ring

end Stage8N2Sharp
