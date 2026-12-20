import PerdewSunSchurPSD.M1AllDensityMaster

noncomputable section
namespace Stage8Universal
open MeasureTheory PerdewSunSchurPSD
open scoped RealInnerProductSpace ComplexConjugate

/-- A real amplitude in frequency space. Its squared norm scales linearly. -/
structure FourierRow where
  amplitude : ℝ → Space → ℝ
  kernel : ℝ → ℝ → ℝ → ℝ
  mass : ℝ
  measurable : Measurable (fun z : ℝ × Space => amplitude z.1 z.2)
  bounded : ∀ k, ∃ B : ℝ, ∀ a, ‖amplitude a k‖ ≤ B
  square : ∀ {a : ℝ}, 0 ≤ a → Integrable (fun k => amplitude a k ^ 2) ∧
    (∫ k, amplitude a k ^ 2) = mass * a
  fourier : ∀ a b (w : Space), kernel a b ‖w‖ =
    ∫ k, amplitude a k * amplitude b k * Real.cos ⟪w,k⟫

-- The weighted-hole argument from M1AllDensityMaster, with a general Fourier amplitude.
private theorem amplitude_phase (k x y : Space) (u v : ℝ) :
    (((u:ℂ)*planeWave k x)*conj ((v:ℂ)*planeWave k y)).re =
      u*v*Real.cos ⟪x-y,k⟫ := by
  rw [map_mul, Complex.conj_ofReal]
  rw [show ((u:ℂ)*planeWave k x)*(v*(starRingEnd ℂ) (planeWave k y)) =
      ((u*v:ℝ):ℂ)*(planeWave k x*(starRingEnd ℂ) (planeWave k y)) by push_cast; ring]
  rw [Complex.re_ofReal_mul]
  congr 1
  rw [planeWave, planeWave, ← Complex.exp_conj, ← Complex.exp_add, real_inner_comm k (x-y), inner_sub_right]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← sub_eq_add_neg, ← sub_mul,
    ← Complex.ofReal_sub, Complex.exp_ofReal_mul_I_re]

private theorem amplitude_on_pairs (r : FourierRow) {s : PairSpace → ℝ}
    (hs : AEMeasurable s) : AEMeasurable (fun q : Space × PairSpace => r.amplitude (s q.2) q.1) := by
  have h₁ : AEMeasurable (fun q : Space × PairSpace => s q.2) := hs.comp_snd
  have h₂ : AEMeasurable (fun q : Space × PairSpace => q.1) := measurable_fst.aemeasurable
  exact (r.measurable).comp_aemeasurable (h₁.prodMk h₂)

set_option maxHeartbeats 1000000 in
theorem FourierRow.exchange {N : ℕ} (γ : FiniteRankRDM N)
    (r : FourierRow) {s : Space → ℝ}
    (hs : AEMeasurable s) (hsn : ∀ x, 0 ≤ s x)
    (hweight : Integrable (fun z : PairSpace => s z.1 * exchangeHole γ z.1 z.2)) :
    let V (z : PairSpace) := r.kernel (s z.1) (s z.2)
      ‖z.1-z.2‖ * exchangeHole γ z.1 z.2
    Integrable V ∧ 0 ≤ ∫ z, V z := by
  let H (z : PairSpace) := exchangeHole γ z.1 z.2
  let A (k x : Space) := r.amplitude (s x) k
  let P (k x : Space) : ℂ := (A k x:ℂ)*planeWave k x
  let V (x y : Space) := r.kernel (s x) (s y) ‖x-y‖
  have hH : Integrable H := exchangeHole_integrable γ
  have hHn (z) : 0 ≤ H z := exchangeHole_nonneg γ _ _
  have hA (k) : AEMeasurable (A k) :=
    (r.measurable).comp_aemeasurable (hs.prodMk aemeasurable_const)
  have hP (k) : AEStronglyMeasurable (P k) :=
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable (hA k).aestronglyMeasurable).mul
      (show Continuous (planeWave k) by unfold planeWave; fun_prop).aestronglyMeasurable)
  have hPn (k x) : ‖P k x‖ = ‖A k x‖ := by simp [P, planeWave]
  have hW : ∀ (proj : PairSpace → Space),
      AEMeasurable (fun z : PairSpace => s (proj z)) →
      Integrable (fun z => s (proj z)*H z) →
      Integrable (fun q : Space × PairSpace => A q.1 (proj q.2)^2 * H q.2) := by
    intro proj hsp hw
    have hm : AEMeasurable (fun q : Space × PairSpace => A q.1 (proj q.2)) :=
      amplitude_on_pairs r hsp
    apply (integrable_prod_iff' (μ := (volume : Measure Space)) (ν := (volume : Measure PairSpace))
      (f := fun q : Space × PairSpace => A q.1 (proj q.2)^2 * H q.2)
      ((hm.pow_const (2:ℕ)).mul (hH.aemeasurable.comp_snd (μ := (volume : Measure Space)))).aestronglyMeasurable).2
    constructor
    · exact .of_forall fun z => ((r.square (hsn (proj z))).1).mul_const (H z)
    · have he (k z) : ‖A k (proj z)^2 * H z‖ = A k (proj z)^2 * H z :=
        Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hHn z))
      change Integrable (fun z : PairSpace => ∫ k : Space, ‖A k (proj z)^2 * H z‖)
      simp_rw [he, integral_mul_const]
      change Integrable (fun z : PairSpace => (∫ k, r.amplitude (s (proj z)) k ^ 2)*H z)
      simp_rw [fun z => (r.square (hsn (proj z))).2]
      simpa only [mul_assoc] using hw.const_mul (r.mass)
  have hWx := hW Prod.fst hs.comp_fst hweight
  have hWy := hW Prod.snd hs.comp_snd (by
    have h := hweight.swap
    change Integrable (fun z : PairSpace => s z.2 * exchangeHole γ z.2 z.1) at h
    exact h.congr (.of_forall fun z => by
      dsimp only [H]; rw [exchangeHole_symm γ z.2 z.1]))
  let T (q : Space × PairSpace) := (P q.1 q.2.1 * conj (P q.1 q.2.2)).re * H q.2
  have hTx (q : Space × PairSpace) : T q =
      A q.1 q.2.1 * A q.1 q.2.2 * Real.cos ⟪q.2.1-q.2.2,q.1⟫ * H q.2 := by
    simp only [T, P, amplitude_phase]
  have hx : AEMeasurable (fun q : Space × PairSpace => A q.1 q.2.1) :=
    amplitude_on_pairs r (s := fun z => s z.1) hs.comp_fst
  have hy : AEMeasurable (fun q : Space × PairSpace => A q.1 q.2.2) :=
    amplitude_on_pairs r (s := fun z => s z.2) hs.comp_snd
  have hT : Integrable T := by
    apply (hWx.add hWy).mono'
    · simp_rw [funext hTx]
      exact ((((hx.mul hy).mul (by fun_prop)).mul hH.aemeasurable.comp_snd).aestronglyMeasurable)
    · apply Filter.Eventually.of_forall
      intro q
      rw [hTx]
      simp only [norm_mul, Real.norm_of_nonneg (hHn _)]
      change _ ≤ A _ _ ^ 2 * H _ + A _ _ ^ 2 * H _
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (hHn _)
      apply (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.abs_cos_le_one _)).trans
      simp only [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|A q.1 q.2.1|-|A q.1 q.2.2|), sq_abs (A q.1 q.2.1),
        sq_abs (A q.1 q.2.2), sq_nonneg (A q.1 q.2.1), sq_nonneg (A q.1 q.2.2)]
  have hrepr (x y) : V x y = ∫ k, (P k x * conj (P k y)).re := by
    simp_rw [P, amplitude_phase]
    exact r.fourier _ _ _
  have hpair (z : PairSpace) : ∫ k, T (k,z) = V z.1 z.2 * H z := by
    simp only [T, integral_mul_const, ← hrepr]
  have hi : Integrable (fun z : PairSpace => V z.1 z.2 * H z) := by
    simpa only [← hpair] using hT.integral_prod_right
  refine ⟨hi, ?_⟩
  have hpos := schur_psd_integral_nonneg γ (volume : Measure Space) (fun _ => 1)
    (fun _ => zero_le_one) P (fun k i j => by
      have ho : Integrable (fun x => γ.φ i x * conj (γ.φ j x)) := by
        simpa [mul_comm] using γ.overlap_integrable j i
      obtain ⟨B,hB⟩ := r.bounded k
      exact ho.mul_bdd (hP k) (.of_forall fun x => (hPn k x).trans_le (hB _)))
    (fun k => by
      obtain ⟨B,hB⟩ := r.bounded k
      have h : Integrable (fun z : PairSpace => (H z : ℂ)) := hH.ofReal
      exact (h.mul_bdd (hP k).comp_fst (.of_forall fun z => (hPn k z.1).trans_le (hB _))).mul_bdd
        ((hP k).comp_snd.star) (.of_forall fun z => by simpa using (hPn k z.2).trans_le (hB _)))
    (by simp only [one_mul]; exact hT) (fun x y => V x y)
    (by simpa only [one_mul] using hrepr)
  change 0 ≤ ∫ x, ∫ y, V x y * H (x,y) at hpos
  change 0 ≤ ∫ z : PairSpace, V z.1 z.2 * H z
  rw [show (∫ z : PairSpace, V z.1 z.2 * H z) = _ from integral_prod _ hi]
  exact hpos


def gram {R : ℕ} (rows : Fin R → FourierRow) (a b t : ℝ) :=
  ∑ i, (rows i).kernel a b t

theorem gram_exchange {R N : ℕ} (rows : Fin R → FourierRow) (γ : FiniteRankRDM N)
    (hρ : Integrable fun x => density γ x ^ (4/3:ℝ)) :
    Integrable (fun z : PairSpace => gram rows (densityScale γ z.1) (densityScale γ z.2)
      ‖z.1-z.2‖ * exchangeHole γ z.1 z.2) ∧
    0 ≤ ∫ x, ∫ y, gram rows (densityScale γ x) (densityScale γ y) ‖x-y‖ *
      exchangeHole γ x y := by
  have hm : AEMeasurable (densityScale γ) :=
    ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/3)).comp_aestronglyMeasurable
      (density_integrable γ).aestronglyMeasurable).aemeasurable
  let v (i : Fin R) (z : PairSpace) := (rows i).kernel (densityScale γ z.1)
    (densityScale γ z.2) ‖z.1-z.2‖ * exchangeHole γ z.1 z.2
  have hv (i) : Integrable (v i) ∧ 0 ≤ ∫ z, v i z := (rows i).exchange γ hm
    (fun x => Real.rpow_nonneg (density_nonneg γ x) _) (densityScale_weightedHole_integrable γ hρ)
  simp only [gram, Finset.sum_mul]
  have hi : Integrable fun z => ∑ i, v i z := integrable_finsetSum _ fun i _ => (hv i).1
  refine ⟨hi, ?_⟩
  change 0 ≤ ∫ x, ∫ y, ∑ i, v i (x,y)
  rw [← integral_prod (fun z => ∑ i, v i z) hi,
    show (∫ z : Space × Space, ∑ i, v i z ∂volume.prod volume) = _ from
      integral_finsetSum _ fun i _ => (hv i).1]
  exact Finset.sum_nonneg fun i _ => (hv i).2

end Stage8Universal
