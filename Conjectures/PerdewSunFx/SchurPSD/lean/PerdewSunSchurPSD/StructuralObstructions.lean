import PerdewSunSchurPSD.M3NonSphericalN2

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped NNReal ComplexConjugate RealInnerProductSpace
noncomputable section

namespace PerdewSunSchurPSD.StructuralObstructions

/-! ## Mellin modulation -/

def phase (u : ℝ) : ℂ := Complex.exp ((u : ℂ) * Complex.I)

private lemma phase_sub (a b : ℝ) : conj (phase a) * phase b = phase (b-a) := by
  rw [phase, phase, ← Complex.exp_conj, ← Complex.exp_add, phase, Complex.ofReal_sub]
  congr 1
  simp
  ring

def mellinModulate (ω : ℝ) (ψ : ℝ → ℂ) (k : ℝ) : ℂ := phase (ω * Real.log k) * ψ k

theorem modulation_transfer_pointwise (ω θ k : ℝ) (hθ : 0 < θ) (hk : k ≠ 0) (ψ : ℝ → ℂ) :
    conj (mellinModulate ω ψ k) * mellinModulate ω ψ (k/θ) =
      phase (-(ω * Real.log θ)) * (conj (ψ k) * ψ (k/θ)) := by
  simp only [mellinModulate, map_mul]
  rw [mul_mul_mul_comm, phase_sub, Real.log_div hk hθ.ne']
  ring_nf

theorem modulation_transfer_cosine_symmetrization (ω θ k K : ℝ) (hθ : 0 < θ)
    (hk : k ≠ 0) (ψ : ℝ → ℂ) :
    let pair := fun t => conj (mellinModulate t ψ k) * mellinModulate t ψ (k/θ)
    let z := conj (ψ k) * ψ (k/θ)
    K * (pair ω).re = K * (Real.cos (ω * Real.log θ) * z.re +
      Real.sin (ω * Real.log θ) * z.im) ∧
    (K * (pair ω).re + K * (pair (-ω)).re)/2 = K * Real.cos (ω * Real.log θ) * z.re := by
  dsimp only
  simp only [modulation_transfer_pointwise _ _ _ hθ hk, phase, Complex.mul_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, neg_mul, neg_neg,
    Real.cos_neg, Real.sin_neg]
  constructor <;> ring

theorem mellin_cosine_kernel_psd {ι : Type*} [Fintype ι] (ω : ℝ) (a c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * Real.cos (ω * (Real.log (a i) - Real.log (a j))) := by
  let u i := c i * Real.cos (ω * Real.log (a i))
  let v i := c i * Real.sin (ω * Real.log (a i))
  have eqn (i j : ι) : c i * c j * Real.cos (ω * (Real.log (a i) - Real.log (a j))) =
      u i * u j + v i * v j := by rw [mul_sub, Real.cos_sub]; dsimp [u, v]; ring
  simp_rw [eqn, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem mellin_cosine_gram_rank_le_two {ι : Type*} [Fintype ι] (ω : ℝ) (a : ι → ℝ) :
    let K : Matrix ι ι ℝ := fun i j => Real.cos (ω * (Real.log (a i) - Real.log (a j)))
    K.PosSemidef ∧ K.rank ≤ 2 := by
  classical
  intro K
  let A : Matrix ι (Fin 2) ℝ := fun i b => if b = 0 then Real.cos (ω*Real.log (a i)) else Real.sin (ω*Real.log (a i))
  have gram : K = A * A.conjTranspose := by
    ext i j
    rw [Matrix.mul_apply]
    change K i j = ∑ b, A i b * star (A j b)
    simp [K, Fin.sum_univ_two, A, mul_sub, Real.cos_sub]
  rw [gram]
  exact ⟨Matrix.posSemidef_self_mul_conjTranspose A,
    (Matrix.rank_mul_le_left _ _).trans (by simpa using A.rank_le_card_width)⟩

/-! ## Spectral caps and positive marked densities -/

def spectralCap (Q : ℝ) := (⌊Q⌋₊ : ℝ) + (Q - ⌊Q⌋₊)^2

private lemma spectralCap_step {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    spectralCap x + a^2 ≤ spectralCap (x+a) := by
  have hf := Nat.floor_le hx
  have hg := Nat.lt_floor_add_one x
  have hxa := add_nonneg hx ha
  by_cases h : x+a < (⌊x⌋₊ : ℝ)+1
  · have e := (Nat.floor_eq_iff hxa).2 ⟨hf.trans (by linarith), h⟩
    simp only [spectralCap, e]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hf) ha]
  · have he : ⌊x+a⌋₊ = ⌊x⌋₊ + 1 := (Nat.floor_eq_iff hxa).2 (by
      push_cast; constructor <;> linarith)
    simp only [spectralCap, he, Nat.cast_add, Nat.cast_one]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hg.le)]

theorem spectral_cap_fQ_sharp {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ 1) :
    (∑ i ∈ s, q i^2) ≤ spectralCap (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [spectralCap]
  | @insert a s ha ih =>
    have hs i hi := hq i (Finset.mem_insert_of_mem hi)
    have h := spectralCap_step (Finset.sum_nonneg fun i hi => (hs i hi).1)
      (hq a (Finset.mem_insert_self ..)).1 (hq a (Finset.mem_insert_self ..)).2
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_comm (q a)]
    linarith only [h, ih hs]

theorem spectral_cap_attained (Q : ℝ) (hQ : 0 ≤ Q) :
    ∃ (n : ℕ) (q : Fin n → ℝ), (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧
      (∑ i, q i) = Q ∧ (∑ i, q i^2) = spectralCap Q := by
  refine ⟨⌊Q⌋₊+1, Fin.cons (Q - ⌊Q⌋₊) (fun _ => 1), ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun _ => ?_) i
    · simpa only [Fin.cons_zero] using And.intro (sub_nonneg.mpr (Nat.floor_le hQ))
        (by linarith only [Nat.lt_floor_add_one Q] : Q - (⌊Q⌋₊ : ℝ) ≤ 1)
    · simp
  · simp [Fin.sum_univ_succ]
  · simp [Fin.sum_univ_succ, spectralCap, add_comm]

theorem ball_accumulation_le_spectral_cap {Q : ℝ} (hQ : 1 ≤ Q) :
    Q - 9/16 * Q^(2/3 : ℝ) + 1/32 ≤ Q - 1/4 ∧ Q - 1/4 ≤ spectralCap Q := by
  constructor
  · linarith only [Real.one_le_rpow hQ (by norm_num : (0:ℝ) ≤ 2/3)]
  · unfold spectralCap
    nlinarith only [sq_nonneg (Q - (⌊Q⌋₊ : ℝ) - 1/2)]

section MarkedDensity

variable {ι : Type*} [Fintype ι]

def markedMass (f : ι → ℝ) := ∑ i, f i
def markedFirst (a f : ι → ℝ) := ∑ i, a i * f i
def markedInverse (a f : ι → ℝ) := ∑ i, f i / (a i)^3

theorem positive_marked_gram_pointwise (a f : ι → ℝ) (ha : ∀ i, 0 < a i) (hf : ∀ i, 0 ≤ f i) :
    let w := markedMass f
    let s := markedFirst a f
    let t := markedInverse a f
    w^4 ≤ s^3 * t ∧ w^(4/3:ℝ) ≤ s^(2/3:ℝ) * (s*t)^(1/3:ℝ) := by
  dsimp only
  let w := markedMass f
  let s := markedFirst a f
  let t := markedInverse a f
  have hw : 0 ≤ w := Finset.sum_nonneg fun i _ => hf i
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => mul_nonneg (ha i).le (hf i)
  have ht : 0 ≤ t := Finset.sum_nonneg fun i _ => div_nonneg (hf i) (pow_nonneg (ha i).le _)
  have hmain : w^4 ≤ s^3 * t := by
    rcases hw.eq_or_lt with hz | hp
    · rw [← hz, zero_pow (by decide : 4 ≠ 0)]; positivity
    have hs' : 0 < s := by
      obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => hf i)).mp hp
      exact Finset.sum_pos' (fun j _ => mul_nonneg (ha j).le (hf j))
        ⟨i, Finset.mem_univ _, mul_pos (ha i) hi⟩
    have hj := Real.zpow_arith_mean_le_arith_mean_zpow Finset.univ (fun i => f i / w) a
      (fun i _ => div_nonneg (hf i) hw) (by rw [← Finset.sum_div]; exact div_self hp.ne')
      (fun i _ => ha i) (-3)
    have e₁ : (∑ i, f i / w * a i) = s/w := by
      dsimp only [s, markedFirst]
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have e₂ : (∑ i, f i / w * a i ^ (-3:ℤ)) = t/w := by
      dsimp [t, markedInverse]
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by simp [_root_.zpow_neg, div_eq_mul_inv]; ring
    rw [e₁, e₂] at hj
    norm_num [_root_.zpow_neg, div_pow] at hj
    field_simp [hp.ne', hs'.ne', hp, hs'] at hj
    nlinarith only [hj]
  refine ⟨hmain, ?_⟩
  change w^(4/3:ℝ) ≤ s^(2/3:ℝ)*(s*t)^(1/3:ℝ)
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
  have cube (x : ℝ) (hx : 0 ≤ x) (p : ℕ) :
      (x^((p:ℝ)/3))^3 = x^p := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hx]
    rw [Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0), Real.rpow_natCast]
  have cw := cube w hw 4
  have cs := cube s hs 2
  have ct := cube (s*t) (mul_nonneg hs ht) 1
  norm_num only [Nat.cast_ofNat, Nat.cast_one, pow_one] at cw cs ct
  rw [mul_pow, cw, cs, ct]
  linarith only [hmain]

private lemma root_memLp (g : Space → ℝ) (hg : Integrable g) (hn : ∀ x, 0 ≤ g x)
    (p : ℝ) (hp : 0 < p) :
    MemLp (fun x => g x^(1/p)) (ENNReal.ofReal p) volume := by
  apply (integrable_norm_rpow_iff ((Real.continuous_rpow_const (show 0 ≤ 1/p by positivity)).comp_aestronglyMeasurable hg.aestronglyMeasurable) (by positivity)
    ENNReal.ofReal_ne_top).mp
  simp only [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg (Real.rpow_nonneg (hn _) _),
    ← Real.rpow_mul (hn _), one_div_mul_cancel hp.ne', Real.rpow_one]
  exact hg

theorem positive_marked_gram_holder_bound (a : ι → ℝ) (f : ι → Space → ℝ)
    (ha : ∀ i, 0 < a i) (hf : ∀ i x, 0 ≤ f i x) :
    let w := fun x => markedMass (fun i => f i x)
    let s := fun x => markedFirst a (fun i => f i x)
    let t := fun x => markedInverse a (fun i => f i x)
    Integrable s → Integrable (fun x => s x * t x) →
      (∫ x, w x ^ (4/3:ℝ)) ≤ (∫ x, s x)^(2/3:ℝ) * (∫ x, s x*t x)^(1/3:ℝ) := by
  intro w s t hI hJ
  have hs (x : Space) : 0 ≤ s x := Finset.sum_nonneg fun i _ => mul_nonneg (ha i).le (hf i x)
  have ht (x : Space) : 0 ≤ t x := Finset.sum_nonneg fun i _ => div_nonneg (hf i x) (pow_nonneg (ha i).le _)
  have hw (x : Space) : 0 ≤ w x := Finset.sum_nonneg fun i _ => hf i x
  have hst x := mul_nonneg (hs x) (ht x)
  have p := root_memLp s hI hs (3/2) (by norm_num)
  have q := root_memLp (fun x => s x * t x) hJ hst 3 (by norm_num)
  have hpq : (3/2:ℝ).HolderConjugate 3 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (.of_forall fun x => Real.rpow_nonneg (hs x) _) (.of_forall fun x => Real.rpow_nonneg (hst x) _) p q
  have := hpq.ennrealOfReal
  have hi := p.integrable_mul q
  have e₁ : (1/(3/2):ℝ) = 2/3 := by norm_num
  rw [e₁] at hi hh
  change Integrable (fun x => s x^(2/3:ℝ) * (s x*t x)^(1/3:ℝ)) at hi
  apply (integral_mono_of_nonneg (.of_forall fun x => Real.rpow_nonneg (hw x) _) hi
    (.of_forall fun x => (positive_marked_gram_pointwise a _ ha (fun i => hf i x)).2)).trans
  simpa only [← Real.rpow_mul (hs _), ← Real.rpow_mul (hst _),
    show (2/3:ℝ)*(3/2) = 1 by norm_num, show (1/3:ℝ)*3 = 1 by norm_num, Real.rpow_one] using hh

theorem positive_marked_gram_coulomb_ceiling (a : ι → ℝ) (f : ι → Space → ℝ)
    (ha : ∀ i, 0 < a i) (hf : ∀ i x, 0 ≤ f i x) (C : ℝ) (hC : LaneEmdenBound C) (hC₀ : 0 ≤ C) :
    let w := fun x => markedMass (fun i => f i x)
    let s := fun x => markedFirst a (fun i => f i x)
    let t := fun x => markedInverse a (fun i => f i x)
    Integrable w → (∫ x, w x) = 1 → HasCoulombEnergy w → Integrable (fun x => w x^(4/3:ℝ)) →
      Integrable s → Integrable (fun x => s x * t x) →
        coulombPair w w ≤ C*((∫ x, s x)^(2/3:ℝ) * (∫ x, s x*t x)^(1/3:ℝ)) := by
  intro w s t hw hm he hi hs ht
  exact (hC w (fun x => Finset.sum_nonneg fun i _ => hf i x) hw hm he hi).trans
    (mul_le_mul_of_nonneg_left (positive_marked_gram_holder_bound a f ha hf hs ht) hC₀)

end MarkedDensity

/-! ## Half-occupied matrices and the two-mode obstruction -/

open Matrix
open scoped MatrixOrder ComplexOrder

section Matrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℂ}

omit [DecidableEq ι] in
private lemma gram_square_diag (h : G.IsHermitian) (i : ι) :
    ((G * G) i i).re = ∑ j, ‖G i j‖^2 := by
  rw [Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← h.apply j i]
  change (G i j * conj (G i j)).re = _
  rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem half_occupied_row_sum_le_one (hg : G.PosSemidef) (hc : (1-G).PosSemidef)
    (hd : ∀ i, G i i = 1/2) (i : ι) : (∑ j ∈ Finset.univ.erase i, 4 * ‖G i j‖^2) ≤ 1 := by
  have hcomm : Commute G (1 - G) := (Commute.one_right G).sub_right (Commute.refl G)
  have hpos := (Commute.mul_nonneg hg.nonneg hc.nonneg hcomm).posSemidef
  rw [mul_sub, mul_one] at hpos
  have hh := (Complex.nonneg_iff.mp (hpos.diag_nonneg (i := i))).1
  rw [Matrix.sub_apply, Complex.sub_re, gram_square_diag hg.1, hd] at hh
  have he := Finset.sum_erase_add Finset.univ (fun j => ‖G i j‖^2) (Finset.mem_univ i)
  rw [hd] at he
  norm_num only [Complex.div_ofNat_re, Complex.one_re] at hh
  have en : ‖(1/2 : ℂ)‖^2 = (1/4 : ℝ) := by norm_num
  rw [en] at he
  rw [← Finset.mul_sum]
  linarith

private lemma eigen_le_one (hg : G.PosSemidef) (hc : (1-G).PosSemidef) (i : ι) :
    hg.1.eigenvalues i ≤ 1 := by
  let v := hg.1.eigenvectorBasis i
  have h := hc.re_dotProduct_nonneg (v : ι → ℂ)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, map_sub] at h
  have hv : star (v : ι → ℂ) ⬝ᵥ (v : ι → ℂ) = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct v v, inner_self_eq_norm_sq_to_K]
    simp [v, hg.1.eigenvectorBasis.orthonormal.1 i]
  rw [hv] at h
  rw [hg.1.eigenvalues_eq i]
  exact sub_nonneg.mp h

private lemma trace_square_eigen (hg : G.IsHermitian) :
    (G^2).trace.re = ∑ i, hg.eigenvalues i ^ 2 := by
  conv_lhs => rw [hg.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
    trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, diagonal_pow, trace_diagonal]
  simp [Complex.re_sum, Function.comp_def, ← Complex.ofReal_pow]

omit [Fintype ι] in
/-- Trace of the compressed centered matrix, with the unordered edge convention obtained
by counting the two orientations of each edge. -/
theorem edmonds_odd_set_constraint (hg : G.PosSemidef) (hc : (1-G).PosSemidef)
    (hd : ∀ i, G i i = 1/2) (S : Finset ι) (hs : Odd S.card) :
    let B := G.submatrix (fun i : S => i.val) (fun i : S => i.val)
    (((2 : Matrix S S ℂ) * B - 1)^2).trace.re ≤ (S.card : ℝ) - 1 := by
  let e : S → ι := Subtype.val
  let B := G.submatrix e e
  have hb : B.PosSemidef := hg.submatrix e
  have hc' : (1-B).PosSemidef := by
    simpa only [B, Matrix.submatrix_sub, Pi.sub_apply, Matrix.submatrix_one e Subtype.val_injective] using hc.submatrix e
  have hd' (i : S) : B i i = 1/2 := hd i.val
  have ht : B.trace = (S.card : ℂ)/2 := by simp [Matrix.trace, Matrix.diag_apply, hd', div_eq_mul_inv]
  have he := congrArg Complex.re hb.1.trace_eq_sum_eigenvalues
  rw [ht] at he
  simp only [Complex.div_ofNat_re, Complex.natCast_re, Complex.re_sum] at he
  change (S.card : ℝ)/2 = ∑ i, hb.1.eigenvalues i at he
  obtain ⟨m, hm⟩ := hs
  have hcard : (S.card : ℝ) = 2 * m + 1 := by exact_mod_cast hm
  have hfloor : ⌊(S.card : ℝ)/2⌋₊ = m := (Nat.floor_eq_iff (by positivity)).2 (by
    constructor <;> linarith)
  have hsum := spectral_cap_fQ_sharp Finset.univ hb.1.eigenvalues
    (fun i _ => ⟨hb.eigenvalues_nonneg i, eigen_le_one hb hc' i⟩)
  have he' : (∑ i, hb.1.eigenvalues i) = (S.card : ℝ)/2 := by linarith only [he]
  rw [he', spectralCap, hfloor, ← trace_square_eigen hb.1] at hsum
  change (((2 : Matrix S S ℂ) * B - 1)^2).trace.re ≤ _
  have alg : ((2 : Matrix S S ℂ)*B-1)^2 = (4:ℂ) • (B^2) - (4:ℂ) • B + 1 := by
    simp only [two_mul, sq, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one]
    module
  rw [alg]
  simp only [trace_add, trace_sub, trace_smul, smul_eq_mul, ht, trace_one,
    Fintype.card_coe, Complex.add_re, Complex.sub_re, Complex.mul_re]
  norm_num at *
  nlinarith only [hsum, hcard, sq_nonneg (m : ℝ)]

end Matrices

section Matching

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {G : Matrix ι ι ℂ}

omit [Fintype ι] in
theorem edmonds_odd_set_edges (hg : G.PosSemidef) (hc : (1-G).PosSemidef)
    (hd : ∀ i, G i i = 1/2) (S : Finset ι) (hs : Odd S.card) :
    (∑ i : S, ∑ j : S, if i < j then 4 * ‖G i.val j.val‖^2 else 0) ≤ ((S.card : ℝ)-1)/2 := by
  let B := G.submatrix (fun i : S => i.val) (fun i : S => i.val)
  let H := B+B-1
  have hH : H.IsHermitian := ((hg.1.submatrix _).add (hg.1.submatrix _)).sub Matrix.isHermitian_one
  have bound : (H^2).trace.re ≤ (S.card : ℝ)-1 := by
    simpa only [H, two_mul] using edmonds_odd_set_constraint hg hc hd S hs
  let A (i j : S) : ℝ := if i < j then 4*‖G i.val j.val‖^2 else 0
  have symm (i j : S) : ‖G i.val j.val‖ = ‖G j.val i.val‖ := by
    rw [← hg.1.apply i.val j.val, norm_star]
  have split (i j : S) : ‖H i j‖^2 = A i j + A j i := by
    change ‖G i.val j.val + G i.val j.val - (1 : Matrix S S ℂ) i j‖^2 = _
    rcases lt_trichotomy i j with h | rfl | h
    · simp [A, h, h.not_gt, Matrix.one_apply_ne h.ne, ← two_mul, mul_pow]; norm_num
    · norm_num [hd, A]
    · simp [A, h, h.not_gt, Matrix.one_apply_ne h.ne', ← two_mul, mul_pow, symm i j]; norm_num
  have eqn : (H^2).trace.re = (∑ i, ∑ j, A i j) + (∑ i, ∑ j, A i j) := by
    simp only [sq, Matrix.trace, Matrix.diag_apply, Complex.re_sum, gram_square_diag hH,
      split, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => A j i)]
  rw [eqn] at bound
  change (∑ i, ∑ j, A i j) ≤ _
  linarith

theorem three_half_occupied_single_mode_le_quarter {G : Matrix (Fin 3) (Fin 3) ℂ}
    (hg : G.PosSemidef) (hc : (1-G).PosSemidef) (hd : ∀ i, G i i = 1/2) :
    ‖G 0 1‖^2 + ‖G 0 2‖^2 + ‖G 1 2‖^2 ≤ 1/4 := by
  have h := edmonds_odd_set_edges hg hc hd Finset.univ (by decide)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  norm_num [Fin.sum_univ_succ] at h
  linarith

end Matching

/-- A matching is encoded by an involution; fixed vertices are unmatched. -/
theorem matching_attained_by_half_occupied_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ι ≃ ι) (hσ : Function.Involutive σ) :
    ∃ G : Matrix ι ι ℂ, G.PosSemidef ∧ (1-G).PosSemidef ∧ (∀ i, G i i = 1/2) ∧
      ∀ i j, i ≠ j → G i j = if σ i = j then 1/2 else 0 := by
  let c (i : ι) : ℂ := if σ i = i then Complex.I else 1
  let U : Matrix ι ι ℂ := fun i j => if σ i = j then c i else 0
  have unit : U * Uᴴ = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ k, U i k * conj (U j k)) = _
    simp only [U, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    by_cases h : i = j
    · subst j
      by_cases hc : σ i = i <;> simp [c, hc]
    · simp [σ.injective.ne (Ne.symm h), Matrix.one_apply_ne h]
  let G := (1/4:ℂ) • ((1+U)*(1+U)ᴴ)
  have hG : G.PosSemidef := (Matrix.posSemidef_self_mul_conjTranspose _).smul (by norm_num [Complex.nonneg_iff] : (0:ℂ) ≤ 1/4)
  have alg : G = (1/4:ℂ) • ((1+1)+U+Uᴴ) := by
    dsimp only [G]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_one, add_mul, mul_add, unit, one_mul, mul_one]
    congr 1
    abel
  refine ⟨G, hG, ?_, ?_, ?_⟩
  · have comp : 1-G = (1/4:ℂ) • ((1-U)*(1-U)ᴴ) := by
      rw [alg]
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, sub_mul, mul_sub, unit, one_mul, mul_one]
      module
    rw [comp]
    exact (Matrix.posSemidef_self_mul_conjTranspose _).smul (by norm_num [Complex.nonneg_iff] : (0:ℂ) ≤ 1/4)
  · intro i
    rw [alg]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, smul_eq_mul]
    by_cases h : σ i = i <;> norm_num [U, c, h]
  · intro i j hij
    rw [alg]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, smul_eq_mul]
    have hij' : σ j = i ↔ σ i = j := ⟨fun h => by rw [← h, hσ], fun h => by rw [← h, hσ]⟩
    by_cases h : σ i = j
    · norm_num [U, c, h, hij'.2 h, hij, hij.symm, Matrix.one_apply_ne hij]
    · have hn : σ j ≠ i := fun he => h (hij'.mp he)
      norm_num [U, h, hn, Matrix.one_apply_ne hij]

section TwoMode

def twoModeProjection : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ :=
  fun i j => if i.2 = j.2 then 1/4 else 0

def modeBlock (i j : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  twoModeProjection.submatrix (Prod.mk i) (Prod.mk j)

theorem two_mode_counterexample_exceeds_product_bound :
    let d := fun i => (modeBlock i i).trace.re
    let b := fun i j => ((modeBlock i j) * (modeBlock j i)).trace.re
    twoModeProjection.IsHermitian ∧ twoModeProjection^2 = twoModeProjection ∧
    (∀ i, d i = 1/2) ∧ (∀ i j, b i j = 1/8) ∧
    b 0 1 + b 0 2 + b 1 2 = 3/8 ∧
    d 0*d 1*d 2 + (1-d 0)*(1-d 1)*(1-d 2) < b 0 1 + b 0 2 + b 1 2 := by
  have hm (i j : Fin 4) : modeBlock i j = (1/4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext a b
    by_cases h : a = b <;> simp [modeBlock, twoModeProjection, h]
  dsimp only
  simp_rw [hm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    by_cases h : i.2 = j.2 <;> simp [twoModeProjection, Matrix.conjTranspose_apply, h, eq_comm]
  · ext i j
    simp only [sq, Matrix.mul_apply, Fintype.sum_prod_type, twoModeProjection]
    by_cases h : i.2 = j.2 <;> simp [h, ite_mul, mul_ite, eq_comm]
  all_goals norm_num [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul]

end TwoMode

/-! ## Fourier replicas and reduction to projections -/

theorem rational_occupation_approximation {N : ℕ} (γ : FiniteRankRDM N)
    (ε : ℝ) (hε : 0 < ε) : ∃ M : ℕ, 0 < M ∧ ∃ m : Fin N → ℕ,
      ∀ i, m i ≤ M ∧ 0 ≤ γ.occ i - (m i : ℝ)/M ∧ γ.occ i - (m i : ℝ)/M < ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let M := n+1
  have hn' : (0:ℝ) < M := by dsimp [M]; positivity
  refine ⟨M, Nat.succ_pos _, fun i => ⌊γ.occ i * M⌋₊, fun i => ?_⟩
  have hle := mul_le_mul_of_nonneg_right (γ.occ_bounds i).2 hn'.le
  have h := Nat.floor_le (mul_nonneg (γ.occ_bounds i).1 hn'.le)
  have hh := Nat.lt_floor_add_one (γ.occ i * M)
  refine ⟨by simpa using Nat.floor_le_floor hle, sub_nonneg.mpr ((div_le_iff₀ hn').mpr h), ?_⟩
  apply lt_trans _ (show 1/(M:ℝ) < ε by simpa [M] using hn)
  rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hn']
  linarith

section FourierReplicas

open ZMod
variable {M N : ℕ} [NeZero M]

/-- The unnormalized Fourier projection kernel on the cyclic copy index, divided by M. -/
def copyKernel (modes : Finset (ZMod M)) (r s : ZMod M) : ℂ :=
  (∑ a ∈ modes, stdAddChar (a*(r-s))) / M

private lemma character_orthogonality (t : ZMod M) :
    (∑ r : ZMod M, stdAddChar (t*r)) = if t = 0 then (M:ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar M h)

private lemma copy_kernel_comp (m : Finset (ZMod M)) (r s : ZMod M) :
    (∑ t, copyKernel m r t * copyKernel m t s) = copyKernel m r s := by
  have e (a b : ZMod M) : (∑ t : ZMod M, stdAddChar (a*(r-t)) * stdAddChar (b*(t-s))) =
      if a=b then (M:ℂ)*stdAddChar (a*(r-s)) else 0 := by
    have fac (t : ZMod M) : stdAddChar (a*(r-t)) * stdAddChar (b*(t-s)) =
        stdAddChar (a*r-b*s) * stdAddChar ((b-a)*t) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp_rw [fac, ← Finset.mul_sum, character_orthogonality]
    by_cases h : a=b <;> simp [h, sub_eq_zero, Ne.symm, mul_sub, mul_comm]
  unfold copyKernel
  simp_rw [div_mul_div_comm, ← Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := m), e]
  simp [← Finset.mul_sum, field]

private lemma copy_diag (m : Finset (ZMod M)) (r : ZMod M) :
    copyKernel m r r = (m.card : ℂ)/M := by simp [copyKernel]

/-- Exact projection as a kernel on the disjoint union of M copies of the orbital space. -/
def replicaKernel (γ : FiniteRankRDM N) (m : Fin N → Finset (ZMod M))
    (r s : ZMod M) (x y : Space) : ℂ :=
  ∑ i, copyKernel (m i) r s * γ.φ i x * conj (γ.φ i y)

theorem spatial_replica_projection_orthonormal (γ : FiniteRankRDM N) (m : Fin N → Finset (ZMod M)) :
    let P := replicaKernel γ m
    (∀ r s x y, conj (P r s x y) = P s r y x) ∧
    (∀ r s x y, (∑ t, ∫ z, P r t x z * P t s z y) = P r s x y) := by
  dsimp only
  constructor
  · intro r s x y
    have ch (a : ZMod M) : conj (stdAddChar (a*(r-s))) = stdAddChar (a*(s-r)) := by
      rw [show a*(s-r) = -(a*(r-s)) by ring]
      rw [stdAddChar_apply, stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
    simp only [replicaKernel, map_sum, map_mul, copyKernel, map_div₀, ch, map_natCast,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro r s x y
    let c (t : ZMod M) (i j : Fin N) :=
      copyKernel (m i) r t * copyKernel (m j) t s * γ.φ i x * conj (γ.φ j y)
    have e (t : ZMod M) (z : Space) : replicaKernel γ m r t x z * replicaKernel γ m t s z y =
        ∑ i, ∑ j, c t i j * (conj (γ.φ i z) * γ.φ j z) := by
      simp only [replicaKernel, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by dsimp [c]; ring
    have hi t i j := (γ.overlap_integrable i j).const_mul (c t i j)
    simp_rw [e, integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi _ i j),
      integral_finsetSum _ (fun j _ => hi _ _ j), integral_const_mul, γ.orthonormal]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    simp only [c, ← Finset.sum_mul, copy_kernel_comp, replicaKernel]

theorem spatial_replica_within_copy (γ : FiniteRankRDM N) (m : Fin N → Finset (ZMod M))
    (h : ∀ i, γ.occ i = ((m i).card : ℝ)/M) (r : ZMod M) (x y : Space) :
    replicaKernel γ m r r x y = gamma γ x y ∧
      (replicaKernel γ m r r x x).re = density γ x := by
  have e (z : Space) : replicaKernel γ m r r x z = gamma γ x z := by
    simp [replicaKernel, gamma, copy_diag, h]
  exact ⟨e y, (congrArg Complex.re (e x)).trans (gamma_diag_re γ x)⟩

end FourierReplicas

section SpatialCopies

open ZMod

variable {N M : ℕ} [NeZero M]

/-- At a physical point x only the translate indexed by tag x may be nonzero. -/
def SeparatedCopies (γ : FiniteRankRDM N) (d : ZMod M → Space) (tag : Space → ZMod M) : Prop :=
  ∀ x r, r ≠ tag x → ∀ i, γ.φ i (x-d r) = 0

abbrev Modes (m : Fin N → Finset (ZMod M)) := Σ i, ↥(m i)

private def character (a r : ZMod M) : ℂ := stdAddChar (a*r)
private def weight (a r : ZMod M) := character a r / (Real.sqrt M : ℂ)

private lemma character_conj (a r : ZMod M) : conj (character a r) = stdAddChar (-(a*r)) := by
  rw [character, stdAddChar_apply, stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

private lemma weight_inner (a b r : ZMod M) : conj (weight a r) * weight b r =
    stdAddChar ((b-a)*r) / M := by
  have e : (Real.sqrt M : ℂ) * (Real.sqrt M : ℂ) = (M : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
  rw [weight, weight, map_div₀, Complex.conj_ofReal, div_mul_div_comm, e, character_conj,
    character, ← AddChar.map_add_eq_mul]
  congr 2
  ring

private def copyOrb (γ : FiniteRankRDM N) (d : ZMod M → Space) (tag : Space → ZMod M)
    {m : Fin N → Finset (ZMod M)} (p : Modes m) (x : Space) :=
  weight p.2.val (tag x) * γ.φ p.1 (x-d (tag x))

private lemma copyOrb_inner (γ : FiniteRankRDM N) (d : ZMod M → Space) (tag : Space → ZMod M)
    (hd : SeparatedCopies γ d tag) {m : Fin N → Finset (ZMod M)} (p q : Modes m) :
    let u := copyOrb γ d tag (m := m)
    Integrable (fun x => conj (u p x) * u q x) ∧
      (∫ x, conj (u p x) * u q x) = if p = q then 1 else 0 := by
  classical
  dsimp only
  let f r (x : Space) := (conj (weight p.2.val r) * weight q.2.val r) *
    (conj (γ.φ p.1 (x-d r)) * γ.φ q.1 (x-d r))
  have e (x : Space) : conj (copyOrb γ d tag p x) * copyOrb γ d tag q x = ∑ r, f r x := by
    rw [Finset.sum_eq_single (tag x)]
    · simp only [copyOrb, map_mul, f]; ring
    · intro r _ hr
      simp [f, hd x r hr]
    · simp
  have hi (r : ZMod M) : Integrable (f r) :=
    ((γ.overlap_integrable p.1 q.1).comp_sub_right (d r)).const_mul _
  simp_rw [e]
  refine ⟨integrable_finsetSum _ fun r _ => hi r, ?_⟩
  rw [integral_finsetSum _ fun r _ => hi r]
  have int (r : ZMod M) : (∫ x, f r x) = (conj (weight p.2.val r) * weight q.2.val r) *
      (if p.1 = q.1 then 1 else 0) := by
    rw [show (∫ x, f r x) = _ from integral_const_mul _ _, integral_sub_right_eq_self
      (fun x => conj (γ.φ p.1 x) * γ.φ q.1 x), γ.orthonormal]
  obtain ⟨i,a⟩ := p
  obtain ⟨j,b⟩ := q
  simp_rw [int, weight_inner, ← Finset.sum_mul, ← Finset.sum_div, character_orthogonality]
  by_cases hij : i = j
  · subst j
    by_cases hab : a = b
    · subst b
      simp
    · have hn : b.val ≠ a.val := fun e => hab (Subtype.ext e.symm)
      simp [sub_eq_zero, hn, hab]
  · simp [hij]

/-- The occupied modes, reindexed as the orbitals of an ordinary projection on Euclidean space. -/
def spatialReplica (γ : FiniteRankRDM N) (m : Fin N → Finset (ZMod M)) (d : ZMod M → Space)
    (tag : Space → ZMod M) (hd : SeparatedCopies γ d tag) : FiniteRankRDM (Fintype.card (Modes m)) where
  occ := fun _ => 1
  occ_bounds _ := ⟨zero_le_one, le_rfl⟩
  φ i := copyOrb γ d tag ((Fintype.equivFin (Modes m)).symm i)
  overlap_integrable i j := (copyOrb_inner γ d tag hd _ _).1
  orthonormal i j := by
    simp only [(copyOrb_inner γ d tag hd _ _).2, Equiv.apply_eq_iff_eq]

theorem spatial_replica_diagonal_block (γ : FiniteRankRDM N) (m : Fin N → Finset (ZMod M))
    (d : ZMod M → Space) (tag : Space → ZMod M) (hd : SeparatedCopies γ d tag)
    (ho : ∀ i, γ.occ i = ((m i).card:ℝ)/M) (x y : Space) (hxy : tag x = tag y) :
    gamma (spatialReplica γ m d tag hd) x y = gamma γ (x-d (tag x)) (y-d (tag x)) := by
  let v (p : Modes m) := copyOrb γ d tag p x * conj (copyOrb γ d tag p y)
  change (∑ i, (↑(1:ℝ):ℂ) * _ * _) = _
  simp only [Complex.ofReal_one, one_mul]
  change (∑ i, v ((Fintype.equivFin (Modes m)).symm i)) = _
  rw [Equiv.sum_comp, Fintype.sum_sigma]
  unfold gamma
  apply Finset.sum_congr rfl
  intro i _
  have e (a : ↥(m i)) : v ⟨i,a⟩ = (1/(M:ℂ)) * γ.φ i (x-d (tag x)) * conj (γ.φ i (y-d (tag x))) := by
    dsimp only [v, copyOrb]
    rw [← hxy, map_mul]
    have he := weight_inner a.val a.val (tag x)
    simp only [sub_self, zero_mul, AddChar.map_zero_eq_one] at he
    linear_combination (γ.φ i (x-d (tag x)) * conj (γ.φ i (y-d (tag x)))) * he
  simp_rw [e]
  simp [ho, div_eq_mul_inv]
  ring

theorem spatial_replica_density_moment (γ : FiniteRankRDM N) (m : Fin N → Finset (ZMod M))
    (d : ZMod M → Space) (tag : Space → ZMod M) (hd : SeparatedCopies γ d tag)
    (ho : ∀ i, γ.occ i = ((m i).card:ℝ)/M) (hi : Integrable fun x => density γ x^(4/3:ℝ)) :
    let P := spatialReplica γ m d tag hd
    (∀ x, density P x = density γ (x-d (tag x))) ∧
      (∫ x, density P x^(4/3:ℝ)) = M*(∫ x, density γ x^(4/3:ℝ)) ∧ Integrable (fun x => density P x^(4/3:ℝ)) := by
  intro P
  have e (x : Space) : density P x = density γ (x-d (tag x)) := by
    simpa only [gamma_diag_re] using congrArg Complex.re (spatial_replica_diagonal_block γ m d tag hd ho x x rfl)
  refine ⟨e, ?_⟩
  let f (x : Space) := density γ x^(4/3:ℝ)
  have es (x : Space) : density P x^(4/3:ℝ) = ∑ r, f (x-d r) := by
    rw [Finset.sum_eq_single (tag x), e]
    · intro r _ hr
      simp [f, density, hd x r hr, Real.zero_rpow (by norm_num : (4/3:ℝ) ≠ 0)]
    · simp
  simp_rw [es]
  refine ⟨?_, integrable_finsetSum _ fun r _ => hi.comp_sub_right (d r)⟩
  rw [integral_finsetSum _ fun r _ => hi.comp_sub_right (d r)]
  simp [integral_sub_right_eq_self f, ZMod.card, f]

/-- Composition of the Euclidean integral kernel of a fully occupied orthonormal family. -/
theorem filled_kernel_is_projection {n : ℕ} (P : FiniteRankRDM n) (h : ∀ i, P.occ i = 1)
    (x y : Space) : (∫ z, gamma P x z * gamma P z y) = gamma P x y := by
  let c (i j : Fin n) := P.φ i x * conj (P.φ j y)
  have e (z : Space) : gamma P x z * gamma P z y =
      ∑ i, ∑ j, c i j * (conj (P.φ i z) * P.φ j z) := by
    simp only [gamma, h, Complex.ofReal_one, one_mul]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by dsimp [c]; ring
  have hi i j := (P.overlap_integrable i j).const_mul (c i j)
  simp_rw [e, integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j),
    integral_finsetSum _ (fun j _ => hi _ j), integral_const_mul, P.orthonormal]
  simp [c, gamma, h, mul_ite]

theorem spatial_replica_euclidean_projection (γ : FiniteRankRDM N) (m : Fin N → Finset (ZMod M))
    (d : ZMod M → Space) (tag : Space → ZMod M) (hd : SeparatedCopies γ d tag) :
    let P := spatialReplica γ m d tag hd
    (∀ i, P.occ i = 1) ∧ (∀ x y, conj (gamma P x y) = gamma P y x) ∧
      ∀ x y, (∫ z, gamma P x z * gamma P z y) = gamma P x y := by
  intro P
  exact ⟨fun _ => rfl, gamma_conj P, filled_kernel_is_projection P (fun _ => rfl)⟩

end SpatialCopies
section ReplicaEnergy

variable {N M : ℕ} [NeZero M]

def exchangeIntegrand {n : ℕ} (γ : FiniteRankRDM n) (z : PairSpace) :=
  coulombHalf z.1 z.2 * exchangeHole γ z.1 z.2

private lemma exchangeIntegrand_nonneg {n : ℕ} (γ : FiniteRankRDM n) (z : PairSpace) :
    0 ≤ exchangeIntegrand γ z := mul_nonneg (by unfold coulombHalf; positivity) (exchangeHole_nonneg γ _ _)

private lemma exchange_integral {n : ℕ} (γ : FiniteRankRDM n) (hi : Integrable (exchangeIntegrand γ)) :
    exchangeMagnitude γ = ∫ z, exchangeIntegrand γ z := (integral_prod _ hi).symm

theorem spatial_replica_exchange_decomposition (γ : FiniteRankRDM N) (m : Fin N → Finset (ZMod M))
    (d : ZMod M → Space) (tag : Space → ZMod M) (hd : SeparatedCopies γ d tag)
    (ho : ∀ i, γ.occ i = ((m i).card:ℝ)/M) (hγ : Integrable (exchangeIntegrand γ)) :
    let P := spatialReplica γ m d tag hd
    Integrable (exchangeIntegrand P) →
    let between := ∫ z : PairSpace, if tag z.1 = tag z.2 then 0 else exchangeIntegrand P z
    (∫ z : PairSpace, if tag z.1 = tag z.2 then exchangeIntegrand P z else 0) = M * exchangeMagnitude γ ∧
    0 ≤ between ∧ exchangeMagnitude P = M * exchangeMagnitude γ + between := by
  intro P hP between
  have : (volume : Measure PairSpace).IsAddRightInvariant := by
    change ((volume : Measure Space).prod (volume : Measure Space)).IsAddRightInvariant
    infer_instance
  let F (r : ZMod M) (z : PairSpace) := exchangeIntegrand γ (z-(d r, d r))
  have same (z : PairSpace) (hr : tag z.1 = tag z.2) :
      F (tag z.1) z = exchangeIntegrand P z := by
    dsimp only [F, exchangeIntegrand, Prod.fst_sub, Prod.snd_sub, exchangeHole]
    rw [spatial_replica_diagonal_block γ m d tag hd ho _ _ hr]
    simp only [coulombHalf, sub_sub_sub_cancel_right]
  have off (r : ZMod M) (z : PairSpace) (hr : r ≠ tag z.1 ∨ r ≠ tag z.2) : F r z = 0 := by
    rcases hr with h|h <;> simp [F, exchangeIntegrand, exchangeHole, gamma, hd _ _ h]
  let innerPart (z : PairSpace) := if tag z.1 = tag z.2 then exchangeIntegrand P z else 0
  have split (z : PairSpace) : (∑ r, F r z) = innerPart z := by
    rw [Finset.sum_eq_single (tag z.1) (fun r _ h => off r z (.inl h)) (by simp)]
    by_cases h : tag z.1 = tag z.2
    · simpa [innerPart, h] using same z h
    · simpa [innerPart, h] using off (tag z.1) z (.inr h)
  have hsum : Integrable innerPart := (integrable_finsetSum Finset.univ fun r _ =>
    hγ.comp_sub_right (d r,d r)).congr (.of_forall split)
  have within : (∫ z, innerPart z) = M * exchangeMagnitude γ := by
    have hf (r : ZMod M) : Integrable (F r) := hγ.comp_sub_right (d r,d r)
    rw [show (∫ z, innerPart z) = ∫ z, ∑ r, F r z from integral_congr_ae (.of_forall fun z => (split z).symm),
      integral_finsetSum Finset.univ (fun r _ => hf r)]
    simp [F, integral_sub_right_eq_self, ZMod.card, ← exchange_integral γ hγ]
  refine ⟨within, integral_nonneg (fun z => by split_ifs <;> simp [exchangeIntegrand_nonneg]), ?_⟩
  have ec (z : PairSpace) : (if tag z.1 = tag z.2 then 0 else exchangeIntegrand P z) =
      exchangeIntegrand P z - innerPart z := by by_cases h : tag z.1 = tag z.2 <;> simp [innerPart,h]
  dsimp only [between]
  simp_rw [ec, integral_sub hP hsum, within, ← exchange_integral P hP]
  ring

theorem spatial_replica_exchange_ratio_ge (γ : FiniteRankRDM N) (m : Fin N → Finset (ZMod M))
    (d : ZMod M → Space) (tag : Space → ZMod M) (hd : SeparatedCopies γ d tag)
    (ho : ∀ i, γ.occ i = ((m i).card:ℝ)/M) (hi : Integrable fun x => density γ x^(4/3:ℝ)) :
    let P := spatialReplica γ m d tag hd
    Integrable (exchangeIntegrand γ) → Integrable (exchangeIntegrand P) →
      M * exchangeMagnitude γ ≤ exchangeMagnitude P ∧
      exchangeMagnitude γ / (∫ x, density γ x^(4/3:ℝ)) ≤
        exchangeMagnitude P / (∫ x, density P x^(4/3:ℝ)) := by
  intro P hγ hP
  have decomp := spatial_replica_exchange_decomposition γ m d tag hd ho hγ hP
  have hx : M * exchangeMagnitude γ ≤ exchangeMagnitude P := by
    rw [decomp.2.2]
    exact le_add_of_nonneg_right decomp.2.1
  refine ⟨hx, ?_⟩
  have hI := (spatial_replica_density_moment γ m d tag hd ho hi).2.1
  change (∫ x, density P x^(4/3:ℝ)) = _ at hI
  rw [hI]
  have hM : (0:ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hn : 0 ≤ ∫ x, density γ x^(4/3:ℝ) :=
    integral_nonneg fun x => Real.rpow_nonneg (density_nonneg γ x) _
  calc
    _ = (M * exchangeMagnitude γ)/((M:ℝ) * ∫ x, density γ x^(4/3:ℝ)) :=
      (mul_div_mul_left _ _ hM.ne').symm
    _ ≤ _ := div_le_div_of_nonneg_right hx (mul_nonneg hM.le hn)

end ReplicaEnergy
section ProjectionReduction

open Filter
open scoped Topology

variable {N : ℕ}

private lemma energy_measurable {n : ℕ} (γ : FiniteRankRDM n) :
    AEStronglyMeasurable (exchangeIntegrand γ) volume :=
  (((measurable_const.div
    (measurable_const.mul (measurable_fst.sub measurable_snd).norm)).aestronglyMeasurable :
    AEStronglyMeasurable (fun z : PairSpace => coulombHalf z.1 z.2) volume)).mul
    (exchangeHole_integrable γ).aestronglyMeasurable

def withOccupations (γ : FiniteRankRDM N) (w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) :
    FiniteRankRDM N := {γ with occ := w, occ_bounds := hw}

private lemma density_mono (γ : FiniteRankRDM N) {w : Fin N → ℝ}
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (h : ∀ i, w i ≤ γ.occ i) (x : Space) :
    density (withOccupations γ w hw) x ≤ density γ x :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

theorem occupation_exchange_continuity_from_below (γ : FiniteRankRDM N) (w : ℕ → Fin N → ℝ)
    (hw : ∀ n i, 0 ≤ w n i ∧ w n i ≤ 1) (hle : ∀ n i, w n i ≤ γ.occ i)
    (hc : ∀ i, Tendsto (fun n => w n i) atTop (𝓝 (γ.occ i))) (hD : HasCoulombEnergy (density γ)) :
    Tendsto (fun n => exchangeMagnitude (withOccupations γ (w n) (hw n))) atTop (𝓝 (exchangeMagnitude γ)) := by
  let P n := withOccupations γ (w n) (hw n)
  let D (z : PairSpace) := coulombHalf z.1 z.2 * (density γ z.1 * density γ z.2)
  have dom (n : ℕ) (z : PairSpace) : ‖exchangeIntegrand (P n) z‖ ≤ D z := by
    rw [Real.norm_of_nonneg (exchangeIntegrand_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left ((exchangeHole_le_density_mul (P n) _ _).trans
      (mul_le_mul (density_mono γ _ (hle n) _) (density_mono γ _ (hle n) _)
        (density_nonneg (P n) _) (density_nonneg γ _))) (by unfold coulombHalf; positivity)
  have hi n : Integrable (exchangeIntegrand (P n)) := hD.mono' (energy_measurable _) (.of_forall (dom n))
  have hlim (z : PairSpace) : Tendsto (fun n => exchangeIntegrand (P n) z) atTop
      (𝓝 (exchangeIntegrand γ z)) := by
    have hg : Tendsto (fun n => gamma (P n) z.1 z.2) atTop (𝓝 (gamma γ z.1 z.2)) :=
      tendsto_finsetSum _ fun i _ => ((Complex.continuous_ofReal.continuousAt.tendsto.comp
        (hc i)).mul_const (γ.φ i z.1)).mul_const (conj (γ.φ i z.2))
    exact (hg.norm.pow 2).const_mul _
  change Tendsto (fun n => exchangeMagnitude (P n)) atTop _
  simp_rw [exchange_integral _ (hi _)]
  rw [exchangeMagnitude_eq_coulomb_integral γ hD]
  exact tendsto_integral_of_dominated_convergence D (fun _ => energy_measurable _) hD
    (fun n => .of_forall (dom n)) (.of_forall hlim)

private lemma centers_apart (M : ℕ) [NeZero M] (R : ℝ) (hR : 0 ≤ R) :
    ∃ d : ZMod M → Space, ∀ r s, r ≠ s → 2*R+2 ≤ dist (d r) (d s) := by
  let e : Space := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single]
  refine ⟨fun r => ((2*R+2)*r.val) • e, fun r s hrs => ?_⟩
  rw [dist_eq_norm, ← sub_smul, ← mul_sub, norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2*R+2)]
  have hn := (ZMod.val_injective M).ne hrs
  have h : 1 ≤ |(r.val : ℝ)-s.val| := by
    rcases lt_or_gt_of_ne hn with h|h
    · have hh : (r.val:ℝ)+1 ≤ s.val := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hh : (s.val:ℝ)+1 ≤ r.val := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
  exact le_mul_of_one_le_right (by positivity) h

private lemma replica_geometry (γ : FiniteRankRDM N) (M : ℕ) [NeZero M] (R : ℝ) (hR : 0 ≤ R)
    (hsupp : ∀ i x, R < ‖x‖ → γ.φ i x = 0) :
    ∃ (d : ZMod M → Space) (tag : Space → ZMod M), SeparatedCopies γ d tag ∧
      ∀ x y, tag x ≠ tag y → density γ (x-d (tag x)) ≠ 0 → density γ (y-d (tag y)) ≠ 0 →
        1 ≤ ‖x-y‖ := by
  classical
  obtain ⟨d, hdist⟩ := centers_apart M R hR
  let tag (x : Space) : ZMod M := if h : ∃ r, dist x (d r) ≤ R then h.choose else 0
  have unique (x : Space) (r : ZMod M) (hr : dist x (d r) ≤ R) : r = tag x := by
    have h : ∃ s, dist x (d s) ≤ R := ⟨r, hr⟩
    simp only [tag, dite_eq_left h]
    by_contra hne
    have h' := dist_triangle_left (d r) (d h.choose) x
    linarith only [h', hr, h.choose_spec, hdist _ _ hne]
  have van (x : Space) (hx : R < ‖x‖) : density γ x = 0 := by simp [density, hsupp _ x hx]
  refine ⟨d,tag, fun x r hr i => hsupp _ _ (lt_of_not_ge (fun h => hr (unique x r h))), ?_⟩
  intro x y hxy hx hy
  have hx' : dist x (d (tag x)) ≤ R := le_of_not_gt fun h => hx (van _ h)
  have hy' : dist y (d (tag y)) ≤ R := le_of_not_gt fun h => hy (van _ h)
  have tri := dist_triangle4 (d (tag x)) x y (d (tag y))
  rw [dist_comm (d (tag x)) x] at tri
  change 1 ≤ dist x y
  linarith only [tri, hx', hy', hdist _ _ hxy]

private lemma rational_projection_bound (γ : FiniteRankRDM N) (M : ℕ) [NeZero M]
    (m : Fin N → Finset (ZMod M)) (ho : ∀ i, γ.occ i = ((m i).card:ℝ)/M)
    (R : ℝ) (hR : 0 ≤ R) (hsupp : ∀ i x, R < ‖x‖ → γ.φ i x = 0)
    (hi : Integrable fun x => density γ x^(4/3:ℝ)) (hγ : Integrable (exchangeIntegrand γ))
    (C : ℝ) (hC : ∀ n (P : FiniteRankRDM n), (∀ i, P.occ i = 1) →
      Integrable (fun x => density P x^(4/3:ℝ)) → Integrable (exchangeIntegrand P) →
      exchangeMagnitude P ≤ C * ∫ x, density P x^(4/3:ℝ)) :
    exchangeMagnitude γ ≤ C * ∫ x, density γ x^(4/3:ℝ) := by
  obtain ⟨d, tag, hd, gap⟩ := replica_geometry γ M R hR hsupp
  let P := spatialReplica γ m d tag hd
  have ed := spatial_replica_density_moment γ m d tag hd ho hi
  let f (r : ZMod M) (z : PairSpace) := exchangeIntegrand γ (z-(d r,d r))
  have : (volume : Measure PairSpace).IsAddRightInvariant := by
    change ((volume : Measure Space).prod (volume : Measure Space)).IsAddRightInvariant
    infer_instance
  have hP : Integrable (exchangeIntegrand P) := by
    refine ((integrable_finsetSum Finset.univ fun r _ => hγ.comp_sub_right (d r,d r)).add
      (exchangeHole_integrable P)).mono' (energy_measurable _) (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (exchangeIntegrand_nonneg _ _)]
    change exchangeIntegrand P z ≤ (∑ r, f r z) + exchangeHole P z.1 z.2
    by_cases h : tag z.1 = tag z.2
    · have e : exchangeIntegrand P z = f (tag z.1) z := by
        dsimp only [exchangeIntegrand, f, exchangeHole, Prod.fst_sub, Prod.snd_sub]
        rw [spatial_replica_diagonal_block γ m d tag hd ho _ _ h]
        simp only [coulombHalf, sub_sub_sub_cancel_right]
      exact e.le.trans <| (Finset.single_le_sum
        (fun r _ => exchangeIntegrand_nonneg γ (z-(d r,d r))) (Finset.mem_univ _)).trans
        (le_add_of_nonneg_right (exchangeHole_nonneg _ _ _))
    · have nn : 0 ≤ ∑ r, f r z := Finset.sum_nonneg fun _ _ => exchangeIntegrand_nonneg _ _
      apply (le_add_of_nonneg_left nn).trans' 
      by_cases hz : exchangeHole P z.1 z.2 = 0
      · simp [exchangeIntegrand, hz]
      have hp := exchangeHole_le_density_mul P z.1 z.2
      have hn := ne_of_gt ((exchangeHole_nonneg _ _ _).lt_of_ne (Ne.symm hz) |>.trans_le hp)
      have hx := left_ne_zero_of_mul hn
      have hy := right_ne_zero_of_mul hn
      rw [ed.1] at hx hy
      have dist := gap _ _ h hx hy
      exact (mul_le_mul_of_nonneg_right (show coulombHalf z.1 z.2 ≤ 1 by
        unfold coulombHalf; apply (div_le_iff₀ (by linarith)).2; linarith) (exchangeHole_nonneg P _ _)).trans_eq (one_mul _)
  have hX := (spatial_replica_exchange_ratio_ge γ m d tag hd ho hi hγ hP).1
  have b := hC _ P (fun _ => rfl) ed.2.2 hP
  change _ ≤ C*(∫ x, density (spatialReplica γ m d tag hd) x^(4/3:ℝ)) at b
  rw [ed.2.1] at b
  apply le_of_mul_le_mul_left (a := (M:ℝ)) _ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _)))
  linarith only [hX, b]

end ProjectionReduction
open Filter
open scoped Topology

theorem compact_projection_bound_implies_contraction_bound {N : ℕ} (γ : FiniteRankRDM N)
    (R : ℝ) (hR : 0 ≤ R) (hs : ∀ i x, R < ‖x‖ → γ.φ i x = 0)
    (hD : HasCoulombEnergy (density γ)) (hi : Integrable fun x => density γ x^(4/3:ℝ))
    (C : ℝ) (hn : 0 ≤ C) (hC : ∀ n (P : FiniteRankRDM n), (∀ i, P.occ i = 1) →
      Integrable (fun x => density P x^(4/3:ℝ)) → Integrable (exchangeIntegrand P) →
      exchangeMagnitude P ≤ C * ∫ x, density P x^(4/3:ℝ)) :
    exchangeMagnitude γ ≤ C * ∫ x, density γ x^(4/3:ℝ) := by
  classical
  choose M hM k hk using fun n : ℕ => rational_occupation_approximation γ (1/((n:ℝ)+1)) (by positivity)
  let w n i := (k n i : ℝ)/M n
  have hm (n : ℕ) : 0 < (M n : ℝ) := Nat.cast_pos.mpr (hM n)
  have hw (n i) : 0 ≤ w n i ∧ w n i ≤ 1 := ⟨div_nonneg (Nat.cast_nonneg _) (hm n).le,
    (div_le_one (hm n)).mpr (by exact_mod_cast (hk n i).1)⟩
  have hle n i : w n i ≤ γ.occ i := sub_nonneg.mp (hk n i).2.1
  have hc (i : Fin N) : Tendsto (fun n => w n i) atTop (𝓝 (γ.occ i)) := by
    have he := squeeze_zero (fun n => (hk n i).2.1) (fun n => (hk n i).2.2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [w] using (tendsto_const_nhds (x := γ.occ i)).sub he
  apply le_of_tendsto' (occupation_exchange_continuity_from_below γ w hw hle hc hD)
  intro n
  let P := withOccupations γ (w n) (hw n)
  have : NeZero (M n) := ⟨(hM n).ne'⟩
  have hcard i : k n i ≤ (Finset.univ : Finset (ZMod (M n))).card := by simpa [ZMod.card] using (hk n i).1
  choose m _ hcount using fun i => Finset.exists_subset_card_eq (hcard i)
  have hocc i : P.occ i = ((m i).card:ℝ)/M n := by simp [P, withOccupations, w, hcount]
  have dens x := density_mono γ (hw n) (hle n) x
  have dm x : density P x^(4/3:ℝ) ≤ density γ x^(4/3:ℝ) :=
    Real.rpow_le_rpow (density_nonneg P _) (dens x) (by norm_num)
  have hI : Integrable fun x => density P x^(4/3:ℝ) := hi.mono'
    ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 4/3)).comp_aestronglyMeasurable
      (density_integrable P).aestronglyMeasurable) (.of_forall fun x => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (density_nonneg P _) _)]; exact dm x)
  have he : Integrable (exchangeIntegrand P) := hD.mono' (energy_measurable _) (.of_forall fun z => by
    rw [Real.norm_of_nonneg (exchangeIntegrand_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left ((exchangeHole_le_density_mul P _ _).trans
      (mul_le_mul (dens _) (dens _) (density_nonneg P _) (density_nonneg γ _)))
        (by unfold coulombHalf; positivity))
  exact (rational_projection_bound P (M n) m hocc R hR hs hI he C hC).trans
    (mul_le_mul_of_nonneg_left (integral_mono hI hi dm) hn)

section Compression

variable {N : ℕ}

private def orbitalGram (μ : Measure Space) (v : Fin N → Space → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => ∫ x, conj (v i x) * v j x ∂μ

private def combine (v : Fin N → Space → ℂ) (a : Fin N → ℂ) (x : Space) := ∑ i, a i * v i x

private lemma combine_inner (μ : Measure Space) (v : Fin N → Space → ℂ)
    (hi : ∀ i j, Integrable (fun x => conj (v i x) * v j x) μ) (a b : Fin N → ℂ) :
    Integrable (fun x => conj (combine v a x) * combine v b x) μ ∧
    (∫ x, conj (combine v a x) * combine v b x ∂μ) = star a ⬝ᵥ ((orbitalGram μ v) *ᵥ b) := by
  let k (i j : Fin N) (x : Space) := (conj (a i) * b j) * (conj (v i x) * v j x)
  have e (x : Space) : conj (combine v a x) * combine v b x = ∑ i, ∑ j, k i j x := by
    dsimp only [combine]
    rw [map_sum, Finset.sum_mul]
    simp only [map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by dsimp [k]; ring
  have hk i j : Integrable (k i j) μ := (hi i j).const_mul _
  simp_rw [e]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hk i j, ?_⟩
  simp_rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hk i j),
    integral_finsetSum _ (fun j _ => hk _ j)]
  simp only [k, integral_const_mul, dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply,
    orbitalGram, RCLike.star_def]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma gram_psd (μ : Measure Space) (v : Fin N → Space → ℂ)
    (hi : ∀ i j, Integrable (fun x => conj (v i x) * v j x) μ) : (orbitalGram μ v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun a => ?_
  · ext i j
    change conj (∫ x, conj (v j x) * v i x ∂μ) = ∫ x, conj (v i x) * v j x ∂μ
    rw [← integral_conj]
    simp [mul_comm]
  · rw [← (combine_inner μ v hi a a).2]
    simp_rw [mul_comm (conj _) _, Complex.mul_conj', ← Complex.ofReal_pow]
    rw [integral_complex_ofReal]
    exact_mod_cast (integral_nonneg (μ := μ) fun x => sq_nonneg ‖combine v a x‖)

private lemma unitary_kernel (U : Matrix.unitaryGroup (Fin N) ℂ) (v : Fin N → Space → ℂ) (x y : Space) :
    (∑ i, combine v (fun j => U.val j i) x * conj (combine v (fun j => U.val j i) y)) =
      ∑ i, v i x * conj (v i y) := by
  let a : Fin N → ℂ := fun j => v j x
  let b : Fin N → ℂ := fun j => v j y
  have eqc (z : Space) (i : Fin N) : combine v (fun j => U.val j i) z =
      ((fun j => v j z) ᵥ* U.val) i := by simp [combine, Matrix.vecMul, dotProduct, mul_comm]
  simp_rw [eqc]
  change (a ᵥ* U.val) ⬝ᵥ star (b ᵥ* U.val) = a ⬝ᵥ star b
  rw [Matrix.star_vecMul, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    show U.val * U.valᴴ = 1 from Unitary.coe_mul_star_self U, Matrix.one_mulVec]

private def weightedOrb (γ : FiniteRankRDM N) (i : Fin N) (x : Space) : ℂ := (Real.sqrt (γ.occ i) : ℂ) * γ.φ i x

private lemma weighted_overlap (γ : FiniteRankRDM N) (i j : Fin N) (x : Space) :
    conj (weightedOrb γ i x) * weightedOrb γ j x =
      ((Real.sqrt (γ.occ i) : ℂ) * Real.sqrt (γ.occ j)) * (conj (γ.φ i x) * γ.φ j x) := by
  simp only [weightedOrb, map_mul, Complex.conj_ofReal]
  ring

private lemma weighted_kernel (γ : FiniteRankRDM N) (x y : Space) :
    (∑ i, weightedOrb γ i x * conj (weightedOrb γ i y)) = gamma γ x y := by
  apply Finset.sum_congr rfl
  intro i _
  have he := congrArg Complex.ofReal (Real.mul_self_sqrt (γ.occ_bounds i).1)
  simp only [Complex.ofReal_mul] at he
  simp only [weightedOrb, map_mul, Complex.conj_ofReal]
  linear_combination (γ.φ i x * conj (γ.φ i y)) * he

private lemma compressed_spectrum (γ : FiniteRankRDM N) (s : Set Space) (hs : MeasurableSet s) :
    let G := orbitalGram (volume.restrict s) (weightedOrb γ)
    G.PosSemidef ∧ (1-G).PosSemidef := by
  classical
  let v := weightedOrb γ
  have hv i j : Integrable (fun x => conj (v i x) * v j x) := by
    simp only [v, weighted_overlap]
    exact (γ.overlap_integrable i j).const_mul _
  have full : orbitalGram volume v = diagonal (fun i => (γ.occ i : ℂ)) := by
    ext i j
    change (∫ x, conj (weightedOrb γ i x) * weightedOrb γ j x) = _
    simp_rw [weighted_overlap, integral_const_mul, γ.orthonormal]
    by_cases h : i = j
    · subst j
      simp [← Complex.ofReal_mul, Real.mul_self_sqrt (γ.occ_bounds i).1]
    · simp [h, diagonal]
  have add : orbitalGram (volume.restrict s) v + orbitalGram (volume.restrict sᶜ) v = orbitalGram volume v := by
    ext i j
    exact integral_add_compl hs (hv i j)
  have diff : 1 - orbitalGram volume v = diagonal (fun i => (1 : ℂ) - γ.occ i) := by
    rw [full]
    ext i j
    by_cases h : i = j <;> simp [diagonal, h]
  refine ⟨gram_psd _ _ (fun i j => (hv i j).integrableOn), ?_⟩
  have hp : (1 - orbitalGram volume v).PosSemidef := by
    rw [diff]
    apply Matrix.PosSemidef.diagonal
    intro i
    exact sub_nonneg.mpr (Complex.le_def.mpr ⟨(γ.occ_bounds i).2, rfl⟩)
  have hc := hp.add (gram_psd (volume.restrict sᶜ) v (fun i j => (hv i j).integrableOn))
  rw [← add] at hc
  convert hc using 1
  abel

end Compression
section LocalizedContractions

variable {N : ℕ}

/-- Compression to a measurable set, diagonalizing its finite Gram matrix and dropping null modes. -/
private lemma localize_rdm (γ : FiniteRankRDM N) (s : Set Space) [DecidablePred (· ∈ s)] (hs : MeasurableSet s) :
    ∃ (n : ℕ) (P : FiniteRankRDM n), (∀ i x, x ∉ s → P.φ i x = 0) ∧
      ∀ᵐ x ∂volume, ∀ y, gamma P x y = if x ∈ s ∧ y ∈ s then gamma γ x y else 0 := by
  classical
  let v := weightedOrb γ
  let G := orbitalGram (volume.restrict s) v
  obtain ⟨hg,hc⟩ := compressed_spectrum γ s hs
  change G.PosSemidef at hg
  change (1-G).PosSemidef at hc
  let ev := hg.1.eigenvalues
  let U := hg.1.eigenvectorUnitary
  let a (i : Fin N) (j : Fin N) := U.val j i
  let o (i : Fin N) := s.indicator (combine v (a i))
  have hi i j : Integrable (fun x => conj (v i x) * v j x) (volume.restrict s) := by
    simp only [v, weighted_overlap]
    exact ((γ.overlap_integrable i j).const_mul _).integrableOn
  have ortho (i j : Fin N) : Integrable (fun x => conj (o i x) * o j x) ∧
      (∫ x, conj (o i x) * o j x) = if i=j then (ev i : ℂ) else 0 := by
    have e (x : Space) : conj (o i x) * o j x = s.indicator
        (fun z => conj (combine v (a i) z) * combine v (a j) z) x := by
      by_cases h : x ∈ s <;> simp [o, h]
    simp_rw [e]
    obtain ⟨h₁,h₂⟩ := combine_inner (volume.restrict s) v hi (a i) (a j)
    refine ⟨(integrable_indicator_iff hs).2 h₁, ?_⟩
    rw [integral_indicator hs, h₂]
    have hdiag := hg.1.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, mul_assoc] at hdiag
    have hentry := congrArg (fun A : Matrix (Fin N) (Fin N) ℂ => A i j) hdiag
    change star (a i) ⬝ᵥ (G *ᵥ a j) = _
    change star (a i) ⬝ᵥ (G *ᵥ a j) = diagonal (RCLike.ofReal ∘ ev) i j at hentry
    rw [hentry]
    by_cases h : i=j <;> simp [diagonal, h]
  have good : ∀ᵐ x ∂volume, ∀ i, ev i = 0 → o i x = 0 := by
    apply ae_all_iff.mpr
    intro i
    by_cases hz : ev i = 0
    · have fun_eq (x : Space) : (conj (o i x) * o i x).re = ‖o i x‖^2 := by
        rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hI := (ortho i i).1
      have e := (ortho i i).2
      simp only [ite_true, hz, Complex.ofReal_zero] at e
      have he : (∫ x, ‖o i x‖^2) = 0 := by
        simp_rw [← fun_eq]
        exact (integral_re hI).trans (congrArg Complex.re e)
      have hn := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖o i x‖)
        (hI.re.congr (.of_forall fun_eq))).mp he
      filter_upwards [hn] with x hx
      intro _
      simpa using hx
    · exact .of_forall fun _ h => (hz h).elim
  let S := Finset.univ.filter (fun i => 0 < ev i)
  have pos (i : S) : 0 < ev i := (Finset.mem_filter.mp i.property).2
  let b (i : S) : ℂ := (Real.sqrt (ev i) : ℂ)
  have bne (i : S) : b i ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (pos i)).ne'
  have bs (i : S) : b i * b i = (ev i : ℂ) := by
    dsimp only [b]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (pos i).le]
  let orb (i : S) (x : Space) := o i x / b i
  have coeff (i j : S) (x : Space) : conj (orb i x) * orb j x =
      (1/(b i*b j))*(conj (o i x) * o j x) := by
    simp only [orb, b, map_div₀, Complex.conj_ofReal]
    ring
  have hnorm (i j : S) : Integrable (fun x => conj (orb i x)*orb j x) ∧
      (∫ x, conj (orb i x)*orb j x) = if i=j then 1 else 0 := by
    simp_rw [coeff]
    refine ⟨(ortho i j).1.const_mul _, ?_⟩
    rw [integral_const_mul, (ortho i j).2]
    by_cases h : i=j
    · subst j
      simp only [ite_true, ← bs i, one_div, inv_mul_cancel₀ (mul_ne_zero (bne i) (bne i))]
    · have hij := Subtype.val_injective.ne h
      simp [hij,h]
  let e := (Fintype.equivFin S).symm
  let P : FiniteRankRDM (Fintype.card S) := {
    occ := fun i => ev (e i)
    occ_bounds := fun i => ⟨(pos (e i)).le, eigen_le_one hg hc _⟩
    φ := fun i => orb (e i)
    overlap_integrable := fun i j => (hnorm (e i) (e j)).1
    orthonormal := fun i j => by simp only [(hnorm (e i) (e j)).2, Equiv.apply_eq_iff_eq] }
  refine ⟨_, P, fun i x hx => by simp [P, orb, o, hx], ?_⟩
  filter_upwards [good] with x hx
  intro y
  change (∑ i, (ev (e i) : ℂ) * orb (e i) x * conj (orb (e i) y)) = _
  rw [e.sum_comp (fun i : S => (ev i : ℂ) * orb i x * conj (orb i y))]
  have cancel (i : S) : (ev i : ℂ) * orb i x * conj (orb i y) = o i x * conj (o i y) := by
    rw [← bs i]
    simp only [orb, map_div₀]
    rw [show conj (b i) = b i from Complex.conj_ofReal _]
    field_simp [bne]
  simp_rw [cancel]
  rw [Finset.sum_coe_sort S (fun i => o i x * conj (o i y))]
  have hsums : (∑ i ∈ S, o i x * conj (o i y)) = ∑ i, o i x * conj (o i y) :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ h => by
      have heig : ev i = 0 := le_antisymm (le_of_not_gt (fun hp => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)))
        (hg.eigenvalues_nonneg i)
      simp [hx i heig]
  rw [hsums]
  by_cases h₁ : x ∈ s <;> by_cases h₂ : y ∈ s <;> simp [o, h₁, h₂]
  exact (unitary_kernel U v x y).trans (weighted_kernel γ x y)

end LocalizedContractions
/-- All-rank projection bounds pass to finite-rank contractions on the finite-energy domain. -/
private lemma projection_bound_of_hartree {N : ℕ} (γ : FiniteRankRDM N)
    (hi : Integrable fun x => density γ x^(4/3:ℝ)) (hD : HasCoulombEnergy (density γ))
    (C : ℝ) (hn : 0 ≤ C) (hC : ∀ n (P : FiniteRankRDM n), (∀ i, P.occ i = 1) →
      Integrable (fun x => density P x^(4/3:ℝ)) → Integrable (exchangeIntegrand P) →
      exchangeMagnitude P ≤ C * ∫ x, density P x^(4/3:ℝ)) :
    exchangeMagnitude γ ≤ C * ∫ x, density γ x^(4/3:ℝ) := by
  classical
  let s (n : ℕ) := Metric.closedBall (0 : Space) (n:ℝ)
  have hs (n : ℕ) : MeasurableSet (s n) := Metric.isClosed_closedBall.measurableSet
  choose k P supp kernel using fun n : ℕ => localize_rdm γ (s n) (hs n)
  have hd n : ∀ᵐ x ∂volume, density (P n) x = if x ∈ s n then density γ x else 0 := by
    filter_upwards [kernel n] with x hx
    have hh := congrArg Complex.re (hx x)
    by_cases h : x ∈ s n <;> simpa [h, gamma_diag_re] using hh
  let D (z : PairSpace) := coulombHalf z.1 z.2 * (density γ z.1 * density γ z.2)
  have dmono n : ∀ᵐ x ∂volume, density (P n) x ≤ density γ x :=
    (hd n).mono fun x h => by rw [h]; split_ifs <;> simp [density_nonneg]
  have dprod n : ∀ᵐ z : PairSpace ∂volume,
      density (P n) z.1 ≤ density γ z.1 ∧ density (P n) z.2 ≤ density γ z.2 :=
    Filter.Eventually.and (Measure.quasiMeasurePreserving_fst.tendsto_ae (dmono n))
      (Measure.quasiMeasurePreserving_snd.tendsto_ae (dmono n))
  have hcoul : AEStronglyMeasurable (fun z : PairSpace => coulombHalf z.1 z.2) volume :=
    (measurable_const.div (measurable_const.mul (measurable_fst.sub measurable_snd).norm)).aestronglyMeasurable
  have hDn (n : ℕ) : HasCoulombEnergy (density (P n)) := hD.mono'
    (hcoul.mul ((density_integrable (P n)).mul_prod (density_integrable (P n))).aestronglyMeasurable)
    ((dprod n).mono fun z h => by
      have hK : 0 ≤ coulombHalf z.1 z.2 := by unfold coulombHalf; positivity
      rw [Real.norm_of_nonneg (mul_nonneg hK (mul_nonneg (density_nonneg _ _) (density_nonneg _ _)))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h.1 h.2 (density_nonneg _ _) (density_nonneg _ _)) hK)
  have mm n : ∀ᵐ x ∂volume, density (P n) x^(4/3:ℝ) ≤ density γ x^(4/3:ℝ) :=
    (dmono n).mono fun x h => Real.rpow_le_rpow (density_nonneg _ _) h (by norm_num)
  have cutBound (n : ℕ) : exchangeMagnitude (P n) ≤ C * ∫ x, density γ x^(4/3:ℝ) := by
    have hin : Integrable fun x => density (P n) x^(4/3:ℝ) := hi.mono'
      ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 4/3)).comp_aestronglyMeasurable
        (density_integrable (P n)).aestronglyMeasurable) ((mm n).mono fun x h => by
          rwa [Real.norm_of_nonneg (Real.rpow_nonneg (density_nonneg _ _) _)])
    exact (compact_projection_bound_implies_contraction_bound (P n) n (Nat.cast_nonneg _) (fun i x h =>
      supp n i x (by simpa [s, Metric.mem_closedBall, dist_zero_right] using h.not_ge)) (hDn n) hin C hn hC).trans
      (mul_le_mul_of_nonneg_left (integral_mono_ae hin hi (mm n)) hn)
  have dom n : ∀ᵐ z : PairSpace ∂volume, ‖exchangeIntegrand (P n) z‖ ≤ D z :=
    (dprod n).mono fun z h => by
      rw [Real.norm_of_nonneg (exchangeIntegrand_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left ((exchangeHole_le_density_mul _ _ _).trans
        (mul_le_mul h.1 h.2 (density_nonneg _ _) (density_nonneg _ _))) (by unfold coulombHalf; positivity)
  have hlim : ∀ᵐ z : PairSpace ∂volume, Tendsto (fun n => exchangeIntegrand (P n) z) atTop
      (𝓝 (exchangeIntegrand γ z)) := by
    have hk : ∀ᵐ z : PairSpace ∂volume, ∀ n, ∀ y, gamma (P n) z.1 y =
        if z.1 ∈ s n ∧ y ∈ s n then gamma γ z.1 y else 0 :=
      Measure.quasiMeasurePreserving_fst.tendsto_ae (ae_all_iff.mpr kernel)
    filter_upwards [hk] with z hz
    apply tendsto_const_nhds.congr'
    have mem (x : Space) : ∀ᶠ n : ℕ in atTop, x ∈ s n := by
      simpa [s, Metric.mem_closedBall, dist_zero_right] using
        (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖))
    filter_upwards [mem z.1, mem z.2] with n hx hy
    simp [exchangeIntegrand, exchangeHole, hz, hx, hy]
  have h := tendsto_integral_of_dominated_convergence D (fun n => energy_measurable (P n)) hD dom hlim
  rw [exchangeMagnitude_eq_coulomb_integral γ hD]
  apply le_of_tendsto' h
  intro n
  simpa only [exchangeIntegrand, exchangeMagnitude_eq_coulomb_integral _ (hDn n)] using cutBound n

private lemma finite_hartree_of_moment (ρ : Space → ℝ) (hn : ∀ x, 0 ≤ ρ x) (hi : Integrable ρ)
    (hm : Integrable fun x => ρ x^(4/3:ℝ)) : HasCoulombEnergy ρ := by
  let m (x : Space) := ρ x^(4/3:ℝ)
  let k := (Metric.ball (0:Space) 1).indicator (fun z => (‖z‖^2)⁻¹)
  have hk : Integrable k := by
    apply (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) (by simp [Space]) (by norm_num [Space])
    · exact .of_forall fun x => by
        rw [Real.norm_of_nonneg (by positivity), one_mul, Real.rpow_neg (norm_nonneg _)]
        norm_num
    · fun_prop
  have hkn (z : Space) : 0 ≤ k z := Set.indicator_nonneg (fun _ _ => by positivity) _
  have mn x : 0 ≤ m x := Real.rpow_nonneg (hn x) _
  have ha : Integrable (fun z : PairSpace => m z.1 * k (z.2-z.1)) :=
    (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable (hm.mul_prod hk)
  have hb : Integrable (fun z : PairSpace => m z.2 * k (z.1-z.2)) :=
    (measurePreserving_prod_sub_swap volume volume).integrable_comp_of_integrable (hm.mul_prod hk)
  refine (((hi.mul_prod hi).add (hm.mul_prod hm)).add (ha.add hb)).mono' ?_ (.of_forall fun z => ?_)
  · exact (((measurable_const.div (measurable_const.mul (measurable_fst.sub measurable_snd).norm)).aestronglyMeasurable :
      AEStronglyMeasurable (fun z : PairSpace => coulombHalf z.1 z.2) volume)).mul (hi.mul_prod hi).aestronglyMeasurable
  have hK : 0 ≤ coulombHalf z.1 z.2 := by unfold coulombHalf; positivity
  rw [Real.norm_of_nonneg (mul_nonneg hK (mul_nonneg (hn _) (hn _)))]
  change coulombHalf z.1 z.2 * (ρ z.1 * ρ z.2) ≤ ρ z.1 * ρ z.2 + m z.1 * m z.2 +
    (m z.1 * k (z.2-z.1) + m z.2 * k (z.1-z.2))
  by_cases hr : ‖z.1-z.2‖ < 1
  · have ka : k (z.1-z.2) = ‖z.1-z.2‖⁻¹^2 := by simp [k, Metric.mem_ball, hr]
    have kb : k (z.2-z.1) = ‖z.1-z.2‖⁻¹^2 := by simp [k, Metric.mem_ball, norm_sub_rev z.2 z.1, hr]
    let a := ρ z.1^(1/3:ℝ)
    let b := ρ z.2^(1/3:ℝ)
    let t := ‖z.1-z.2‖⁻¹
    have cube (x : Space) : (ρ x^(1/3:ℝ))^3 = ρ x := by
      simpa [one_div] using Real.rpow_inv_natCast_pow (hn x) (by decide : 3 ≠ 0)
    have fourth (x : Space) : m x = (ρ x^(1/3:ℝ))^4 := by
      dsimp only [m]
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (hn x)]
      norm_num
    rw [ka, kb, ← cube z.1, ← cube z.2, fourth, fourth]
    change 1/(2*‖z.1-z.2‖) * (a^3*b^3) ≤ a^3*b^3 + a^4*b^4 + (a^4*t^2 + b^4*t^2)
    rw [show 1/(2*‖z.1-z.2‖) = t/2 by dsimp [t]; ring]
    have prod : 0 ≤ a^3*b^3 := mul_nonneg (pow_nonneg (Real.rpow_nonneg (hn _) _) _) (pow_nonneg (Real.rpow_nonneg (hn _) _) _)
    nlinarith only [sq_nonneg (a^2*b^2-a*b*t), sq_nonneg ((a^2-b^2)*t), prod,
      sq_nonneg (a^2*b^2), sq_nonneg (a^2*t), sq_nonneg (b^2*t)]
  · have small : coulombHalf z.1 z.2 ≤ 1 := by
      unfold coulombHalf
      apply (div_le_iff₀ (by linarith)).2
      linarith
    have h := mul_le_mul_of_nonneg_right small (mul_nonneg (hn z.1) (hn z.2))
    linarith only [h, mul_nonneg (mn z.1) (mn z.2), mul_nonneg (mn z.1) (hkn (z.2-z.1)),
      mul_nonneg (mn z.2) (hkn (z.1-z.2))]

/-- A projection-only exchange bound at all ranks extends to every finite-rank contraction
with finite density moment. The Coulomb integrability needed for the limiting argument follows
from this moment and the integrability of its density. -/
theorem projection_bound_implies_contraction_bound {N : ℕ} (γ : FiniteRankRDM N)
    (hi : Integrable fun x => density γ x^(4/3:ℝ)) (C : ℝ) (hn : 0 ≤ C)
    (hC : ∀ n (P : FiniteRankRDM n), (∀ i, P.occ i = 1) →
      Integrable (fun x => density P x^(4/3:ℝ)) → exchangeMagnitude P ≤ C * ∫ x, density P x^(4/3:ℝ)) :
    exchangeMagnitude γ ≤ C * ∫ x, density γ x^(4/3:ℝ) :=
  projection_bound_of_hartree γ hi (finite_hartree_of_moment _ (density_nonneg _) (density_integrable _) hi)
    C hn (fun n P h hI _ => hC n P h hI)

/-- The extended-integral form also covers densities with infinite four-thirds moment. -/
theorem projection_bound_all_contractions {N : ℕ} (γ : FiniteRankRDM N) (C : ℝ) (hC₀ : 0 < C)
    (hC : ∀ n (P : FiniteRankRDM n), (∀ i, P.occ i = 1) → Integrable (fun x => density P x^(4/3:ℝ)) →
      exchangeMagnitude P ≤ C * ∫ x, density P x^(4/3:ℝ)) :
    (∫⁻ z, ENNReal.ofReal (exchangeIntegrand γ z)) ≤
      ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (density γ x^(4/3:ℝ)) := by
  let f (x : Space) := density γ x^(4/3:ℝ)
  have hf (x : Space) : 0 ≤ f x := Real.rpow_nonneg (density_nonneg γ _) _
  have hm : AEStronglyMeasurable f volume :=
    (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 4/3)).comp_aestronglyMeasurable
      (density_integrable γ).aestronglyMeasurable
  change _ ≤ ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (f x)
  by_cases hi : Integrable f
  · have hd := finite_hartree_of_moment _ (density_nonneg γ) (density_integrable γ) hi
    have he : Integrable (exchangeIntegrand γ) := hd.mono' (energy_measurable _) (.of_forall fun z => by
      rw [Real.norm_of_nonneg (exchangeIntegrand_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (exchangeHole_le_density_mul _ _ _) (by unfold coulombHalf; positivity))
    rw [← ofReal_integral_eq_lintegral_ofReal he (.of_forall (exchangeIntegrand_nonneg γ)),
      ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hf), ← ENNReal.ofReal_mul hC₀.le, ← exchange_integral γ he]
    exact ENNReal.ofReal_le_ofReal (projection_bound_implies_contraction_bound γ hi C hC₀.le hC)
  · have htop : (∫⁻ x, ENNReal.ofReal (f x)) = ⊤ := by
      by_contra h
      exact hi ⟨hm, (hasFiniteIntegral_iff_ofReal (.of_forall hf)).2 (lt_top_iff_ne_top.mpr h)⟩
    simp [htop, ENNReal.ofReal_ne_zero_iff.mpr hC₀]

theorem full_support_excludes_separated_copies {N M : ℕ} [NeZero M] (hM : 1 < M)
    (γ : FiniteRankRDM N) (i : Fin N) (hn : ∀ x, γ.φ i x ≠ 0)
    (d : ZMod M → Space) (tag : Space → ZMod M) : ¬ SeparatedCopies γ d tag := by
  have : Fact (1 < M) := ⟨hM⟩
  obtain ⟨r, hr⟩ := exists_ne (tag 0)
  exact fun h => hn _ (h 0 r hr i)

/-! ## Upper trace duality and the uniform-ball witness -/

theorem upper_trace_q_duality_identity {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : ι → E) (ρ : ι → ℝ)
    (q : ι → ι → ℝ) (hs : ∀ i j, q i j = q j i) :
    (∑ i, ρ i * ‖v i‖^2) - (∑ i, ∑ j, q i j * ⟪v i, v j⟫) =
      (∑ i, (ρ i - ∑ j, q i j) * ‖v i‖^2) + (∑ i, ∑ j, q i j * ‖v i-v j‖^2)/2 := by
  have swap : (∑ i, ∑ j, q i j * ‖v j‖^2) = ∑ i, ∑ j, q i j * ‖v i‖^2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs j i]
  have eqn (i j : ι) : q i j * ‖v i-v j‖^2 =
      q i j * ‖v i‖^2 - 2 * (q i j * ⟪v i, v j⟫) + q i j * ‖v j‖^2 := by
    rw [norm_sub_sq_real]; ring
  simp only [eqn, sub_mul, Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [swap]
  ring

/-- Finite-space bathtub dual, minimized over the nonnegative row multipliers. -/
def upperTraceBathtub {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ι → E) (ρ : ι → ℝ) (K : ι → ι → ℝ) : ℝ :=
  sInf (Set.range fun μ : ι → ℝ≥0 => (∑ i, (ρ i * ‖v i‖^2 +
    (ρ i * μ i + ∑ j, ρ i * ρ j * max 0 (K i j - ⟪v i, v j⟫ - μ i))))/2)

theorem upper_trace_q_duality_floor {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : ι → E) (ρ : ι → ℝ)
    (K q : ι → ι → ℝ) (hs : ∀ i j, q i j = q j i) (hq : ∀ i j, 0 ≤ q i j)
    (hcap : ∀ i j, q i j ≤ ρ i * ρ j) (hrow : ∀ i, ∑ j, q i j ≤ ρ i) :
    (∑ i, ∑ j, q i j * K i j)/2 ≤ upperTraceBathtub v ρ K := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨μ, rfl⟩
  have htr := upper_trace_q_duality_identity v ρ q hs
  have h₁ : 0 ≤ ∑ i, (ρ i - ∑ j, q i j) * ‖v i‖^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hrow i)) (sq_nonneg _)
  have h₂ : 0 ≤ ∑ i, ∑ j, q i j * ‖v i - v j‖^2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hq i j) (sq_nonneg _)
  have h₃ (i : ι) : (∑ j, q i j * K i j) - (∑ j, q i j * ⟪v i,v j⟫) ≤
      ρ i * μ i + ∑ j, ρ i * ρ j * max 0 (K i j - ⟪v i,v j⟫ - μ i) := by
    have hm := mul_le_mul_of_nonneg_right (hrow i) (μ i).coe_nonneg
    rw [Finset.sum_mul] at hm
    have hp (j : ι) := (mul_le_mul_of_nonneg_left
      (le_max_right 0 (K i j - ⟪v i,v j⟫ - μ i)) (hq i j)).trans
      (mul_le_mul_of_nonneg_right (hcap i j) (le_max_left 0 _))
    have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => hp j
    simp_rw [mul_sub, Finset.sum_sub_distrib] at h
    linarith
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => h₃ i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at h ⊢
  linarith

theorem uniform_ball_constant_comparison :
    let Cs := (3/4 : ℝ)*(4*Real.pi/3)^(1/3 : ℝ)
    let Cd := (3/4 : ℝ)*(6/Real.pi)^(1/3 : ℝ)
    Cs^3 = (3/4)^3 * (4*Real.pi/3) ∧ Cd^3 = (3/4)^3 * (6/Real.pi) ∧
    (11083/10000 : ℝ) < Cs*(1-1/12+1/8640) ∧ (1174/1000)*Cd < 11083/10000 := by
  dsimp only
  have cube (x : ℝ) (hx : 0 ≤ x) : (x ^ (1/3 : ℝ))^3 = x := by
    simpa [one_div] using Real.rpow_inv_natCast_pow hx (by decide : 3 ≠ 0)
  have h₁ := cube (4*Real.pi/3) (by positivity)
  have h₂ := cube (6/Real.pi) (by positivity)
  refine ⟨by rw [mul_pow, h₁], by rw [mul_pow, h₂], ?_, ?_⟩
  · apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
    simp only [mul_pow, h₁]
    linarith only [Real.pi_gt_d6]
  · apply lt_of_pow_lt_pow_left₀ 3 (by norm_num)
    simp only [mul_pow, h₂]
    have h : 6 / Real.pi < 6/(3.14 : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith only [Real.pi_gt_d6])
    linarith only [h]

section UniformBall

open Set Metric
private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Cylinder := WithLp 2 (ℝ × Plane)

private lemma axis_isometry (z : Space) : ∃ e : Space ≃ₗᵢ[ℝ] Cylinder,
    e z = WithLp.toLp 2 (‖z‖, (0 : Plane)) := by
  have hdim : Module.finrank ℝ Cylinder = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × Plane)).finrank_eq]
    simp [Plane]
  let c : Space ≃ₗᵢ[ℝ] Cylinder := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hdim.symm)).trans
    (stdOrthonormalBasis ℝ Cylinder).repr.symm
  let b := WithLp.toLp 2 (‖z‖,(0:Plane))
  refine ⟨c.trans (Submodule.reflection (ℝ ∙ (c z-b))ᗮ), ?_⟩
  rw [LinearIsometryEquiv.trans_apply]
  apply Submodule.reflection_sub
  rw [LinearIsometryEquiv.norm_map, WithLp.prod_norm_eq_of_L2]
  simp [b]

private lemma lens_section (r t : ℝ) (y : Plane) :
    WithLp.toLp 2 (t,y) ∈ ball (0:Cylinder) 6 ∩ ball (WithLp.toLp 2 (r,(0:Plane))) 6 ↔
      y ∈ ball (0:Plane) (Real.sqrt (36 - max (t^2) ((t-r)^2))) := by
  have en (u : ℝ) : ‖WithLp.toLp 2 (u,y)‖^2 = u^2 + ‖y‖^2 := by
    simpa [Real.norm_eq_abs] using WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (u,y))
  have ed : dist (WithLp.toLp 2 (t,y)) (WithLp.toLp 2 (r,(0:Plane))) = ‖WithLp.toLp 2 (t-r,y)‖ := by
    rw [dist_eq_norm]
    change ‖WithLp.toLp 2 (t-r,y-(0:Plane))‖ = _
    rw [sub_zero]
  simp only [mem_inter_iff, mem_ball, dist_zero_right, ed, Real.lt_sqrt (norm_nonneg _)]
  rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 6), en,
    ← sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 6), en]
  constructor
  · intro ⟨h₁,h₂⟩
    rw [lt_sub_comm, max_lt_iff]
    constructor <;> linarith
  · intro h
    have h₁ := le_max_left (t^2) ((t-r)^2)
    have h₂ := le_max_right (t^2) ((t-r)^2)
    constructor <;> linarith

private lemma disk_area (Q : ℝ) :
    volume.real (ball (0:Plane) (Real.sqrt Q)) = Real.pi * max 0 Q := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_two]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg Q), ENNReal.toReal_ofReal Real.pi_pos.le]
  rcases le_total 0 Q with h|h
  · rw [Real.sq_sqrt h, max_eq_right h, mul_comm]
  · simp [Real.sqrt_eq_zero_of_nonpos h, max_eq_left h]

private lemma lens_polynomial_integral (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (∫ t : ℝ, Real.pi * max 0 (36-max (t^2) ((t-r)^2))) =
      Real.pi * (288 - 36*r + r^3/12) := by
  let A (t : ℝ) := Real.pi * (36-(t-r)^2)
  let B (t : ℝ) := Real.pi * (36-t^2)
  have e (t : ℝ) : Real.pi * max 0 (36-max (t^2) ((t-r)^2)) =
      (Ioc (r-6) (r/2)).indicator A t + (Ioc (r/2) 6).indicator B t := by
    rcases le_or_gt t (r/2) with ht|ht
    · have hmax : t^2 ≤ (t-r)^2 := by nlinarith only [mul_nonneg hr (show 0 ≤ r-2*t by linarith)]
      rw [max_eq_right hmax, indicator_of_notMem (fun h : t ∈ Ioc (r/2) 6 => ht.not_gt h.1), add_zero]
      by_cases h : r-6 < t
      · rw [indicator_of_mem (show t ∈ Ioc (r-6) (r/2) from ⟨h,ht⟩), max_eq_right]
        nlinarith only [mul_nonneg (by linarith : 0 ≤ t-r+6) (by linarith : 0 ≤ 6-(t-r))]
      · rw [indicator_of_notMem (fun h' : t ∈ Ioc (r-6) (r/2) => h h'.1), max_eq_left, mul_zero]
        nlinarith only [mul_nonneg (by linarith : 0 ≤ r-t-6) (by linarith : 0 ≤ r-t+6)]
    · have hmax : (t-r)^2 ≤ t^2 := by nlinarith only [mul_nonneg hr (show 0 ≤ 2*t-r by linarith)]
      rw [max_eq_left hmax, indicator_of_notMem (fun h : t ∈ Ioc (r-6) (r/2) => ht.not_ge h.2), zero_add]
      by_cases h : t ≤ 6
      · rw [indicator_of_mem (show t ∈ Ioc (r/2) 6 from ⟨ht,h⟩), max_eq_right]
        nlinarith only [mul_nonneg (by linarith : 0 ≤ 6+t) (by linarith : 0 ≤ 6-t)]
      · rw [indicator_of_notMem (fun h' : t ∈ Ioc (r/2) 6 => h h'.2), max_eq_left, mul_zero]
        nlinarith only [mul_nonneg (by linarith : 0 ≤ t-6) (by linarith : 0 ≤ t+6)]
  have ca : Continuous A := by dsimp [A]; fun_prop
  have cb : Continuous B := by dsimp [B]; fun_prop
  have hab : r-6 ≤ r/2 := by linarith
  have hbc : r/2 ≤ 6 := by linarith
  have prim (a b c : ℝ) : (∫ t in a..b, Real.pi*(36-(t-c)^2)) =
      Real.pi*(36*b-(b-c)^3/3) - Real.pi*(36*a-(a-c)^3/3) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t _
      convert! (((hasDerivAt_id t).const_mul 36).sub
        ((((hasDerivAt_id t).sub_const c).pow 3).div_const 3)).const_mul Real.pi using 1; dsimp; ring
    · exact (by fun_prop : Continuous (fun t : ℝ => Real.pi*(36-(t-c)^2))).intervalIntegrable ..
  simp_rw [e]
  rw [integral_add ((ca.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc)
    ((cb.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc),
    integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hbc]
  dsimp only [A, B]
  rw [prim, show (∫ t in r/2..6, Real.pi*(36-t^2)) = _ from by simpa using prim (r/2) 6 0]
  ring

theorem uniform_ball_intersection_volume (z : Space) (hz : ‖z‖ ≤ 1) :
    volume.real (ball (0:Space) 6 ∩ ball z 6) = Real.pi*(288-36*‖z‖+‖z‖^3/12) := by
  classical
  obtain ⟨e,he⟩ := axis_isometry z
  let r := ‖z‖
  let c : Cylinder := WithLp.toLp 2 (r,(0:Plane))
  let S := ball (0:Cylinder) 6 ∩ ball c 6
  have hS : MeasurableSet S := isOpen_ball.measurableSet.inter isOpen_ball.measurableSet
  have pre : e ⁻¹' S = ball 0 6 ∩ ball z 6 := by
    ext x
    simp only [S, mem_preimage, mem_inter_iff, mem_ball, dist_zero_right, e.norm_map]
    rw [show c = e z from he.symm, e.dist_map]
  rw [← pre, Measure.real, e.measurePreserving.measure_preimage hS.nullMeasurableSet]
  change volume.real S = _
  let I := S.indicator (fun _ : Cylinder => (1:ℝ))
  have hi : Integrable I := (integrableOn_const ((measure_mono (inter_subset_left (s := ball (0:Cylinder) 6) (t := ball c 6))).trans_lt
    measure_ball_lt_top).ne).integrable_indicator hS
  have hj := (WithLp.volume_preserving_toLp ℝ Plane).integrable_comp_of_integrable hi
  have hsec (t : ℝ) : (∫ y : Plane, I (WithLp.toLp 2 (t,y))) =
      Real.pi * max 0 (36-max (t^2) ((t-r)^2)) := by
    have sec (y : Plane) : I (WithLp.toLp 2 (t,y)) =
        (ball (0:Plane) (Real.sqrt (36-max (t^2) ((t-r)^2)))).indicator (fun _ => (1:ℝ)) y := by
      simp only [I, S, c, Set.indicator_apply, lens_section]
    simp_rw [sec]
    rw [integral_indicator isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul, mul_one, disk_area]
  have eqv : (∫ p, I p) = volume.real S := by simp [I, integral_indicator hS]
  rw [← eqv, ← (WithLp.volume_preserving_toLp ℝ Plane).integral_comp
    (MeasurableEquiv.toLp 2 (ℝ × Plane)).measurableEmbedding]
  change (∫ p, (I ∘ WithLp.toLp 2) p ∂(volume.prod volume)) = _
  rw [integral_prod _ hj]
  change (∫ t, ∫ y, I (WithLp.toLp 2 (t,y))) = _
  simp_rw [hsec]
  exact lens_polynomial_integral r (norm_nonneg _) hz

end UniformBall
section BallWitness

open Set Metric

def uniformBallDensity : Space → ℝ := (ball 0 6).indicator (fun _ => 3/(4*Real.pi))

def uniformBallHole (x y : Space) : ℝ :=
  if ‖x-y‖ ≤ 1 then uniformBallDensity x * uniformBallDensity y else 0

private lemma ball_density_nonneg (x : Space) : 0 ≤ uniformBallDensity x :=
  indicator_nonneg (fun _ _ => by positivity) _

private lemma ball_density_le (x : Space) : uniformBallDensity x ≤ 3/(4*Real.pi) := by
  by_cases h : x ∈ ball (0:Space) 6 <;> simp [uniformBallDensity, h]
  positivity

theorem uniform_ball_hole_feasible :
    (∀ x y, uniformBallHole x y = uniformBallHole y x) ∧
    (∀ x y, 0 ≤ uniformBallHole x y ∧ uniformBallHole x y ≤ uniformBallDensity x * uniformBallDensity y) ∧
    ∀ x, (∫ y, uniformBallHole x y) ≤ uniformBallDensity x := by
  refine ⟨fun x y => by simp only [uniformBallHole, norm_sub_rev x y, mul_comm], ?_, ?_⟩
  · intro x y
    have h := mul_nonneg (ball_density_nonneg x) (ball_density_nonneg y)
    by_cases hd : ‖x-y‖ ≤ 1 <;> simp [uniformBallHole, hd, h]
  · intro x
    let S := closedBall x 1
    let c := uniformBallDensity x * (3/(4*Real.pi))
    have hs : MeasurableSet S := isClosed_closedBall.measurableSet
    have hi : Integrable (S.indicator fun _ => c) := (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator hs
    have hp (y : Space) : uniformBallHole x y ≤ S.indicator (fun _ => c) y := by
      have eqv : y ∈ S ↔ ‖x-y‖ ≤ 1 := by simp [S, mem_closedBall, dist_eq_norm, norm_sub_rev]
      by_cases h : y ∈ S
      · rw [indicator_of_mem h, uniformBallHole, ite_eq_left (eqv.mp h)]
        exact mul_le_mul_of_nonneg_left (ball_density_le _) (ball_density_nonneg _)
      · simp [uniformBallHole, indicator_of_notMem h, mt eqv.mpr h]
    have b := integral_mono_of_nonneg
      (.of_forall fun y => show 0 ≤ uniformBallHole x y by
        unfold uniformBallHole; split_ifs <;> simp [mul_nonneg (ball_density_nonneg x) (ball_density_nonneg y)])
      hi (.of_forall hp)
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul] at b
    have e : volume.real S * c = uniformBallDensity x := by
      simp only [S, c, Measure.real, EuclideanSpace.volume_closedBall_fin_three,
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ Real.pi*4/3),
        ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1)]
      field_simp [Real.pi_ne_zero]
    exact b.trans_eq e

private lemma radial_ball_energy :
    (∫ z : Space, if ‖z‖ ≤ 1 then (1/(2*‖z‖))*(3/(4*Real.pi))^2 *
      (Real.pi*(288-36*‖z‖+‖z‖^3/12)) else 0) =
      (3/(4*Real.pi))^2 * 2*Real.pi^2*(144-12+1/60) := by
  let c : ℝ := (3/(4*Real.pi))^2 * Real.pi/2
  let g (r : ℝ) := r * (288-36*r+r^3/12)
  rw [radial_integral_three (fun r => if r ≤ 1 then (1/(2*r))*(3/(4*Real.pi))^2 *
    (Real.pi*(288-36*r+r^3/12)) else 0)]
  have e (r : ℝ) : r^2 * (if r ≤ 1 then (1/(2*r))*(3/(4*Real.pi))^2 *
      (Real.pi*(288-36*r+r^3/12)) else 0) = (Iic 1).indicator (fun t => c*g t) r := by
    by_cases hr : r ≤ 1
    · rw [ite_eq_left hr, indicator_of_mem (s := Iic 1) hr]
      by_cases h : r = 0
      · simp [h,g]
      · dsimp [c,g]; field_simp
    · simp [hr]
  simp_rw [e]
  rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, integral_const_mul,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have hprim : (∫ r in (0:ℝ)..1, g r) = 144-12+1/60 := by
    let F (t : ℝ) := 144*t^2-12*t^3+t^5/60
    have dF (t : ℝ) : HasDerivAt F (g t) t := by
      dsimp only [F,g]
      convert! ((((hasDerivAt_pow 2 t).const_mul 144).sub
        ((hasDerivAt_pow 3 t).const_mul 12)).add ((hasDerivAt_pow 5 t).div_const 60)) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dF x)
      (show IntervalIntegrable g volume 0 1 from (by dsimp [g]; fun_prop : Continuous g).intervalIntegrable ..)]
    norm_num [F]
  rw [hprim]
  dsimp only [c]
  ring

private lemma ball_witness_energy :
    (∫ x, ∫ y, coulombHalf x y * uniformBallHole x y) =
      (3/(4*Real.pi))^2 * 2*Real.pi^2*(144-12+1/60) := by
  let f := uniformBallDensity
  let K (z : PairSpace) := coulombHalf z.1 z.2 * uniformBallHole z.1 z.2
  let I := ball (0:Space) 6
  have hm : Measurable f := measurable_const.indicator isOpen_ball.measurableSet
  have hf : Integrable f := (integrableOn_const measure_ball_lt_top.ne).integrable_indicator isOpen_ball.measurableSet
  have hpow : (fun x => f x^(4/3:ℝ)) = I.indicator (fun _ => (3/(4*Real.pi))^(4/3:ℝ)) := by
    funext x; by_cases h : x ∈ I <;> simp [f, uniformBallDensity, I] at h ⊢ <;>
      simp [h, Real.zero_rpow (by norm_num : (4/3:ℝ) ≠ 0)]
  have hfi : Integrable fun x => f x^(4/3:ℝ) := by
    rw [hpow]
    exact (integrableOn_const measure_ball_lt_top.ne).integrable_indicator isOpen_ball.measurableSet
  have hH := finite_hartree_of_moment f ball_density_nonneg hf hfi
  have hK : Integrable K := hH.mono' (by
    dsimp only [K, coulombHalf, uniformBallHole]
    have hm' : Measurable uniformBallDensity := hm
    exact ((measurable_const.div (measurable_const.mul (measurable_fst.sub measurable_snd).norm)).mul
      (Measurable.ite (measurableSet_le (measurable_fst.sub measurable_snd).norm measurable_const)
        ((hm'.comp measurable_fst).mul (hm'.comp measurable_snd)) measurable_const)).aestronglyMeasurable) (.of_forall fun z => by
      have hc : 0 ≤ coulombHalf z.1 z.2 := by unfold coulombHalf; positivity
      rw [show ‖K z‖ = K z from Real.norm_of_nonneg (mul_nonneg hc (uniform_ball_hole_feasible.2.1 _ _).1)]
      exact mul_le_mul_of_nonneg_left (uniform_ball_hole_feasible.2.1 _ _).2 hc)
  let L (x z : Space) := K (x,x+z)
  have hL : Integrable (Function.uncurry L) := (measurePreserving_prod_add volume volume).integrable_comp_of_integrable hK
  have tr (x : Space) : (∫ y, coulombHalf x y * uniformBallHole x y) = ∫ z, L x z :=
    (integral_add_left_eq_self (fun y => K (x,y)) x).symm
  simp_rw [tr]
  rw [integral_integral_swap hL]
  have sec (z : Space) : (∫ x, L x z) = if ‖z‖ ≤ 1 then 1/(2*‖z‖)*(3/(4*Real.pi))^2 *
      (Real.pi * (288-36*‖z‖+‖z‖^3/12)) else 0 := by
    have dg (x : Space) : x-(x+z) = -z := by abel
    by_cases hz : ‖z‖ ≤ 1
    · let S := I ∩ ball (-z) 6
      have hs : MeasurableSet S := isOpen_ball.measurableSet.inter isOpen_ball.measurableSet
      have e (x : Space) : L x z = S.indicator (fun _ => 1/(2*‖z‖)*(3/(4*Real.pi))^2) x := by
        have hzmem : x+z ∈ I ↔ x ∈ ball (-z) 6 := by simp [I, mem_ball, dist_eq_norm]
        dsimp only [L,K,coulombHalf,uniformBallHole]
        simp only [dg, norm_neg, hz, ite_true]
        change _ * (I.indicator _ x * I.indicator _ (x+z)) = _
        by_cases hx : x ∈ I <;> by_cases hy : x ∈ ball (-z) 6 <;>
          simp [S, hx, hzmem, hy, sq]
      simp_rw [e]
      rw [integral_indicator hs, setIntegral_const, smul_eq_mul, ite_eq_left hz,
        show volume.real S = _ from uniform_ball_intersection_volume (-z) (by simpa using hz), norm_neg]
      ring
    · simp [L,K,coulombHalf,uniformBallHole,hz]
  simp_rw [sec]
  exact radial_ball_energy

end BallWitness
theorem uniform_ball_n216_floor_gt_ps :
    let X := ∫ x, ∫ y, coulombHalf x y * uniformBallHole x y
    let I := ∫ x, uniformBallDensity x^(4/3:ℝ)
    (∫ x, uniformBallDensity x) = 216 ∧
    X/I = (3/4:ℝ)*(4*Real.pi/3)^(1/3:ℝ)*(1-1/12+1/8640) ∧
    11083/10000 < X/I ∧ (1174/1000)*((3/4)*(6/Real.pi)^(1/3:ℝ)) < 11083/10000 := by
  classical
  let v := (4*Real.pi/3 : ℝ)
  let a := 3/(4*Real.pi)
  let B := Metric.ball (0:Space) 6
  have hv : 0 < v := by dsimp [v]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hav : a*v = 1 := by dsimp [a,v]; field_simp [Real.pi_ne_zero]
  have vol : volume.real B = 216*v := by
    simp only [B, v, Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 6),
      ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ Real.pi*4/3)]
    ring
  have mass : (∫ x, uniformBallDensity x) = 216 := by
    change (∫ x, B.indicator (fun _ => a) x) = _
    rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul, vol]
    linarith only [hav]
  have power (x : Space) : uniformBallDensity x^(4/3:ℝ) = a^(1/3:ℝ)*uniformBallDensity x := by
    by_cases h : x ∈ B
    · change (B.indicator (fun _ => a) x)^(4/3:ℝ) = a^(1/3:ℝ)*B.indicator (fun _ => a) x
      rw [Set.indicator_of_mem h, show (4/3:ℝ) = 1/3+1 by norm_num, Real.rpow_add_one ha.ne']
    · change (B.indicator (fun _ => a) x)^(4/3:ℝ) = a^(1/3:ℝ)*B.indicator (fun _ => a) x
      simp [Set.indicator_of_notMem h, Real.zero_rpow (by norm_num : (4/3:ℝ) ≠ 0)]
  have mom : (∫ x, uniformBallDensity x^(4/3:ℝ)) = a^(1/3:ℝ)*216 := by
    simp_rw [power, integral_const_mul, mass]
  have roots : a^(1/3:ℝ)*v^(1/3:ℝ) = 1 := by rw [← Real.mul_rpow ha.le hv.le, hav, Real.one_rpow]
  dsimp only
  rw [mom, ball_witness_energy]
  have ratio : (3/(4*Real.pi))^2 * 2*Real.pi^2*(144-12+1/60) / (a^(1/3:ℝ)*216) =
      (3/4:ℝ)*v^(1/3:ℝ)*(1-1/12+1/8640) := by
    apply (div_eq_iff (by positivity)).2
    calc
      _ = (9/16:ℝ) * 2 * (144-12+1/60) := by field_simp [Real.pi_ne_zero]; ring
      _ = _ := by linear_combination (9/16 * 2 * (144-12+1/60) : ℝ) * (-roots)
  exact ⟨mass, ratio, ratio.symm ▸ uniform_ball_constant_comparison.2.2.1,
    uniform_ball_constant_comparison.2.2.2⟩

section ContinuumDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Integrability of the signed terms in the upper trace identity. -/
structure UpperTraceIntegrable (v : Space → E) (ρ : Space → ℝ) (q : Space → Space → ℝ) : Prop where
  diagonal : Integrable (fun x => ρ x * ‖v x‖^2)
  rowDiagonal : Integrable (fun z : PairSpace => q z.1 z.2 * ‖v z.1‖^2)
  gram : Integrable (fun z : PairSpace => q z.1 z.2 * inner ℝ (v z.1) (v z.2))

theorem upper_trace_integral_q_duality_identity (v : Space → E) (ρ : Space → ℝ) (q : Space → Space → ℝ)
    (hs : ∀ x y, q x y = q y x) (hi : UpperTraceIntegrable v ρ q) :
    (∫ x, ρ x * ‖v x‖^2) - (∫ z : PairSpace, q z.1 z.2 * inner ℝ (v z.1) (v z.2)) =
      (∫ x, (ρ x - ∫ y, q x y) * ‖v x‖^2) + (∫ z : PairSpace, q z.1 z.2 * ‖v z.1-v z.2‖^2)/2 := by
  let A (z : PairSpace) := q z.1 z.2 * ‖v z.1‖^2
  let B (z : PairSpace) := q z.1 z.2 * inner ℝ (v z.1) (v z.2)
  have hA : Integrable A := hi.rowDiagonal
  have hB : Integrable B := hi.gram
  have hAs : Integrable (fun z : PairSpace => A z.swap) := hA.swap
  have asym : (∫ z : PairSpace, A z.swap) = ∫ z, A z := integral_prod_swap A
  have he (z : PairSpace) : q z.1 z.2 * ‖v z.1-v z.2‖^2 = A z + A z.swap - 2*B z := by
    dsimp only [A,B,Prod.fst_swap,Prod.snd_swap]
    rw [norm_sub_sq_real, hs z.2 z.1]
    ring
  have row (x : Space) : (∫ y, A (x,y)) = (∫ y, q x y)*‖v x‖^2 := integral_mul_const (μ := volume) (‖v x‖^2) (q x)
  have hirow := hA.integral_prod_left
  have hsrow : Integrable (fun x => (∫ y, q x y)*‖v x‖^2) := by simpa only [row] using hirow
  have erow : (∫ x, (∫ y, q x y)*‖v x‖^2) = ∫ z, A z := by
    rw [show (∫ z, A z) = ∫ x, ∫ y, A (x,y) from integral_prod A hA]
    simp_rw [row]
  simp_rw [he, sub_mul]
  have hsum : Integrable (fun z : PairSpace => A z + A z.swap) := hA.add hAs
  rw [integral_sub hi.diagonal hsrow, erow, integral_sub hsum (hB.const_mul 2),
    integral_add hA hAs, integral_const_mul, asym]
  change _ - (∫ z, B z) = _
  ring

/-- Bathtub objective at a nonnegative row price. The kernel is the full Coulomb kernel. -/
def upperTraceCost (v : Space → E) (ρ p : Space → ℝ) : ℝ :=
  ((∫ x, ρ x * ‖v x‖^2) + (∫ x, ρ x * p x) +
    ∫ z : PairSpace, (ρ z.1 * ρ z.2) * max 0 (2*coulombHalf z.1 z.2 - inner ℝ (v z.1) (v z.2) - p z.1))/2

structure BathtubIntegrable (v : Space → E) (ρ p : Space → ℝ) (q : Space → Space → ℝ) : Prop
    extends UpperTraceIntegrable v ρ q where
  energy : Integrable (fun z : PairSpace => coulombHalf z.1 z.2 * q z.1 z.2)
  rowPrice : Integrable (fun z : PairSpace => q z.1 z.2 * p z.1)
  densityPrice : Integrable (fun x => ρ x * p x)
  excess : Integrable (fun z : PairSpace => (ρ z.1 * ρ z.2) *
    max 0 (2*coulombHalf z.1 z.2 - inner ℝ (v z.1) (v z.2) - p z.1))

theorem upper_trace_integral_q_duality_floor (v : Space → E) (ρ p : Space → ℝ)
    (q : Space → Space → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∀ x y, q x y = q y x)
    (hn : ∀ x y, 0 ≤ q x y) (hcap : ∀ x y, q x y ≤ ρ x * ρ y) (hrow : ∀ x, (∫ y, q x y) ≤ ρ x)
    (hi : BathtubIntegrable v ρ p q) :
    (∫ x, ∫ y, coulombHalf x y * q x y) ≤ upperTraceCost v ρ p := by
  let X (z : PairSpace) := coulombHalf z.1 z.2 * q z.1 z.2
  let G (z : PairSpace) := q z.1 z.2 * inner ℝ (v z.1) (v z.2)
  let L (z : PairSpace) := q z.1 z.2 * p z.1
  let S (z : PairSpace) := (ρ z.1 * ρ z.2) * max 0 (2*coulombHalf z.1 z.2 - inner ℝ (v z.1) (v z.2) - p z.1)
  have hX : Integrable X := hi.energy
  have hG : Integrable G := hi.gram
  have hL : Integrable L := hi.rowPrice
  have hS : Integrable S := hi.excess
  have trace := upper_trace_integral_q_duality_identity v ρ q hs hi.toUpperTraceIntegrable
  have h₁ : 0 ≤ ∫ x, (ρ x - ∫ y, q x y) * ‖v x‖^2 := integral_nonneg (fun x => mul_nonneg (sub_nonneg.mpr (hrow x)) (sq_nonneg ‖v x‖))
  have h₂ : 0 ≤ ∫ z : PairSpace, q z.1 z.2 * ‖v z.1-v z.2‖^2 := integral_nonneg (fun z : PairSpace => mul_nonneg (hn z.1 z.2) (sq_nonneg ‖v z.1-v z.2‖))
  have tr : (∫ z, G z) ≤ ∫ x, ρ x * ‖v x‖^2 := by dsimp [G]; linarith only [trace, h₁, h₂]
  have rowL : (∫ z, L z) ≤ ∫ x, ρ x*p x := by
    rw [show (∫ z, L z) = ∫ x, ∫ y, L (x,y) from integral_prod L hL]
    apply integral_mono hL.integral_prod_left hi.densityPrice
    intro x
    change (∫ y, q x y * p x) ≤ _
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hrow x) (hp x)
  have le (z : PairSpace) : 2*X z - G z - L z ≤ S z := by
    let a := 2*coulombHalf z.1 z.2 - inner ℝ (v z.1) (v z.2) - p z.1
    have h := (mul_le_mul_of_nonneg_left (le_max_right 0 a) (hn z.1 z.2)).trans
      (mul_le_mul_of_nonneg_right (hcap z.1 z.2) (le_max_left 0 a))
    dsimp [a, X, G, L, S] at h ⊢
    linarith only [h]
  have bound := integral_mono (((hX.const_mul 2).sub hG).sub hL) hS le
  change (∫ z, 2*X z-G z-L z) ≤ ∫ z, S z at bound
  have hd : Integrable (fun z : PairSpace => 2*X z-G z) := (hX.const_mul 2).sub hG
  rw [integral_sub hd hL, integral_sub (hX.const_mul 2) hG, integral_const_mul] at bound
  change (∫ x, ∫ y, X (x,y)) ≤ ((∫ x, ρ x*‖v x‖^2)+(∫ x, ρ x*p x)+(∫ z, S z))/2
  rw [show (∫ x, ∫ y, X (x,y)) = ∫ z, X z from (integral_prod X hX).symm]
  linarith only [bound, rowL, tr]

theorem uniform_ball_bathtub_obstruction (v : Space → E) (p : Space → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hi : BathtubIntegrable v uniformBallDensity p uniformBallHole) :
    11083/10000 < upperTraceCost v uniformBallDensity p / (∫ x, uniformBallDensity x^(4/3:ℝ)) := by
  have h := uniform_ball_hole_feasible
  exact uniform_ball_n216_floor_gt_ps.2.2.1.trans_le <| div_le_div_of_nonneg_right
    (upper_trace_integral_q_duality_floor v _ p _ hp h.1 (fun x y => (h.2.1 x y).1)
      (fun x y => (h.2.1 x y).2) h.2.2 hi)
    (integral_nonneg fun x => Real.rpow_nonneg (ball_density_nonneg x) _)

end ContinuumDuality

/-! ## Gauge transformations and compact probes -/

private lemma phase_norm (a : ℝ) : ‖phase a‖ = 1 := by simp [phase]

private lemma gauge_overlap (a : ℝ) (u v : ℂ) :
    conj (phase a * u) * (phase a * v) = conj u * v := by
  rw [map_mul, mul_mul_mul_comm, phase_sub]
  simp [phase]

def gaugeBoost {N : ℕ} (γ : FiniteRankRDM N) (φ : Space → ℝ) : FiniteRankRDM N where
  occ := γ.occ
  occ_bounds := γ.occ_bounds
  φ i x := phase (φ x) * γ.φ i x
  overlap_integrable i j := by simpa only [gauge_overlap] using γ.overlap_integrable i j
  orthonormal i j := by simpa only [gauge_overlap] using γ.orthonormal i j

theorem gauge_boost_preserves_density_and_exchange {N : ℕ} (γ : FiniteRankRDM N) (φ : Space → ℝ) :
    density (gaugeBoost γ φ) = density γ ∧ exchangeHole (gaugeBoost γ φ) = exchangeHole γ ∧
      exchangeMagnitude (gaugeBoost γ φ) = exchangeMagnitude γ := by
  have h (x y : Space) : gamma (gaugeBoost γ φ) x y =
      (phase (φ x) * conj (phase (φ y))) * gamma γ x y := by
    simp only [gamma, gaugeBoost, map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have he : exchangeHole (gaugeBoost γ φ) = exchangeHole γ := by
    funext x y
    simp [exchangeHole, h, phase_norm]
  refine ⟨?_, he, ?_⟩
  · funext x
    simp [density, gaugeBoost, phase_norm]
  · simp only [exchangeMagnitude, he]

section Probes

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {N : ℕ}

def probeCovariance (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    (u : Fin N → E) (B : E →L[ℂ] E) : ℝ :=
  ∑ i, ‖(B.adjoint (u i)) - K.starProjection (B.adjoint (u i))‖^2

/-- Trace on the occupied finite-dimensional subspace, i.e. the finite-rank trace of BP. -/
def probeTrace (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    (B : E →L[ℂ] E) : ℂ :=
  LinearMap.trace ℂ K ((K.orthogonalProjectionOnto.comp (B.comp K.subtypeL)).toLinearMap)

theorem gauge_boost_G_probe_bound (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    (u : OrthonormalBasis (Fin N) ℂ K) (B : E →L[ℂ] E) :
    let D := probeCovariance K (fun i => (u i : E)) B
    0 ≤ D ∧ D ≤ ∑ i, ‖B.adjoint (u i : E)‖^2 ∧
      ‖probeTrace K B‖ ≤ ∑ i, ‖B.adjoint (u i : E)‖ := by
  refine ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, Finset.sum_le_sum fun i _ => ?_, ?_⟩
  · exact pow_le_pow_left₀ (norm_nonneg _)
      (by simpa only [Submodule.starProjection_orthogonal_val] using
        Kᗮ.norm_starProjection_apply_le (B.adjoint (u i : E))) 2
  · unfold probeTrace
    rw [LinearMap.trace_eq_sum_inner _ u]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    change ‖inner ℂ (u i) (K.orthogonalProjectionOnto (B (u i : E)))‖ ≤ _
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, ← B.adjoint_inner_left]
    have en : ‖(u i : E)‖ = 1 := u.orthonormal.1 i
    simpa [en] using norm_inner_le_norm (𝕜 := ℂ) (B.adjoint (u i : E)) (u i : E)

theorem gauge_boost_G_probe_vanishes {T : Type*} (l : Filter T) (K : T → Submodule ℂ E)
    [∀ t, (K t).HasOrthogonalProjection] (u : ∀ t, OrthonormalBasis (Fin N) ℂ (K t))
    (B : E →L[ℂ] E) (h : ∀ i, Tendsto (fun t => ‖B.adjoint (u t i : E)‖) l (𝓝 0)) :
    Tendsto (fun t => probeCovariance (K t) (fun i => (u t i : E)) B) l (𝓝 0) ∧
      Tendsto (fun t => probeTrace (K t) B) l (𝓝 0) := by
  have b t := gauge_boost_G_probe_bound (K t) (u t) B
  constructor
  · apply squeeze_zero (fun t => (b t).1) (fun t => (b t).2.1)
    simpa using tendsto_finsetSum Finset.univ (fun i _ => (h i).pow 2)
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun t => (b t).2.2)
    simpa using tendsto_finsetSum Finset.univ (fun i _ => h i)

end Probes

section CompactProbes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A compact probe has small adjoint on any weakly null family of unit vectors. -/
theorem compact_probe_adjoint_vanishes {T : Type*} (l : Filter T) (u : T → E)
    (hu : ∀ t, ‖u t‖ = 1) (hweak : ∀ v : E, Tendsto (fun t => inner ℂ v (u t)) l (𝓝 0))
    (B : E →L[ℂ] E) (hB : IsCompactOperator B) :
    Tendsto (fun t => ‖B.adjoint (u t)‖) l (𝓝 0) := by
  classical
  obtain ⟨K,hK,himage⟩ := hB.image_closedBall_subset_compact 1
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨s,_,hs,cover⟩ := hK.finite_cover_balls (half_pos hε)
  have hsmall : ∀ᶠ t in l, ∀ v ∈ hs.toFinset, ‖inner ℂ v (u t)‖ < ε/2 :=
    (eventually_all_finset _).2 fun v _ => (NormedAddGroup.tendsto_nhds_zero.mp (hweak v)) _ (half_pos hε)
  filter_upwards [hsmall] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  let w := B.adjoint (u t)
  change ‖w‖ < ε
  by_cases hz : w = 0
  · simpa [hz] using hε
  let v := (‖w‖⁻¹ : ℂ) • w
  have hv : ‖v‖ = 1 := norm_smul_inv_norm hz
  have hmem : B v ∈ K := himage ⟨v, by simp [Metric.mem_closedBall, hv], rfl⟩
  obtain ⟨z,hz',hzB⟩ := Set.mem_iUnion₂.mp (cover hmem)
  have near : ‖B v-z‖ < ε/2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hzB
  have hdiff : ‖inner ℂ (B v-z) (u t)‖ ≤ ‖B v-z‖ := by
    simpa only [hu t, mul_one] using norm_inner_le_norm (𝕜 := ℂ) (B v-z) (u t)
  have hpair : ‖inner ℂ (B v) (u t)‖ < ε := by
    have tri := norm_add_le (inner ℂ (B v-z) (u t)) (inner ℂ z (u t))
    rw [inner_sub_left, sub_add_cancel] at tri
    rw [inner_sub_left] at hdiff
    linarith only [tri, hdiff, near, ht z (hs.mem_toFinset.mpr hz')]
  rw [← B.adjoint_inner_right] at hpair
  change ‖inner ℂ v w‖ < ε at hpair
  have he : ‖inner ℂ v w‖ = ‖w‖ := by
    simp [v, inner_self_eq_norm_sq_to_K, field]
  rwa [he] at hpair

abbrev OrbitalL2 := Lp ℂ 2 (volume : Measure Space)

/-- The weak matrix coefficient of an oscillating orbital, in the Fourier convention of Mathlib. -/
theorem gauge_boost_weak_coefficient (u v : OrbitalL2) :
    Tendsto (fun k : Space => ∫ x, conj (v x) *
      (phase (-(2*Real.pi * inner ℝ x k)) * u x)) (cocompact Space) (𝓝 0) := by
  have h := tendsto_integral_exp_inner_smul_cocompact (fun x : Space => conj (v x) * u x)
  refine h.congr fun k => integral_congr_ae (.of_forall fun x => ?_)
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, phase, mul_neg]
  ring

theorem gauge_boost_compact_probes_vanish {N : ℕ} (K : Space → Submodule ℂ OrbitalL2)
    [∀ k, (K k).HasOrthogonalProjection] (u : ∀ k, OrthonormalBasis (Fin N) ℂ (K k))
    (v : Fin N → OrbitalL2)
    (hframe : ∀ k i, (fun x => (u k i : OrbitalL2) x) =ᵐ[volume]
      fun x => phase (-(2*Real.pi * inner ℝ x k)) * v i x)
    (B : OrbitalL2 →L[ℂ] OrbitalL2) (hB : IsCompactOperator B) :
    Tendsto (fun k => probeCovariance (K k) (fun i => (u k i : OrbitalL2)) B)
        (cocompact Space) (𝓝 0) ∧
      Tendsto (fun k => probeTrace (K k) B) (cocompact Space) (𝓝 0) := by
  apply gauge_boost_G_probe_vanishes
  intro i
  apply compact_probe_adjoint_vanishes _ _ (fun k => (u k).orthonormal.1 i) _ B hB
  intro z
  refine (gauge_boost_weak_coefficient (v i) z).congr fun k => ?_
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hframe k i] with x hx
  rw [RCLike.inner_apply]
  change _ = (u k i : OrbitalL2) x * conj (z x)
  rw [hx]
  ring

end CompactProbes

end PerdewSunSchurPSD.StructuralObstructions
