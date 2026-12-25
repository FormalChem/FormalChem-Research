module

public import FormalChemResearch.PhaseEqNRTL.Regular

@[expose] public section
noncomputable section
namespace PhaseEqThermo
open Chemlib.Thermodynamics.ActivityCoefficients Chemlib.Thermodynamics.IdealSolutionMixing
open Set Filter
open scoped Topology
variable {n : ℕ} {x v : Amounts n} {τ G : Matrix (Fin n) (Fin n) ℝ}

def faceRay (k : Fin 3) (t : ℝ) : Triple :=
  if k = 0 then ![-1,t,1-t] else if k = 1 then ![t,-1,1-t] else ![1-t,t,-1]

def regFaceValues (p : RegParams) (t : ℝ) (k : Fin 3) := 2 + interaction p (faceRay k t)

def FaceNonneg (p : RegParams) := ∀ k t, t ∈ Icc (0:ℝ) 1 → 0 ≤ regFaceValues p t k

theorem faceRay_norm (k : Fin 3) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∑ i, |faceRay k t i| = 2 := by
  fin_cases k <;> norm_num [faceRay,Fin.sum_univ_three,abs_of_nonneg ht.1,
    abs_of_nonneg (sub_nonneg.mpr ht.2)]; ring

private theorem pair_split (a b : ℝ) (h : 0 ≤ a*b) :
    ∃ t ∈ Icc (0:ℝ) 1, (a+b)*t = a ∧ (a+b)*(1-t) = b := by
  by_cases e : a+b = 0
  · refine ⟨0,⟨le_rfl,zero_le_one⟩,?_,?_⟩ <;> nlinarith [sq_nonneg a,congrArg (a*·) e]
  refine ⟨a/(a+b),?_,mul_div_cancel₀ _ e,by field_simp; ring⟩
  rcases mul_nonneg_iff.mp h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · have hp := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm e)
    exact ⟨div_nonneg ha hp.le,(div_le_one hp).mpr (le_add_of_nonneg_right hb)⟩
  · have hn := lt_of_le_of_ne (add_nonpos ha hb) e
    exact ⟨div_nonneg_of_nonpos ha hn.le,(div_le_one_of_neg hn).mpr (by linarith)⟩

theorem tangent_decompose {w : Triple} (hw : ∑ i, w i = 0) (hne : w ≠ 0) :
    ∃ k t c, t ∈ Icc (0:ℝ) 1 ∧ c ≠ (0:ℝ) ∧ w = c • faceRay k t := by
  suffices ∃ (k : Fin 3) (t c : ℝ), t ∈ Icc 0 1 ∧ w = c • faceRay k t by
    obtain ⟨k,t,c,ht,e⟩ := this
    exact ⟨k,t,c,ht,fun h => hne (by simpa [h] using e),e⟩
  rw [Fin.sum_univ_three] at hw
  by_cases a : 0 ≤ w 1*w 2
  · obtain ⟨t,ht,h,g⟩ := pair_split _ _ a
    refine ⟨0,t,w 1+w 2,ht,?_⟩
    ext i; fin_cases i <;> norm_num [faceRay] <;> linarith
  by_cases b : 0 ≤ w 0*w 2
  · obtain ⟨t,ht,h,g⟩ := pair_split _ _ b
    refine ⟨1,t,w 0+w 2,ht,?_⟩
    ext i; fin_cases i <;> norm_num [faceRay] <;> linarith
  have c : 0 ≤ w 1*w 0 := by
    have h := mul_pos_of_neg_of_neg (lt_of_not_ge a) (lt_of_not_ge b)
    by_contra! neg
    nlinarith [mul_nonpos_of_nonpos_of_nonneg neg.le (sq_nonneg (w 2))]
  obtain ⟨t,ht,h,g⟩ := pair_split _ _ c
  refine ⟨2,t,w 1+w 0,ht,?_⟩
  ext i; fin_cases i <;> norm_num [faceRay] <;> linarith

variable (p : RegParams) {z : Triple}

theorem face_decomposition (hz : z ∈ OpenSimplex 3) (k : Fin 3) {t : ℝ}
    (ht : t ∈ Icc 0 1) :
    regSecondDeriv p z (faceRay k t) = 2*regFaceValues p t k +
      ∑ i, (|faceRay k t i| - 2*z i)^2 / z i := by
  have expand (i : Fin 3) : (|faceRay k t i|-2*z i)^2/z i =
      faceRay k t i ^ 2 / z i - 4*|faceRay k t i| + 4*z i := by
    field_simp [(hz.1 i).ne']
    rw [sub_sq,sq_abs]
    ring
  simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    faceRay_norm k ht,show ∑ i, z i = 1 from hz.2,regFaceValues,regSecondDeriv]
  ring

theorem scale_curvature (w : Triple) (c : ℝ) :
    regSecondDeriv p z (c • w) = c^2 * regSecondDeriv p z w := by
  simp [regSecondDeriv,interaction,Fin.sum_univ_three]
  ring

theorem face_equality (hf : FaceNonneg p) (hz : z ∈ OpenSimplex 3) (k : Fin 3)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    0 ≤ regSecondDeriv p z (faceRay k t) ∧
    (regSecondDeriv p z (faceRay k t) = 0 →
      regFaceValues p t k = 0 ∧ ∀ i, |faceRay k t i| = 2*z i) := by
  rw [face_decomposition p hz k ht]
  have each (i : Fin 3) (_ : i ∈ Finset.univ) :
      0 ≤ (|faceRay k t i|-2*z i)^2/z i := div_nonneg (sq_nonneg _) (hz.1 i).le
  have a := mul_nonneg two_pos.le (hf k t ht)
  have b := Finset.sum_nonneg each
  refine ⟨add_nonneg a b,fun e => ?_⟩
  obtain ⟨f,g⟩ := (add_eq_zero_iff_of_nonneg a b).mp e
  refine ⟨by linarith,fun i => ?_⟩
  have h := (Finset.sum_eq_zero_iff_of_nonneg each).mp g i (Finset.mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp h).resolve_right (hz.1 i).ne'))

theorem regGlobal_posDef_iff :
    (∀ z ∈ OpenSimplex 3, ∀ w : Triple, ∑ i, w i = 0 → w ≠ 0 →
      0 < regSecondDeriv p z w) ↔
    (∀ k t, t ∈ Ioo (0:ℝ) 1 → 0 < regFaceValues p t k) ∧
    (∀ k, 0 ≤ regFaceValues p 0 k ∧ 0 ≤ regFaceValues p 1 k) := by
  constructor
  · intro h
    have pos (k : Fin 3) (t : ℝ) (ht : t ∈ Ioo 0 1) : 0 < regFaceValues p t k := by
      let y : Triple := fun i => |faceRay k t i| / 2
      have hy : y ∈ OpenSimplex 3 := by
        constructor
        · intro i
          fin_cases k <;> fin_cases i <;> norm_num [y,faceRay,abs_of_pos ht.1,
            abs_of_pos (sub_pos.mpr ht.2)] <;> linarith [ht.1,ht.2]
        · change ∑ i, y i = 1
          simp [y,← Finset.sum_div,faceRay_norm k (Ioo_subset_Icc_self ht)]
      have norm : ∑ i, faceRay k t i = 0 := by
        fin_cases k <;> norm_num [faceRay,Fin.sum_univ_three]; ring
      have ne : faceRay k t ≠ 0 := by
        intro e; have := faceRay_norm k (Ioo_subset_Icc_self ht); simp [e] at this
      have gt := h _ hy _ norm ne
      rw [face_decomposition p hy k (Ioo_subset_Icc_self ht)] at gt
      simp [y,show ∀ a : ℝ, 2*(a/2) = a by intro a; ring] at gt
      linarith
    refine ⟨pos,fun k => ?_⟩
    have hc : Continuous (fun t => regFaceValues p t k) := by
      fin_cases k <;> simp [regFaceValues,faceRay,interaction] <;> fun_prop
    have closed : Icc (0:ℝ) 1 ⊆ {t | 0 ≤ regFaceValues p t k} := by
      rw [← closure_Ioo zero_ne_one]
      exact closure_minimal (fun t ht => (pos k t ht).le) (isClosed_le continuous_const hc)
    exact ⟨closed ⟨le_rfl,zero_le_one⟩,closed ⟨zero_le_one,le_rfl⟩⟩
  · rintro ⟨hi,he⟩ y hy w hw ne
    have hf : FaceNonneg p := by
      intro k t ht
      rcases ht.1.eq_or_lt with h|l
      · rw [← h]; exact (he k).1
      rcases ht.2.eq_or_lt with h|r
      · rw [h]; exact (he k).2
      exact (hi k t ⟨l,r⟩).le
    obtain ⟨k,t,c,ht,hc,rfl⟩ := tangent_decompose hw ne
    rw [scale_curvature]
    obtain ⟨le,eq⟩ := face_equality p hf hy k ht
    apply mul_pos (sq_pos_of_ne_zero hc) (lt_of_le_of_ne le _)
    intro e
    obtain ⟨zero,abs⟩ := eq e.symm
    have nz (i : Fin 3) : faceRay k t i ≠ 0 :=
      abs_pos.mp ((abs i).symm ▸ mul_pos two_pos (hy.1 i))
    have inside : t ∈ Ioo (0:ℝ) 1 := by
      have a := nz 0; have b := nz 1; have d := nz 2
      fin_cases k <;> norm_num [faceRay] at a b d <;>
        constructor <;> first | exact lt_of_le_of_ne ht.1 (Ne.symm (by assumption)) |
          exact lt_of_le_of_ne ht.2 (by intro h; subst t; norm_num at *)
    exact (hi k t inside).ne' zero
