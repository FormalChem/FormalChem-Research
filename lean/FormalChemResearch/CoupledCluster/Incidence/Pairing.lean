module

public import FormalChemResearch.CoupledCluster.Incidence.NormalForm

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster.Ordered.Incidence
open MvPolynomial Matrix
open CCSD (krullDim krullDim_mono)

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def xColIdx (p : Pair 4) (q : Pair 5) : Fin 60 :=
  ⟨10 * (pairEquiv4 p).val + (pairEquiv5 q).val,
    by omega⟩

def yRowIdx (i : Fin 4) (q : Pair 5) : Fin 40 :=
  ⟨10 * (3 - i.val) + (9 - (pairEquiv5 q).val),
    by omega⟩

def skew45X (x : Point 60) : Fin 4 → Fin 4 → Fin 5 → Fin 5 → ℂ :=
  fun (i j : Fin 4) (k l : Fin 5) =>
    if hi : i < j then
      if hk : k < l then x (xColIdx ⟨(i, j), hi⟩ ⟨(k, l), hk⟩)
      else if hk' : l < k then -x (xColIdx ⟨(i, j), hi⟩ ⟨(l, k), hk'⟩)
      else 0
    else if hi' : j < i then
      if hk : k < l then -x (xColIdx ⟨(j, i), hi'⟩ ⟨(k, l), hk⟩)
      else if hk' : l < k then x (xColIdx ⟨(j, i), hi'⟩ ⟨(l, k), hk'⟩)
      else 0
    else 0

def skew45Y (y : Point 40) : Fin 4 → Fin 5 → Fin 5 → ℂ :=
  fun (i : Fin 4) (k l : Fin 5) =>
    if hk : k < l then y (yRowIdx i ⟨(k, l), hk⟩)
    else if hk' : l < k then -y (yRowIdx i ⟨(l, k), hk'⟩)
    else 0

theorem skew45X_eq_of_skew (X : Fin 4 → Fin 4 → Fin 5 → Fin 5 → ℂ)
    (h1 : ∀ i j k l, X j i k l = -X i j k l)
    (h2 : ∀ i j k l, X i j l k = -X i j k l) :
    skew45X (fun m => X (pair4List ⟨m.val / 10, by omega⟩).val.1
      (pair4List ⟨m.val / 10, by omega⟩).val.2
      (pair5List ⟨m.val % 10, by omega⟩).val.1
      (pair5List ⟨m.val % 10, by omega⟩).val.2) = X := by
  have hd1 (i : Fin 4) (k l : Fin 5) : X i i k l = 0 := by
    have h := h1 i i k l
    have h2' : (2 : ℂ) * X i i k l = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2').resolve_left (by norm_num)
  have hd2 (i j : Fin 4) (k : Fin 5) : X i j k k = 0 := by
    have h := h2 i j k k
    have h2' : (2 : ℂ) * X i j k k = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2').resolve_left (by norm_num)
  have hidx (p : Pair 4) (q : Pair 5) :
      pair4List ⟨(xColIdx p q).val / 10, by omega⟩ = p ∧
      pair5List ⟨(xColIdx p q).val % 10, by omega⟩ = q := by
    have hp := (pairEquiv4 p).isLt; have hq := (pairEquiv5 q).isLt
    constructor
    · have hdiv : (⟨(xColIdx p q).val / 10, by omega⟩ : Fin 6) = pairEquiv4 p :=
        Fin.ext (by dsimp only [xColIdx]; omega)
      rw [hdiv, ← pairEquiv4_symm_eq, Equiv.symm_apply_apply]
    · have hmod : (⟨(xColIdx p q).val % 10, by omega⟩ : Fin 10) = pairEquiv5 q :=
        Fin.ext (by dsimp only [xColIdx]; omega)
      rw [hmod, ← pairEquiv5_symm_eq, Equiv.symm_apply_apply]
  funext i j k l
  simp only [skew45X]
  by_cases hi : i < j
  · simp only [dite_eq_left hi]
    by_cases hk : k < l
    · simp only [dite_eq_left hk, (hidx ⟨(i, j), hi⟩ ⟨(k, l), hk⟩).1, (hidx ⟨(i, j), hi⟩ ⟨(k, l), hk⟩).2]
    · by_cases hk' : l < k
      · simp only [dite_eq_right hk, dite_eq_left hk',
          (hidx ⟨(i, j), hi⟩ ⟨(l, k), hk'⟩).1, (hidx ⟨(i, j), hi⟩ ⟨(l, k), hk'⟩).2]
        rw [h2 i j k l, neg_neg]
      · have hkl : k = l := le_antisymm (not_lt.mp hk') (not_lt.mp hk)
        subst hkl; simp only [dite_eq_right hk]; exact (hd2 i j k).symm
  · by_cases hi' : j < i
    · simp only [dite_eq_right hi, dite_eq_left hi']
      by_cases hk : k < l
      · simp only [dite_eq_left hk, (hidx ⟨(j, i), hi'⟩ ⟨(k, l), hk⟩).1, (hidx ⟨(j, i), hi'⟩ ⟨(k, l), hk⟩).2]
        rw [h1 i j k l, neg_neg]
      · by_cases hk' : l < k
        · simp only [dite_eq_right hk, dite_eq_left hk',
            (hidx ⟨(j, i), hi'⟩ ⟨(l, k), hk'⟩).1, (hidx ⟨(j, i), hi'⟩ ⟨(l, k), hk'⟩).2]
          rw [h1 i j l k, h2 i j k l, neg_neg]
        · have hkl : k = l := le_antisymm (not_lt.mp hk') (not_lt.mp hk)
          subst hkl; simp only [dite_eq_right hk]; exact (hd2 i j k).symm
    · have hij : i = j := le_antisymm (not_lt.mp hi') (not_lt.mp hi)
      subst hij; simp only [dite_eq_right hi]; exact (hd1 i k l).symm

theorem skew45Y_eq_of_skew (Y : Fin 4 → Fin 5 → Fin 5 → ℂ)
    (h2 : ∀ i k l, Y i l k = -Y i k l) :
    skew45Y (fun m => Y ⟨3 - m.val / 10, by omega⟩
      (pair5List ⟨9 - m.val % 10, by omega⟩).val.1
      (pair5List ⟨9 - m.val % 10, by omega⟩).val.2) = Y := by
  have hd (i : Fin 4) (k : Fin 5) : Y i k k = 0 := by
    have h := h2 i k k
    have h2' : (2 : ℂ) * Y i k k = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2').resolve_left (by norm_num)
  have hidx (i : Fin 4) (q : Pair 5) :
      (⟨3 - (yRowIdx i q).val / 10, by omega⟩ : Fin 4) = i ∧
      pair5List ⟨9 - (yRowIdx i q).val % 10, by omega⟩ = q := by
    have hi := i.isLt; have hq := (pairEquiv5 q).isLt
    constructor
    · exact Fin.ext (by dsimp only [yRowIdx]; omega)
    · have hmod : (⟨9 - (yRowIdx i q).val % 10, by omega⟩ : Fin 10) = pairEquiv5 q :=
        Fin.ext (by dsimp only [yRowIdx]; omega)
      rw [hmod, ← pairEquiv5_symm_eq, Equiv.symm_apply_apply]
  funext i k l
  simp only [skew45Y]
  by_cases hk : k < l
  · simp only [dite_eq_left hk, (hidx i ⟨(k, l), hk⟩).1, (hidx i ⟨(k, l), hk⟩).2]
  · by_cases hk' : l < k
    · simp only [dite_eq_right hk, dite_eq_left hk', (hidx i ⟨(l, k), hk'⟩).1, (hidx i ⟨(l, k), hk'⟩).2]
      rw [h2 i k l, neg_neg]
    · have hkl : k = l := le_antisymm (not_lt.mp hk') (not_lt.mp hk)
      subst hkl; simp only [dite_eq_right hk]; exact (hd i k).symm

/-- Pairing matrix `W510(α) : Matrix (Fin 40) (Fin 60) ℂ` induced by `triForm510`. -/
def w510Matrix (α : Point 20) : Matrix (Fin 40) (Fin 60) ℂ :=
  Matrix.of fun i j =>
    ∑ h0 : Fin 4, ∑ v0 : Fin 5,
      α ⟨5 * h0.val + v0.val, by omega⟩ *
      (invSign4 h0 ⟨3 - i.val / 10, by omega⟩
        (pair4List ⟨j.val / 10, by omega⟩).val.1
        (pair4List ⟨j.val / 10, by omega⟩).val.2 : ℂ) *
      (invSign5 v0
        (pair5List ⟨9 - i.val % 10, by omega⟩).val.1
        (pair5List ⟨9 - i.val % 10, by omega⟩).val.2
        (pair5List ⟨j.val % 10, by omega⟩).val.1
        (pair5List ⟨j.val % 10, by omega⟩).val.2 : ℂ)

theorem perm4_sum_basis (h0 yh : Fin 4) (p : Pair 4) :
    (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
      (if σ 0 = h0 then (1 : ℂ) else 0) *
      (if σ 1 = yh then (1 : ℂ) else 0) *
      (if σ 2 = p.val.1 ∧ σ 3 = p.val.2 then (1 : ℂ)
       else if σ 2 = p.val.2 ∧ σ 3 = p.val.1 then -1 else 0)) =
    (2 : ℂ) * (invSign4 h0 yh p.val.1 p.val.2 : ℂ) := by
  classical
  let v : Fin 4 → Fin 4 := ![h0, yh, p.val.1, p.val.2]
  by_cases hinj : Function.Injective v
  · let τ : Equiv.Perm (Fin 4) := Equiv.ofBijective v ((Finite.injective_iff_bijective).mp hinj)
    have hτ : ∀ k : Fin 4, τ k = v k := fun _ => rfl
    rw [show (invSign4 h0 yh p.val.1 p.val.2 : ℂ) = (Equiv.Perm.sign τ : ℂ) by
      simpa [τ, v] using invSign4_eq_perm_sign τ]
    let H : Finset (Equiv.Perm (Fin 4)) := {τ, τ * Equiv.swap 2 3}
    have hne_sw : τ ≠ τ * Equiv.swap (2 : Fin 4) 3 := by
      intro h; have h2 : τ 2 = (τ * Equiv.swap (2 : Fin 4) 3) 2 := congrArg (fun f : Equiv.Perm (Fin 4) => f 2) h
      have hs2 : (Equiv.swap (2 : Fin 4) 3) 2 = 3 := by decide
      rw [Equiv.Perm.mul_apply, hs2] at h2
      have := τ.injective h2; simp at this
    rw [← Finset.sum_subset (Finset.subset_univ H)]
    · rw [Finset.sum_insert (by simp [hne_sw]), Finset.sum_singleton]
      have hpne : p.val.1 ≠ p.val.2 := ne_of_lt p.property
      have hsw_sgn : (Equiv.Perm.sign (Equiv.swap (2 : Fin 4) 3) : ℂ) = -1 := by
        rw [Equiv.Perm.sign_swap (by decide)]; norm_num
      have h0 : (Equiv.swap (2 : Fin 4) 3) 0 = 0 := by decide
      have h1 : (Equiv.swap (2 : Fin 4) 3) 1 = 1 := by decide
      have h2 : (Equiv.swap (2 : Fin 4) 3) 2 = 3 := by decide
      have h3 : (Equiv.swap (2 : Fin 4) 3) 3 = 2 := by decide
      simp only [map_mul, Units.val_mul, Int.cast_mul, hsw_sgn, Equiv.Perm.mul_apply,
        h0, h1, h2, h3, hτ, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ite_true, hpne, hpne.symm, and_self, ite_false]
      ring
    · intro σ _ hσ
      by_contra hne0
      have h0 : σ 0 = h0 := by by_contra hc; apply hne0; simp [hc]
      have h1 : σ 1 = yh := by by_contra hc; apply hne0; simp [hc]
      have h23 : (σ 2 = p.val.1 ∧ σ 3 = p.val.2) ∨ (σ 2 = p.val.2 ∧ σ 3 = p.val.1) := by
        by_contra hc; push Not at hc
        apply hne0
        have ha : ¬ (σ 2 = p.val.1 ∧ σ 3 = p.val.2) := fun h => hc.1 h.1 h.2
        have hb : ¬ (σ 2 = p.val.2 ∧ σ 3 = p.val.1) := fun h => hc.2 h.1 h.2
        simp [ha, hb]
      apply hσ
      rcases h23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · have hseq : σ = τ := by
          apply Equiv.ext; intro k; fin_cases k <;> simp [hτ, v, h0, h1, h2, h3]
        simp [H, hseq]
      · have hseq : σ = τ * Equiv.swap 2 3 := by
          apply Equiv.ext; intro k
          fin_cases k <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, hτ, v, h0, h1, h2, h3]
        simp [H, hseq]
  · have hinv0 : invSign4 h0 yh p.val.1 p.val.2 = 0 := by
      unfold invSign4
      have hex : h0 = yh ∨ h0 = p.val.1 ∨ h0 = p.val.2 ∨ yh = p.val.1 ∨ yh = p.val.2 ∨ p.val.1 = p.val.2 := by
        by_contra hno
        simp only [not_or] at hno
        rcases hno with ⟨h01, h02, h03, h12, h13, h23⟩
        apply hinj; intro i j hij
        match i, j with
        | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
        | 0, 1 => exact (h01 hij).elim | 1, 0 => exact (h01 hij.symm).elim
        | 0, 2 => exact (h02 hij).elim | 2, 0 => exact (h02 hij.symm).elim
        | 0, 3 => exact (h03 hij).elim | 3, 0 => exact (h03 hij.symm).elim
        | 1, 2 => exact (h12 hij).elim | 2, 1 => exact (h12 hij.symm).elim
        | 1, 3 => exact (h13 hij).elim | 3, 1 => exact (h13 hij.symm).elim
        | 2, 3 => exact (h23 hij).elim | 3, 2 => exact (h23 hij.symm).elim
      simp [hex]
    rw [hinv0, Int.cast_zero, mul_zero]
    apply Finset.sum_eq_zero; intro σ _
    by_contra hne0
    have h0 : σ 0 = h0 := by by_contra hc; apply hne0; simp [hc]
    have h1 : σ 1 = yh := by by_contra hc; apply hne0; simp [hc]
    have h23 : (σ 2 = p.val.1 ∧ σ 3 = p.val.2) ∨ (σ 2 = p.val.2 ∧ σ 3 = p.val.1) := by
      by_contra hc; push Not at hc
      apply hne0
      have ha : ¬ (σ 2 = p.val.1 ∧ σ 3 = p.val.2) := fun h => hc.1 h.1 h.2
      have hb : ¬ (σ 2 = p.val.2 ∧ σ 3 = p.val.1) := fun h => hc.2 h.1 h.2
      simp [ha, hb]
    apply hinj
    have hsurj : Function.Surjective (fun k : Fin 4 => σ.symm (v k)) := by
      intro m
      have hrng : ∀ y : Fin 4, ∃ k : Fin 4, v k = y := by
        intro y
        have hy : σ (σ.symm y) = y := σ.apply_symm_apply y
        generalize hm : σ.symm y = m'
        rw [hm] at hy
        fin_cases m'
        · exact ⟨0, h0.symm.trans hy⟩
        · exact ⟨1, h1.symm.trans hy⟩
        · rcases h23 with ⟨h2, _⟩ | ⟨h2, _⟩
          · exact ⟨2, h2.symm.trans hy⟩
          · exact ⟨3, h2.symm.trans hy⟩
        · rcases h23 with ⟨_, h3⟩ | ⟨_, h3⟩
          · exact ⟨3, h3.symm.trans hy⟩
          · exact ⟨2, h3.symm.trans hy⟩
      obtain ⟨k, hk⟩ := hrng (σ m)
      exact ⟨k, by dsimp only; rw [hk, Equiv.symm_apply_apply]⟩
    have h1' := (Finite.surjective_iff_bijective.mp hsurj).1
    intro i j hij; exact h1' (congrArg σ.symm hij)

theorem perm5_sum_basis (v0 : Fin 5) (p q : Pair 5) :
    (∑ τ : Equiv.Perm (Fin 5), (Equiv.Perm.sign τ : ℂ) *
      (if τ 0 = v0 then (1 : ℂ) else 0) *
      (if τ 1 = p.val.1 ∧ τ 2 = p.val.2 then (1 : ℂ)
       else if τ 1 = p.val.2 ∧ τ 2 = p.val.1 then -1 else 0) *
      (if τ 3 = q.val.1 ∧ τ 4 = q.val.2 then (1 : ℂ)
       else if τ 3 = q.val.2 ∧ τ 4 = q.val.1 then -1 else 0)) =
    (4 : ℂ) * (invSign5 v0 p.val.1 p.val.2 q.val.1 q.val.2 : ℂ) := by
  classical
  let v : Fin 5 → Fin 5 := ![v0, p.val.1, p.val.2, q.val.1, q.val.2]
  by_cases hinj : Function.Injective v
  · let τ₀ : Equiv.Perm (Fin 5) := Equiv.ofBijective v ((Finite.injective_iff_bijective).mp hinj)
    have hτ : ∀ k : Fin 5, τ₀ k = v k := fun _ => rfl
    rw [show (invSign5 v0 p.val.1 p.val.2 q.val.1 q.val.2 : ℂ) = (Equiv.Perm.sign τ₀ : ℂ) by
      simpa [τ₀, v] using invSign5_eq_perm_sign τ₀]
    let sOf (b1 b2 : Bool) : Equiv.Perm (Fin 5) :=
      (if b1 then Equiv.swap 1 2 else 1) * (if b2 then Equiv.swap 3 4 else 1)
    have hact (b1 b2 : Bool) :
        sOf b1 b2 0 = 0 ∧
        sOf b1 b2 1 = (if b1 then 2 else 1) ∧ sOf b1 b2 2 = (if b1 then 1 else 2) ∧
        sOf b1 b2 3 = (if b2 then 4 else 3) ∧ sOf b1 b2 4 = (if b2 then 3 else 4) := by
      revert b1 b2; decide +kernel
    let H : Finset (Equiv.Perm (Fin 5)) :=
      Finset.univ.image fun b : Bool × Bool => τ₀ * sOf b.1 b.2
    have hbij : Set.InjOn (fun b : Bool × Bool => τ₀ * sOf b.1 b.2) (Finset.univ : Finset (Bool × Bool)) := by
      rintro ⟨a1, a2⟩ _ ⟨c1, c2⟩ _ heq
      have hseq : sOf a1 a2 = sOf c1 c2 := mul_left_cancel heq
      have h1 : sOf a1 a2 1 = sOf c1 c2 1 := congrArg (fun f : Equiv.Perm (Fin 5) => f 1) hseq
      have h3 : sOf a1 a2 3 = sOf c1 c2 3 := congrArg (fun f : Equiv.Perm (Fin 5) => f 3) hseq
      rw [(hact a1 a2).2.1, (hact c1 c2).2.1] at h1
      rw [(hact a1 a2).2.2.2.1, (hact c1 c2).2.2.2.1] at h3
      have ha1 : a1 = c1 := by cases a1 <;> cases c1 <;> first | rfl | (simp at h1)
      have ha2 : a2 = c2 := by cases a2 <;> cases c2 <;> first | rfl | (simp at h3)
      exact Prod.ext ha1 ha2
    rw [← Finset.sum_subset (Finset.subset_univ H)]
    · rw [Finset.sum_image hbij]
      have hterm : ∀ b : Bool × Bool,
          (Equiv.Perm.sign (τ₀ * sOf b.1 b.2) : ℂ) *
          (if (τ₀ * sOf b.1 b.2) 0 = v0 then (1 : ℂ) else 0) *
          (if (τ₀ * sOf b.1 b.2) 1 = p.val.1 ∧ (τ₀ * sOf b.1 b.2) 2 = p.val.2 then (1 : ℂ)
           else if (τ₀ * sOf b.1 b.2) 1 = p.val.2 ∧ (τ₀ * sOf b.1 b.2) 2 = p.val.1 then -1 else 0) *
          (if (τ₀ * sOf b.1 b.2) 3 = q.val.1 ∧ (τ₀ * sOf b.1 b.2) 4 = q.val.2 then (1 : ℂ)
           else if (τ₀ * sOf b.1 b.2) 3 = q.val.2 ∧ (τ₀ * sOf b.1 b.2) 4 = q.val.1 then -1 else 0) =
          (Equiv.Perm.sign τ₀ : ℂ) := by
        rintro ⟨b1, b2⟩
        have hpne : p.val.1 ≠ p.val.2 := ne_of_lt p.property
        have hqne : q.val.1 ≠ q.val.2 := ne_of_lt q.property
        have ha := hact b1 b2
        have hm (k : Fin 5) : (τ₀ * sOf b1 b2) k = τ₀ (sOf b1 b2 k) := rfl
        simp only [hm, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2]
        cases b1 <;> cases b2 <;>
          simp [sOf, map_mul, hτ, v, hpne, hpne.symm, hqne, hqne.symm]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ]
      norm_num
    · intro τ _ hτmem
      by_contra hne0
      have h0 : τ 0 = v0 := by by_contra hc; apply hne0; simp [hc]
      have hp' : (τ 1 = p.val.1 ∧ τ 2 = p.val.2) ∨ (τ 1 = p.val.2 ∧ τ 2 = p.val.1) := by
        by_contra hc; push Not at hc; apply hne0
        have ha : ¬ (τ 1 = p.val.1 ∧ τ 2 = p.val.2) := fun h => hc.1 h.1 h.2
        have hb : ¬ (τ 1 = p.val.2 ∧ τ 2 = p.val.1) := fun h => hc.2 h.1 h.2
        simp [ha, hb]
      have hq' : (τ 3 = q.val.1 ∧ τ 4 = q.val.2) ∨ (τ 3 = q.val.2 ∧ τ 4 = q.val.1) := by
        by_contra hc; push Not at hc; apply hne0
        have ha : ¬ (τ 3 = q.val.1 ∧ τ 4 = q.val.2) := fun h => hc.1 h.1 h.2
        have hb : ¬ (τ 3 = q.val.2 ∧ τ 4 = q.val.1) := fun h => hc.2 h.1 h.2
        simp [ha, hb]
      let b1 := decide (τ 1 = p.val.2)
      let b2 := decide (τ 3 = q.val.2)
      apply hτmem
      refine Finset.mem_image.mpr ⟨(b1, b2), Finset.mem_univ _, ?_⟩
      apply Equiv.ext; intro k
      rw [Equiv.Perm.mul_apply]
      have ha := hact b1 b2
      have hpne : p.val.1 ≠ p.val.2 := ne_of_lt p.property
      have hqne : q.val.1 ≠ q.val.2 := ne_of_lt q.property
      fin_cases k
      · change τ₀ (sOf b1 b2 0) = τ 0; rw [ha.1]; simp [hτ, v, h0]
      · change τ₀ (sOf b1 b2 1) = τ 1; rw [ha.2.1]; rcases hp' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [b1, h1, hpne, hτ, v]
      · change τ₀ (sOf b1 b2 2) = τ 2; rw [ha.2.2.1]; rcases hp' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [b1, h1, h2, hpne, hτ, v]
      · change τ₀ (sOf b1 b2 3) = τ 3; rw [ha.2.2.2.1]; rcases hq' with ⟨h3, _⟩ | ⟨h3, _⟩ <;> simp [b2, h3, hqne, hτ, v]
      · change τ₀ (sOf b1 b2 4) = τ 4; rw [ha.2.2.2.2]; rcases hq' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp [b2, h3, h4, hqne, hτ, v]
  · have hinv0 : invSign5 v0 p.val.1 p.val.2 q.val.1 q.val.2 = 0 := by
      unfold invSign5
      have hex : v0 = p.val.1 ∨ v0 = p.val.2 ∨ v0 = q.val.1 ∨ v0 = q.val.2 ∨
          p.val.1 = p.val.2 ∨ p.val.1 = q.val.1 ∨ p.val.1 = q.val.2 ∨
          p.val.2 = q.val.1 ∨ p.val.2 = q.val.2 ∨ q.val.1 = q.val.2 := by
        by_contra hno
        simp only [not_or] at hno
        rcases hno with ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩
        apply hinj; intro i j hij
        match i, j with
        | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => rfl
        | 0, 1 => exact (h01 hij).elim | 1, 0 => exact (h01 hij.symm).elim
        | 0, 2 => exact (h02 hij).elim | 2, 0 => exact (h02 hij.symm).elim
        | 0, 3 => exact (h03 hij).elim | 3, 0 => exact (h03 hij.symm).elim
        | 0, 4 => exact (h04 hij).elim | 4, 0 => exact (h04 hij.symm).elim
        | 1, 2 => exact (h12 hij).elim | 2, 1 => exact (h12 hij.symm).elim
        | 1, 3 => exact (h13 hij).elim | 3, 1 => exact (h13 hij.symm).elim
        | 1, 4 => exact (h14 hij).elim | 4, 1 => exact (h14 hij.symm).elim
        | 2, 3 => exact (h23 hij).elim | 3, 2 => exact (h23 hij.symm).elim
        | 2, 4 => exact (h24 hij).elim | 4, 2 => exact (h24 hij.symm).elim
        | 3, 4 => exact (h34 hij).elim | 4, 3 => exact (h34 hij.symm).elim
      simp [hex]
    rw [hinv0, Int.cast_zero, mul_zero]
    apply Finset.sum_eq_zero; intro τ _
    by_contra hne0
    have h0 : τ 0 = v0 := by by_contra hc; apply hne0; simp [hc]
    have hp' : (τ 1 = p.val.1 ∧ τ 2 = p.val.2) ∨ (τ 1 = p.val.2 ∧ τ 2 = p.val.1) := by
      by_contra hc; push Not at hc; apply hne0
      have ha : ¬ (τ 1 = p.val.1 ∧ τ 2 = p.val.2) := fun h => hc.1 h.1 h.2
      have hb : ¬ (τ 1 = p.val.2 ∧ τ 2 = p.val.1) := fun h => hc.2 h.1 h.2
      simp [ha, hb]
    have hq' : (τ 3 = q.val.1 ∧ τ 4 = q.val.2) ∨ (τ 3 = q.val.2 ∧ τ 4 = q.val.1) := by
      by_contra hc; push Not at hc; apply hne0
      have ha : ¬ (τ 3 = q.val.1 ∧ τ 4 = q.val.2) := fun h => hc.1 h.1 h.2
      have hb : ¬ (τ 3 = q.val.2 ∧ τ 4 = q.val.1) := fun h => hc.2 h.1 h.2
      simp [ha, hb]
    apply hinj
    have hsurj : Function.Surjective (fun k : Fin 5 => τ.symm (v k)) := by
      intro m
      have hrng : ∀ y : Fin 5, ∃ k : Fin 5, v k = y := by
        intro y
        have hy : τ (τ.symm y) = y := τ.apply_symm_apply y
        generalize hm : τ.symm y = m'
        rw [hm] at hy
        fin_cases m'
        · exact ⟨0, h0.symm.trans hy⟩
        · rcases hp' with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact ⟨1, h1.symm.trans hy⟩
          · exact ⟨2, h1.symm.trans hy⟩
        · rcases hp' with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact ⟨2, h2.symm.trans hy⟩
          · exact ⟨1, h2.symm.trans hy⟩
        · rcases hq' with ⟨h3, _⟩ | ⟨h3, _⟩
          · exact ⟨3, h3.symm.trans hy⟩
          · exact ⟨4, h3.symm.trans hy⟩
        · rcases hq' with ⟨_, h4⟩ | ⟨_, h4⟩
          · exact ⟨4, h4.symm.trans hy⟩
          · exact ⟨3, h4.symm.trans hy⟩
      obtain ⟨k, hk⟩ := hrng (τ m)
      exact ⟨k, by dsimp only; rw [hk, Equiv.symm_apply_apply]⟩
    have h1' := (Finite.surjective_iff_bijective.mp hsurj).1
    intro i j hij; exact h1' (congrArg τ.symm hij)

end FormalChemResearch.CoupledCluster.Ordered.Incidence
