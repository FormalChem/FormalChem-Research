module

public import FormalChemResearch.CoupledCluster.Incidence.Pairing

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster.Ordered.Incidence
open MvPolynomial Matrix
open CCSD (krullDim krullDim_mono)

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

theorem triForm510_eq_w510Matrix (α : Point 20) (x : Point 60) (y : Point 40) :
    triForm510 (mat45 α) (skew45X x) (skew45Y y) =
      (8 : ℂ) * dotProduct y (w510Matrix α *ᵥ x) := by
  -- Express `mat45 α`, `skew45Y y`, `skew45X x` as linear combinations of basis elements
  have hA (a : Fin 4) (b : Fin 5) :
      mat45 α a b = ∑ h0 : Fin 4, ∑ v0 : Fin 5,
        α ⟨5 * h0.val + v0.val, by have := h0.isLt; have := v0.isLt; omega⟩ *
        (if a = h0 then (1 : ℂ) else 0) * (if b = v0 then (1 : ℂ) else 0) := by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [mat45]
      · intro v0 _ hv; simp [Ne.symm hv]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro h0 _ hh; apply Finset.sum_eq_zero; intro v0 _; simp [Ne.symm hh]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hY (a : Fin 4) (k l : Fin 5) :
      skew45Y y a k l = ∑ i : Fin 40,
        y i * (if a = ⟨3 - i.val / 10, by omega⟩ then (1 : ℂ) else 0) *
        (let p := pair5List ⟨9 - i.val % 10, by omega⟩
         if k = p.val.1 ∧ l = p.val.2 then (1 : ℂ)
         else if k = p.val.2 ∧ l = p.val.1 then -1 else 0) := by
    let e40 : Fin 4 × Pair 5 ≃ Fin 40 :=
      { toFun := fun ⟨r, p⟩ => yRowIdx r p
        invFun := fun i => (⟨3 - i.val / 10, by omega⟩, pair5List ⟨9 - i.val % 10, by omega⟩)
        left_inv := fun ⟨r, p⟩ => by
          have hr := r.isLt; have hp := (pairEquiv5 p).isLt
          refine Prod.ext (Fin.ext (by dsimp only [yRowIdx]; omega)) ?_
          dsimp only
          have hmod : (⟨9 - (yRowIdx r p).val % 10, by omega⟩ : Fin 10) = pairEquiv5 p :=
            Fin.ext (by dsimp only [yRowIdx]; omega)
          rw [hmod, ← pairEquiv5_symm_eq, Equiv.symm_apply_apply]
        right_inv := fun i => by
          have hi := i.isLt
          apply Fin.ext
          dsimp only [yRowIdx]
          have h5 : (pairEquiv5 (pair5List ⟨9 - i.val % 10, by omega⟩)).val = 9 - i.val % 10 := by
            rw [← pairEquiv5_symm_eq, Equiv.apply_symm_apply]
          rw [h5]; omega }
    rw [← e40.sum_comp, Fintype.sum_prod_type]
    have hidx_eq (r : Fin 4) (p : Pair 5) :
        (⟨3 - (yRowIdx r p).val / 10, by omega⟩ : Fin 4) = r ∧
        pair5List ⟨9 - (yRowIdx r p).val % 10, by omega⟩ = p := by
      have hr := r.isLt; have hp := (pairEquiv5 p).isLt
      refine ⟨Fin.ext (by dsimp only [yRowIdx]; omega), ?_⟩
      have hmod : (⟨9 - (yRowIdx r p).val % 10, by omega⟩ : Fin 10) = pairEquiv5 p :=
        Fin.ext (by dsimp only [yRowIdx]; omega)
      rw [hmod, ← pairEquiv5_symm_eq, Equiv.symm_apply_apply]
    simp only [e40, Equiv.coe_fn_mk, (hidx_eq _ _).1, (hidx_eq _ _).2]
    rw [Finset.sum_eq_single a]
    · simp only [ite_true, mul_one, skew45Y]
      by_cases hk : k < l
      · simp only [dite_eq_left hk]
        rw [Finset.sum_eq_single (⟨(k, l), hk⟩ : Pair 5)]
        · simp
        · intro p _ hp
          have h1 : ¬ (k = p.val.1 ∧ l = p.val.2) := fun ⟨h1, h2⟩ => hp (Subtype.ext (Prod.ext h1.symm h2.symm))
          have h2 : ¬ (k = p.val.2 ∧ l = p.val.1) := fun ⟨h1, h2⟩ => by
            have := p.property; rw [← h1, ← h2] at this; exact not_lt.mpr (le_of_lt hk) this
          simp [h1, h2]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · by_cases hk' : l < k
        · simp only [dite_eq_right hk, dite_eq_left hk']
          rw [Finset.sum_eq_single (⟨(l, k), hk'⟩ : Pair 5)]
          · have hne : k ≠ l := ne_of_gt hk'
            simp [hne]
          · intro p _ hp
            have h1 : ¬ (k = p.val.1 ∧ l = p.val.2) := fun ⟨h1, h2⟩ => by
              have := p.property; rw [← h1, ← h2] at this; exact hk this
            have h2 : ¬ (k = p.val.2 ∧ l = p.val.1) := fun ⟨h1, h2⟩ => hp (Subtype.ext (Prod.ext h2.symm h1.symm))
            simp [h1, h2]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [dite_eq_right hk, dite_eq_right hk']
          symm; apply Finset.sum_eq_zero; intro p _
          have h1 : ¬ (k = p.val.1 ∧ l = p.val.2) := fun ⟨h1, h2⟩ => hk (h1.symm ▸ h2.symm ▸ p.property)
          have h2 : ¬ (k = p.val.2 ∧ l = p.val.1) := fun ⟨h1, h2⟩ => hk' (h1.symm ▸ h2.symm ▸ p.property)
          simp [h1, h2]
    · intro r _ hr; apply Finset.sum_eq_zero; intro p _; simp [Ne.symm hr]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hX (a b : Fin 4) (k l : Fin 5) :
      skew45X x a b k l = ∑ j : Fin 60,
        x j *
        (let p := pair4List ⟨j.val / 10, by omega⟩
         if a = p.val.1 ∧ b = p.val.2 then (1 : ℂ)
         else if a = p.val.2 ∧ b = p.val.1 then -1 else 0) *
        (let q := pair5List ⟨j.val % 10, by omega⟩
         if k = q.val.1 ∧ l = q.val.2 then (1 : ℂ)
         else if k = q.val.2 ∧ l = q.val.1 then -1 else 0) := by
    let e60 : Pair 4 × Pair 5 ≃ Fin 60 :=
      { toFun := fun ⟨p, q⟩ => xColIdx p q
        invFun := fun j => (pair4List ⟨j.val / 10, by omega⟩, pair5List ⟨j.val % 10, by omega⟩)
        left_inv := fun ⟨p, q⟩ => by
          have hp := (pairEquiv4 p).isLt; have hq := (pairEquiv5 q).isLt
          refine Prod.ext ?_ ?_
          · dsimp only
            have hdiv : (⟨(xColIdx p q).val / 10, by omega⟩ : Fin 6) = pairEquiv4 p :=
              Fin.ext (by dsimp only [xColIdx]; omega)
            rw [hdiv, ← pairEquiv4_symm_eq, Equiv.symm_apply_apply]
          · dsimp only
            have hmod : (⟨(xColIdx p q).val % 10, by omega⟩ : Fin 10) = pairEquiv5 q :=
              Fin.ext (by dsimp only [xColIdx]; omega)
            rw [hmod, ← pairEquiv5_symm_eq, Equiv.symm_apply_apply]
        right_inv := fun j => by
          have hj := j.isLt
          apply Fin.ext; dsimp only [xColIdx]
          have h4 : (pairEquiv4 (pair4List ⟨j.val / 10, by omega⟩)).val = j.val / 10 := by
            rw [← pairEquiv4_symm_eq, Equiv.apply_symm_apply]
          have h5 : (pairEquiv5 (pair5List ⟨j.val % 10, by omega⟩)).val = j.val % 10 := by
            rw [← pairEquiv5_symm_eq, Equiv.apply_symm_apply]
          rw [h4, h5]; omega }
    rw [← e60.sum_comp, Fintype.sum_prod_type]
    have hidx_eq (p : Pair 4) (q : Pair 5) :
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
    simp only [e60, Equiv.coe_fn_mk, (hidx_eq _ _).1, (hidx_eq _ _).2, skew45X]
    have hv_sum (c : Pair 5 → ℂ) :
        (∑ q : Pair 5, c q *
          (if k = q.val.1 ∧ l = q.val.2 then (1 : ℂ)
           else if k = q.val.2 ∧ l = q.val.1 then -1 else 0)) =
        (if hk : k < l then c ⟨(k, l), hk⟩
         else if hk' : l < k then -c ⟨(l, k), hk'⟩ else 0) := by
      by_cases hk : k < l
      · simp only [dite_eq_left hk]
        rw [Finset.sum_eq_single (⟨(k, l), hk⟩ : Pair 5)]
        · simp
        · intro q _ hq
          have h1 : ¬ (k = q.val.1 ∧ l = q.val.2) := fun ⟨h1, h2⟩ => hq (Subtype.ext (Prod.ext h1.symm h2.symm))
          have h2 : ¬ (k = q.val.2 ∧ l = q.val.1) := fun ⟨h1, h2⟩ => by
            have := q.property; rw [← h1, ← h2] at this; exact not_lt.mpr (le_of_lt hk) this
          simp [h1, h2]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · by_cases hk' : l < k
        · simp only [dite_eq_right hk, dite_eq_left hk']
          rw [Finset.sum_eq_single (⟨(l, k), hk'⟩ : Pair 5)]
          · have hne : k ≠ l := ne_of_gt hk'; simp [hne]
          · intro q _ hq
            have h1 : ¬ (k = q.val.1 ∧ l = q.val.2) := fun ⟨h1, h2⟩ => by
              have := q.property; rw [← h1, ← h2] at this; exact hk this
            have h2 : ¬ (k = q.val.2 ∧ l = q.val.1) := fun ⟨h1, h2⟩ => hq (Subtype.ext (Prod.ext h2.symm h1.symm))
            simp [h1, h2]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [dite_eq_right hk, dite_eq_right hk']
          apply Finset.sum_eq_zero; intro q _
          have h1 : ¬ (k = q.val.1 ∧ l = q.val.2) := fun ⟨h1, h2⟩ => hk (h1.symm ▸ h2.symm ▸ q.property)
          have h2 : ¬ (k = q.val.2 ∧ l = q.val.1) := fun ⟨h1, h2⟩ => hk' (h1.symm ▸ h2.symm ▸ q.property)
          simp [h1, h2]
    by_cases hi : a < b
    · simp only [dite_eq_left hi]
      rw [Finset.sum_eq_single (⟨(a, b), hi⟩ : Pair 4)]
      · simpa using (hv_sum (fun q => x (xColIdx ⟨(a, b), hi⟩ q))).symm
      · intro p _ hp
        apply Finset.sum_eq_zero; intro q _
        have h1 : ¬ (a = p.val.1 ∧ b = p.val.2) := fun ⟨h1, h2⟩ => hp (Subtype.ext (Prod.ext h1.symm h2.symm))
        have h2 : ¬ (a = p.val.2 ∧ b = p.val.1) := fun ⟨h1, h2⟩ => by
          have := p.property; rw [← h1, ← h2] at this; exact not_lt.mpr (le_of_lt hi) this
        simp [h1, h2]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · by_cases hi' : b < a
      · simp only [dite_eq_right hi, dite_eq_left hi']
        rw [Finset.sum_eq_single (⟨(b, a), hi'⟩ : Pair 4)]
        · have hne : a ≠ b := ne_of_gt hi'
          have hv := hv_sum (fun q => -x (xColIdx ⟨(b, a), hi'⟩ q))
          have hv' : (∑ q : Pair 5,
              x (xColIdx ⟨(b, a), hi'⟩ q) * (-1 : ℂ) *
              (if k = q.val.1 ∧ l = q.val.2 then (1 : ℂ)
               else if k = q.val.2 ∧ l = q.val.1 then -1 else 0)) =
              (if hk : k < l then -x (xColIdx ⟨(b, a), hi'⟩ ⟨(k, l), hk⟩)
               else if hk' : l < k then x (xColIdx ⟨(b, a), hi'⟩ ⟨(l, k), hk'⟩) else 0) := by
            convert hv using 2
            · ring
            · split_ifs <;> ring
          simpa [hne] using hv'.symm
        · intro p _ hp
          apply Finset.sum_eq_zero; intro q _
          have h1 : ¬ (a = p.val.1 ∧ b = p.val.2) := fun ⟨h1, h2⟩ => by
            have := p.property; rw [← h1, ← h2] at this; exact hi this
          have h2 : ¬ (a = p.val.2 ∧ b = p.val.1) := fun ⟨h1, h2⟩ => hp (Subtype.ext (Prod.ext h2.symm h1.symm))
          simp [h1, h2]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [dite_eq_right hi, dite_eq_right hi']
        symm; apply Finset.sum_eq_zero; intro p _
        apply Finset.sum_eq_zero; intro q _
        have h1 : ¬ (a = p.val.1 ∧ b = p.val.2) := fun ⟨h1, h2⟩ => hi (h1.symm ▸ h2.symm ▸ p.property)
        have h2 : ¬ (a = p.val.2 ∧ b = p.val.1) := fun ⟨h1, h2⟩ => hi' (h1.symm ▸ h2.symm ▸ p.property)
        simp [h1, h2]
  -- Expand RHS `(8 : ℂ) * dotProduct y (w510Matrix α *ᵥ x)` using `perm4_sum_basis` and `perm5_sum_basis`
  symm
  simp only [dotProduct, Matrix.mulVec, w510Matrix, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  let F (i : Fin 40) (j : Fin 60) (h0 : Fin 4) (v0 : Fin 5)
      (σ : Equiv.Perm (Fin 4)) (τ : Equiv.Perm (Fin 5)) : ℂ :=
    y i * x j * α ⟨5 * h0.val + v0.val, by have := h0.isLt; have := v0.isLt; omega⟩ *
    ((Equiv.Perm.sign σ : ℂ) *
      (if σ 0 = h0 then (1 : ℂ) else 0) *
      (if σ 1 = ⟨3 - i.val / 10, by omega⟩ then (1 : ℂ) else 0) *
      (if σ 2 = (pair4List ⟨j.val / 10, by omega⟩).val.1 ∧ σ 3 = (pair4List ⟨j.val / 10, by omega⟩).val.2 then (1 : ℂ)
       else if σ 2 = (pair4List ⟨j.val / 10, by omega⟩).val.2 ∧ σ 3 = (pair4List ⟨j.val / 10, by omega⟩).val.1 then -1 else 0)) *
    ((Equiv.Perm.sign τ : ℂ) *
      (if τ 0 = v0 then (1 : ℂ) else 0) *
      (if τ 1 = (pair5List ⟨9 - i.val % 10, by omega⟩).val.1 ∧ τ 2 = (pair5List ⟨9 - i.val % 10, by omega⟩).val.2 then (1 : ℂ)
       else if τ 1 = (pair5List ⟨9 - i.val % 10, by omega⟩).val.2 ∧ τ 2 = (pair5List ⟨9 - i.val % 10, by omega⟩).val.1 then -1 else 0) *
      (if τ 3 = (pair5List ⟨j.val % 10, by omega⟩).val.1 ∧ τ 4 = (pair5List ⟨j.val % 10, by omega⟩).val.2 then (1 : ℂ)
       else if τ 3 = (pair5List ⟨j.val % 10, by omega⟩).val.2 ∧ τ 4 = (pair5List ⟨j.val % 10, by omega⟩).val.1 then -1 else 0))
  have hrhs : (∑ i : Fin 40, ∑ j : Fin 60, ∑ h0 : Fin 4, ∑ v0 : Fin 5,
      (8 : ℂ) * (y i * (α ⟨5 * h0.val + v0.val, by have := h0.isLt; have := v0.isLt; omega⟩ *
        (invSign4 h0 ⟨3 - i.val / 10, by omega⟩
          (pair4List ⟨j.val / 10, by omega⟩).val.1
          (pair4List ⟨j.val / 10, by omega⟩).val.2 : ℂ) *
        (invSign5 v0
          (pair5List ⟨9 - i.val % 10, by omega⟩).val.1
          (pair5List ⟨9 - i.val % 10, by omega⟩).val.2
          (pair5List ⟨j.val % 10, by omega⟩).val.1
          (pair5List ⟨j.val % 10, by omega⟩).val.2 : ℂ) * x j))) =
      ∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 5),
        ∑ i : Fin 40, ∑ j : Fin 60, ∑ h0 : Fin 4, ∑ v0 : Fin 5, F i j h0 v0 σ τ := by
    have hinner (i : Fin 40) (j : Fin 60) (h0 : Fin 4) (v0 : Fin 5) :
        (8 : ℂ) * (y i * (α ⟨5 * h0.val + v0.val, by have := h0.isLt; have := v0.isLt; omega⟩ *
          (invSign4 h0 ⟨3 - i.val / 10, by omega⟩
            (pair4List ⟨j.val / 10, by omega⟩).val.1
            (pair4List ⟨j.val / 10, by omega⟩).val.2 : ℂ) *
          (invSign5 v0
            (pair5List ⟨9 - i.val % 10, by omega⟩).val.1
            (pair5List ⟨9 - i.val % 10, by omega⟩).val.2
            (pair5List ⟨j.val % 10, by omega⟩).val.1
            (pair5List ⟨j.val % 10, by omega⟩).val.2 : ℂ) * x j)) =
        ∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 5), F i j h0 v0 σ τ := by
      have hp4 := perm4_sum_basis h0 ⟨3 - i.val / 10, by omega⟩ (pair4List ⟨j.val / 10, by omega⟩)
      have hp5 := perm5_sum_basis v0 (pair5List ⟨9 - i.val % 10, by omega⟩) (pair5List ⟨j.val % 10, by omega⟩)
      have hfac : (8 : ℂ) * (y i * (α ⟨5 * h0.val + v0.val, by have := h0.isLt; have := v0.isLt; omega⟩ *
          (invSign4 h0 ⟨3 - i.val / 10, by omega⟩
            (pair4List ⟨j.val / 10, by omega⟩).val.1
            (pair4List ⟨j.val / 10, by omega⟩).val.2 : ℂ) *
          (invSign5 v0
            (pair5List ⟨9 - i.val % 10, by omega⟩).val.1
            (pair5List ⟨9 - i.val % 10, by omega⟩).val.2
            (pair5List ⟨j.val % 10, by omega⟩).val.1
            (pair5List ⟨j.val % 10, by omega⟩).val.2 : ℂ) * x j)) =
          y i * x j * α ⟨5 * h0.val + v0.val, by have := h0.isLt; have := v0.isLt; omega⟩ *
          ((2 : ℂ) * (invSign4 h0 ⟨3 - i.val / 10, by omega⟩
            (pair4List ⟨j.val / 10, by omega⟩).val.1
            (pair4List ⟨j.val / 10, by omega⟩).val.2 : ℂ)) *
          ((4 : ℂ) * (invSign5 v0
            (pair5List ⟨9 - i.val % 10, by omega⟩).val.1
            (pair5List ⟨9 - i.val % 10, by omega⟩).val.2
            (pair5List ⟨j.val % 10, by omega⟩).val.1
            (pair5List ⟨j.val % 10, by omega⟩).val.2 : ℂ)) := by ring
      rw [hfac, ← hp4, ← hp5]
      rw [Finset.mul_sum (s := Finset.univ (α := Equiv.Perm (Fin 4))), Finset.sum_mul]
      apply Finset.sum_congr rfl; intro σ _
      rw [Finset.mul_sum]
    simp_rw [hinner]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin 5)) (t := Finset.univ (α := Equiv.Perm (Fin 4)))]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin 4)) (t := Finset.univ (α := Equiv.Perm (Fin 4)))]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin 60)) (t := Finset.univ (α := Equiv.Perm (Fin 4)))]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin 40)) (t := Finset.univ (α := Equiv.Perm (Fin 4)))]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin 5)) (t := Finset.univ (α := Equiv.Perm (Fin 5)))]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin 4)) (t := Finset.univ (α := Equiv.Perm (Fin 5)))]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin 60)) (t := Finset.univ (α := Equiv.Perm (Fin 5)))]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin 40)) (t := Finset.univ (α := Equiv.Perm (Fin 5)))]
  rw [hrhs]
  unfold triForm510
  apply Finset.sum_congr rfl; intro σ _
  apply Finset.sum_congr rfl; intro τ _
  rw [hA (σ 0) (τ 0), hY (σ 1) (τ 1) (τ 2), hX (σ 2) (σ 3) (τ 3) (τ 4)]
  symm
  dsimp only
  rw [Finset.mul_sum (s := Finset.univ (α := Fin 40)), Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum (s := Finset.univ (α := Fin 60))]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.mul_sum (s := Finset.univ (α := Fin 4)), Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro h0 _
  rw [Finset.mul_sum (s := Finset.univ (α := Fin 5)), Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro v0 _
  dsimp only [F]
  ring

/-- `GL_4 × GL_5` rank invariance of `w510Matrix α`. -/
theorem w510Matrix_rank_congr (P : Matrix (Fin 4) (Fin 4) ℂ) (Q : Matrix (Fin 5) (Fin 5) ℂ)
    (hP : P.det ≠ 0) (hQ : Q.det ≠ 0) (α α' : Point 20)
    (hcongr : Pᵀ * mat45 α * Q = mat45 α') :
    (w510Matrix α').rank = (w510Matrix α).rank := by
  let actX (P : Matrix (Fin 4) (Fin 4) ℂ) (Q : Matrix (Fin 5) (Fin 5) ℂ)
      (X : Fin 4 → Fin 4 → Fin 5 → Fin 5 → ℂ) : Fin 4 → Fin 4 → Fin 5 → Fin 5 → ℂ :=
    fun i j k l => ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 5, ∑ d : Fin 5,
      P a i * P b j * Q c k * Q d l * X a b c d
  let actY (P : Matrix (Fin 4) (Fin 4) ℂ) (Q : Matrix (Fin 5) (Fin 5) ℂ)
      (Y : Fin 4 → Fin 5 → Fin 5 → ℂ) : Fin 4 → Fin 5 → Fin 5 → ℂ :=
    fun i k l => ∑ a : Fin 4, ∑ c : Fin 5, ∑ d : Fin 5, P a i * Q c k * Q d l * Y a c d
  have hactX_skew (X : Fin 4 → Fin 4 → Fin 5 → Fin 5 → ℂ)
      (h1 : ∀ a b c d, X b a c d = -X a b c d) (h2 : ∀ a b c d, X a b d c = -X a b c d) :
      (∀ i j k l, actX P Q X j i k l = -actX P Q X i j k l) ∧
      (∀ i j k l, actX P Q X i j l k = -actX P Q X i j k l) := by
    constructor
    · intro i j k l
      simp only [actX, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro c _
      apply Finset.sum_congr rfl; intro d _
      rw [h1 a b c d]; ring
    · intro i j k l
      simp only [actX, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c _
      apply Finset.sum_congr rfl; intro d _
      rw [h2 a b c d]; ring
  have hactY_skew (Y : Fin 4 → Fin 5 → Fin 5 → ℂ) (h2 : ∀ a c d, Y a d c = -Y a c d) :
      ∀ i k l, actY P Q Y i l k = -actY P Q Y i k l := by
    intro i k l
    simp only [actY, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    rw [h2 a c d]; ring
  have hskewX (x : Point 60) :
      (∀ a b c d, skew45X x b a c d = -skew45X x a b c d) ∧
      (∀ a b c d, skew45X x a b d c = -skew45X x a b c d) := by
    constructor
    · intro a b c d; simp only [skew45X]
      by_cases h : a < b
      · have h' : ¬ b < a := not_lt.mpr (le_of_lt h)
        simp only [dite_eq_left h, dite_eq_right h']; split_ifs <;> ring
      · by_cases h' : b < a
        · simp only [dite_eq_right h, dite_eq_left h']; split_ifs <;> ring
        · simp [h, h']
    · intro a b c d; simp only [skew45X]
      by_cases hi : a < b
      · simp only [dite_eq_left hi]
        by_cases hk : c < d
        · have hk' : ¬ d < c := not_lt.mpr (le_of_lt hk)
          simp [hk, hk']
        · by_cases hk' : d < c <;> simp [hk, hk']
      · by_cases hi' : b < a
        · simp only [dite_eq_right hi, dite_eq_left hi']
          by_cases hk : c < d
          · have hk' : ¬ d < c := not_lt.mpr (le_of_lt hk)
            simp [hk, hk']
          · by_cases hk' : d < c <;> simp [hk, hk']
        · simp [hi, hi']
  have hskewY (y : Point 40) : ∀ a c d, skew45Y y a d c = -skew45Y y a c d := by
    intro a c d; simp only [skew45Y]
    by_cases hk : c < d
    · have hk' : ¬ d < c := not_lt.mpr (le_of_lt hk)
      simp [hk, hk']
    · by_cases hk' : d < c <;> simp [hk, hk']
  have hactX_comp (P₁ P₂ : Matrix (Fin 4) (Fin 4) ℂ) (Q₁ Q₂ : Matrix (Fin 5) (Fin 5) ℂ)
      (X : Fin 4 → Fin 4 → Fin 5 → Fin 5 → ℂ) :
      actX P₂ Q₂ (actX P₁ Q₁ X) = actX (P₁ * P₂) (Q₁ * Q₂) X := by
    funext i j k l
    simp only [actX, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    -- Reorder sums cleanly via `Fintype.sum_prod_type` on `(Fin 4 × Fin 4 × Fin 5 × Fin 5)`
    let lhsF (u v : Fin 4 × Fin 4 × Fin 5 × Fin 5) : ℂ :=
      P₂ u.1 i * P₂ u.2.1 j * Q₂ u.2.2.1 k * Q₂ u.2.2.2 l *
      (P₁ v.1 u.1 * P₁ v.2.1 u.2.1 * Q₁ v.2.2.1 u.2.2.1 * Q₁ v.2.2.2 u.2.2.2 * X v.1 v.2.1 v.2.2.1 v.2.2.2)
    have hL : (∑ a, ∑ b, ∑ c, ∑ d, ∑ a', ∑ b', ∑ c', ∑ d',
        P₂ a i * P₂ b j * Q₂ c k * Q₂ d l * (P₁ a' a * P₁ b' b * Q₁ c' c * Q₁ d' d * X a' b' c' d')) =
        ∑ u : Fin 4 × Fin 4 × Fin 5 × Fin 5, ∑ v : Fin 4 × Fin 4 × Fin 5 × Fin 5, lhsF u v := by
      simp only [Fintype.sum_prod_type, lhsF]
    have hR : (∑ a', ∑ b', ∑ c', ∑ d',
        (∑ a, P₁ a' a * P₂ a i) * (∑ b, P₁ b' b * P₂ b j) *
        (∑ c, Q₁ c' c * Q₂ c k) * (∑ d, Q₁ d' d * Q₂ d l) * X a' b' c' d') =
        ∑ v : Fin 4 × Fin 4 × Fin 5 × Fin 5, ∑ u : Fin 4 × Fin 4 × Fin 5 × Fin 5, lhsF u v := by
      simp only [Fintype.sum_prod_type, lhsF]
      apply Finset.sum_congr rfl; intro a' _
      apply Finset.sum_congr rfl; intro b' _
      apply Finset.sum_congr rfl; intro c' _
      apply Finset.sum_congr rfl; intro d' _
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a _
      have hb : P₁ a' a * P₂ a i * (∑ b, P₁ b' b * P₂ b j) = ∑ b, P₁ a' a * P₂ a i * (P₁ b' b * P₂ b j) :=
        Finset.mul_sum _ _ _
      rw [hb, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro b _
      have hc : P₁ a' a * P₂ a i * (P₁ b' b * P₂ b j) * (∑ c, Q₁ c' c * Q₂ c k) =
          ∑ c, P₁ a' a * P₂ a i * (P₁ b' b * P₂ b j) * (Q₁ c' c * Q₂ c k) := Finset.mul_sum _ _ _
      rw [hc, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro c _
      have hd : P₁ a' a * P₂ a i * (P₁ b' b * P₂ b j) * (Q₁ c' c * Q₂ c k) * (∑ d, Q₁ d' d * Q₂ d l) =
          ∑ d, P₁ a' a * P₂ a i * (P₁ b' b * P₂ b j) * (Q₁ c' c * Q₂ c k) * (Q₁ d' d * Q₂ d l) :=
        Finset.mul_sum _ _ _
      rw [hd, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro d _
      ring
    simpa only [Finset.mul_sum, Finset.sum_mul] using (hL.trans (Finset.sum_comm.trans hR.symm))
  have hactX_one (X : Fin 4 → Fin 4 → Fin 5 → Fin 5 → ℂ) : actX 1 1 X = X := by
    funext i j k l
    simp only [actX, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single k]
        · rw [Finset.sum_eq_single l]
          · simp
          · intro d _ hd; simp [hd]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro c _ hc; apply Finset.sum_eq_zero; intro d _; simp [hc]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro b _ hb; apply Finset.sum_eq_zero; intro c _; apply Finset.sum_eq_zero; intro d _; simp [hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a _ ha; apply Finset.sum_eq_zero; intro b _; apply Finset.sum_eq_zero; intro c _
      apply Finset.sum_eq_zero; intro d _; simp [ha]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hactY_comp (P₁ P₂ : Matrix (Fin 4) (Fin 4) ℂ) (Q₁ Q₂ : Matrix (Fin 5) (Fin 5) ℂ)
      (Y : Fin 4 → Fin 5 → Fin 5 → ℂ) :
      actY P₂ Q₂ (actY P₁ Q₁ Y) = actY (P₁ * P₂) (Q₁ * Q₂) Y := by
    funext i k l
    simp only [actY, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    let lhsF (u v : Fin 4 × Fin 5 × Fin 5) : ℂ :=
      P₂ u.1 i * Q₂ u.2.1 k * Q₂ u.2.2 l * (P₁ v.1 u.1 * Q₁ v.2.1 u.2.1 * Q₁ v.2.2 u.2.2 * Y v.1 v.2.1 v.2.2)
    have hL : (∑ a, ∑ c, ∑ d, ∑ a', ∑ c', ∑ d',
        P₂ a i * Q₂ c k * Q₂ d l * (P₁ a' a * Q₁ c' c * Q₁ d' d * Y a' c' d')) =
        ∑ u : Fin 4 × Fin 5 × Fin 5, ∑ v : Fin 4 × Fin 5 × Fin 5, lhsF u v := by
      simp only [Fintype.sum_prod_type, lhsF]
    have hR : (∑ a', ∑ c', ∑ d',
        (∑ a, P₁ a' a * P₂ a i) * (∑ c, Q₁ c' c * Q₂ c k) * (∑ d, Q₁ d' d * Q₂ d l) * Y a' c' d') =
        ∑ v : Fin 4 × Fin 5 × Fin 5, ∑ u : Fin 4 × Fin 5 × Fin 5, lhsF u v := by
      simp only [Fintype.sum_prod_type, lhsF]
      apply Finset.sum_congr rfl; intro a' _
      apply Finset.sum_congr rfl; intro c' _
      apply Finset.sum_congr rfl; intro d' _
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a _
      have hc : P₁ a' a * P₂ a i * (∑ c, Q₁ c' c * Q₂ c k) = ∑ c, P₁ a' a * P₂ a i * (Q₁ c' c * Q₂ c k) :=
        Finset.mul_sum _ _ _
      rw [hc, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro c _
      have hd : P₁ a' a * P₂ a i * (Q₁ c' c * Q₂ c k) * (∑ d, Q₁ d' d * Q₂ d l) =
          ∑ d, P₁ a' a * P₂ a i * (Q₁ c' c * Q₂ c k) * (Q₁ d' d * Q₂ d l) := Finset.mul_sum _ _ _
      rw [hd, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro d _
      ring
    simpa only [Finset.mul_sum, Finset.sum_mul] using (hL.trans (Finset.sum_comm.trans hR.symm))
  have hactY_one (Y : Fin 4 → Fin 5 → Fin 5 → ℂ) : actY 1 1 Y = Y := by
    funext i k l
    simp only [actY, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single l]
        · simp
        · intro d _ hd; simp [hd]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro c _ hc; apply Finset.sum_eq_zero; intro d _; simp [hc]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a _ ha; apply Finset.sum_eq_zero; intro c _; apply Finset.sum_eq_zero; intro d _; simp [ha]
    · intro h; exact (h (Finset.mem_univ _)).elim
  let TX : Point 60 →ₗ[ℂ] Point 60 :=
    { toFun := fun x j => actX P Q (skew45X x)
        (pair4List ⟨j.val / 10, by omega⟩).val.1 (pair4List ⟨j.val / 10, by omega⟩).val.2
        (pair5List ⟨j.val % 10, by omega⟩).val.1 (pair5List ⟨j.val % 10, by omega⟩).val.2
      map_add' := fun x₁ x₂ => by
        funext j
        have hadd : ∀ a b c d, skew45X (x₁ + x₂) a b c d = skew45X x₁ a b c d + skew45X x₂ a b c d := by
          intro a b c d; simp only [skew45X, Pi.add_apply]; split_ifs <;> ring
        simp only [actX, hadd, mul_add, Finset.sum_add_distrib, Pi.add_apply]
      map_smul' := fun c x => by
        funext j
        have hsm : ∀ a b c' d, skew45X (c • x) a b c' d = c * skew45X x a b c' d := by
          intro a b c' d; simp only [skew45X, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
        simp only [actX, hsm, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
        apply Finset.sum_congr rfl; intro c' _; apply Finset.sum_congr rfl; intro d _; ring }
  let TY : Point 40 →ₗ[ℂ] Point 40 :=
    { toFun := fun y i => actY P Q (skew45Y y)
        ⟨3 - i.val / 10, by omega⟩
        (pair5List ⟨9 - i.val % 10, by omega⟩).val.1 (pair5List ⟨9 - i.val % 10, by omega⟩).val.2
      map_add' := fun y₁ y₂ => by
        funext i
        have hadd : ∀ a c d, skew45Y (y₁ + y₂) a c d = skew45Y y₁ a c d + skew45Y y₂ a c d := by
          intro a c d; simp only [skew45Y, Pi.add_apply]; split_ifs <;> ring
        simp only [actY, hadd, mul_add, Finset.sum_add_distrib, Pi.add_apply]
      map_smul' := fun c y => by
        funext i
        have hsm : ∀ a c' d, skew45Y (c • y) a c' d = c * skew45Y y a c' d := by
          intro a c' d; simp only [skew45Y, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
        simp only [actY, hsm, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro c' _
        apply Finset.sum_congr rfl; intro d _; ring }
  have hTX_eq (x : Point 60) : skew45X (TX x) = actX P Q (skew45X x) :=
    skew45X_eq_of_skew (actX P Q (skew45X x))
      (hactX_skew _ (hskewX x).1 (hskewX x).2).1 (hactX_skew _ (hskewX x).1 (hskewX x).2).2
  have hTY_eq (y : Point 40) : skew45Y (TY y) = actY P Q (skew45Y y) :=
    skew45Y_eq_of_skew (actY P Q (skew45Y y)) (hactY_skew _ (hskewY y))
  have hTX_inj : Function.Injective TX := by
    intro x₁ x₂ h
    have hact : actX P Q (skew45X x₁) = actX P Q (skew45X x₂) := by rw [← hTX_eq x₁, ← hTX_eq x₂, h]
    have hinv := congrArg (actX P⁻¹ Q⁻¹) hact
    rw [hactX_comp, hactX_comp, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP),
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hQ), hactX_one, hactX_one] at hinv
    funext j
    let p := pair4List ⟨j.val / 10, by omega⟩
    let q := pair5List ⟨j.val % 10, by omega⟩
    have hj := congrFun (congrFun (congrFun (congrFun hinv p.val.1) p.val.2) q.val.1) q.val.2
    have hcol : xColIdx ⟨(p.val.1, p.val.2), p.property⟩ ⟨(q.val.1, q.val.2), q.property⟩ = j := by
      apply Fin.ext; dsimp only [xColIdx]
      have h4 : (pairEquiv4 p).val = j.val / 10 := by dsimp only [p]; rw [← pairEquiv4_symm_eq, Equiv.apply_symm_apply]
      have h5 : (pairEquiv5 q).val = j.val % 10 := by dsimp only [q]; rw [← pairEquiv5_symm_eq, Equiv.apply_symm_apply]
      change 10 * (pairEquiv4 p).val + (pairEquiv5 q).val = j.val
      rw [h4, h5]; omega
    simp only [skew45X, dite_eq_left p.property, dite_eq_left q.property, hcol] at hj
    exact hj
  have hTY_inj : Function.Injective TY := by
    intro y₁ y₂ h
    have hact : actY P Q (skew45Y y₁) = actY P Q (skew45Y y₂) := by rw [← hTY_eq y₁, ← hTY_eq y₂, h]
    have hinv := congrArg (actY P⁻¹ Q⁻¹) hact
    rw [hactY_comp, hactY_comp, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP),
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hQ), hactY_one, hactY_one] at hinv
    funext i
    let r : Fin 4 := ⟨3 - i.val / 10, by omega⟩
    let q := pair5List ⟨9 - i.val % 10, by omega⟩
    have hi := congrFun (congrFun (congrFun hinv r) q.val.1) q.val.2
    have hrow : yRowIdx r ⟨(q.val.1, q.val.2), q.property⟩ = i := by
      apply Fin.ext; dsimp only [yRowIdx, r]
      have h5 : (pairEquiv5 q).val = 9 - i.val % 10 := by
        dsimp only [q]; rw [← pairEquiv5_symm_eq, Equiv.apply_symm_apply]
      change 10 * (3 - (3 - i.val / 10)) + (9 - (pairEquiv5 q).val) = i.val
      rw [h5]; have := i.isLt; omega
    simp only [skew45Y, dite_eq_left q.property, hrow] at hi
    exact hi
  let MX : Matrix (Fin 60) (Fin 60) ℂ := TX.toMatrix'
  let MY : Matrix (Fin 40) (Fin 40) ℂ := TY.toMatrix'
  have hMX_det : MX.det ≠ 0 := by
    let eX := LinearEquiv.ofBijective TX ⟨hTX_inj, LinearMap.injective_iff_surjective.mp hTX_inj⟩
    let MXinv : Matrix (Fin 60) (Fin 60) ℂ := eX.symm.toLinearMap.toMatrix'
    have hmul1 : MX * MXinv = 1 := by
      apply Matrix.toLin'.injective; apply LinearMap.ext; intro v
      simp only [MX, MXinv, Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix',
        Matrix.toLin'_one, LinearMap.id_apply]
      exact eX.apply_symm_apply v
    intro h0; have hd := congrArg Matrix.det hmul1
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd; exact zero_ne_one hd
  have hMY_det : MY.det ≠ 0 := by
    let eY := LinearEquiv.ofBijective TY ⟨hTY_inj, LinearMap.injective_iff_surjective.mp hTY_inj⟩
    let MYinv : Matrix (Fin 40) (Fin 40) ℂ := eY.symm.toLinearMap.toMatrix'
    have hmul1 : MY * MYinv = 1 := by
      apply Matrix.toLin'.injective; apply LinearMap.ext; intro v
      simp only [MY, MYinv, Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix',
        Matrix.toLin'_one, LinearMap.id_apply]
      exact eY.apply_symm_apply v
    intro h0; have hd := congrArg Matrix.det hmul1
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd; exact zero_ne_one hd
  have hmat : MYᵀ * w510Matrix α' * MX = (P.det * Q.det) • w510Matrix α := by
    ext i j
    have heq := triForm510_congr P Q (mat45 α) (skew45X (Pi.single j 1)) (skew45Y (Pi.single i 1))
    change triForm510 (Pᵀ * mat45 α * Q) (actX P Q (skew45X (Pi.single j 1)))
      (actY P Q (skew45Y (Pi.single i 1))) = _ at heq
    rw [hcongr, ← hTX_eq, ← hTY_eq, triForm510_eq_w510Matrix, triForm510_eq_w510Matrix] at heq
    have h8 : (8 : ℂ) ≠ 0 := by norm_num
    have hdot : dotProduct (TY (Pi.single i 1)) (w510Matrix α' *ᵥ TX (Pi.single j 1)) =
        P.det * Q.det * dotProduct (Pi.single i 1) (w510Matrix α *ᵥ Pi.single j 1) := by
      apply mul_left_cancel₀ h8
      linear_combination heq
    have hYi : TY (Pi.single i 1) = MY *ᵥ Pi.single i 1 := (TY.toMatrix'_mulVec _).symm
    have hXj : TX (Pi.single j 1) = MX *ᵥ Pi.single j 1 := (TX.toMatrix'_mulVec _).symm
    rw [hYi, hXj] at hdot
    have hlhs : dotProduct (MY *ᵥ Pi.single i 1) (w510Matrix α' *ᵥ (MX *ᵥ Pi.single j 1)) =
        (MYᵀ * w510Matrix α' * MX) i j := by
      have h1 : dotProduct (Pi.single i (1 : ℂ)) ((MYᵀ * w510Matrix α' * MX) *ᵥ Pi.single j 1) =
          (MYᵀ * w510Matrix α' * MX) i j := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [← h1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec (Pi.single i 1) MYᵀ, Matrix.vecMul_transpose]
    have hrhs : dotProduct (Pi.single i (1 : ℂ)) (w510Matrix α *ᵥ Pi.single j 1) = w510Matrix α i j := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hlhs, hrhs] at hdot
    simpa [Matrix.smul_apply, smul_eq_mul] using hdot
  have hr1 : (MYᵀ * w510Matrix α' * MX).rank = (w510Matrix α').rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (isUnit_iff_ne_zero.mpr hMX_det),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hMY_det)]
  have hr2 : ((P.det * Q.det) • w510Matrix α).rank = (w510Matrix α).rank := by
    let D40 : Matrix (Fin 40) (Fin 40) ℂ := Matrix.diagonal (fun _ : Fin 40 => P.det * Q.det)
    have hsm : (P.det * Q.det) • w510Matrix α = D40 * w510Matrix α := by
      ext i j; simp [D40, Matrix.diagonal_mul]
    rw [hsm, Matrix.rank_mul_eq_right_of_isUnit_det]
    rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero 40 (mul_ne_zero hP hQ))
  rw [← hr1, hmat, hr2]

def stdMat45Alpha (r : ℕ) (m : Fin 20) : ℂ := stdMat45 r ⟨m.val / 5, by omega⟩ ⟨m.val % 5, by omega⟩

theorem mat45_stdMat45Alpha (r : ℕ) : mat45 (stdMat45Alpha r) = stdMat45 r := by
  ext i j
  simp only [mat45, stdMat45Alpha, stdMat45, Matrix.of_apply]
  have hi := i.isLt; have hj := j.isLt
  have hdiv : (5 * i.val + j.val) / 5 = i.val := by omega
  have hmod : (5 * i.val + j.val) % 5 = j.val := by omega
  simp [hdiv, hmod]

end FormalChemResearch.CoupledCluster.Ordered.Incidence
