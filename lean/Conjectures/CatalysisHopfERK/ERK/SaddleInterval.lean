import Conjectures.CatalysisHopfERK.ERK.RootCount

namespace CatalysisHopfERK.ERK
open Matrix
noncomputable section

private theorem transfer {A B T : Mat9 ℝ} {d k : ℝ} (hd : 0 < d) (hk : 0 < k)
    (hinv : T * B = d • (1 : Mat9 ℝ)) (h : separated (B * (k • A) * T)) : IndexOne A := by
  let c := (d*k)⁻¹
  have hc : 0 < c := inv_pos.mpr (mul_pos hd hk)
  have hs : separated (c • (B * (k • A) * T)) := by
    intro i
    have hh := mul_neg_of_pos_of_neg hc (h i)
    rw [mul_add, Finset.mul_sum] at hh
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc]
    simpa only [mul_ite, mul_neg] using hh
  have eq : (complexify (c • (B * (k • A) * T))).charpoly = (complexify A).charpoly := by
    have hm (X Y : Mat9 ℝ) : complexify (X * Y) = complexify X * complexify Y := map_mul _ _ _
    rw [← smul_mul_assoc,hm,charpoly_mul_comm,← hm,Algebra.mul_smul_comm,
      ← mul_assoc,hinv,smul_mul_assoc,one_mul,smul_smul,smul_smul,
      mul_assoc c, inv_mul_cancel₀ (mul_pos hd hk).ne',one_smul]
  have hi := separated_index hs
  unfold IndexOne at *
  rwa [eq] at hi

def saddleBound (a : MatrixCoeffs) (q l h : ℤ) (i : Fin 9) : ℤ :=
  (if i = 0 then -(bounds a q l h i i).1 else (bounds a q l h i i).2) +
    ∑ j ∈ Finset.univ.erase i, max (-(bounds a q l h i j).1) (bounds a q l h i j).2

theorem interval_index {A : Mat9 ℝ} {a : MatrixCoeffs} {k u : ℝ} (hk : 0 < k)
    (ha : k • A = matrixEval a u) (B T : Mat9 ℤ) {d q l h : ℤ}
    (hd : 0 < d) (hTB : T*B = d • (1 : Mat9 ℤ)) (hq : 0 < q) (hl : 0 ≤ l)
    (hu : (l:ℝ) ≤ q*u) (hv : (q:ℝ)*u ≤ h)
    (hrow : ∀ i, saddleBound (simCoeffs a B T) q l h i < 0) : IndexOne A := by
  apply transfer (B:=realMatrix B) (T:=realMatrix T)
    (show 0 < (d:ℝ) by exact_mod_cast hd) hk
  · change (Int.castRingHom ℝ).mapMatrix T * (Int.castRingHom ℝ).mapMatrix B = _
    rw [← map_mul,hTB]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.intCast_apply,hij]
  rw [ha,transform_eval]
  intro i
  let b := simCoeffs a B T
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hb (j) := bounds_sound b hq hl hu hv i j
  have hsum : ∑ j ∈ Finset.univ.erase i, (q:ℝ)^7*|matrixEval b u i j| ≤
      ∑ j ∈ Finset.univ.erase i, ((max (-(bounds b q l h i j).1) (bounds b q l h i j).2 : ℤ) : ℝ) := by
    apply Finset.sum_le_sum
    intro j _
    rw [← abs_of_nonneg (pow_nonneg hq'.le 7),← abs_mul]
    push_cast
    exact abs_le.mpr ⟨by have := (hb j).1; grind, (hb j).2.trans (le_max_right ..)⟩
  have hr : ((saddleBound b q l h i:ℤ):ℝ) < 0 := by exact_mod_cast hrow i
  simp only [saddleBound, Int.cast_add, Int.cast_sum, apply_ite Int.cast, Int.cast_neg] at hr
  apply neg_of_mul_neg_right (a := (q:ℝ)^7) _ (pow_nonneg hq'.le 7)
  rw [mul_add, Finset.mul_sum]
  refine lt_of_le_of_lt (add_le_add ?_ hsum) hr
  by_cases hi : i = 0
  · rw [ite_eq_left hi, ite_eq_left hi, mul_neg, neg_le_neg_iff]
    exact (hb i).1
  · rw [ite_eq_right hi, ite_eq_right hi]
    exact (hb i).2

end
end CatalysisHopfERK.ERK
