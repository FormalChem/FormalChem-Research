import Foundation
import Cert44
import Cert53

/-! The dimension-three refined BMV bounds of bidegrees (5,3) and (4,4). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

noncomputable section

private abbrev Mat₃ := Matrix (Fin 3) (Fin 3) ℂ

/-- An exhaustive composition list evaluates the kernel numerator as a list sum. -/
private theorem sum_composition_list {n m : ℕ} (hm : 1 ≤ m)
    (cs : List (Fin m → ℕ)) (hd : cs.Nodup)
    (hs : ∀ c ∈ cs, ∑ i, c i = n)
    (hc : cs.length = Nat.choose (n + m - 1) (m - 1)) (f : (Fin m → ℕ) → ℝ) :
    ∑ c ∈ compositions n m, f c = (cs.map f).sum := by
  let s : Finset (Fin m → ℕ) := ⟨cs, hd⟩
  have he : s = compositions n m := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun c h => mem_compositions.mpr (hs c h)
    · rw [card_compositions n m hm, ← hc]
      exact le_rfl
  rw [← he]
  rfl

private def cs53 : List (Fin 3 → ℕ) :=
  [![0,0,5], ![0,1,4], ![0,2,3], ![0,3,2], ![0,4,1],
   ![0,5,0], ![1,0,4], ![1,1,3], ![1,2,2], ![1,3,1],
   ![1,4,0], ![2,0,3], ![2,1,2], ![2,2,1], ![2,3,0],
   ![3,0,2], ![3,1,1], ![3,2,0], ![4,0,1], ![4,1,0],
   ![5,0,0]]

theorem deltaKernel_5_3 (x y z : ℝ) :
    deltaKernel 5 3 ![x, y, z] = Cert53.delta5_3 x y z := by
  rw [deltaKernel, kappaKernel, sum_composition_list (cs := cs53) (by decide)
    (by decide) (by decide) (by decide), card_compositions _ _ (by decide)]
  simp only [cs53, Cert53.delta5_3, Cert53.h5, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.prod_univ_three, Matrix.cons_val,
    Nat.reduceAdd, Nat.reduceSub, show Nat.choose 7 2 = 21 by decide, Nat.cast_ofNat]
  ring

private def cs44 : List (Fin 4 → ℕ) :=
  [![0,0,0,4], ![0,0,1,3], ![0,0,2,2], ![0,0,3,1], ![0,0,4,0],
   ![0,1,0,3], ![0,1,1,2], ![0,1,2,1], ![0,1,3,0], ![0,2,0,2],
   ![0,2,1,1], ![0,2,2,0], ![0,3,0,1], ![0,3,1,0], ![0,4,0,0],
   ![1,0,0,3], ![1,0,1,2], ![1,0,2,1], ![1,0,3,0], ![1,1,0,2],
   ![1,1,1,1], ![1,1,2,0], ![1,2,0,1], ![1,2,1,0], ![1,3,0,0],
   ![2,0,0,2], ![2,0,1,1], ![2,0,2,0], ![2,1,0,1], ![2,1,1,0],
   ![2,2,0,0], ![3,0,0,1], ![3,0,1,0], ![3,1,0,0], ![4,0,0,0]]

theorem deltaKernel_4_4 (x y z w : ℝ) :
    deltaKernel 4 4 ![x, y, z, w] = Cert44.delta4 x y z w := by
  rw [deltaKernel, kappaKernel, sum_composition_list (cs := cs44) (by decide)
    (by decide) (by decide) (by decide), card_compositions _ _ (by decide)]
  simp only [cs44, Cert44.delta4, Cert44.h4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.prod_univ_four, Matrix.cons_val,
    Nat.reduceAdd, Nat.reduceSub, show Nat.choose 7 3 = 35 by decide, Nat.cast_ofNat]
  norm_num
  ring

theorem conjectureE_d3_5_3 : ConjectureE 3 5 3 := by
  apply conjectureE_d3_m3_of_G_nonneg
  intro a ha
  have he : a = ![a 0, a 1, a 2] := by funext i; fin_cases i <;> rfl
  apply sub_nonneg.mpr
  rw [show deltaKernel 5 3 a = Cert53.delta5_3 (a 0) (a 1) (a 2) from
    (congrArg (deltaKernel 5 3) he).trans (deltaKernel_5_3 ..)]
  simpa only [deltaKernel_5_3] using (Cert53.G5_nonneg a ha)

theorem conjectureE_d3_5_3_complexOrder (A B : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.PosSemidef)
    (hB : B.PosSemidef) :
    ((A ^ ((5 : ℝ) / 3) * B) ^ 3).trace ≤ wordAvg 5 3 A B :=
  (conjectureE_iff_complexOrder 3 5 3).mp conjectureE_d3_5_3 A B hA hB


/-- The nonconstant four-step paths, grouped by visit multiplicities.
Here u, v, w are the squared edge norms, and t is the real triangle product. -/
def pathValue (x y z p q r u v w t : ℝ) : ℝ :=
  4 * (p^2*u*Cert44.L x y + p^2*v*Cert44.L x z +
       q^2*u*Cert44.L y x + q^2*w*Cert44.L y z +
       r^2*v*Cert44.L z x + r^2*w*Cert44.L z y) +
  (4*p*q*u+2*u^2)*Cert44.M x y + (4*p*r*v+2*v^2)*Cert44.M x z +
  (4*q*r*w+2*w^2)*Cert44.M y z +
  (8*p*t+4*u*v)*Cert44.D x y z + (8*q*t+4*u*w)*Cert44.D y x z +
  (8*r*t+4*v*w)*Cert44.D z x y

private theorem sum_heads {R V : Type*} [AddCommMonoid R] [Fintype V]
    {k : ℕ} (f : (Fin (k+1) → V) → R) :
    ∑ p, f p = ∑ i, ∑ q : Fin k → V, f (Fin.cons i q) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => V)).sum_comp f, Fintype.sum_prod_type]
  rfl

private theorem sum_quadruples {R V : Type*} [AddCommMonoid R] [Fintype V]
    (f : (Fin 4 → V) → R) :
    ∑ p, f p = ∑ i, ∑ j, ∑ k, ∑ l, f ![i,j,k,l] := by
  simp [sum_heads, show (default : Fin 0 → V) = ![] from Subsingleton.elim _ _]

set_option maxHeartbeats 4000000 in
theorem path_expansion_d3_m4 (a : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i)
    (B : Matrix (Fin 3) (Fin 3) ℂ) (hB : B.IsHermitian) :
    (wordAvg 4 4 (diagonal (Complex.ofReal ∘ a)) B).re -
      (((diagonal (Complex.ofReal ∘ a) ^ ((4 : ℝ) / 4) * B) ^ 4).trace).re =
    pathValue (a 0) (a 1) (a 2) (B 0 0).re (B 1 1).re (B 2 2).re
      (‖B 0 1‖^2) (‖B 0 2‖^2) (‖B 1 2‖^2) (B 0 1 * B 1 2 * B 2 0).re := by
  rw [← Nat.cast_ofNat (R := ℝ) (n := 4), path_expansion_re 4 4 (by decide) a ha B,
    sum_quadruples]
  have weight (i j k l : Fin 3) : pathWeight B ![i,j,k,l] =
      B i j * B j k * B k l * B l i := by rw [pathWeight, Fin.prod_univ_four]; rfl
  have kernel (i j k l : Fin 3) : deltaKernel 4 4 (a ∘ ![i,j,k,l]) =
      Cert44.delta4 (a i) (a j) (a k) (a l) := by
    rw [← deltaKernel_4_4]
    congr 1; funext t; fin_cases t <;> rfl
  have s12 (x y z w : ℝ) : Cert44.delta4 y x z w = Cert44.delta4 x y z w := by
    unfold Cert44.delta4 Cert44.h4; ring
  have s23 (x y z w : ℝ) : Cert44.delta4 x z y w = Cert44.delta4 x y z w := by
    unfold Cert44.delta4 Cert44.h4; ring
  have s34 (x y z w : ℝ) : Cert44.delta4 x y w z = Cert44.delta4 x y z w := by
    unfold Cert44.delta4 Cert44.h4; ring
  have constant (x : ℝ) : Cert44.delta4 x x x x = 0 := by unfold Cert44.delta4 Cert44.h4; ring
  have diag_im (i : Fin 3) : (B i i).im = 0 := Complex.conj_eq_iff_im.mp (hB.apply i i)
  simp only [Fin.sum_univ_three, weight, kernel, pathValue, Cert44.L, Cert44.M, Cert44.D,
    s12, s23, s34, constant, mul_zero, zero_add, add_zero]
  simp only [(hB.apply 1 0).symm, (hB.apply 2 0).symm, (hB.apply 2 1).symm,
    Complex.star_def, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, diag_im, zero_mul, mul_zero, add_zero, zero_add, sub_zero]
  ring

/-- Normalize an edge magnitude even when the product of its diagonal entries is zero. -/
private theorem normalized_edge {b s : ℝ} (hb : 0 ≤ b) (h : b^2 ≤ s) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ u^2 * s = b^2 := by
  rcases (le_trans (sq_nonneg b) h).eq_or_lt with hz | hs
  · refine ⟨0, le_rfl, zero_le_one, ?_⟩
    linarith [sq_nonneg b]
  · refine ⟨b / √s, by positivity, (div_le_one (Real.sqrt_pos.2 hs)).2
      (Real.le_sqrt_of_sq_le h), ?_⟩
    rw [div_pow, Real.sq_sqrt hs.le, div_mul_cancel₀ _ hs.ne']

private theorem pathValue_nonneg {x y z p q r b c d T : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hb' : b^2 ≤ p*q) (hc' : c^2 ≤ p*r) (hd' : d^2 ≤ q*r)
    (hT : |T| ≤ b*c*d) : 0 ≤ pathValue x y z p q r (b^2) (c^2) (d^2) T := by
  obtain ⟨u, hu, hu', eu⟩ := normalized_edge hb hb'
  obtain ⟨v, hv, hv', ev⟩ := normalized_edge hc hc'
  obtain ⟨w, hw, hw', ew⟩ := normalized_edge hd hd'
  have ep : u*v*w*(p*q*r) = b*c*d := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    calc
      _ = (u^2*(p*q))*(v^2*(p*r))*(w^2*(q*r)) := by ring
      _ = _ := by rw [eu, ev, ew]; ring
  obtain ⟨t, ht, et⟩ : ∃ t : ℝ, -(u*v*w) ≤ t ∧ t*(p*q*r) = T := by
    rcases (show 0 ≤ p*q*r by positivity).eq_or_lt with hz | hs
    · rw [← ep, ← hz, mul_zero] at hT
      have hT0 := abs_eq_zero.mp (le_antisymm hT (abs_nonneg _))
      exact ⟨0, neg_nonpos.mpr (by positivity), by simp [hT0]⟩
    · refine ⟨T / (p*q*r), (le_div_iff₀ hs).2 ?_, div_mul_cancel₀ _ hs.ne'⟩
      rw [neg_mul, ep]
      exact (abs_le.mp hT).1
  have h := Cert44.pairing_d3_m4 hx hxy hyz hp hq hr hu hu' hv hv' hw hw' ht
  convert h using 1
  rw [← eu, ← ev, ← ew, ← et]
  unfold pathValue Cert44.pairingValue
  ring

private theorem sorted_four (a : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : Monotone a)
    (B : Mat₃) (hB : B.PosSemidef) :
    (((diagonal (Complex.ofReal ∘ a) ^ ((4 : ℝ) / 4) * B) ^ 4).trace).re ≤
    (wordAvg 4 4 (diagonal (Complex.ofReal ∘ a)) B).re := by
  apply sub_nonneg.mp
  rw [path_expansion_d3_m4 a ha B hB.1]
  have diag (i : Fin 3) := (Complex.nonneg_iff.mp (hB.diag_nonneg (i := i))).1
  apply pathValue_nonneg (ha 0) (hs (by decide : (0 : Fin 3) ≤ 1))
    (hs (by decide : (1 : Fin 3) ≤ 2)) (diag 0) (diag 1) (diag 2)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (psd_entry_norm_sq_le B hB 0 1) (psd_entry_norm_sq_le B hB 0 2)
    (psd_entry_norm_sq_le B hB 1 2)
  have he : ‖B 2 0‖ = ‖B 0 2‖ := by
    rw [← hB.1.apply 2 0, Complex.star_def, Complex.norm_conj]
  simpa only [norm_mul, he, mul_right_comm ‖B 0 1‖ ‖B 1 2‖ ‖B 0 2‖] using
    Complex.abs_re_le_norm (B 0 1 * B 1 2 * B 2 0)

theorem conjectureE_d3_4_4 : ConjectureE 3 4 4 := by
  apply conjectureE_of_diagonal
  intro a B ha hB
  let e := Tuple.sort a
  let U : Matrix.unitaryGroup (Fin 3) ℂ := ⟨e.permMatrix ℂ, by
    apply Matrix.mem_unitaryGroup_iff.mpr
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
    simp⟩
  let A := diagonal (Complex.ofReal ∘ a)
  have hA : A.PosSemidef := Matrix.PosSemidef.diagonal (fun i => by simpa using ha i)
  let F := Unitary.conjStarAlgAut ℂ _ U
  have perm (X : Mat₃) : F X = X.submatrix e e := by
    change e.permMatrix ℂ * X * star (e.permMatrix ℂ) = _
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    rfl
  have hs : F A = diagonal (Complex.ofReal ∘ (a ∘ e)) :=
    (perm A).trans (Matrix.submatrix_diagonal_equiv _ _)
  have h := sorted_four (a ∘ e) (fun i => ha (e i)) (Tuple.monotone_sort a)
    (F B) (hB.mul_mul_conjTranspose_same _)
  rw [← hs] at h
  change (((Unitary.conjStarAlgAut ℂ _ U A ^ ((4 : ℝ) / 4) * F B) ^ 4).trace).re ≤ _ at h
  rw [show ((Unitary.conjStarAlgAut ℂ _ U A ^ ((4 : ℝ) / 4) * F B) ^ 4).trace =
    ((A ^ ((4 : ℝ) / 4) * B) ^ 4).trace from evenTrace_unitary 4 4 A B hA U] at h
  simpa only [F, Unitary.conjStarAlgAut_apply, wordAvg_unitary, A, Nat.cast_ofNat] using h

theorem refinedBMV_E_d3_4_4 (A B : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (((A * B) ^ 4).trace).re ≤ (wordAvg 4 4 A B).re := by
  have h := conjectureE_d3_4_4 A B hA hB
  simpa only [Nat.cast_ofNat, div_self (by norm_num : (4 : ℝ) ≠ 0), CFC.rpow_one A hA.nonneg]
    using h

theorem conjectureE_d3_4_4_complexOrder (A B : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ((A ^ ((4 : ℝ) / 4) * B) ^ 4).trace ≤ wordAvg 4 4 A B :=
  (conjectureE_iff_complexOrder 3 4 4).mp conjectureE_d3_4_4 A B hA hB

end
end RefinedBMV
