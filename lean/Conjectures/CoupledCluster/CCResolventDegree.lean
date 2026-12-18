import Mathlib

/-! # Coupled-cluster resolvents and the exterior-square CCD quadrics

The bordered system orders its unknowns as the exterior coordinate followed by the
amplitudes. Its Cramer numerators remain polynomial even at singular energies.
The five-hole contraction pairs terms by exchanging the two hole pairs containing
the contraction index, together with their assigned virtual pairs.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Matrix Polynomial
open Matrix

namespace W4_CoupledCluster.CCResolventDegree

noncomputable section

def ccdVars (d v : ℕ) := d.choose 2 * v.choose 2
def ccdQuads (d v : ℕ) := d.choose 4 * v.choose 4
def ccdHextuples (d v : ℕ) := d.choose 6 * v.choose 6
def holeFixedVars (d v : ℕ) := (d - 1) * v.choose 2

theorem linear_ccd_degree_values :
    ccdVars 3 2 + 1 = 4 ∧ ccdVars 3 3 + 1 = 10 ∧ ccdVars 3 4 + 1 = 19 := by decide

def singleExteriorBound (d : ℕ) := d * ((2 * d).choose d - 2) + 1

theorem single_exterior_bound_values :
    singleExteriorBound 2 = 9 ∧ singleExteriorBound 3 = 55 ∧ 2 * ccdVars 4 4 + 1 = 73 ∧
    singleExteriorBound 4 = 273 ∧ singleExteriorBound 5 = 1251 := by decide

private theorem choose_two_le_four (n : ℕ) (hn : 6 ≤ n) : n.choose 2 ≤ n.choose 4 := by
  have a := Nat.choose_succ_right_eq n 2
  have b := Nat.choose_succ_right_eq n 3
  have h₁ : 4 ≤ n - 2 := by omega
  have h₂ : 3 ≤ n - 3 := by omega
  nlinarith [Nat.mul_le_mul_left (n.choose 2) h₁, Nat.mul_le_mul_left (n.choose 3) h₂]

theorem d_ge_6_overflow {d v : ℕ} (hd : 6 ≤ d) (hv : 6 ≤ v) :
    ccdVars d v ≤ ccdQuads d v ∧ 1 ≤ ccdHextuples d v :=
  ⟨Nat.mul_le_mul (choose_two_le_four d hd) (choose_two_le_four v hv),
   Nat.mul_pos (Nat.choose_pos hd) (Nat.choose_pos hv)⟩

theorem d4_holeFixed_obstruction_iff (v : ℕ) (hv : 4 ≤ v) :
    holeFixedVars 4 v > ccdVars 4 v - ccdQuads 4 v ↔ 9 ≤ v := by
  by_cases h : 9 ≤ v
  · have a := Nat.choose_succ_right_eq v 2
    have b := Nat.choose_succ_right_eq v 3
    have p := Nat.choose_pos (show 2 ≤ v by omega)
    have h₁ : 7 ≤ v - 2 := by omega
    have h₂ : 6 ≤ v - 3 := by omega
    have g : 3 * v.choose 2 < v.choose 4 := by
      nlinarith [Nat.mul_le_mul_left (v.choose 2) h₁, Nat.mul_le_mul_left (v.choose 3) h₂]
    simp only [holeFixedVars, ccdVars, ccdQuads]
    norm_num [Nat.choose] at ⊢
    omega
  · interval_cases v <;> decide

section Linear
variable {R : Type*} [CommRing R] {m : ℕ}

def blockH (h00 : R) (h g : Fin m → R) (A : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin (m+1)) (Fin (m+1)) R :=
  Matrix.of (Fin.cons (Fin.cons h00 h) (fun i => Fin.cons (g i) (A i)))

private theorem block_mul (a : R) (h b : Fin m → R) (M : Matrix (Fin m) (Fin m) R)
    (y : R) (t : Fin m → R) :
    blockH a h b M *ᵥ Fin.cons y t =
      Fin.cons (a * y + h ⬝ᵥ t) (fun i => b i * y + (M *ᵥ t) i) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [blockH, mulVec, dotProduct, Fin.sum_univ_succ]

theorem linear_truncation_iff (h00 E : R) (h g t : Fin m → R) (A : Matrix (Fin m) (Fin m) R) :
    ((A - E • 1) *ᵥ t = -g ∧ E = h00 + h ⬝ᵥ t) ↔
    blockH h00 h g A *ᵥ Fin.cons 1 t = E • Fin.cons 1 t := by
  rw [block_mul, sub_mulVec, smul_mulVec, one_mulVec]
  constructor
  · rintro ⟨ht, he⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using he.symm
    · have hj := congrFun ht j
      simp at hj ⊢
      linear_combination hj
  · intro H
    constructor
    · funext j
      have hj := congrFun H j.succ
      simp at hj ⊢
      linear_combination hj
    · simpa using (congrFun H 0).symm

theorem linear_truncation_det (h00 E : R) (h g t : Fin m → R) (A : Matrix (Fin m) (Fin m) R)
    (ht : (A - E • 1) *ᵥ t = -g) (he : E = h00 + h ⬝ᵥ t) :
    (blockH h00 h g A - E • 1).det = 0 := by
  apply det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (v := Fin.cons 1 t) (i := 0)
  · rw [sub_mulVec, smul_mulVec, one_mulVec, (linear_truncation_iff ..).mp ⟨ht, he⟩, sub_self]
  · simp

theorem linear_charpoly_degree [Nontrivial R] (h00 : R) (h g : Fin m → R)
    (A : Matrix (Fin m) (Fin m) R) :
    (blockH h00 h g A).charpoly.natDegree = m+1 := by simp

end Linear

section Minors
variable {R : Type*} [CommRing R] {m : ℕ}

/-- Two-column Cramer cancellation over an arbitrary commutative ring. -/
theorem det_dvd_adjugate_minor (M : Matrix (Fin m) (Fin m) R) (i j k l : Fin m) :
    M.det ∣ M.adjugate i j * M.adjugate k l - M.adjugate i l * M.adjugate k j := by
  classical
  by_cases hik : i = k
  · subst k
    simp [mul_comm]
  let B := M.updateCol i (Pi.single j 1)
  let w := B.cramer (Pi.single l 1)
  have hc (T : Matrix (Fin m) (Fin m) R) (r s : Fin m) :
      T.adjugate r s = (T.updateCol r (Pi.single s 1)).det := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_single_one, col_apply]
  have wi : w i = M.adjugate i l := by simp [w, B, cramer_apply, hc M i l]
  have bd : B.det = M.adjugate i j := (hc M i j).symm
  have H := congrArg (fun u => (M.adjugate *ᵥ u) k) (B.mulVec_cramer (Pi.single l 1))
  change (M.adjugate *ᵥ (B *ᵥ w)) k = _ at H
  rw [mulVec_mulVec, show M.adjugate * B = (M.det • (1 : Matrix (Fin m) (Fin m) R)).updateCol i
    (M.adjugate.col j) by dsimp only [B]; rw [mul_updateCol, adjugate_mul, mulVec_single_one],
    mulVec_smul, mulVec_single_one, Pi.smul_apply, smul_eq_mul, col_apply, bd] at H
  unfold mulVec dotProduct at H
  have hs (a : Fin m) :
      ((M.det • (1 : Matrix (Fin m) (Fin m) R)).updateCol i (M.adjugate.col j)) k a * w a =
      (if a = i then M.adjugate k j * w i else 0) + (if a = k then M.det * w k else 0) := by
    by_cases ha : a = i
    · subst a; simp [hik, col_apply]
    · by_cases hb : a = k
      · subst a; simp [ha]
      · simp [ha, hb, Ne.symm hb]
  simp_rw [hs] at H
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, wi] at H
  exact ⟨w k, by linear_combination -H⟩

end Minors

section Resolvent
open Polynomial
variable {K : Type*} [Field K] {m : ℕ}

structure CCData (K : Type*) (m : ℕ) where
  A : Matrix (Fin m) (Fin m) K
  g : Fin m → K
  b : Fin m → K
  h : Fin m → K
  h00 : K
  hExt : K

variable (s : CCData K m)

namespace CCData

def pencil := s.A.map C - (X : K[X]) • 1
def P_poly := s.pencil.det

def border := blockH (C s.hExt) (C ∘ s.h) (C ∘ s.b) s.pencil
def rhs : Fin (m+1) → K[X] := Fin.cons (X - C s.h00) (fun i => -C (s.g i))
def D_poly := s.border.det
def N_poly := s.border.cramer s.rhs 0
def W_poly (i : Fin m) := s.border.cramer s.rhs i.succ
def U_poly := s.pencil.adjugate *ᵥ (fun i => -C (s.g i))
def V_poly := s.pencil.adjugate *ᵥ (fun i => -C (s.b i))

end CCData
open CCData

private theorem pencil_ne_zero : s.P_poly ≠ 0 := by
  have hM : s.pencil = -s.A.charmatrix := by
    ext i j
    by_cases hij : i = j <;> simp [pencil, hij]
  rw [P_poly, hM, det_neg]
  exact mul_ne_zero (by simp) s.A.charpoly_monic.ne_zero

private theorem bordered_schur {S : Type*} [CommRing S] [IsDomain S] (a : S)
    (h b : Fin m → S) (M : Matrix (Fin m) (Fin m) S) (hm : M.det ≠ 0) :
    (blockH a h b M).det = a * M.det - h ⬝ᵥ (M.adjugate *ᵥ b) := by
  let T := blockH a h b M
  let r := a * M.det - h ⬝ᵥ (M.adjugate *ᵥ b)
  let w := M.adjugate *ᵥ b
  have hw : M *ᵥ w = M.det • b := by
    rw [show w = M.cramer b from (cramer_eq_adjugate_mulVec M b).symm, mulVec_cramer]
  have hsys : T *ᵥ Fin.cons M.det (-w) = r • Pi.single 0 1 := by
    rw [show T = blockH a h b M from rfl, block_mul, mulVec_neg, hw]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [r, w, dotProduct_neg, sub_eq_add_neg, mul_comm]
  have hminor : T.submatrix Fin.succ Fin.succ = M := by ext; simp [T, blockH]
  have h00 : T.adjugate 0 0 = M.det := by
    rw [adjugate_fin_succ_eq_det_submatrix]; simp [hminor]
  have H := congrArg (fun x => (T.adjugate *ᵥ x) 0) hsys
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul,
    Fin.cons_zero, mulVec_smul, mulVec_single_one, col_apply, h00] at H
  exact mul_right_cancel₀ hm H

theorem schur_denominator :
    s.D_poly = C s.hExt * s.P_poly + (C ∘ s.h) ⬝ᵥ s.V_poly := by
  rw [D_poly, border, bordered_schur _ _ _ _ (pencil_ne_zero s)]
  change _ = _ + _ ⬝ᵥ (s.pencil.adjugate *ᵥ (-(C ∘ s.b)))
  rw [mulVec_neg, dotProduct_neg, sub_eq_add_neg]
  rfl

theorem schur_numerator :
    s.N_poly = (X - C s.h00) * s.P_poly - (C ∘ s.h) ⬝ᵥ s.U_poly := by
  rw [N_poly, cramer_apply]
  have ht : s.border.updateCol 0 s.rhs =
      blockH (X - C s.h00) (C ∘ s.h) (-(C ∘ s.g)) s.pencil := by
    ext i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;>
      simp [blockH, border, rhs]
  rw [ht, bordered_schur _ _ _ _ (pencil_ne_zero s)]
  rfl

private theorem border_solves :
    s.border *ᵥ Fin.cons s.N_poly s.W_poly = s.D_poly • s.rhs := by
  change s.border *ᵥ Fin.cons (s.border.cramer s.rhs 0) (Fin.tail (s.border.cramer s.rhs)) = _
  rw [Fin.cons_self_tail]
  exact s.border.mulVec_cramer s.rhs

theorem polynomial_cancellation :
    s.P_poly • s.W_poly = s.D_poly • s.U_poly + s.N_poly • s.V_poly := by
  have H := border_solves s
  rw [border, block_mul] at H
  have htail : s.pencil *ᵥ s.W_poly =
      s.D_poly • (fun i => -C (s.g i)) + s.N_poly • (fun i => -C (s.b i)) := by
    funext i
    have hi := congrFun H i.succ
    simp [rhs] at hi ⊢
    linear_combination hi
  have h := congrArg (fun v => s.pencil.adjugate *ᵥ v) htail
  simpa only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_add, mulVec_smul,
    P_poly, U_poly, V_poly] using h

private theorem det_degree {n : ℕ} (M : Matrix (Fin n) (Fin n) K[X]) (f : Fin n → ℕ)
    (H : ∀ i j, (M i j).natDegree ≤ f j) : M.det.natDegree ≤ ∑ j, f j := by
  classical
  rw [det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
    simp only [hs, Units.neg_smul, one_smul, natDegree_neg] <;>
    exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum (fun j _ => H (σ j) j))

private theorem pencil_degree (i j : Fin m) : (s.pencil i j).natDegree ≤ 1 := by
  simp only [pencil, Matrix.sub_apply, map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split <;> simp
  compute_degree

private theorem border_degree (i j : Fin (m+1)) :
    (s.border i j).natDegree ≤ Fin.cons (α := fun _ => ℕ) 0 (fun _ => 1) j := by
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;>
    simp [border, blockH, pencil_degree]

private theorem rhs_degree (i : Fin (m+1)) : (s.rhs i).natDegree ≤ 1 := by
  refine Fin.cases ?_ (fun a => ?_) i <;> simp [rhs]

theorem D_natDegree_le : s.D_poly.natDegree ≤ m := by
  simpa [Fin.sum_univ_succ, D_poly] using det_degree s.border _ (border_degree s)

theorem N_natDegree_le : s.N_poly.natDegree ≤ m + 1 := by
  unfold N_poly
  rw [cramer_apply]
  apply le_trans (det_degree _ (fun _ => 1) ?_) (by simp)
  intro i j
  rw [updateCol_apply]
  split
  · exact rhs_degree s i
  · exact (border_degree s i j).trans (Fin.cases (by simp) (fun _ => le_rfl) j)

theorem W_natDegree_le (a : Fin m) : (s.W_poly a).natDegree ≤ m := by
  unfold W_poly
  rw [cramer_apply]
  apply le_trans (det_degree _ (Fin.cons 0 (fun _ => 1)) ?_) (by simp [Fin.sum_univ_succ])
  intro i j
  rw [updateCol_apply]
  split
  · rename_i e; subst j; exact rhs_degree s i
  · exact border_degree s i j

/-- Clear the bordered denominator to order `k` in the exterior equation `y = Φ(t)`.
A component of degree `j` contributes the factor `D^(k-j)`. -/
def CCData.F_resolvent (k : ℕ) (Φ : MvPolynomial (Fin m) K) : K[X] :=
  s.N_poly * s.D_poly ^ (k-1) - ∑ j ∈ Finset.range (k+1),
    s.D_poly ^ (k-j) * MvPolynomial.aeval s.W_poly (MvPolynomial.homogeneousComponent j Φ)

private theorem substituted_degree {k : ℕ} {Φ : MvPolynomial (Fin m) K} (hΦ : Φ.IsHomogeneous k) :
    (Φ.eval₂ C s.W_poly).natDegree ≤ k*m := by
  rw [MvPolynomial.eval₂_eq]
  apply natDegree_sum_le_of_forall_le
  intro d hd
  apply (natDegree_mul_le ..).trans
  simp only [natDegree_C, zero_add]
  apply (natDegree_prod_le ..).trans
  calc
    _ ≤ ∑ i ∈ d.support, d i * m := Finset.sum_le_sum fun i _ =>
      natDegree_pow_le.trans (Nat.mul_le_mul_left _ (W_natDegree_le s i))
    _ = k*m := by rw [← Finset.sum_mul, ← hΦ.degree_eq_sum_deg_support hd]

private theorem homogenized_degree {k : ℕ} {Φ : MvPolynomial (Fin m) K} (hΦ : Φ.totalDegree ≤ k)
    (degrees : Finset ℕ) :
    (∑ j ∈ degrees, s.D_poly ^ (k-j) *
      MvPolynomial.aeval s.W_poly (MvPolynomial.homogeneousComponent j Φ)).natDegree ≤ k*m := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  by_cases hj : j ≤ Φ.totalDegree
  · calc
      _ ≤ (k-j)*m + j*m := (natDegree_mul_le ..).trans (Nat.add_le_add
        (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (D_natDegree_le s)))
        (substituted_degree s (MvPolynomial.homogeneousComponent_isHomogeneous j Φ)))
      _ = k*m := by rw [← Nat.add_mul, Nat.sub_add_cancel (hj.trans hΦ)]
  · simp [MvPolynomial.homogeneousComponent_eq_zero j Φ (Nat.lt_of_not_ge hj)]

theorem resolvent_natDegree_le {k : ℕ} (hk : 1 ≤ k) {Φ : MvPolynomial (Fin m) K}
    (hΦ : Φ.totalDegree ≤ k) : (s.F_resolvent k Φ).natDegree ≤ k*m+1 := by
  classical
  unfold F_resolvent
  apply (natDegree_sub_le ..).trans (max_le ?_ ?_)
  · apply (natDegree_mul_le ..).trans
    have hd := (natDegree_pow_le (p := s.D_poly) (n := k-1)).trans
      (Nat.mul_le_mul_left (k-1) (D_natDegree_le s))
    have hn := N_natDegree_le s
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.succ_sub_one, Nat.succ_mul] at *
    omega
  · exact (homogenized_degree s hΦ _).trans (Nat.le_succ _)


private theorem coeff_product_at_bound {ι : Type*} (s : Finset ι) (p : ι → K[X]) (f : ι → ℕ)
    (hp : ∀ i, (p i).natDegree ≤ f i) :
    (∏ i ∈ s, p i).coeff (∑ i ∈ s, f i) = ∏ i ∈ s, (p i).coeff (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
      coeff_mul_add_eq_of_natDegree_le (hp a) ((natDegree_prod_le s p).trans
        (Finset.sum_le_sum (fun i _ => hp i))), ih]

private theorem coeff_det_at_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) K[X]) (f : Fin n → ℕ)
    (H : ∀ i j, (M i j).natDegree ≤ f j) :
    M.det.coeff (∑ j, f j) = (Matrix.of (fun i j => (M i j).coeff (f j))).det := by
  classical
  rw [det_apply, finsetSum_coeff, det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  rw [AddMonoidAlgebra.coeff_smul_apply, coeff_product_at_bound _ _ _ (fun j => H (σ j) j)]
  rfl

private theorem det_scalar_border (a : K) (b : Fin m → K) :
    (blockH a 0 b (-1 : Matrix (Fin m) (Fin m) K)).det = a * (-1)^m := by
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  have hM : (blockH a 0 b (-1 : Matrix (Fin m) (Fin m) K)).submatrix Fin.succ
      (Fin.succAbove 0) = -1 := by ext; simp [blockH]
  rw [hM]
  simp [blockH, det_neg]

private theorem D_top_coeff : s.D_poly.coeff m = s.hExt * (-1)^m := by
  let f : Fin (m+1) → ℕ := Fin.cons 0 (fun _ => 1)
  have eqM : Matrix.of (fun i j => (s.border i j).coeff (f j)) =
      blockH s.hExt 0 s.b (-1 : Matrix (Fin m) (Fin m) K) := by
    ext i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;>
      simp [border, blockH, f, pencil, Matrix.one_apply, apply_ite]
    split <;> simp_all
  simpa only [D_poly, f, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, zero_add] using
    (coeff_det_at_bound s.border f (border_degree s)).trans (eqM ▸ det_scalar_border s.hExt s.b)

private theorem N_top_coeff : s.N_poly.coeff (m+1) = (-1)^m := by
  let T := s.border.updateCol 0 s.rhs
  have hT (i j : Fin (m+1)) : (T i j).natDegree ≤ 1 := by
    dsimp only [T]
    rw [updateCol_apply]
    split
    · exact rhs_degree s i
    · exact (border_degree s i j).trans (Fin.cases (by simp) (fun _ => le_rfl) j)
  have eqM : Matrix.of (fun i j => (T i j).coeff 1) =
      blockH 1 0 0 (-1 : Matrix (Fin m) (Fin m) K) := by
    ext i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;>
      simp [T, border, blockH, rhs, pencil, Matrix.one_apply, apply_ite]
    split <;> simp_all
  change T.det.coeff (m+1) = _
  have ht := coeff_det_at_bound T (fun _ => 1) hT
  rw [eqM, det_scalar_border, one_mul] at ht
  simpa using ht

/-- On the generic-Hamiltonian locus `hExt ≠ 0`, the cleared resolvent has degree
`k*m+1` over every field. This is the polynomial degree, counting multiplicities. -/
theorem resolvent_natDegree_eq {k : ℕ} (hk : 1 ≤ k) (he : s.hExt ≠ 0)
    {Φ : MvPolynomial (Fin m) K} (hΦ : Φ.totalDegree ≤ k) :
    (s.F_resolvent k Φ).natDegree = k*m+1 := by
  have hn : s.N_poly.coeff (m+1) ≠ 0 := by rw [N_top_coeff]; simp
  have hd : s.D_poly.coeff m ≠ 0 := by rw [D_top_coeff]; exact mul_ne_zero he (by simp)
  have hdn := natDegree_eq_of_le_of_coeff_ne_zero (D_natDegree_le s) hd
  have hnn := natDegree_eq_of_le_of_coeff_ne_zero (N_natDegree_le s) hn
  have hN : s.N_poly ≠ 0 := fun h => hn (by simp [h])
  have hD : s.D_poly ≠ 0 := fun h => hd (by simp [h])
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hprod : (s.N_poly * s.D_poly ^ l).natDegree = (l+1)*m+1 := by
    rw [natDegree_mul hN (pow_ne_zero _ hD), natDegree_pow, hnn, hdn]
    ring
  unfold F_resolvent
  rw [Nat.succ_sub_one, natDegree_sub_eq_left_of_natDegree_lt, hprod]
  rw [hprod]
  exact Nat.lt_succ_of_le (homogenized_degree s hΦ _)

theorem single_exterior_family_degree {d : ℕ} (hd : 1 ≤ d)
    (s : CCData K ((2*d).choose d - 2)) (he : s.hExt ≠ 0)
    {Φ : MvPolynomial (Fin ((2*d).choose d - 2)) K} (hΦ : Φ.totalDegree ≤ d) :
    (s.F_resolvent d Φ).natDegree = singleExteriorBound d :=
  resolvent_natDegree_eq s hd he hΦ

/-- The triples give (amplitude dimension, homogenization degree, resolvent degree) for
CCS(2,4), CCSD(3,6), CCD(4,8), CCSDT(4,8), and the five-electron single-exterior case. -/
theorem resolvent_closed_forms {k n : ℕ}
    (hc : (m,k,n) ∈ [(4,2,9), (18,3,55), (ccdVars 4 4,2,73), (68,4,273), (250,5,1251)])
    (he : s.hExt ≠ 0) {Φ : MvPolynomial (Fin m) K} (hΦ : Φ.totalDegree ≤ k) :
    (s.F_resolvent k Φ).natDegree = n := by
  have hb : 1 ≤ k ∧ k*m+1 = n := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ <;> decide
  exact (resolvent_natDegree_eq s hb.1 he hΦ).trans hb.2

private theorem eval_homogeneous_scale {k : ℕ} {Φ : MvPolynomial (Fin m) K}
    (hΦ : Φ.IsHomogeneous k) (a : K) (x : Fin m → K) :
    MvPolynomial.eval (a • x) Φ = a ^ k * MvPolynomial.eval x Φ := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hΦ.degree_eq_sum_deg_support hd]
  ring

private theorem eval_homogenized_sum {k : ℕ} {Φ : MvPolynomial (Fin m) K}
    (hΦ : Φ.totalDegree ≤ k) (d : K) (t : Fin m → K) :
    (∑ j ∈ Finset.range (k+1), d^(k-j) *
      MvPolynomial.eval (d • t) (MvPolynomial.homogeneousComponent j Φ)) =
      d^k * MvPolynomial.eval t Φ := by
  have hsum : ∑ j ∈ Finset.range (k+1), MvPolynomial.homogeneousComponent j Φ = Φ := by
    refine Eq.trans ?_ (MvPolynomial.sum_homogeneousComponent Φ)
    symm
    exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hΦ))
      (fun j _ hj => MvPolynomial.homogeneousComponent_eq_zero j Φ (by
        simp only [Finset.mem_range] at hj
        omega))
  calc
    _ = ∑ j ∈ Finset.range (k+1), d^k *
        MvPolynomial.eval t (MvPolynomial.homogeneousComponent j Φ) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [eval_homogeneous_scale (MvPolynomial.homogeneousComponent_isHomogeneous j Φ),
        ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    _ = _ := by rw [← Finset.mul_sum, ← map_sum, hsum]

private theorem specialize_border (E : K) :
    s.border.map (evalRingHom E) = blockH s.hExt s.h s.b (s.A - E • 1) := by
  ext i j
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;>
    simp [border, blockH, pencil, Matrix.one_apply, apply_ite]
  split <;> simp_all

private theorem energy_system_iff (E y : K) (t : Fin m → K) :
    ((s.A - E • 1) *ᵥ t = -(s.g + y • s.b) ∧ E = s.h00 + s.h ⬝ᵥ t + s.hExt*y) ↔
      s.border.map (evalRingHom E) *ᵥ Fin.cons y t = Fin.cons (E - s.h00) (-s.g) := by
  rw [specialize_border, block_mul]
  constructor
  · rintro ⟨ht, he⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp; linear_combination -he
    · have hj := congrFun ht j
      simp at hj ⊢
      linear_combination hj
  · intro H
    constructor
    · funext j
      have hj := congrFun H j.succ
      simp at hj ⊢
      linear_combination hj
    · have hh := congrFun H 0
      simp at hh
      linear_combination -hh

/-- Where the bordered determinant is nonzero, each energy root recovers an amplitude. -/
theorem cc_solution_iff_resolvent_root {k : ℕ} (hk : 1 ≤ k) {Φ : MvPolynomial (Fin m) K}
    (hΦ : Φ.totalDegree ≤ k) (E : K) (hD : s.D_poly.eval E ≠ 0) :
    (∃ (t : Fin m → K) (y : K), (s.A - E • 1) *ᵥ t = -(s.g + y • s.b) ∧
      E = s.h00 + s.h ⬝ᵥ t + s.hExt*y ∧ y = MvPolynomial.eval t Φ) ↔
    (s.F_resolvent k Φ).eval E = 0 := by
  classical
  let f := evalRingHom E
  let d := s.D_poly.eval E
  let n := s.N_poly.eval E
  let w : Fin m → K := f ∘ s.W_poly
  let M := s.border.map f
  let z : Fin (m+1) → K := Fin.cons n w
  let r : Fin (m+1) → K := Fin.cons (E - s.h00) (-s.g)
  have hdz : d ≠ 0 := hD
  have hz : M *ᵥ z = d • r := by
    have hcomp : f ∘ Fin.cons s.N_poly s.W_poly = z := by
      funext i; exact Fin.cases rfl (fun _ => rfl) i
    funext i
    have hh := congrArg f (congrFun (border_solves s) i)
    rw [RingHom.map_mulVec, hcomp] at hh
    change (M *ᵥ z) i = _
    rw [hh, Pi.smul_apply, smul_eq_mul, map_mul]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [f, rhs, r]
  have hinj : Function.Injective M.mulVec := by
    apply Matrix.mulVec_injective_of_det_ne_zero
    change (f.mapMatrix s.border).det ≠ 0
    rwa [← f.map_det]
  have hc : ∀ (t : Fin m → K) (y : K), M *ᵥ Fin.cons y t = r ↔ n = d*y ∧ w = d • t := by
    intro t y
    constructor
    · intro h
      have h' : z = d • Fin.cons y t := hinj (by rw [mulVec_smul, h, hz])
      exact ⟨congrFun h' 0, funext (fun j => congrFun h' j.succ)⟩
    · rintro ⟨hy, ht⟩
      have h' : z = d • Fin.cons y t := funext fun i =>
        Fin.cases hy (fun j => congrFun ht j) i
      rw [h', mulVec_smul] at hz
      funext i
      exact mul_left_cancel₀ hdz (congrFun hz i)
  have hf : (s.F_resolvent k Φ).eval E = n * d^(k-1) -
      ∑ j ∈ Finset.range (k+1), d^(k-j) * MvPolynomial.eval w (MvPolynomial.homogeneousComponent j Φ) := by
    change f _ = _
    simp only [F_resolvent, map_sub, map_sum, map_mul, map_pow]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    have hfC : f.comp (algebraMap K K[X]) = RingHom.id K := by
      ext c
      exact Polynomial.eval_C
    rw [MvPolynomial.map_aeval, hfC]
    rfl
  rw [hf, sub_eq_zero]
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_sub_one]
  constructor
  · rintro ⟨t, y, ht, he, hΦt⟩
    obtain ⟨hn, hw⟩ := (hc t y).mp ((energy_system_iff s E y t).mp ⟨ht, he⟩)
    rw [hn, hw, eval_homogenized_sum hΦ, ← hΦt, pow_succ]; ring
  · intro H
    let t := d⁻¹ • w
    let y := d⁻¹ * n
    have hw : w = d • t := by simp [t, smul_smul, hdz]
    have hn : n = d*y := by simp [y, hdz]
    obtain ⟨ht, he⟩ := (energy_system_iff s E y t).mpr ((hc t y).mpr ⟨hn, hw⟩)
    refine ⟨t, y, ht, he, mul_left_cancel₀ (pow_ne_zero (l+1) hdz) ?_⟩
    rw [hn, hw, eval_homogenized_sum hΦ] at H
    rw [pow_succ] at H ⊢
    linear_combination H

end Resolvent


abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev Quad4 (n : ℕ) := {q : Finset (Fin n) // q.card = 4}
abbrev DoubleExc (d v : ℕ) := Pair d × Pair v
abbrev QuadExc (d v : ℕ) := Quad4 d × Quad4 v

private def mkPair {n : ℕ} (a b : Fin n) (h : a < b := by decide) : Pair n := ⟨(a,b),h⟩
private def pairMap {m n : ℕ} (B : Fin m ↪o Fin n) (p : Pair m) : Pair n :=
  ⟨(B p.val.1, B p.val.2), B.strictMono p.property⟩

private def pairFinset {n : ℕ} (p : Pair n) : Finset (Fin n) := {p.val.1, p.val.2}

private theorem pairCard {n : ℕ} (p : Pair n) : (pairFinset p).card = 2 := by
  simp [pairFinset, p.property.ne]

private def quadEmb {n : ℕ} (q : Quad4 n) := q.val.orderEmbOfFin q.property

theorem card_pair (n : ℕ) : Fintype.card (Pair n) = n.choose 2 := by
  let f (p : Pair n) : {s : Finset (Fin n) // s.card = 2} := ⟨pairFinset p, pairCard p⟩
  have hf (s : {s : Finset (Fin n) // s.card = 2}) :
      ∃! p, f p = s := by
    let e := s.val.orderEmbOfFin s.property
    let p : Pair n := ⟨(e 0, e 1), e.strictMono (by decide : (0:Fin 2) < 1)⟩
    have hp : f p = s := by
      apply Subtype.ext
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        change x ∈ {e 0, e 1} at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.orderEmbOfFin_mem _ _ _
      · simp [f, pairCard, s.property]
    refine ⟨p, hp, ?_⟩
    rintro ⟨⟨a,b⟩, hab⟩ h
    have hp' := congrArg Subtype.val (h.trans hp.symm)
    change ({a,b} : Finset _) = {e 0,e 1} at hp'
    have h₀ : a ∈ ({e 0,e 1} : Finset _) := hp' ▸ Finset.mem_insert_self _ _
    have h₁ : b ∈ ({e 0,e 1} : Finset _) := hp' ▸ (by simp : b ∈ ({a,b} : Finset _))
    have he := p.property
    change e 0 < e 1 at he
    change a < b at hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at h₀ h₁
    apply Subtype.ext
    change (a,b) = (e 0,e 1)
    grind
  have hbij := (Function.bijective_iff_existsUnique f).mpr hf
  simpa [Fintype.card_finset_len] using Fintype.card_congr (Equiv.ofBijective f hbij)

theorem card_quad4 (n : ℕ) : Fintype.card (Quad4 n) = n.choose 4 := by
  simp [Quad4, Fintype.card_finset_len]

theorem card_doubleExc (d v : ℕ) : Fintype.card (DoubleExc d v) = ccdVars d v := by
  rw [Fintype.card_prod, card_pair, card_pair, ccdVars]

theorem card_quadExc (d v : ℕ) : Fintype.card (QuadExc d v) = ccdQuads d v := by
  rw [Fintype.card_prod, card_quad4, card_quad4, ccdQuads]

/-- The three unordered bisections of an increasing quadruple. -/
private def firstPair : Fin 3 → Pair 4 := ![mkPair 0 1, mkPair 0 2, mkPair 0 3]
private def secondPair : Fin 3 → Pair 4 := ![mkPair 2 3, mkPair 1 3, mkPair 1 2]

private def signed {S : Type*} [Neg S] (b : Bool) (x : S) := if b then -x else x

private def quadraticTerm {S : Type*} [CommRing S] {d v : ℕ} (x : DoubleExc d v → S)
    (H : Fin 4 ↪o Fin d) (V : Fin 4 ↪o Fin v) (a b : Fin 3) :=
  let h := pairMap H (firstPair a)
  let h' := pairMap H (secondPair a)
  let p := pairMap V (firstPair b)
  let p' := pairMap V (secondPair b)
  signed (decide (a = 1) ^^ decide (b = 1))
    (x (h,p) * x (h',p') + x (h,p') * x (h',p))

def ccdQuad (R : Type*) [CommRing R] (d v : ℕ) (α : QuadExc d v) :
    MvPolynomial (DoubleExc d v) R :=
  ∑ a, ∑ b, quadraticTerm MvPolynomial.X (quadEmb α.1) (quadEmb α.2) a b

theorem ccdQuad_isHomogeneous_two (R : Type*) [CommRing R] (d v : ℕ) (α : QuadExc d v) :
    (ccdQuad R d v α).IsHomogeneous 2 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro a _
  apply MvPolynomial.IsHomogeneous.sum
  intro b _
  unfold quadraticTerm signed
  dsimp only
  have prodH (i j : DoubleExc d v) : ((MvPolynomial.X i : MvPolynomial _ R) * MvPolynomial.X j).IsHomogeneous 2 :=
    (MvPolynomial.isHomogeneous_X R i).mul (MvPolynomial.isHomogeneous_X R j)
  split <;> solve_by_elim [MvPolynomial.IsHomogeneous.neg, MvPolynomial.IsHomogeneous.add]

theorem ccdQuad_eval_holeFixed_eq_zero {R : Type*} [CommRing R] {d v : ℕ}
    (h₀ : Fin d) (t : DoubleExc d v → R)
    (ht : ∀ e : DoubleExc d v, e.1.val.1 ≠ h₀ → e.1.val.2 ≠ h₀ → t e = 0)
    (α : QuadExc d v) : MvPolynomial.eval t (ccdQuad R d v α) = 0 := by
  classical
  simp only [ccdQuad, map_sum]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  let H := quadEmb α.1
  have disj : ((pairMap H (firstPair a)).val.1 ≠ h₀ ∧
      (pairMap H (firstPair a)).val.2 ≠ h₀) ∨
      ((pairMap H (secondPair a)).val.1 ≠ h₀ ∧ (pairMap H (secondPair a)).val.2 ≠ h₀) := by
    have h (i j : Fin 4) (hi : i ≠ j) : H i ≠ H j := H.injective.ne hi
    fin_cases a <;> simp [pairMap, firstPair, secondPair, mkPair] <;> grind
  rcases disj with hd | hd
  case inl =>
    have hz (p : Pair v) : t (pairMap H (firstPair a),p) = 0 := ht _ hd.1 hd.2
    unfold quadraticTerm signed
    dsimp only
    split <;> simp [← show H = quadEmb α.1 from rfl, hz]
  case inr =>
    have hz (p : Pair v) : t (pairMap H (secondPair a),p) = 0 := ht _ hd.1 hd.2
    unfold quadraticTerm signed
    dsimp only
    split <;> simp [← show H = quadEmb α.1 from rfl, hz]

/-- The linear subspace supported on hole pairs containing hole zero has three
free hole coordinates per virtual pair, and every CCD quadric vanishes there. -/
theorem d4_holeFixed_subspace (K : Type*) [Field K] (v : ℕ) :
    ∃ L : Submodule K (DoubleExc 4 v → K), Module.finrank K L = holeFixedVars 4 v ∧
      ∀ t ∈ L, ∀ α, MvPolynomial.eval t (ccdQuad K 4 v α) = 0 := by
  let insert : (Fin 3 × Pair v → K) →ₗ[K] (DoubleExc 4 v → K) :=
    { toFun := fun c e => if e.1.val.1 = 0 then
        c (e.1.val.2.pred (lt_of_le_of_lt (Fin.zero_le _) e.1.property).ne', e.2) else 0
      map_add' := by intros; funext e; by_cases h : e.1.val.1 = 0 <;> simp [h]
      map_smul' := by intros; funext e; by_cases h : e.1.val.1 = 0 <;> simp [h] }
  have hi : Function.Injective insert := by
    intro c c' h
    funext ⟨j,p⟩
    have he := congrFun h (mkPair 0 j.succ (Fin.succ_pos j), p)
    simpa [insert, mkPair] using he
  refine ⟨insert.range, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hi, Module.finrank_pi, Fintype.card_prod,
      Fintype.card_fin, card_pair]
    rfl
  · rintro _ ⟨c,rfl⟩ α
    exact ccdQuad_eval_holeFixed_eq_zero 0 _ (fun e h _ => by simp [insert, h]) α

section Regular
open MvPolynomial
variable {σ K : Type*} [CommRing K] {r : ℕ}

/-- Successive multiplication is injective modulo the preceding quadrics. The usual
regular-sequence condition also requires the final quotient to be nonzero. Failure
of this injectivity condition alone is therefore a stronger obstruction. -/
def IsRegularSeq (q : Fin r → MvPolynomial σ K) : Prop :=
  ∀ (i : Fin r) (p : MvPolynomial σ K),
    p * q i ∈ Ideal.span (Set.range fun j : {j : Fin r // j < i} => q j.val) →
    p ∈ Ideal.span (Set.range fun j : {j : Fin r // j < i} => q j.val)

private theorem low_coeff {p q : MvPolynomial σ K} (hq : q.IsHomogeneous 2)
    {d : σ →₀ ℕ} (hd : d.degree = 1) : (p*q).coeff d = 0 := by
  classical
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro z hz
  have h := congrArg Finsupp.degree (Finset.HasAntidiagonal.mem_antidiagonal.mp hz)
  rw [map_add, hd] at h
  rw [hq.coeff_eq_zero (by omega : z.2.degree ≠ 2), mul_zero]

theorem no_linear_syzygy_of_regularSeq_quadrics (q L : Fin r → MvPolynomial σ K)
    (hq : ∀ i, (q i).IsHomogeneous 2) (hL : ∀ i, (L i).IsHomogeneous 1)
    (hr : IsRegularSeq q) (hs : ∑ i, L i * q i = 0) : ∀ i, L i = 0 := by
  classical
  by_contra! H
  obtain ⟨j,hj⟩ := H
  let s := Finset.univ.filter fun i => L i ≠ 0
  have hn : s.Nonempty := ⟨j, by simpa [s] using hj⟩
  let i := s.max' hn
  have hi : L i ≠ 0 := (Finset.mem_filter.mp (s.max'_mem hn)).2
  let I := Ideal.span (Set.range fun a : {a : Fin r // a < i} => q a.val)
  have hsum : ∑ a ∈ Finset.univ.erase i, L a * q a ∈ I := by
    apply Ideal.sum_mem
    intro a ha
    by_cases h : L a = 0
    · simp [h]
    have hm : a ≤ i := s.le_max' a (by simp [s, h])
    have ha' : a < i := lt_of_le_of_ne hm (Finset.ne_of_mem_erase ha)
    exact I.mul_mem_left _ (Ideal.subset_span ⟨⟨a,ha'⟩,rfl⟩)
  have hiq : L i * q i ∈ I := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hs
    rw [eq_neg_of_add_eq_zero_right hs]
    exact I.neg_mem hsum
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hr i _ hiq)
  apply hi
  ext d
  by_cases hd : d.degree = 1
  · rw [← hc, coeff_sum]
    change _ = 0
    exact Finset.sum_eq_zero fun a _ => low_coeff (hq a.val) hd
  · simp [(hL i).coeff_eq_zero hd]

end Regular


/-- The increasing parametrization obtained by deleting the two entries of a pair. -/
private def complementEmb (p : Pair 6) : Fin 4 ↪o Fin 6 :=
  let j : Fin 5 := ⟨p.val.2.val - 1, by have := p.val.2.isLt; omega⟩
  (Fin.succAboveOrderEmb j).trans (Fin.succAboveOrderEmb p.val.1)

private def quadOfEmb {n : ℕ} (f : Fin 4 ↪o Fin n) : Quad4 n :=
  ⟨Finset.univ.map f.toEmbedding, by simp⟩

private theorem quadEmb_ofEmb {n : ℕ} (f : Fin 4 ↪o Fin n) :
    quadEmb (quadOfEmb f) = f :=
  (Finset.orderEmbOfFin_unique' _ (fun i => Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)).symm

private def orderedEdge (ξ h : Fin 5) (hne : h ≠ ξ) : Pair 5 :=
  if hlt : ξ < h then mkPair ξ h hlt else mkPair h ξ (lt_of_le_of_ne (le_of_not_gt hlt) hne)

private def holeParity (ξ h : Fin 5) := decide (h < ξ) ^^ (h.val % 2 == 1)
private def particleParity (p : Pair 6) := (p.val.1.val + p.val.2.val - 1) % 2 == 1

private def syzIndex {d v : ℕ} (S5 : Fin 5 ↪o Fin d) (ξ : Fin 5) (B : Fin 6 ↪o Fin v)
    (z : Fin 4 × Pair 6) : QuadExc d v :=
  (quadOfEmb ((Fin.succAboveOrderEmb (ξ.succAbove z.1)).trans S5),
    quadOfEmb ((complementEmb z.2).trans B))

private def coeffTerm (R : Type*) [CommRing R] {d v : ℕ} (S5 : Fin 5 ↪o Fin d)
    (ξ : Fin 5) (B : Fin 6 ↪o Fin v) (z : Fin 4 × Pair 6) : MvPolynomial (DoubleExc d v) R :=
  let h := ξ.succAbove z.1
  signed (holeParity ξ h ^^ particleParity z.2)
    (MvPolynomial.X (pairMap S5 (orderedEdge ξ h (ξ.succAbove_ne _)), pairMap B z.2))

/-- Signed contraction on the selected five holes and six virtuals, extended by zero. -/
def syzCoeffGen (R : Type*) [CommRing R] (d v : ℕ) (S5 : Fin 5 ↪o Fin d) (ξ : Fin 5)
    (B : Fin 6 ↪o Fin v) (α : QuadExc d v) : MvPolynomial (DoubleExc d v) R :=
  ∑ z : Fin 4 × Pair 6, if syzIndex S5 ξ B z = α then coeffTerm R S5 ξ B z else 0

/-- The contraction using all five hole indices. -/
def syzCoeff (R : Type*) [CommRing R] (v : ℕ) (ξ : Fin 5) (B : Fin 6 ↪o Fin v) :=
  syzCoeffGen R 5 v (RelEmbedding.refl _) ξ B

private theorem quadOfEmb_cancel {m n : ℕ} (S : Fin m ↪o Fin n) {a b : Fin 4 ↪o Fin m}
    (h : quadOfEmb (a.trans S) = quadOfEmb (b.trans S)) : quadOfEmb a = quadOfEmb b := by
  apply Subtype.ext
  apply Finset.map_injective S.toEmbedding
  have comp (f : Fin 4 ↪o Fin m) : (f.trans S).toEmbedding =
      f.toEmbedding.trans S.toEmbedding := by ext; rfl
  simpa only [quadOfEmb, Finset.map_map, comp] using congrArg Subtype.val h

private theorem syzIndex_injective {d v : ℕ} (S5 : Fin 5 ↪o Fin d) (ξ : Fin 5) (B : Fin 6 ↪o Fin v) :
    Function.Injective (syzIndex S5 ξ B) := by
  have hh : ∀ a b : Fin 5, quadOfEmb (Fin.succAboveOrderEmb a) =
      quadOfEmb (Fin.succAboveOrderEmb b) → a = b := by decide
  have hv : ∀ a b : Pair 6, quadOfEmb (complementEmb a) = quadOfEmb (complementEmb b) →
      a = b := by decide
  rintro ⟨a,p⟩ ⟨a',p'⟩ H
  exact Prod.ext (ξ.succAbove_right_injective (hh _ _ (quadOfEmb_cancel S5 (congrArg Prod.fst H))))
    (hv _ _ (quadOfEmb_cancel B (congrArg Prod.snd H)))

private theorem syzCoeff_at (R : Type*) [CommRing R] {d v : ℕ} (S5 : Fin 5 ↪o Fin d)
    (ξ : Fin 5) (B : Fin 6 ↪o Fin v) (z : Fin 4 × Pair 6) :
    syzCoeffGen R d v S5 ξ B (syzIndex S5 ξ B z) = coeffTerm R S5 ξ B z := by
  simp [syzCoeffGen, (syzIndex_injective S5 ξ B).eq_iff]

theorem syzCoeffGen_isHomogeneous_one (R : Type*) [CommRing R] (d v : ℕ) (S5 : Fin 5 ↪o Fin d)
    (ξ : Fin 5) (B : Fin 6 ↪o Fin v) (α : QuadExc d v) : (syzCoeffGen R d v S5 ξ B α).IsHomogeneous 1 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro z _
  split
  · unfold coeffTerm signed
    dsimp only
    split <;> solve_by_elim [MvPolynomial.IsHomogeneous.neg, MvPolynomial.isHomogeneous_X]
  · exact MvPolynomial.isHomogeneous_zero _ _ _

theorem syzCoeffGen_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (d v : ℕ) (S5 : Fin 5 ↪o Fin d)
    (ξ : Fin 5) (B : Fin 6 ↪o Fin v) : ∃ α, syzCoeffGen R d v S5 ξ B α ≠ 0 := by
  let z : Fin 4 × Pair 6 := (0, mkPair 0 1)
  refine ⟨syzIndex S5 ξ B z, ?_⟩
  rw [syzCoeff_at]
  unfold coeffTerm signed
  dsimp only
  split <;> simp [MvPolynomial.X_ne_zero]

theorem syzCoeff_isHomogeneous_one (R : Type*) [CommRing R] (v : ℕ) (ξ : Fin 5)
    (B : Fin 6 ↪o Fin v) (α : QuadExc 5 v) : (syzCoeff R v ξ B α).IsHomogeneous 1 :=
  syzCoeffGen_isHomogeneous_one R 5 v (RelEmbedding.refl _) ξ B α

theorem syzCoeff_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (v : ℕ) (ξ : Fin 5)
    (B : Fin 6 ↪o Fin v) : ∃ α, syzCoeff R v ξ B α ≠ 0 :=
  syzCoeffGen_ne_zero R 5 v (RelEmbedding.refl _) ξ B

private abbrev HoleState := Fin 4 × Fin 3
private abbrev ParticleState := Pair 6 × Fin 3 × Bool

private def selectSplit {n : ℕ} (e : Fin 4 ↪o Fin n) (p : Pair n) : Fin 3 :=
  let isPart (i : Fin 3) := p == pairMap e (firstPair i) || p == pairMap e (secondPair i)
  if isPart 0 then 0 else if isPart 1 then 1 else 2

private def containsHole (ξ : Fin 5) (p : Pair 5) := ξ == p.val.1 || ξ == p.val.2

private def holeTriple (ξ : Fin 5) (u : HoleState) : Pair 5 × Pair 5 × Pair 5 :=
  let h := ξ.succAbove u.1
  let e := Fin.succAboveOrderEmb h
  let a := pairMap e (firstPair u.2)
  let b := pairMap e (secondPair u.2)
  (orderedEdge ξ h (ξ.succAbove_ne _), if containsHole ξ a then (a,b) else (b,a))

private def particleTriple (u : ParticleState) : Pair 6 × Pair 6 × Pair 6 :=
  let e := complementEmb u.1
  let a := pairMap e (firstPair u.2.1)
  let b := pairMap e (secondPair u.2.1)
  (u.1, if u.2.2 then (b,a) else (a,b))

private def exchangeHole (ξ : Fin 5) (u : HoleState) : HoleState :=
  let t := holeTriple ξ u
  let h := if t.2.1.val.1 = ξ then t.2.1.val.2 else t.2.1.val.1
  (Fin.succAboveCases ξ 0 id h, selectSplit (Fin.succAboveOrderEmb h) t.1)

private def exchangeParticle (u : ParticleState) : ParticleState :=
  let t := particleTriple u
  let p := t.2.1
  let a := selectSplit (complementEmb p) t.1
  (p, a, decide (t.1 ≠ pairMap (complementEmb p) (firstPair a)))

private def holeSign (ξ : Fin 5) (u : HoleState) :=
  holeParity ξ (ξ.succAbove u.1) ^^ decide (u.2 = 1)
private def particleSign (u : ParticleState) := particleParity u.1 ^^ decide (u.2.1 = 1)

private def swapFirst {α : Type*} (t : α × α × α) := (t.2.1,t.1,t.2.2)

/-- Local enumeration of the twelve hole splittings, including their insertion signs. -/
private theorem exchangeHole_spec : ∀ (ξ : Fin 5) (u : HoleState),
    holeTriple ξ (exchangeHole ξ u) = swapFirst (holeTriple ξ u) ∧
    holeSign ξ (exchangeHole ξ u) = !(holeSign ξ u) ∧
    exchangeHole ξ (exchangeHole ξ u) = u ∧ exchangeHole ξ u ≠ u := by decide

set_option maxRecDepth 8192 in
/-- Exchanging two even virtual blocks preserves the shuffle sign. -/
private theorem exchangeParticle_spec : ∀ u : ParticleState,
    particleTriple (exchangeParticle u) = swapFirst (particleTriple u) ∧
    particleSign (exchangeParticle u) = particleSign u ∧
    exchangeParticle (exchangeParticle u) = u := by decide


private def signScalar {S : Type*} [Ring S] (b : Bool) : S := if b then -1 else 1

private theorem signed_eq_mul {S : Type*} [Ring S] (b : Bool) (x : S) :
    signed b x = signScalar b * x := by cases b <;> simp [signed, signScalar]

private theorem signScalar_xor {S : Type*} [Ring S] (a b : Bool) :
    signScalar (S := S) (a ^^ b) = signScalar a * signScalar b := by
  cases a <;> cases b <;> simp [signScalar]

private theorem signScalar_not {S : Type*} [Ring S] (b : Bool) :
    signScalar (S := S) (!b) = - signScalar b := by cases b <;> simp [signScalar]

private def cubicTerm {S : Type*} [CommRing S] (x : Pair 5 → Pair 6 → S)
    (ξ : Fin 5) (i : HoleState × ParticleState) :=
  let h := holeTriple ξ i.1
  let p := particleTriple i.2
  signScalar (holeSign ξ i.1) * signScalar (particleSign i.2) *
    (x h.1 p.1 * x h.2.1 p.2.1 * x h.2.2 p.2.2)

private theorem cubic_sum_zero {S : Type*} [CommRing S] (x : Pair 5 → Pair 6 → S) (ξ : Fin 5) :
    ∑ i, cubicTerm x ξ i = 0 := by
  apply Finset.sum_ninvolution (fun i : HoleState × ParticleState =>
    (exchangeHole ξ i.1, exchangeParticle i.2))
  · rintro ⟨u,v⟩
    obtain ⟨hh,hs,-,-⟩ := exchangeHole_spec ξ u
    obtain ⟨hv,hp,-⟩ := exchangeParticle_spec v
    simp only [cubicTerm, hh, hs, hv, hp, swapFirst, signScalar_not]
    ring
  · rintro ⟨u,v⟩ _ h
    exact (exchangeHole_spec ξ u).2.2.2 (congrArg Prod.fst h)
  · exact fun _ => Finset.mem_univ _
  · rintro ⟨u,v⟩
    exact Prod.ext (exchangeHole_spec ξ u).2.2.1 (exchangeParticle_spec v).2.2

private theorem pairMap_trans {l m n : ℕ} (e : Fin l ↪o Fin m) (f : Fin m ↪o Fin n) (p : Pair l) :
    pairMap (e.trans f) p = pairMap f (pairMap e p) := rfl

private theorem expand_cubic (R : Type*) [CommRing R] {d v : ℕ} (S5 : Fin 5 ↪o Fin d) (ξ : Fin 5) (B : Fin 6 ↪o Fin v)
    (u : Fin 4) (p : Pair 6) (a b : Fin 3) :
    coeffTerm R S5 ξ B (u,p) * quadraticTerm MvPolynomial.X
      ((Fin.succAboveOrderEmb (ξ.succAbove u)).trans S5) ((complementEmb p).trans B) a b =
    ∑ sw : Bool, cubicTerm (fun h j => (MvPolynomial.X (pairMap S5 h,pairMap B j) :
      MvPolynomial (DoubleExc d v) R)) ξ ((u,a),(p,b,sw)) := by
  simp only [Fintype.sum_bool, cubicTerm, holeTriple, particleTriple, coeffTerm, quadraticTerm,
    pairMap_trans, holeSign, particleSign, signed_eq_mul, signScalar_xor, Bool.false_eq_true,
    ite_true, ite_false]
  split <;> ring

/-- The contraction identity for any five selected holes and six selected virtuals. -/
theorem d_ge_5_exterior_contraction_syzygy (R : Type*) [CommRing R] (d v : ℕ)
    (S5 : Fin 5 ↪o Fin d) (ξ : Fin 5)
    (B : Fin 6 ↪o Fin v) :
    ∑ α : QuadExc d v, syzCoeffGen R d v S5 ξ B α * ccdQuad R d v α = 0 := by
  classical
  simp only [syzCoeffGen, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Fintype.sum_prod_type, ccdQuad, syzIndex, quadEmb_ofEmb, Finset.mul_sum, expand_cubic]
  have H := cubic_sum_zero (fun h p => (MvPolynomial.X (pairMap S5 h,pairMap B p) :
    MvPolynomial (DoubleExc d v) R)) ξ
  simp only [Fintype.sum_prod_type] at H
  convert H using 1
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]

theorem d5_exterior_contraction_syzygy (R : Type*) [CommRing R] (v : ℕ) (ξ : Fin 5)
    (B : Fin 6 ↪o Fin v) :
    ∑ α : QuadExc 5 v, syzCoeff R v ξ B α * ccdQuad R 5 v α = 0 :=
  d_ge_5_exterior_contraction_syzygy R 5 v (RelEmbedding.refl _) ξ B

theorem d_ge_5_ccd_not_regularSeq (R : Type*) [CommRing R] [Nontrivial R] {d v : ℕ}
    (hd : 5 ≤ d) (hv : 6 ≤ v)
    (e : Fin (ccdQuads d v) ≃ QuadExc d v) :
    ¬ IsRegularSeq (fun i => ccdQuad R d v (e i)) := by
  intro hr
  let S5 := Fin.castLEOrderEmb hd
  let B := Fin.castLEOrderEmb hv
  let L := syzCoeffGen R d v S5 0 B
  have hh := no_linear_syzygy_of_regularSeq_quadrics _ (L ∘ e)
    (fun i => ccdQuad_isHomogeneous_two R d v (e i))
    (fun i => syzCoeffGen_isHomogeneous_one R d v S5 0 B (e i)) hr
  have hs : ∑ i, L (e i) * ccdQuad R d v (e i) = 0 :=
    (e.sum_comp (fun α => L α * ccdQuad R d v α)).trans (d_ge_5_exterior_contraction_syzygy R d v S5 0 B)
  obtain ⟨α,hα⟩ := syzCoeffGen_ne_zero R d v S5 0 B
  exact hα (by simpa [L] using hh hs (e.symm α))

theorem d5_ccd_not_regularSeq (R : Type*) [CommRing R] [Nontrivial R] {v : ℕ} (hv : 6 ≤ v)
    (e : Fin (ccdQuads 5 v) ≃ QuadExc 5 v) :
    ¬ IsRegularSeq (fun i => ccdQuad R 5 v (e i)) :=
  d_ge_5_ccd_not_regularSeq R le_rfl hv e

def ccdJacobian (R : Type*) [CommRing R] (d v : ℕ) (t : DoubleExc d v → R) :
    Matrix (QuadExc d v) (DoubleExc d v) R :=
  Matrix.of fun α e => MvPolynomial.eval t (MvPolynomial.pderiv e (ccdQuad R d v α))

theorem syzygy_in_jacobian_left_kernel {R : Type*} [CommRing R] {v : ℕ}
    (t : DoubleExc 5 v → R) (ht : ∀ α, MvPolynomial.eval t (ccdQuad R 5 v α) = 0)
    (ξ : Fin 5) (B : Fin 6 ↪o Fin v) (e : DoubleExc 5 v) :
    ∑ α, MvPolynomial.eval t (syzCoeff R v ξ B α) * ccdJacobian R 5 v t α e = 0 := by
  have H := congrArg (fun p => MvPolynomial.eval t (MvPolynomial.pderiv e p))
    (d5_exterior_contraction_syzygy R v ξ B)
  simpa [ccdJacobian, map_sum, Derivation.leibniz, ht] using H


section Cliff
variable {K : Type*} [Field K]

private def contractionEntry (t : DoubleExc 5 6 → K) (ξ h : Fin 5) (p : Pair 6) : K :=
  if he : h = ξ then 0 else signed (decide (h < ξ)) (t (orderedEdge ξ h he,p))

/-- Contraction in the hole index, with one output coordinate per hole and virtual pair. -/
def holeFlattening (t : DoubleExc 5 6 → K) : (Fin 5 → K) →ₗ[K] (Fin 5 × Pair 6 → K) :=
  (Matrix.of fun (z : Fin 5 × Pair 6) (ξ : Fin 5) => contractionEntry t ξ z.1 z.2).mulVecLin

private def cliffIndex (h : Fin 5) (p : Pair 6) : QuadExc 5 6 :=
  (quadOfEmb (Fin.succAboveOrderEmb h), quadOfEmb (complementEmb p))

private theorem eval_signed {σ : Type*} (t : σ → K) (b : Bool) (q : MvPolynomial σ K) :
    MvPolynomial.eval t (signed b q) = signed b (MvPolynomial.eval t q) := by
  cases b <;> simp [signed]

private theorem cliff_coordinate (t : DoubleExc 5 6 → K) (ξ h : Fin 5) (p : Pair 6) :
    MvPolynomial.eval t (syzCoeff K 6 ξ (RelEmbedding.refl _) (cliffIndex h p)) =
      signScalar ((h.val % 2 == 1) ^^ particleParity p) * contractionEntry t ξ h p := by
  have hh : ∀ a b : Fin 5, quadOfEmb (Fin.succAboveOrderEmb a) =
      quadOfEmb (Fin.succAboveOrderEmb b) → a = b := by decide
  by_cases hn : h = ξ
  · subst h
    have hz (z : Fin 4 × Pair 6) : syzIndex (RelEmbedding.refl _) ξ (RelEmbedding.refl _) z ≠ cliffIndex ξ p :=
      fun h => ξ.succAbove_ne z.1 (hh _ _ (congrArg Prod.fst h))
    simp [syzCoeff, syzCoeffGen, hz, contractionEntry]
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hn
    have hidx : cliffIndex (ξ.succAbove j) p = syzIndex (RelEmbedding.refl _) ξ (RelEmbedding.refl _) (j,p) := by
      apply Prod.ext rfl
      apply congrArg quadOfEmb
      ext; rfl
    rw [hidx, syzCoeff, syzCoeff_at]
    simp only [coeffTerm, holeParity, contractionEntry, dite_eq_right hn]
    change MvPolynomial.eval t (signed _ (MvPolynomial.X (orderedEdge ξ (ξ.succAbove j) hn,p))) = _
    rw [eval_signed, MvPolynomial.eval_X]
    simp only [signed_eq_mul, signScalar_xor]
    ring

theorem syzygy_linearIndependent_of_fullHoleRank (t : DoubleExc 5 6 → K)
    (ht : Function.Injective (holeFlattening t)) :
    LinearIndependent K (fun ξ α => MvPolynomial.eval t
      (syzCoeff K 6 ξ (RelEmbedding.refl _) α)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have hz : holeFlattening t c = 0 := by
    funext z
    have H := congrFun hc (cliffIndex z.1 z.2)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, cliff_coordinate] at H
    rw [show (∑ ξ, c ξ * (signScalar ((z.1.val % 2 == 1) ^^ particleParity z.2) *
      contractionEntry t ξ z.1 z.2)) =
      signScalar ((z.1.val % 2 == 1) ^^ particleParity z.2) *
        (∑ ξ, contractionEntry t ξ z.1 z.2 * c ξ) by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring] at H
    change ∑ ξ, contractionEntry t ξ z.1 z.2 * c ξ = 0
    exact (mul_eq_zero.mp H).resolve_left (by unfold signScalar; split <;> simp)
  exact fun i => congrFun (ht (hz.trans (map_zero _).symm)) i

theorem d5_jacobian_corank_bound (t : DoubleExc 5 6 → K)
    (ht : ∀ α, MvPolynomial.eval t (ccdQuad K 5 6 α) = 0)
    (hr : Function.Injective (holeFlattening t)) :
    5 ≤ Module.finrank K (LinearMap.ker (ccdJacobian K 5 6 t)ᵀ.mulVecLin) ∧
    Module.finrank K (LinearMap.range (ccdJacobian K 5 6 t).mulVecLin) ≤ 70 := by
  let J := ccdJacobian K 5 6 t
  let v (ξ : Fin 5) (α : QuadExc 5 6) := MvPolynomial.eval t (syzCoeff K 6 ξ (RelEmbedding.refl _) α)
  have hv (ξ : Fin 5) : v ξ ∈ LinearMap.ker Jᵀ.mulVecLin := by
    apply funext
    intro e
    change ∑ α, J α e * v ξ α = 0
    simp_rw [mul_comm (J _ e)]
    exact syzygy_in_jacobian_left_kernel t ht ξ (RelEmbedding.refl _) e
  let w (ξ : Fin 5) : LinearMap.ker Jᵀ.mulVecLin := ⟨v ξ,hv ξ⟩
  have hw : LinearIndependent K w := LinearIndependent.of_comp (v := w) (LinearMap.ker Jᵀ.mulVecLin).subtype
    (syzygy_linearIndependent_of_fullHoleRank t hr)
  have hk : 5 ≤ Module.finrank K (LinearMap.ker Jᵀ.mulVecLin) := by simpa using hw.fintype_card_le_finrank
  refine ⟨hk, ?_⟩
  change J.rank ≤ 70
  have hn := Jᵀ.mulVecLin.finrank_range_add_finrank_ker
  change Jᵀ.rank + _ = _ at hn
  have hcard : Fintype.card (QuadExc 5 6) = 75 := by
    rw [Fintype.card_prod, card_quad4, card_quad4]; decide
  rw [Matrix.rank_transpose, Module.finrank_pi, hcard] at hn
  omega

/-- The three nonzero coordinates correspond to the oriented hole pairs
`(0,1), (2,3), (4,0)` and virtual pairs `(0,1), (0,2), (0,3)`, respectively. -/
def d5_v6_witnessAmplitude (K : Type*) [Field K] (e : DoubleExc 5 6) : K :=
  if e.2.val.1 = 0 then
    if (e.1 = mkPair 0 1 ∧ e.2.val.2 = 1) ∨ (e.1 = mkPair 2 3 ∧ e.2.val.2 = 2) then 1
    else if e.1 = mkPair 0 4 ∧ e.2.val.2 = 3 then -1 else 0
  else 0

/-- A common zero of the CCD quadrics with injective hole contraction over any field. -/
theorem d5_v6_fullHoleRank_witness (K : Type*) [Field K] :
    (∀ α, MvPolynomial.eval (d5_v6_witnessAmplitude K) (ccdQuad K 5 6 α) = 0) ∧
    Function.Injective (holeFlattening (d5_v6_witnessAmplitude K)) := by
  constructor
  · intro α
    simp only [ccdQuad, map_sum]
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    let V := quadEmb α.2
    have hpos : ∀ j : Fin 3, 0 < (secondPair j).val.1 := by decide
    have hp : V (secondPair b).val.1 ≠ 0 :=
      (lt_of_le_of_lt (Fin.zero_le (V 0)) (V.strictMono (hpos b))).ne'
    have hz (h : Pair 5) : d5_v6_witnessAmplitude K (h,pairMap V (secondPair b)) = 0 := by
      simp [d5_v6_witnessAmplitude, pairMap, hp]
    simp only [quadraticTerm, eval_signed, map_add, map_mul, MvPolynomial.eval_X]
    simp [← show V = quadEmb α.2 from rfl, hz, signed]
  · intro c c' hc
    let row : Fin 5 → Fin 5 × Pair 6 :=
      ![(1,mkPair 0 1), (0,mkPair 0 1), (3,mkPair 0 2), (2,mkPair 0 2), (0,mkPair 0 3)]
    funext i
    have h := congrFun hc (row i)
    change (∑ ξ, contractionEntry (d5_v6_witnessAmplitude K) ξ (row i).1 (row i).2 * c ξ) =
      (∑ ξ, contractionEntry (d5_v6_witnessAmplitude K) ξ (row i).1 (row i).2 * c' ξ) at h
    fin_cases i <;> simpa [row, Fin.sum_univ_succ, contractionEntry, orderedEdge, signed,
      d5_v6_witnessAmplitude, mkPair, Fin.isValue] using h

/-- A point of the five-hole, six-virtual CCD zero set has Jacobian corank at least five. -/
theorem d5_v6_corank_ge_five_witness (K : Type*) [Field K] :
    ∃ t : DoubleExc 5 6 → K, (∀ α, MvPolynomial.eval t (ccdQuad K 5 6 α) = 0) ∧
      5 ≤ Module.finrank K (LinearMap.ker (ccdJacobian K 5 6 t)ᵀ.mulVecLin) ∧
      Module.finrank K (LinearMap.range (ccdJacobian K 5 6 t).mulVecLin) ≤ 70 := by
  obtain ⟨hz, hr⟩ := d5_v6_fullHoleRank_witness K
  exact ⟨d5_v6_witnessAmplitude K, hz, d5_jacobian_corank_bound _ hz hr⟩

end Cliff

inductive CCDRegime
  /-- No quadruple excitations. -/
  | linear
  /-- Six nonlinear complete-intersection candidates up to particle-hole duality. -/
  | ci_candidate
  /-- The fixed-hole linear subspace exceeds the expected complete-intersection dimension. -/
  | hole_fixed_subspace_obstruction
  /-- A nonzero linear syzygy obstructs every ordering of the quadrics. -/
  | syzygy_non_regular
  deriving DecidableEq

/-- Classification after ordering the two orbital counts by particle-hole duality. -/
def InCCDRegime.{u} (d v : ℕ) : CCDRegime → Prop
  | .linear => min d v ≤ 3 ∧ ccdQuads d v = 0
  | .ci_candidate => (min d v = 4 ∧ 4 ≤ max d v ∧ max d v ≤ 8) ∨ (d = 5 ∧ v = 5)
  | .hole_fixed_subspace_obstruction => min d v = 4 ∧ 9 ≤ max d v ∧
      ccdVars d v - ccdQuads d v < holeFixedVars (min d v) (max d v) ∧
      ∀ (K : Type u) [Field K], ∃ L : Submodule K (DoubleExc (min d v) (max d v) → K),
        Module.finrank K L = holeFixedVars (min d v) (max d v) ∧
        ∀ t ∈ L, ∀ α, MvPolynomial.eval t (ccdQuad K (min d v) (max d v) α) = 0
  | .syzygy_non_regular => 5 ≤ min d v ∧ 6 ≤ max d v ∧
      (∀ (R : Type u) [CommRing R] [Nontrivial R]
        (e : Fin (ccdQuads (min d v) (max d v)) ≃ QuadExc (min d v) (max d v)),
        ¬ IsRegularSeq (fun i => ccdQuad R (min d v) (max d v) (e i))) ∧
      (6 ≤ min d v → ccdVars d v ≤ ccdQuads d v ∧ 1 ≤ ccdHextuples d v)

/-- Every orbital pair lies in exactly one of the four regimes. The candidate
regime records the six parameter pairs. The fixed-hole regime exhibits a
subspace of common zeros and gives its dimension. -/
theorem ccd_complete_classification (d v : ℕ) : ∃! r, InCCDRegime d v r := by
  have hc : ccdVars (min d v) (max d v) = ccdVars d v ∧
      ccdQuads (min d v) (max d v) = ccdQuads d v := by
    rcases le_total d v with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h, ccdVars, ccdQuads, mul_comm]
  have he : ∃ r, InCCDRegime d v r := by
    by_cases hl : min d v ≤ 3
    · refine ⟨.linear, hl, ?_⟩
      rw [← hc.2]
      simp [ccdQuads, Nat.choose_eq_zero_of_lt (show min d v < 4 by omega)]
    by_cases h₄ : min d v = 4
    · by_cases hb : max d v ≤ 8
      · exact ⟨.ci_candidate, Or.inl ⟨h₄, by omega, hb⟩⟩
      · refine ⟨.hole_fixed_subspace_obstruction, h₄, by omega, ?_, ?_⟩
        · rw [← hc.1, ← hc.2, h₄]
          exact (d4_holeFixed_obstruction_iff _ (by omega)).mpr (by omega)
        · rw [h₄]
          exact fun K _ => d4_holeFixed_subspace K _
    by_cases hb : 6 ≤ max d v
    · exact ⟨.syzygy_non_regular, by omega, hb,
        fun R _ _ e => d_ge_5_ccd_not_regularSeq R (by omega) hb e,
        fun h => d_ge_6_overflow (le_trans h (min_le_left ..)) (le_trans h (min_le_right ..))⟩
    · exact ⟨.ci_candidate, Or.inr ⟨by omega, by omega⟩⟩
  obtain ⟨r,hr⟩ := he
  refine ⟨r,hr,?_⟩
  intro q hq
  cases q <;> cases r <;> first | rfl | (
    simp only [InCCDRegime] at hq hr
    exfalso
    grind only)

end
end W4_CoupledCluster.CCResolventDegree
