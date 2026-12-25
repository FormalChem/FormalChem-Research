module

public import FormalChemResearch.CoupledCluster.Exterior.ExteriorSquare

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Matrix
namespace FormalChemResearch.CoupledCluster.Exterior.Lie
open Cartan Chart Certificates Reduction Orbit Invariants

noncomputable section
theorem sl8_decomp (X : Mat8 ℂ) :
    X = diagonal (fun a => X a a) +
      ∑ a : Fin 8, ∑ b : Fin 8, if a = b then 0 else X a b • Matrix.single a b 1 := by
  ext i j
  simp only [Matrix.add_apply, diagonal_apply, Matrix.sum_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    suffices (∑ a : Fin 8, ∑ b : Fin 8,
        (if a = b then (0 : Mat8 ℂ) else X a b • Matrix.single a b 1) i i) = 0 by
      rw [this, add_zero]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hab : a = b
    · simp [hab]
    · rw [ite_eq_right hab]
      simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      have hnot : ¬(a = i ∧ b = i) := fun ⟨h1, h2⟩ => hab (h1.trans h2.symm)
      simp [hnot]
  · rw [ite_eq_right hij, zero_add, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [hij]
      · intro b _ hbj
        by_cases hib : i = b
        · simp [hib]
        · rw [ite_eq_right hib]; simp [hbj]
      · simp
    · intro a _ hai
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hab : a = b
      · simp [hab]
      · rw [ite_eq_right hab]; simp [hai]
    · simp

theorem contractMatrix48_sl8InfAct_traceless (X : Mat8 ℂ) (hX : X.trace = 0) (α : Z412Alpha) :
    contractMatrix48 (sl8InfAct X α) =
      dWedge2 X * contractMatrix48 α + contractMatrix48 α * (dWedge2 X)ᵀ := by
  have hdiag_tr : ∑ a : Fin 8, X a a = 0 := by simpa [Matrix.trace, Matrix.diag] using hX
  let Φ : Mat8 ℂ →ₗ[ℂ] Matrix (Fin 28) (Fin 28) ℂ :=
    { toFun := fun A =>
        contractMatrix48 (sl8InfAct A α) -
          (dWedge2 A * contractMatrix48 α + contractMatrix48 α * (dWedge2 A)ᵀ)
      map_add' := fun A B => by
        have hd : dual4 (sl8InfAct A α + sl8InfAct B α) =
            dual4 (sl8InfAct A α) + dual4 (sl8InfAct B α) := by
          funext q; simp [dual4, mul_add]
        rw [sl8InfAct_add_left, contractMatrix48, hd, wedgeMatrix48_add, ← contractMatrix48,
          ← contractMatrix48, dWedge2_add, transpose_add, Matrix.add_mul, Matrix.mul_add]
        abel
      map_smul' := fun c A => by
        have hd : dual4 (c • sl8InfAct A α) = c • dual4 (sl8InfAct A α) := by
          funext q; simp [dual4, mul_left_comm]
        rw [sl8InfAct_smul_left, contractMatrix48, hd, wedgeMatrix48_smul, ← contractMatrix48,
          dWedge2_smul, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, ← smul_sub]
        rfl }
  suffices h0 : Φ X = 0 from sub_eq_zero.mp h0
  rw [sl8_decomp X, map_add,
    show Φ (diagonal fun a => X a a) = 0 from
      sub_eq_zero.mpr (contractMatrix48_sl8InfAct_diagonal (fun a => X a a) hdiag_tr α),
    zero_add, map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hab : a = b
  · rw [ite_eq_left hab, map_zero]
  · rw [ite_eq_right hab, map_smul,
      show Φ (Matrix.single a b 1) = 0 from
        sub_eq_zero.mpr (contractMatrix48_sl8InfAct_single a b hab α),
      smul_zero]

/-! ## Section 3: The 56×56 blocks, trace pairings, and Levi-Civita proof of `[g_1, g_1] = g_0` -/

def block56 (A B C D : Matrix (Fin 28) (Fin 28) ℂ) : Matrix (Fin 56) (Fin 56) ℂ :=
  (Matrix.fromBlocks A B C D).reindex finSumFinEquiv finSumFinEquiv

theorem block56_add (A1 B1 C1 D1 A2 B2 C2 D2 : Matrix (Fin 28) (Fin 28) ℂ) :
    block56 A1 B1 C1 D1 + block56 A2 B2 C2 D2 =
      block56 (A1 + A2) (B1 + B2) (C1 + C2) (D1 + D2) := by
  ext i j
  simp only [block56, Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    ← Matrix.fromBlocks_add]

theorem block56_sub (A1 B1 C1 D1 A2 B2 C2 D2 : Matrix (Fin 28) (Fin 28) ℂ) :
    block56 A1 B1 C1 D1 - block56 A2 B2 C2 D2 =
      block56 (A1 - A2) (B1 - B2) (C1 - C2) (D1 - D2) := by
  ext i j
  simp only [block56, Matrix.sub_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  cases (finSumFinEquiv (m := 28) (n := 28)).symm i <;>
    cases (finSumFinEquiv (m := 28) (n := 28)).symm j <;> simp

theorem block56_smul (c : ℂ) (A B C D : Matrix (Fin 28) (Fin 28) ℂ) :
    c • block56 A B C D = block56 (c • A) (c • B) (c • C) (c • D) := by
  ext i j
  simp only [block56, Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    ← Matrix.fromBlocks_smul]

theorem block56_zero : block56 0 0 0 0 = 0 := by
  simp [block56, Matrix.fromBlocks_zero]

theorem block56_one : block56 1 0 0 1 = 1 := by
  simp [block56, Matrix.fromBlocks_one]

theorem block56_mul (A1 B1 C1 D1 A2 B2 C2 D2 : Matrix (Fin 28) (Fin 28) ℂ) :
    block56 A1 B1 C1 D1 * block56 A2 B2 C2 D2 =
      block56 (A1 * A2 + B1 * C2) (A1 * B2 + B1 * D2)
              (C1 * A2 + D1 * C2) (C1 * B2 + D1 * D2) := by
  have h := (Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv).map_mul
    (Matrix.fromBlocks A1 B1 C1 D1) (Matrix.fromBlocks A2 B2 C2 D2)
  rw [Matrix.fromBlocks_multiply] at h
  exact h.symm

theorem block56_trace (A B C D : Matrix (Fin 28) (Fin 28) ℂ) :
    Matrix.trace (block56 A B C D) = Matrix.trace A + Matrix.trace D := by
  simp only [Matrix.trace, Matrix.diag, block56, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [Equiv.sum_comp finSumFinEquiv.symm (fun x => Matrix.fromBlocks A B C D x x),
    Fintype.sum_sum_type]
  simp

theorem block56_inj {A1 B1 C1 D1 A2 B2 C2 D2 : Matrix (Fin 28) (Fin 28) ℂ}
    (h : block56 A1 B1 C1 D1 = block56 A2 B2 C2 D2) :
    A1 = A2 ∧ B1 = B2 ∧ C1 = C2 ∧ D1 = D2 := by
  unfold block56 at h
  have hf : Matrix.fromBlocks A1 B1 C1 D1 = Matrix.fromBlocks A2 B2 C2 D2 :=
    (Matrix.reindex finSumFinEquiv finSumFinEquiv).injective h
  exact Matrix.fromBlocks_inj.mp hf

def phi0 (X : Mat8 ℂ) : Matrix (Fin 56) (Fin 56) ℂ :=
  block56 (dWedge2 X) 0 0 (-(dWedge2 X)ᵀ)

def phi1 (α : Z412Alpha) : Matrix (Fin 56) (Fin 56) ℂ :=
  block56 0 (contractMatrix48 α) (wedgeMatrix48 α) 0

def thetaMat : Matrix (Fin 56) (Fin 56) ℂ :=
  block56 1 0 0 (-1)

def theta (M : Matrix (Fin 56) (Fin 56) ℂ) : Matrix (Fin 56) (Fin 56) ℂ :=
  thetaMat * M * thetaMat

theorem phi0_add (X Y : Mat8 ℂ) : phi0 (X + Y) = phi0 X + phi0 Y := by
  simp only [phi0, dWedge2_add, transpose_add, neg_add_rev, block56_add, add_zero]
  congr 1; abel

theorem phi0_sub (X Y : Mat8 ℂ) : phi0 (X - Y) = phi0 X - phi0 Y := by
  simp only [phi0, dWedge2_sub, transpose_sub, neg_sub, block56_sub, sub_zero]
  congr 1; abel

theorem phi0_smul (c : ℂ) (X : Mat8 ℂ) : phi0 (c • X) = c • phi0 X := by
  simp [phi0, dWedge2_smul, block56_smul]

theorem phi0_zero : phi0 0 = 0 := by
  simp [phi0, dWedge2_zero, block56_zero]

theorem phi1_add (α β : Z412Alpha) : phi1 (α + β) = phi1 α + phi1 β := by
  have hc : contractMatrix48 (α + β) = contractMatrix48 α + contractMatrix48 β := by
    have hd : dual4 (α + β) = dual4 α + dual4 β := by funext q; simp [dual4, mul_add]
    rw [contractMatrix48, contractMatrix48, contractMatrix48, hd]; exact wedgeMatrix48_add _ _
  simp [phi1, hc, wedgeMatrix48_add, block56_add]

theorem phi1_sub (α β : Z412Alpha) : phi1 (α - β) = phi1 α - phi1 β := by
  have hc : contractMatrix48 (α - β) = contractMatrix48 α - contractMatrix48 β := by
    have hd : dual4 (α - β) = dual4 α - dual4 β := by funext q; simp [dual4, mul_sub]
    rw [contractMatrix48, contractMatrix48, contractMatrix48, hd]; exact wedgeMatrix48_sub _ _
  simp [phi1, hc, wedgeMatrix48_sub, block56_sub]

theorem phi1_smul (c : ℂ) (α : Z412Alpha) : phi1 (c • α) = c • phi1 α := by
  have hc : contractMatrix48 (c • α) = c • contractMatrix48 α := by
    have hd : dual4 (c • α) = c • dual4 α := by funext q; simp [dual4, mul_left_comm]
    rw [contractMatrix48, contractMatrix48, hd]; exact wedgeMatrix48_smul _ _
  simp [phi1, hc, wedgeMatrix48_smul, block56_smul]

theorem phi1_zero : phi1 0 = 0 := by
  have hc : contractMatrix48 (0 : Z412Alpha) = 0 := by
    have hd : dual4 (0 : Z412Alpha) = 0 := by funext q; simp [dual4]
    rw [contractMatrix48, hd]; exact wedgeMatrix48_zero
  simp [phi1, hc, wedgeMatrix48_zero, block56_zero]

theorem theta_phi0 (X : Mat8 ℂ) : theta (phi0 X) = phi0 X := by
  simp [theta, thetaMat, phi0, block56_mul]

theorem theta_phi1 (α : Z412Alpha) : theta (phi1 α) = -phi1 α := by
  rw [← neg_one_smul ℂ (phi1 α), phi1, block56_smul]
  simp [theta, thetaMat, block56_mul]

theorem theta_involutive (M : Matrix (Fin 56) (Fin 56) ℂ) : theta (theta M) = M := by
  have hsq : thetaMat * thetaMat = 1 := by simp [thetaMat, block56_mul, block56_one]
  calc
    theta (theta M) = (thetaMat * thetaMat) * M * (thetaMat * thetaMat) := by
      simp only [theta, Matrix.mul_assoc]
    _ = M := by rw [hsq, Matrix.one_mul, Matrix.mul_one]

theorem theta_mul (M N : Matrix (Fin 56) (Fin 56) ℂ) :
    theta (M * N) = theta M * theta N := by
  have hsq : thetaMat * thetaMat = 1 := by simp [thetaMat, block56_mul, block56_one]
  calc
    theta (M * N) = thetaMat * M * 1 * N * thetaMat := by
      simp only [theta, Matrix.mul_one, Matrix.mul_assoc]
    _ = thetaMat * M * (thetaMat * thetaMat) * N * thetaMat := by rw [hsq]
    _ = theta M * theta N := by simp only [theta, Matrix.mul_assoc]

theorem bracket_phi0_phi0 (X Y : Mat8 ℂ) :
    phi0 X * phi0 Y - phi0 Y * phi0 X = phi0 (X * Y - Y * X) := by
  simp only [phi0, block56_mul, block56_sub, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    sub_zero, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_zero]
  congr 1
  · exact (dWedge2_bracket X Y).symm
  · rw [dWedge2_bracket X Y, transpose_sub, transpose_mul, transpose_mul]
    abel

theorem bracket_phi0_phi1 (X : Mat8 ℂ) (hX : X.trace = 0) (α : Z412Alpha) :
    phi0 X * phi1 α - phi1 α * phi0 X = phi1 (sl8InfAct X α) := by
  simp only [phi0, phi1, block56_mul, block56_sub, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, sub_zero, Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add]
  congr 1
  · exact (contractMatrix48_sl8InfAct_traceless X hX α).symm
  · rw [wedgeMatrix48_sl8InfAct_traceless X hX α]
    noncomm_ring

theorem trace_phi0_phi0 (X Y : Mat8 ℂ) (hX : X.trace = 0) (hY : Y.trace = 0) :
    Matrix.trace (phi0 X * phi0 Y) = 12 * Matrix.trace (X * Y) := by
  simp only [phi0, block56_mul, block56_trace, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [← transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm (dWedge2 Y),
    dWedge2_trace_mul, hX, hY]
  ring

theorem trace_phi1_phi1 (α β : Z412Alpha) :
    Matrix.trace (phi1 α * phi1 β) = 12 * ∑ q : Fin 70, epsilon ℂ q * α q * β q.rev := by
  simp only [phi1, block56_mul, block56_trace, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [Matrix.trace_mul_comm (wedgeMatrix48 α) (contractMatrix48 β)]
  have hcw (x y : Z412Alpha) :
      Matrix.trace (contractMatrix48 x * wedgeMatrix48 y) =
        6 * ∑ q : Fin 70, epsilon ℂ q * x q * y q.rev := by
    rw [Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply]
    have hpair : (∑ p : Fin 28, ∑ q : Fin 28, contractMatrix48 x p q * wedgeMatrix48 y q p) =
        ∑ iu : Fin 70 × Fin 6,
          contractMatrix48 x (exteriorPair iu).1 (exteriorPair iu).2 *
          wedgeMatrix48 y (exteriorPair iu).2 (exteriorPair iu).1 := by
      symm
      rw [← Fintype.sum_prod_type']
      apply Fintype.sum_of_injective exteriorPair exteriorPair_injective
      · rintro ⟨p, q⟩ hnot
        have hw0 : wedgeCode p q = 0 := by
          by_contra hne
          obtain ⟨u, hu⟩ := wedgeCode_support p q hne
          exact hnot ⟨_, hu⟩
        rw [contractMatrix48, wedgeMatrix48_eq_bridgeWedge, bridgeWedge, of_apply, Certificates.coefficient,
          ite_eq_left hw0, zero_mul]
      · intro iu; rfl
    rw [hpair, Fintype.sum_prod_type]
    have hslot (q : Fin 70) (u : Fin 6) :
        contractMatrix48 x (bridgeSlot q u) (bridgeSlot q u.rev) *
        wedgeMatrix48 y (bridgeSlot q u.rev) (bridgeSlot q u) =
        epsilon ℂ q * x q * y q.rev := by
      have hw_slot (z : Z412Alpha) :
          wedgeMatrix48 z (bridgeSlot q u) (bridgeSlot q u.rev) =
            oriented u (epsilon ℂ q * z q.rev) := by
        obtain ⟨hn, hi, hs⟩ := wedgeCode_pair q u
        rw [wedgeMatrix48_eq_bridgeWedge]
        simp only [bridgeWedge, of_apply, Certificates.coefficient, ite_eq_right hn, hi, hs, epsilon, oriented]
        cases complementNegative q <;> by_cases h : u.val = 1 ∨ u.val = 4 <;> simp [h]
      have hsym : wedgeMatrix48 y (bridgeSlot q u.rev) (bridgeSlot q u) =
          wedgeMatrix48 y (bridgeSlot q u) (bridgeSlot q u.rev) :=
        congrFun (congrFun (wedge_symm y) (bridgeSlot q u)) (bridgeSlot q u.rev)
      rw [contractMatrix48, hsym, hw_slot (dual4 x), hw_slot y, dual4, Fin.rev_rev, epsilon_rev]
      have hsq := epsilon_sq (R := ℂ) q
      unfold oriented
      split_ifs <;> linear_combination (x q * y q.rev * epsilon ℂ q) * hsq
    simp only [exteriorPair, hslot, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    norm_num
  have hsym : (∑ q : Fin 70, epsilon ℂ q * β q * α q.rev) =
      ∑ q : Fin 70, epsilon ℂ q * α q * β q.rev := by
    rw [← Equiv.sum_comp (Function.Involutive.toPerm _ Fin.rev_involutive)]
    refine Finset.sum_congr rfl fun q _ => ?_
    change epsilon ℂ q.rev * β q.rev * α q.rev.rev = _
    rw [epsilon_rev, Fin.rev_rev]; ring
  rw [hcw α β, hcw β α, hsym]
  ring

theorem trace_phi0_phi1 (X : Mat8 ℂ) (α : Z412Alpha) :
    Matrix.trace (phi0 X * phi1 α) = 0 := by
  simp [phi0, phi1, block56_mul, block56_trace]

theorem trace_phi1_phi0 (α : Z412Alpha) (X : Mat8 ℂ) :
    Matrix.trace (phi1 α * phi0 X) = 0 := by
  rw [Matrix.trace_mul_comm, trace_phi0_phi1]

def tracelessSingle (a b : Fin 8) : Mat8 ℂ :=
  Matrix.single a b 1 - if a = b then (1 / 8 : ℂ) • 1 else 0

theorem tracelessSingle_trace (a b : Fin 8) : (tracelessSingle a b).trace = 0 := by
  unfold tracelessSingle
  by_cases h : a = b
  · subst h
    simp [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
  · simp [h]

def bracket11 (α β : Z412Alpha) : Mat8 ℂ :=
  .of fun a b =>
    ∑ q : Fin 70, epsilon ℂ q * sl8InfAct (tracelessSingle b a) α q * β q.rev

def hasDigit (q : Fin 70) (a : Fin 8) : Bool :=
  bridgeRowDigit q 0 == a || bridgeRowDigit q 1 == a ||
  bridgeRowDigit q 2 == a || bridgeRowDigit q 3 == a

theorem sl8InfAct_tracelessSingle_diag (a : Fin 8) (α : Z412Alpha) (q : Fin 70) :
    sl8InfAct (tracelessSingle a a) α q =
      (if hasDigit q a then (1 / 2 : ℂ) else -1 / 2) * α q := by
  have hts : tracelessSingle a a = diagonal (fun i => (if i = a then (1 : ℂ) else 0) - 1 / 8) := by
    ext i j
    simp only [tracelessSingle, ite_true, Matrix.sub_apply, Matrix.single_apply,
      Matrix.smul_apply, Matrix.one_apply, diagonal_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hij : i = j
    · subst hij; by_cases hia : i = a <;> simp [hia, Ne.symm]
    · have : ¬(a = i ∧ a = j) := fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)
      simp [hij, this]
  rw [hts, sl8InfAct_diagonal, Fin.sum_univ_four]
  have hdist : ∀ q : Fin 70,
      bridgeRowDigit q 0 ≠ bridgeRowDigit q 1 ∧ bridgeRowDigit q 0 ≠ bridgeRowDigit q 2 ∧
      bridgeRowDigit q 0 ≠ bridgeRowDigit q 3 ∧ bridgeRowDigit q 1 ≠ bridgeRowDigit q 2 ∧
      bridgeRowDigit q 1 ≠ bridgeRowDigit q 3 ∧ bridgeRowDigit q 2 ≠ bridgeRowDigit q 3 := by
    decide +kernel
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hdist q
  congr 1
  unfold hasDigit
  by_cases h0 : bridgeRowDigit q 0 = a
  · subst h0; simp [h01.symm, h02.symm, h03.symm]; ring
  · by_cases h1 : bridgeRowDigit q 1 = a
    · subst h1; simp [h01, h12.symm, h13.symm]; ring
    · by_cases h2 : bridgeRowDigit q 2 = a
      · subst h2; simp [h02, h12, h23.symm]; ring
      · by_cases h3 : bridgeRowDigit q 3 = a
        · subst h3; simp [h03, h13, h23]; ring
        · simp [h0, h1, h2, h3]; ring

def sum8Z (f : Fin 8 → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

theorem finset_sum8Z (f : Fin 8 → ℤ) : (∑ a : Fin 8, f a) = sum8Z f := by
  rw [Fin.sum_univ_eight]; rfl

def sum7Z (f : Fin 7 → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6

theorem finset_sum7Z (f : Fin 7 → ℤ) : (∑ i : Fin 7, f i) = sum7Z f := by
  rw [Fin.sum_univ_seven]; rfl

theorem bracket11_trace (α β : Z412Alpha) : (bracket11 α β).trace = 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag, bracket11, of_apply, sl8InfAct_tracelessSingle_diag]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun q _ => ?_
  have hcount : ∀ q : Fin 70,
      sum8Z (fun a => if hasDigit q a then (1 : ℤ) else -1) = 0 := by decide +kernel
  have hQ : (∑ a : Fin 8, if hasDigit q a then (1 / 2 : ℂ) else -1 / 2) = 0 := by
    have hZ : (∑ a : Fin 8, (if hasDigit q a then (1 : ℂ) else -1)) = 0 := by
      have h1 : (∑ a : Fin 8, if hasDigit q a then (1 : ℤ) else -1) = 0 := by
        rw [finset_sum8Z]; exact hcount q
      have := congrArg (Int.cast : ℤ → ℂ) h1
      simpa [apply_ite (Int.cast : ℤ → ℂ)] using this
    calc
      (∑ a : Fin 8, if hasDigit q a then (1 / 2 : ℂ) else -1 / 2)
        = (1 / 2 : ℂ) * ∑ a : Fin 8, (if hasDigit q a then (1 : ℂ) else -1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          cases hasDigit q a <;> simp [neg_div]
      _ = 0 := by rw [hZ, mul_zero]
  calc
    ∑ a : Fin 8, epsilon ℂ q * ((if hasDigit q a then (1 / 2 : ℂ) else -1 / 2) * α q) * β q.rev
      = (∑ a : Fin 8, if hasDigit q a then (1 / 2 : ℂ) else -1 / 2) *
          (epsilon ℂ q * α q * β q.rev) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
    _ = 0 := by rw [hQ, zero_mul]

/-- Exact trace-extraction formula for `bracket11 α β` in terms of
`M = contractMatrix48 α * wedgeMatrix48 β - contractMatrix48 β * wedgeMatrix48 α`:
`6 * bracket11 α β a b = tr_28 (dWedge2 (tracelessSingle b a) * M)`. -/
theorem six_mul_bracket11_eq_trace (α β : Z412Alpha) (a b : Fin 8) :
    6 * bracket11 α β a b =
      Matrix.trace (dWedge2 (tracelessSingle b a) *
        (contractMatrix48 α * wedgeMatrix48 β - contractMatrix48 β * wedgeMatrix48 α)) := by
  have hcyc_gen (A B C : Matrix (Fin 56) (Fin 56) ℂ) :
      Matrix.trace (A * (B * C - C * B)) = Matrix.trace ((A * B - B * A) * C) := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.sub_mul, Matrix.trace_sub,
      Matrix.mul_assoc, Matrix.mul_assoc]
    apply congrArg (fun t : ℂ => Matrix.trace (A * (B * C)) - t)
    rw [Matrix.trace_mul_comm A (C * B), Matrix.mul_assoc,
      Matrix.trace_mul_comm C (B * A), Matrix.mul_assoc]
  have h2_gen (D M : Matrix (Fin 28) (Fin 28) ℂ) :
      Matrix.trace (block56 D 0 0 (-Dᵀ) * block56 M 0 0 (-Mᵀ)) = 2 * Matrix.trace (D * M) := by
    rw [block56_mul, block56_trace]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg, ← transpose_mul, Matrix.trace_transpose]
    rw [Matrix.trace_mul_comm M D, two_mul]
  have hcomm_gen (C1 W1 C2 W2 : Matrix (Fin 28) (Fin 28) ℂ)
      (hC1 : C1ᵀ = C1) (hW1 : W1ᵀ = W1) (hC2 : C2ᵀ = C2) (hW2 : W2ᵀ = W2) :
      block56 0 C1 W1 0 * block56 0 C2 W2 0 - block56 0 C2 W2 0 * block56 0 C1 W1 0 =
        block56 (C1 * W2 - C2 * W1) 0 0 (-(C1 * W2 - C2 * W1)ᵀ) := by
    rw [block56_mul, block56_mul, block56_sub]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, sub_zero,
      transpose_sub, transpose_mul, hC1, hW1, hC2, hW2, neg_sub]
  have h1 : Matrix.trace (phi0 (tracelessSingle b a) * (phi1 α * phi1 β - phi1 β * phi1 α)) =
      12 * bracket11 α β a b := by
    rw [hcyc_gen, bracket_phi0_phi1 _ (tracelessSingle_trace b a) α, trace_phi1_phi1,
      bracket11, Matrix.of_apply]
  have h2 : Matrix.trace (phi0 (tracelessSingle b a) * (phi1 α * phi1 β - phi1 β * phi1 α)) =
      2 * Matrix.trace (dWedge2 (tracelessSingle b a) *
        (contractMatrix48 α * wedgeMatrix48 β - contractMatrix48 β * wedgeMatrix48 α)) := by
    have hcs (x : Z412Alpha) : (contractMatrix48 x)ᵀ = contractMatrix48 x := wedge_symm (dual4 x)
    rw [phi0, phi1, phi1, hcomm_gen _ _ _ _ (hcs α) (wedge_symm α) (hcs β) (wedge_symm β), h2_gen]
  have h12 := h2.symm.trans h1
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  rw [← mul_assoc, show (2 : ℂ) * 6 = 12 by norm_num]
  exact h12.symm

/-! ### Fast Levi-Civita proof of `dWedge2_bracket11` (zero large `decide +kernel` tables!) -/

def pairIdx28 (i j : Fin 8) : Fin 28 :=
  Fin.ofNat 28 (i.val * (15 - i.val) / 2 + (j.val - i.val - 1))

theorem lo_hi_pairIdx28 : ∀ i j : Fin 8, i < j →
    lo (pairIdx28 i j) = i ∧ hi (pairIdx28 i j) = j := by decide +kernel

theorem pairIdx28_lo_hi : ∀ p : Fin 28, pairIdx28 (lo p) (hi p) = p := by decide +kernel

/-- Completely alternating 4-form `W4 α a b c d` extending `wedgeMatrix48 α`. -/
def W4 (α : Z412Alpha) (a b c d : Fin 8) : ℂ :=
  let s1 : ℂ := if a < b then 1 else if b < a then -1 else 0
  let s2 : ℂ := if c < d then 1 else if d < c then -1 else 0
  let p := if a < b then pairIdx28 a b else pairIdx28 b a
  let q := if c < d then pairIdx28 c d else pairIdx28 d c
  s1 * s2 * wedgeMatrix48 α p q

def C4 (α : Z412Alpha) (a b c d : Fin 8) : ℂ := W4 (dual4 α) a b c d

theorem W4_pair (α : Z412Alpha) (p q : Fin 28) :
    W4 α (lo p) (hi p) (lo q) (hi q) = wedgeMatrix48 α p q := by
  simp [W4, lo_lt_hi p, lo_lt_hi q, pairIdx28_lo_hi]

theorem C4_pair (α : Z412Alpha) (p q : Fin 28) :
    C4 α (lo p) (hi p) (lo q) (hi q) = contractMatrix48 α p q :=
  W4_pair (dual4 α) p q

theorem W4_swap12 (α : Z412Alpha) (a b c d : Fin 8) :
    W4 α b a c d = -W4 α a b c d := by
  dsimp only [W4]
  rcases lt_trichotomy a b with h | rfl | h
  · simp only [h, h.not_gt, ite_true, ite_false]; ring
  · simp
  · simp only [h, h.not_gt, ite_true, ite_false]; ring

theorem W4_swap34 (α : Z412Alpha) (a b c d : Fin 8) :
    W4 α a b d c = -W4 α a b c d := by
  dsimp only [W4]
  rcases lt_trichotomy c d with h | rfl | h
  · simp only [h, h.not_gt, ite_true, ite_false]; ring
  · simp
  · simp only [h, h.not_gt, ite_true, ite_false]; ring

theorem W4_swap_pairs (α : Z412Alpha) (a b c d : Fin 8) :
    W4 α c d a b = W4 α a b c d := by
  dsimp only [W4]
  have hsym := congrFun (congrFun (wedge_symm α)
    (if c < d then pairIdx28 c d else pairIdx28 d c))
    (if a < b then pairIdx28 a b else pairIdx28 b a)
  dsimp only [transpose_apply] at hsym
  rw [hsym]; ring

theorem W4_swap23 (α : Z412Alpha) (a b c d : Fin 8) :
    W4 α a c b d = -W4 α a b c d := by
  -- Use `wedge_pair_sum` on `Pi.single p 1` / `form_middle` directly from `wedgeCode`!
  have hquad (q : Fin 70) :
      let e (u v : Fin 8) (s : Fin 28) : ℂ :=
        (if lo s = u ∧ hi s = v then 1 else 0) - (if lo s = v ∧ hi s = u then 1 else 0)
      (∑ u : Fin 6, oriented u (e a b (bridgeSlot q u) * e c d (bridgeSlot q u.rev))) =
        -(∑ u : Fin 6, oriented u (e a c (bridgeSlot q u) * e b d (bridgeSlot q u.rev))) := by
    intro e
    have h6 (f : Fin 6 → Fin 6 → ℂ) :
        (∑ u : Fin 6, oriented u (f u u.rev)) =
          f 0 5 - f 1 4 + f 2 3 + f 3 2 - f 4 1 + f 5 0 := by
      rw [show (∑ u : Fin 6, oriented u (f u u.rev)) = f 0 5 + (-f 1 4 + (f 2 3 + (f 3 2 +
          (-f 4 1 + (f 5 0 + 0))))) from by
        simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]; rfl]
      ring
    have hslots : ∀ q : Fin 70,
        lo (bridgeSlot q 0) = bridgeRowDigit q 0 ∧ hi (bridgeSlot q 0) = bridgeRowDigit q 1 ∧
        lo (bridgeSlot q 1) = bridgeRowDigit q 0 ∧ hi (bridgeSlot q 1) = bridgeRowDigit q 2 ∧
        lo (bridgeSlot q 2) = bridgeRowDigit q 0 ∧ hi (bridgeSlot q 2) = bridgeRowDigit q 3 ∧
        lo (bridgeSlot q 3) = bridgeRowDigit q 1 ∧ hi (bridgeSlot q 3) = bridgeRowDigit q 2 ∧
        lo (bridgeSlot q 4) = bridgeRowDigit q 1 ∧ hi (bridgeSlot q 4) = bridgeRowDigit q 3 ∧
        lo (bridgeSlot q 5) = bridgeRowDigit q 2 ∧ hi (bridgeSlot q 5) = bridgeRowDigit q 3 := by
      decide +kernel
    have he (x y : Fin 8) (s : Fin 28) :
        e x y s = (1 : Mat8 ℂ) (lo s) x * (1 : Mat8 ℂ) (hi s) y -
                  (1 : Mat8 ℂ) (lo s) y * (1 : Mat8 ℂ) (hi s) x := by
      simp only [e, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_and]
      congr 1 <;> (by_cases h1 : lo s = x <;> by_cases h2 : hi s = y <;>
        by_cases h3 : lo s = y <;> by_cases h4 : hi s = x <;> simp [h1, h2, h3, h4, eq_comm])
    obtain ⟨h0l, h0h, h1l, h1h, h2l, h2h, h3l, h3h, h4l, h4h, h5l, h5h⟩ := hslots q
    rw [h6 (fun u v => e a b (bridgeSlot q u) * e c d (bridgeSlot q v)),
        h6 (fun u v => e a c (bridgeSlot q u) * e b d (bridgeSlot q v))]
    rw [he a b (bridgeSlot q 0), he c d (bridgeSlot q 5),
        he a b (bridgeSlot q 1), he c d (bridgeSlot q 4),
        he a b (bridgeSlot q 2), he c d (bridgeSlot q 3),
        he a b (bridgeSlot q 3), he c d (bridgeSlot q 2),
        he a b (bridgeSlot q 4), he c d (bridgeSlot q 1),
        he a b (bridgeSlot q 5), he c d (bridgeSlot q 0),
        he a c (bridgeSlot q 0), he b d (bridgeSlot q 5),
        he a c (bridgeSlot q 1), he b d (bridgeSlot q 4),
        he a c (bridgeSlot q 2), he b d (bridgeSlot q 3),
        he a c (bridgeSlot q 3), he b d (bridgeSlot q 2),
        he a c (bridgeSlot q 4), he b d (bridgeSlot q 1),
        he a c (bridgeSlot q 5), he b d (bridgeSlot q 0),
        h0l, h0h, h1l, h1h, h2l, h2h, h3l, h3h, h4l, h4h, h5l, h5h]
    ring
  have hW4_dot (x y z w : Fin 8) :
      let e (u v : Fin 8) (s : Fin 28) : ℂ :=
        (if lo s = u ∧ hi s = v then 1 else 0) - (if lo s = v ∧ hi s = u then 1 else 0)
      W4 α x y z w = dotProduct (e x y) (wedgeMatrix48 α *ᵥ e z w) := by
    intro e
    have he_single (u v : Fin 8) :
        e u v = (if u < v then (1 : ℂ) else if v < u then -1 else 0) •
          Pi.single (if u < v then pairIdx28 u v else pairIdx28 v u) 1 := by
      funext s
      simp only [e, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      rcases lt_trichotomy u v with h | rfl | h
      · have hne : ¬(lo s = v ∧ hi s = u) := fun ⟨h1, h2⟩ =>
          not_lt.mpr (le_of_lt h) (h1 ▸ h2 ▸ lo_lt_hi s)
        have hiff : (lo s = u ∧ hi s = v) ↔ s = pairIdx28 u v := by
          constructor
          · rintro ⟨rfl, rfl⟩; exact (pairIdx28_lo_hi s).symm
          · rintro rfl; exact lo_hi_pairIdx28 u v h
        simp [h, hne, hiff]
      · have hne : ¬(lo s = u ∧ hi s = u) := fun ⟨h1, h2⟩ => lo_ne_hi s (h1.trans h2.symm)
        simp [hne]
      · have hne : ¬(lo s = u ∧ hi s = v) := fun ⟨h1, h2⟩ =>
          not_lt.mpr (le_of_lt h) (h1 ▸ h2 ▸ lo_lt_hi s)
        have hiff : (lo s = v ∧ hi s = u) ↔ s = pairIdx28 v u := by
          constructor
          · rintro ⟨rfl, rfl⟩; exact (pairIdx28_lo_hi s).symm
          · rintro rfl; exact lo_hi_pairIdx28 v u h
        simp only [h, h.not_gt, hne, hiff, ite_true, ite_false, zero_sub]
        split_ifs <;> ring
    rw [he_single x y, he_single z w, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      Matrix.mulVec_single_one, single_dotProduct, one_mul, smul_eq_mul, smul_eq_mul, W4]
    simp only [Matrix.col_apply]
    ring
  rw [hW4_dot a c b d, hW4_dot a b c d, wedge_pair_sum, wedge_pair_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_neg, hquad q, neg_neg]


end
end FormalChemResearch.CoupledCluster.Exterior.Lie
