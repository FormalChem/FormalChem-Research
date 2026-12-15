import Conjectures.CoupledCluster.Stage10Closure.Prerequisites.CCZ412CompleteIntersection

/-! # Coordinates and affine dimensions of Z(4,12) -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open scoped Matrix
open MvPolynomial Matrix
open W4_CoupledCluster.CCResolventDegree W4_CoupledCluster.CCGlobalCIAndExcess
open W4_CoupledCluster.CCInfiniteFamiliesAndPfaffian
open W4_CoupledCluster.CCZ412NilpotentOrbits
open W4_CoupledCluster.CCZ412NilpotentOrbits.Certificates
open W4_CoupledCluster.CCZ412CompleteIntersection

namespace W4_CoupledCluster.CCZ412CoordBridge

noncomputable section

/-! ## Lexicographic indices

Each row records an increasing four-tuple in four three-bit fields, least
significant first. The second table gives its six two-subsets in the same
order, using five bits per index. Both tables are checked below against the
ordered embeddings and the excitation factors. -/

def bridgeRowDigit (i : Fin 70) (j : Fin 4) : Fin 8 :=
  Fin.ofNat 8 ((0xfacfabfa3f63d63faafa2f62d62f9af5ad5af1ad1ab1afa9fa1f61d61f99f59d59f19d19b19f91f51d51f11d11b11ed1cd1ad18d1fa8fa0f60d60f98f58d58f18d18b18f90f50d50f10d10b10ed0cd0ad08d0f88f48d48f08d08b08ec8cc8ac88c8e88c88a88888688 >>> (3 * (4 * i.val + j.val))) % 8)

def rowEmbedding (i : Fin 70) : Fin 4 ↪o Fin 8 :=
  OrderEmbedding.ofStrictMono (bridgeRowDigit i) (by
    have h : ∀ i : Fin 70, ∀ j k : Fin 4, j < k → bridgeRowDigit i j < bridgeRowDigit i k := by
      decide +kernel
    exact fun _ _ hlt => h i _ _ hlt)

def orderedQuad {n : ℕ} (e : Fin 4 ↪o Fin n) : Quad4 n :=
  ⟨Finset.univ.map e.toEmbedding, by simp⟩

theorem orderedQuad_order {n : ℕ} (e : Fin 4 ↪o Fin n) :
    (orderedQuad e).val.orderEmbOfFin (orderedQuad e).property = e :=
  (Finset.orderEmbOfFin_unique' _ (fun j => Finset.mem_map.mpr
    ⟨j, Finset.mem_univ _, rfl⟩)).symm

def z412RowEquiv : Fin 70 ≃ QuadExc 4 8 :=
  Equiv.ofBijective (fun i => (orderedQuad (RelEmbedding.refl _), orderedQuad (rowEmbedding i))) (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · intro i j h
      have hs : ∀ a b : Fin 70, (∀ k, bridgeRowDigit a k = bridgeRowDigit b k) → a = b := by decide +kernel
      apply hs
      have he := congrArg (fun q : QuadExc 4 8 => q.2.val.orderEmbOfFin q.2.property) h
      dsimp only at he
      rw [orderedQuad_order, orderedQuad_order] at he
      exact fun k => DFunLike.congr_fun he k
    · rw [Fintype.card_fin, card_quadExc]
      decide)

def bridgePairOrdinal {n : ℕ} (p : Pair n) : ℕ :=
  let i := p.val.1.val
  i * (2*n - 1 - i) / 2 + (p.val.2.val - i - 1)

def z412ColEquiv : DoubleExc 4 8 ≃ Fin 168 :=
  Equiv.ofBijective (fun e => Fin.ofNat 168 (excIndex e)) (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · have h₁ : ∀ a b : Pair 4, bridgePairOrdinal a = bridgePairOrdinal b → a = b := by decide +kernel
      have h₂ : ∀ a b : Pair 8, bridgePairOrdinal a = bridgePairOrdinal b → a = b := by decide +kernel
      have hd : ∀ e : DoubleExc 4 8,
          let j := Fin.ofNat 168 (excIndex e)
          (j.val / 28, j.val % 28) = (bridgePairOrdinal e.1, bridgePairOrdinal e.2) := by
        decide +kernel
      intro a b h
      have he := (hd a).symm.trans ((congrArg (fun j : Fin 168 => (j.val / 28, j.val % 28)) h).trans
        (hd b))
      exact Prod.ext (h₁ _ _ (congrArg Prod.fst he)) (h₂ _ _ (congrArg Prod.snd he))
    · rw [Fintype.card_fin, card_doubleExc]
      decide)

def pairNumber (i : Fin 70) (u : Fin 6) : ℕ :=
  (0xdeb38bdb7acd693de2f5a4b58b5672cded49cb7acc60fde2f183b58b45eecded07bb75a460dd56717b7349c1edc5651736f4941cdb4e4f7377acb16ade2ec5a758b3149cdecb52775a3168d566c523349ad48c564c4a2f492d28b4e4a4a37183167d45ec51f307ad47c45cc49ef072d27b3dca49eb16b107a41ab41e6f6a907939a941f7ac98a4de2e628f58b1883cdec520f75a18a2d566620b3499482c564618af491462b4e4418b71818a1d45e62073079481c45c6186f071461b3dc4186b169841a41a51066f69041939a31076c598a0d31462032b51480c3126182eb49460b2924182ac41840a2d051026a41040925031022c3982082ce5081ea39020724e3081a838820 >>> (5 * (6 * i.val + u.val))) % 32

theorem pairNumber_lt : ∀ i u, pairNumber i u < 28 := by decide +kernel

def bridgeSlot (i : Fin 70) (u : Fin 6) : Fin 28 :=
  ⟨pairNumber i u, pairNumber_lt i u⟩

def blockIndex (a : Fin 3) (p : Fin 28) : Fin 168 :=
  ⟨28 * a.val + p.val, by omega⟩

def dualIndex (a : Fin 3) (p : Fin 28) : Fin 168 :=
  ⟨28 * (a.val + 3) + p.val, by omega⟩

def swapBlock (j : Fin 168) : Fin 168 :=
  if h : 84 ≤ j.val ∧ j.val < 112 then ⟨j.val + 56, by omega⟩
  else if h : 140 ≤ j.val then ⟨j.val - 56, by omega⟩ else j

theorem swapBlock_involutive : Function.Involutive swapBlock := by
  unfold Function.Involutive
  decide +kernel

def negativeBlock (j : Fin 168) : Bool := decide (112 ≤ j.val ∧ j.val < 140)

theorem negativeBlock_swap (j : Fin 168) : negativeBlock (swapBlock j) = negativeBlock j := by
  revert j
  decide +kernel

def blockSign (R : Type*) [CommRing R] (j : Fin 168) : R :=
  if negativeBlock j then -1 else 1

def z412CoordBridge (R : Type*) [CommRing R] : (Fin 168 → R) ≃ₗ[R] (Fin 168 → R) :=
  LinearEquiv.ofInvolutive (show (Fin 168 → R) →ₗ[R] (Fin 168 → R) from
    { toFun := fun x j => blockSign R j * x (swapBlock j)
      map_add' := fun x y => by ext; simp [mul_add]
      map_smul' := fun a x => by ext; simp [mul_left_comm] }) (by
      intro x
      funext j
      change blockSign R j * (blockSign R (swapBlock j) * x (swapBlock (swapBlock j))) = x j
      rw [swapBlock_involutive j]
      unfold blockSign
      rw [negativeBlock_swap]
      split <;> simp)

theorem z412CoordBridge_apply {R : Type*} [CommRing R] (x : Fin 168 → R) (j : Fin 168) :
    z412CoordBridge R x j = blockSign R j * x (swapBlock j) := rfl

theorem z412CoordBridge_involutive (R : Type*) [CommRing R] :
    Function.Involutive (z412CoordBridge R) := (z412CoordBridge R).left_inv

def signedColEquiv : DoubleExc 4 8 ≃ Fin 168 :=
  z412ColEquiv.trans (Function.Involutive.toPerm _ swapBlock_involutive)

def ccdCoordinates (R : Type*) [CommRing R] : (Fin 168 → R) ≃ₗ[R] (DoubleExc 4 8 → R) :=
  (z412CoordBridge R).trans (LinearEquiv.funCongrLeft R R z412ColEquiv)

/-- Coordinates of the two amplitudes in each of the eighteen products. -/
theorem factor_coordinates : ∀ (i : Fin 70) (a b : Fin 3) (c : Bool),
    let e := quadFactors (d := 4) (RelEmbedding.refl _) (rowEmbedding i) a b c
    let u := if c then (b.castLE (by decide : 3 ≤ 6)).rev else b.castLE (by decide : 3 ≤ 6)
    signedColEquiv e.1 = blockIndex a (bridgeSlot i u) ∧
    signedColEquiv e.2 = dualIndex a (bridgeSlot i u.rev) ∧
    negativeBlock (z412ColEquiv e.1) = false ∧
    negativeBlock (z412ColEquiv e.2) = decide (a = 1) := by
  decide +kernel

/-! ## Quadrics and signed substitution -/

def oriented {R : Type*} [Neg R] (u : Fin 6) (x : R) : R :=
  if u.val = 1 ∨ u.val = 4 then -x else x

def term412 {R : Type*} [CommRing R] (x : ℕ → R) (i : Fin 70) (a : Fin 3) (u : Fin 6) : R :=
  oriented u (x (blockIndex a (bridgeSlot i u)).val * x (dualIndex a (bridgeSlot i u.rev)).val)

def bridgeQuadrics {R : Type*} [CommRing R] (x : ℕ → R) (i : Fin 70) : R :=
  ∑ a, ∑ u, term412 x i a u

theorem z412Quadrics_eq_bridgeQuadrics {R : Type*} [CommRing R] (x : ℕ → R) (i : Fin 70) :
    z412Quadrics x i = bridgeQuadrics x i := by
  let f (a : Fin 3) := 0 + term412 x i a 0 + term412 x i a 1 + term412 x i a 2 +
    term412 x i a 3 + term412 x i a 4 + term412 x i a 5
  change 0 + f 0 + f 1 + f 2 = _
  simp only [bridgeQuadrics, Fin.sum_univ_three, Fin.sum_univ_six, f, zero_add]

theorem z412Relation_eq_bridgeQuadrics (R : Type*) [CommRing R] (i : Fin 70) :
    z412Relation R i = bridgeQuadrics (fun j => X (Fin.ofNat 168 j)) i :=
  z412Quadrics_eq_bridgeQuadrics _ i

def pairedTerm {S : Type*} [AddCommGroup S] (a b : Fin 3) (t : Bool → S) : S :=
  if decide (a = 1) ^^ decide (b = 1) then -(t false + t true) else t false + t true

theorem quadSum_row {S : Type*} [AddCommGroup S] (i : Fin 70)
    (f : DoubleExc 4 8 → DoubleExc 4 8 → S) :
    quadSum (z412RowEquiv i) f = ∑ a, ∑ b, pairedTerm a b (fun c =>
      let e := quadFactors (d := 4) (RelEmbedding.refl _) (rowEmbedding i) a b c
      f e.1 e.2) := by
  let H : Fin 4 ↪o Fin 4 := RelEmbedding.refl _
  let V := rowEmbedding i
  change quadSumOn ((orderedQuad H).val.orderEmbOfFin (orderedQuad H).property)
    ((orderedQuad V).val.orderEmbOfFin (orderedQuad V).property) f = _
  rw [orderedQuad_order, orderedQuad_order]
  simp only [Fin.sum_univ_three]
  rfl

theorem ccdCoordinates_apply {R : Type*} [CommRing R] (x : Fin 168 → R) (e : DoubleExc 4 8) :
    ccdCoordinates R x e = blockSign R (z412ColEquiv e) * x (signedColEquiv e) := rfl

theorem factor_product {S : Type*} [CommRing S] (x : ℕ → S) (i : Fin 70) (a b : Fin 3)
    (c : Bool) :
    let e := quadFactors (d := 4) (RelEmbedding.refl _) (rowEmbedding i) a b c
    let t := ccdCoordinates S (fun j => x j.val)
    let u := if c then (b.castLE (by decide : 3 ≤ 6)).rev else b.castLE (by decide : 3 ≤ 6)
    t e.1 * t e.2 = (if a = 1 then -1 else 1) *
      (x (blockIndex a (bridgeSlot i u)).val * x (dualIndex a (bridgeSlot i u.rev)).val) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := factor_coordinates i a b c
  simp only [ccdCoordinates_apply, blockSign, h₁, h₂, h₃, h₄, Bool.false_eq_true,
    ite_false, one_mul, decide_eq_true_eq, mul_left_comm]

theorem paired_product {S : Type*} [CommRing S] (x : ℕ → S) (i : Fin 70) (a b : Fin 3) :
    pairedTerm a b (fun c =>
      let e := quadFactors (d := 4) (RelEmbedding.refl _) (rowEmbedding i) a b c
      let t := ccdCoordinates S (fun j => x j.val)
      t e.1 * t e.2) =
    term412 x i a (b.castLE (by decide)) + term412 x i a (b.castLE (by decide : 3 ≤ 6)).rev := by
  simp only [factor_product]
  have h (t : Fin 6 → S) :
      pairedTerm a b (fun c => (if a = 1 then -1 else 1) *
        t (if c then (b.castLE (by decide : 3 ≤ 6)).rev else b.castLE (by decide : 3 ≤ 6))) =
      oriented (b.castLE (by decide)) (t (b.castLE (by decide))) +
        oriented (b.castLE (by decide : 3 ≤ 6)).rev (t (b.castLE (by decide : 3 ≤ 6)).rev) := by
    fin_cases a <;> fin_cases b <;> norm_num [pairedTerm, oriented, Fin.rev, Fin.castLE,
      Fin.isValue, neg_add_rev, add_comm]
  exact h (fun u => x (blockIndex a (bridgeSlot i u)).val * x (dualIndex a (bridgeSlot i u.rev)).val)

theorem z412Quadrics_aeval (R : Type*) [CommRing R] {S : Type*} [CommRing S] [Algebra R S]
    (x : ℕ → S) (i : Fin 70) :
    z412Quadrics x i =
      aeval (ccdCoordinates S (fun j => x j.val)) (ccdQuad R 4 8 (z412RowEquiv i)) := by
  rw [z412Quadrics_eq_bridgeQuadrics, bridgeQuadrics, ccdQuad_eq_quadSum, quadSum_row, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  have hm (b : Fin 3) (t : Bool → MvPolynomial (DoubleExc 4 8) R) :
      aeval (ccdCoordinates S (fun j => x j.val)) (pairedTerm a b t) =
      pairedTerm a b (fun c => aeval (ccdCoordinates S (fun j => x j.val)) (t c)) := by
    unfold pairedTerm
    split <;> simp
  simp only [hm, map_mul, aeval_X, paired_product]
  have h (t : Fin 6 → S) :
      ∑ u, t u = ∑ b : Fin 3, (t (b.castLE (by decide)) + t (b.castLE (by decide : 3 ≤ 6)).rev) := by
    rw [Fin.sum_univ_six, Fin.sum_univ_three]
    change _ = (t 0 + t 5) + (t 1 + t 4) + (t 2 + t 3)
    abel
  exact h (term412 x i a)

theorem z412Quadrics_eq_ccdQuad {R : Type*} [CommRing R] (x : ℕ → R) (i : Fin 70) :
    z412Quadrics x i =
      eval (ccdCoordinates R (fun j => x j.val)) (ccdQuad R 4 8 (z412RowEquiv i)) := by
  rw [z412Quadrics_aeval R x, aeval_eq_eval]

theorem z412Relation_eq_ccdQuad_aeval (R : Type*) [CommRing R] (i : Fin 70) :
    z412Relation R i =
      aeval (ccdCoordinates (MvPolynomial (Fin 168) R) X) (ccdQuad R 4 8 (z412RowEquiv i)) := by
  unfold z412Relation
  rw [z412Quadrics_aeval R]
  simp

theorem z412Substitution_involutive (R : Type*) [CommRing R] :
    let F := aeval (R := R) (z412CoordBridge (MvPolynomial (Fin 168) R) X)
    F.comp F = AlgHom.id R _ := by
  dsimp only
  ext j
  simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, z412CoordBridge_apply, map_mul,
    blockSign, negativeBlock_swap, swapBlock_involutive j]
  split <;> simp

def z412AlgebraBridge (R : Type*) [CommRing R] :
    MvPolynomial (Fin 168) R ≃ₐ[R] MvPolynomial (Fin 168) R :=
  AlgEquiv.ofAlgHom _ _ (z412Substitution_involutive R) (z412Substitution_involutive R)

theorem z412Relation_eq_signed_rename (R : Type*) [CommRing R] (i : Fin 70) :
    z412Relation R i =
    z412AlgebraBridge R (rename z412ColEquiv (ccdQuad R 4 8 (z412RowEquiv i))) := by
  have h : (z412AlgebraBridge R).toAlgHom.comp (rename z412ColEquiv) =
      aeval (R := R) (ccdCoordinates (MvPolynomial (Fin 168) R) X) := by
    ext e : 1
    rw [AlgHom.comp_apply, rename_X, aeval_X]
    exact aeval_X (R := R) (z412CoordBridge (MvPolynomial (Fin 168) R) X) (z412ColEquiv e)
  rw [z412Relation_eq_ccdQuad_aeval, ← h]
  rfl

/-- Differentiate the independently indexed products before evaluation. -/
def bridgeJacobian {R : Type*} [CommRing R] (x : ℕ → R) : Matrix (Fin 70) (Fin 168) R :=
  .of fun i j => ∑ a : Fin 3, ∑ u : Fin 6,
    let l := (blockIndex a (bridgeSlot i u)).val
    let r := (dualIndex a (bridgeSlot i u.rev)).val
    oriented u ((if l = j.val then 1 else 0) * x r + x l * (if r = j.val then 1 else 0))

theorem z412Jacobian_eq_bridgeJacobian {R : Type*} [CommRing R] (x : ℕ → R) :
    z412Jacobian x = bridgeJacobian x := by
  ext i j
  rw [← z412Jacobian_pderiv, z412Quadrics_eq_bridgeQuadrics]
  have hd (k : ℕ) : eval x (pderiv j.val (X k)) = if k = j.val then 1 else 0 := by
    by_cases h : k = j.val
    · simp [h]
    · rw [pderiv_X_of_ne h, map_zero, ite_eq_right h]
  simp only [bridgeQuadrics, term412, bridgeJacobian, Matrix.of_apply, oriented,
    map_sum, apply_ite (pderiv j.val), apply_ite (eval x), map_neg, pderiv_mul,
    map_add, map_mul, hd, eval_X]

theorem pderiv_ccd_substitution {R : Type*} [CommRing R]
    (P : MvPolynomial (DoubleExc 4 8) R) (j : Fin 168) :
    let t := ccdCoordinates (MvPolynomial ℕ R) (fun k => X k.val)
    pderiv j.val (aeval t P) =
      aeval t (pderiv (signedColEquiv.symm j) P) * C (blockSign R j) := by
  intro t
  have ht (e : DoubleExc 4 8) :
      t e = C (blockSign R (signedColEquiv e)) * X (signedColEquiv e).val := by
    unfold t
    rw [ccdCoordinates_apply]
    congr 1
    unfold blockSign
    change _ = C (if negativeBlock (swapBlock (z412ColEquiv e)) then -1 else 1)
    rw [negativeBlock_swap]
    split <;> simp
  have hd (e : DoubleExc 4 8) : pderiv j.val (t e) =
      aeval t (pderiv (signedColEquiv.symm j) (X e : MvPolynomial _ R)) * C (blockSign R j) := by
    rw [ht, pderiv_mul, pderiv_C, zero_mul, zero_add]
    by_cases he : e = signedColEquiv.symm j
    · rw [he, Equiv.apply_symm_apply, pderiv_X_self, pderiv_X_self, map_one, one_mul, mul_one]
    · have hn : (signedColEquiv e).val ≠ j.val := fun h =>
        he (signedColEquiv.eq_symm_apply.mpr (Fin.ext h))
      rw [pderiv_X_of_ne hn, pderiv_X_of_ne he, map_zero, mul_zero, zero_mul]
  induction P using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, add_mul]
  | mul_X p e hp =>
    rw [map_mul, aeval_X, pderiv_mul, hp, hd, pderiv_mul, map_add, map_mul, map_mul, aeval_X]
    ring

theorem z412Jacobian_eq_ccdJacobian_mul_diag {R : Type*} [CommRing R] (x : ℕ → R) :
    z412Jacobian x =
      (ccdJacobian R 4 8 (ccdCoordinates R (fun j => x j.val))).submatrix
        z412RowEquiv signedColEquiv.symm * diagonal (blockSign R) := by
  ext i j
  rw [← z412Jacobian_pderiv, z412Quadrics_aeval R, pderiv_ccd_substitution,
    map_mul, eval_C, Matrix.mul_diagonal]
  let t := ccdCoordinates (MvPolynomial ℕ R) (fun k => X k.val)
  have ht : (fun e => aeval (R := R) x (t e)) = ccdCoordinates R (fun k => x k.val) := by
    funext e
    unfold t
    rw [ccdCoordinates_apply, ccdCoordinates_apply, map_mul, aeval_X]
    unfold blockSign
    split <;> simp
  rw [← aeval_eq_eval, aeval_eq_bind₁ t, aeval_bind₁, ht, aeval_eq_eval]
  rfl

theorem z412Jacobian_rank_eq_ccdJacobian_rank {K : Type*} [Field K] (x : ℕ → K) :
    (z412Jacobian x).rank = (ccdJacobian K 4 8 (ccdCoordinates K (fun j => x j.val))).rank := by
  have hd : (diagonal (blockSign K)).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by unfold blockSign; split <;> simp
  rw [z412Jacobian_eq_ccdJacobian_mul_diag, Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hd,
    Matrix.rank_submatrix]

/-! ## Exterior pairing -/

/-- The parity of the sum of the four entries gives the sign of the
permutation that places this row before its complement. -/
def complementNegative (i : Fin 70) : Bool :=
  ((bridgeRowDigit i 0).val + (bridgeRowDigit i 1).val + (bridgeRowDigit i 2).val + (bridgeRowDigit i 3).val) % 2 == 1

def epsilon (R : Type*) [CommRing R] (i : Fin 70) : R :=
  if complementNegative i then -1 else 1

theorem complementNegative_count :
    (Finset.univ.filter fun i => complementNegative i).card = 32 := by decide +kernel

def exteriorPair (iu : Fin 70 × Fin 6) : Fin 28 × Fin 28 :=
  (bridgeSlot iu.1 iu.2, bridgeSlot iu.1 iu.2.rev)

def bridgeWedge {R : Type*} [CommRing R] (α : Fin 70 → R) : Matrix (Fin 28) (Fin 28) R :=
  .of fun i j => coefficient α (wedgeCode i j)

theorem wedgeMatrix48_eq_bridgeWedge {R : Type*} [CommRing R] (α : Fin 70 → R) :
    wedgeMatrix48 α = bridgeWedge α := by
  ext i j
  unfold wedgeMatrix48 bridgeWedge
  simp only [Matrix.of_apply]
  apply congrArg (coefficient α)
  revert i j
  decide +kernel

theorem wedgeCode_pair : ∀ (i : Fin 70) (u : Fin 6),
    let w := wedgeCode (bridgeSlot i u) (bridgeSlot i u.rev)
    w ≠ 0 ∧ Fin.ofNat 70 (w % 128 - 1) = i.rev ∧
    (w < 128 ↔ complementNegative i = decide (u.val = 1 ∨ u.val = 4)) := by
  decide +kernel

theorem exteriorPair_injective : Function.Injective exteriorPair := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  have he := congrArg (fun p : Fin 28 × Fin 28 =>
    Fin.ofNat 70 (wedgeCode p.1 p.2 % 128 - 1)) h
  change Fin.ofNat 70 (wedgeCode (bridgeSlot i u) (bridgeSlot i u.rev) % 128 - 1) =
    Fin.ofNat 70 (wedgeCode (bridgeSlot j v) (bridgeSlot j v.rev) % 128 - 1) at he
  rw [(wedgeCode_pair i u).2.1, (wedgeCode_pair j v).2.1] at he
  obtain rfl := Fin.rev_involutive.injective he
  have hi : ∀ a b c, bridgeSlot a b = bridgeSlot a c → b = c := by decide +kernel
  exact congrArg (fun k => (i,k)) (hi i u v (congrArg Prod.fst h))

theorem wedgeCode_support : ∀ p q : Fin 28, wedgeCode p q ≠ 0 →
    ∃ u : Fin 6, exteriorPair ((Fin.ofNat 70 (wedgeCode p q % 128 - 1)).rev, u) = (p,q) := by
  decide +kernel

theorem wedge_pair_sum {R : Type*} [CommRing R] (α : Fin 70 → R) (U V : Fin 28 → R) :
    dotProduct U (wedgeMatrix48 α *ᵥ V) =
      ∑ i, ∑ u, epsilon R i * α i.rev *
        oriented u (U (bridgeSlot i u) * V (bridgeSlot i u.rev)) := by
  rw [wedgeMatrix48_eq_bridgeWedge]
  simp only [mulVec, dotProduct, Finset.mul_sum]
  let g (p : Fin 28 × Fin 28) := U p.1 * (bridgeWedge α p.1 p.2 * V p.2)
  let f (t : Fin 70 × Fin 6) := epsilon R t.1 * α t.1.rev *
    oriented t.2 (U (bridgeSlot t.1 t.2) * V (bridgeSlot t.1 t.2.rev))
  suffices (∑ t, f t) = ∑ p, g p by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at this
    exact this.symm
  apply Fintype.sum_of_injective exteriorPair exteriorPair_injective
  · rintro ⟨p,q⟩ h
    have hz : wedgeCode p q = 0 := by
      by_contra hn
      obtain ⟨u,hu⟩ := wedgeCode_support p q hn
      exact h ⟨_,hu⟩
    simp [g, bridgeWedge, coefficient, hz]
  · rintro ⟨i,u⟩
    obtain ⟨hn,hi,hs⟩ := wedgeCode_pair i u
    simp only [f, g, exteriorPair, bridgeWedge, Matrix.of_apply, coefficient, ite_eq_right hn, hi, hs,
      epsilon, oriented]
    cases complementNegative i <;> by_cases hu : u.val = 1 ∨ u.val = 4 <;> simp [hu] <;> ring

abbrev Half (R : Type*) := Fin 3 → Fin 28 → R

def flattenFn {R : Type*} (p : Half R × Half R) (j : Fin 168) : R :=
  if h : j.val < 84 then p.1 ⟨j.val / 28, by omega⟩ ⟨j.val % 28, by omega⟩
  else p.2 ⟨j.val / 28 - 3, by omega⟩ ⟨j.val % 28, by omega⟩

theorem flatten_block {R : Type*} (p : Half R × Half R) (a : Fin 3) (j : Fin 28) :
    flattenFn p (blockIndex a j) = p.1 a j := by
  unfold flattenFn blockIndex
  rw [dite_eq_left (by simp only; omega)]
  apply congrArg₂ p.1 <;> apply Fin.ext <;> simp only <;> omega

theorem flatten_dual {R : Type*} (p : Half R × Half R) (a : Fin 3) (j : Fin 28) :
    flattenFn p (dualIndex a j) = p.2 a j := by
  unfold flattenFn dualIndex
  rw [dite_eq_right (by simp only; omega)]
  apply congrArg₂ p.2 <;> apply Fin.ext <;> simp only <;> omega

def flattenEquiv (R : Type*) [CommRing R] : (Half R × Half R) ≃ₗ[R] (Fin 168 → R) where
  toFun := flattenFn
  invFun x := (fun a j => x (blockIndex a j), fun a j => x (dualIndex a j))
  left_inv p := Prod.ext (funext fun a => funext fun j => flatten_block p a j)
    (funext fun a => funext fun j => flatten_dual p a j)
  right_inv x := by
    funext j
    unfold flattenFn
    split <;> apply congrArg x <;> apply Fin.ext <;> simp only [blockIndex, dualIndex] <;> omega
  map_add' x y := by funext j; simp only [Pi.add_apply, flattenFn]; split <;> rfl
  map_smul' a x := by funext j; simp only [Pi.smul_apply, flattenFn]; split <;> rfl

def flatten412 : (Z412Half × Z412Half) ≃ₗ[ℂ] (Fin 168 → ℂ) := flattenEquiv ℂ

theorem z412_bilinear_pairing {R : Type*} [CommRing R] (p : Half R × Half R) (α : Fin 70 → R) :
    ∑ a, dotProduct (p.1 a) (wedgeMatrix48 α *ᵥ p.2 a) =
      ∑ i, epsilon R i * α i.rev * z412Quadrics (fun j => flattenFn p (Fin.ofNat 168 j)) i := by
  simp only [wedge_pair_sum, z412Quadrics_eq_bridgeQuadrics, bridgeQuadrics, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [term412, flatten_block, flatten_dual]

theorem z412_pairing_iff {R : Type*} [CommRing R] (p : Half R × Half R) :
    (∀ α : Fin 70 → R, ∑ a, dotProduct (p.1 a) (wedgeMatrix48 α *ᵥ p.2 a) = 0) ↔
      flattenEquiv R p ∈ z412ZeroSet R := by
  change _ ↔ ∀ i, z412Quadrics (fun j => flattenFn p (Fin.ofNat 168 j)) i = 0
  constructor
  · intro h i
    have hi := h (fun j => if j = i.rev then 1 else 0)
    rw [z412_bilinear_pairing, Finset.sum_eq_single i] at hi
    · simp only [ite_true, mul_one, epsilon] at hi
      split at hi <;> simpa using hi
    · intro j _ hj
      rw [ite_eq_right (fun he => hj (Fin.rev_involutive.injective he)), mul_zero, zero_mul]
    · simp
  · intro h α
    rw [z412_bilinear_pairing]
    exact Finset.sum_eq_zero fun i _ => by rw [h i, mul_zero]

theorem z412ZeroLocus_iff_z412Quadrics (p : Z412Half × Z412Half) :
    p ∈ z412ZeroLocus ↔ ∀ i, z412Quadrics (fun j => flatten412 p (Fin.ofNat 168 j)) i = 0 :=
  z412_pairing_iff p

theorem flatten412_image_z412ZeroLocus :
    flatten412 '' z412ZeroLocus = z412ZeroSet ℂ := by
  ext x
  obtain ⟨p,rfl⟩ := flatten412.surjective x
  rw [flatten412.injective.mem_set_image]
  exact z412_pairing_iff p

def ccdZeroLocus (R : Type*) [CommRing R] : Set (DoubleExc 4 8 → R) :=
  {x | ∀ i, eval x (ccdQuad R 4 8 i) = 0}

theorem z412ZeroSet_iff_ccdZeroLocus {R : Type*} [CommRing R] (x : Fin 168 → R) :
    x ∈ z412ZeroSet R ↔ ccdCoordinates R x ∈ ccdZeroLocus R := by
  change (∀ i, z412Quadrics (fun j => x (Fin.ofNat 168 j)) i = 0) ↔ _
  simp only [z412Quadrics_eq_ccdQuad, Fin.ofNat_val_eq_self]
  exact (z412RowEquiv.surjective.forall (p := fun i =>
    eval (ccdCoordinates R x) (ccdQuad R 4 8 i) = 0)).symm

theorem z412ZeroLocus_equiv_ccdZeroLocus :
    (flatten412.trans (ccdCoordinates ℂ)) '' z412ZeroLocus = ccdZeroLocus ℂ := by
  change (ccdCoordinates ℂ ∘ flatten412) '' _ = _
  rw [Set.image_comp, flatten412_image_z412ZeroLocus]
  ext t
  obtain ⟨x,rfl⟩ := (ccdCoordinates ℂ).surjective t
  rw [(ccdCoordinates ℂ).injective.mem_set_image]
  exact z412ZeroSet_iff_ccdZeroLocus x

def z412ZeroSetEquivCCD (R : Type*) [CommRing R] : z412ZeroSet R ≃ ccdZeroLocus R :=
  (ccdCoordinates R).toEquiv.subtypeEquiv z412ZeroSet_iff_ccdZeroLocus

def z412ZeroLocusEquivCCD : z412ZeroLocus ≃ ccdZeroLocus ℂ :=
  (flatten412.toEquiv.subtypeEquiv (p := (· ∈ z412ZeroLocus)) (q := (· ∈ z412ZeroSet ℂ))
    (fun p => z412_pairing_iff p)).trans (z412ZeroSetEquivCCD ℂ)

/-! ## Krull dimension of affine sets -/

def krullDim (n : ℕ) (S : Set (Fin n → ℂ)) : ℕ :=
  ((ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ vanishingIdeal ℂ S)).unbotD 0).toNat

theorem ringKrullDim_quotient_le_nat {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ)) :
    ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ I) ≤ (n : WithBot ℕ∞) := by
  apply (ringKrullDim_quotient_le I).trans
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin]

theorem krullDim_le_iff {n : ℕ} (S : Set (Fin n → ℂ)) (d : ℕ) :
    krullDim n S ≤ d ↔
      ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ vanishingIdeal ℂ S) ≤ (d : WithBot ℕ∞) := by
  unfold krullDim
  have h := ringKrullDim_quotient_le_nat (vanishingIdeal ℂ S)
  generalize ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ vanishingIdeal ℂ S) = a at h ⊢
  rw [← WithBot.coe_natCast, ← WithBot.unbotD_le_iff (a := (0 : ℕ∞)) (fun _ => bot_le)]
  rw [← WithBot.coe_natCast, ← WithBot.unbotD_le_iff (a := (0 : ℕ∞)) (fun _ => bot_le)] at h
  have hf := ne_of_lt (lt_of_le_of_lt h (ENat.natCast_lt_top n))
  rw [← ENat.natCast_toNat hf, Nat.cast_le]
  simp

theorem krullDim_le_ambient (n : ℕ) (S : Set (Fin n → ℂ)) : krullDim n S ≤ n :=
  (krullDim_le_iff S n).mpr (ringKrullDim_quotient_le_nat _)

theorem krullDim_zero_singleton : krullDim 70 {0} = 0 := by
  let I := vanishingIdeal ℂ ({0} : Set Z412Alpha)
  let := Ideal.Quotient.field I
  apply Nat.eq_zero_of_le_zero
  rw [krullDim_le_iff, Nat.cast_zero]
  exact (ringKrullDim_eq_zero_of_field (MvPolynomial (Fin 70) ℂ ⧸ I)).le

theorem quotientDim_antitone {R : Type*} [CommRing R] {I J : Ideal R} (h : I ≤ J) :
    ringKrullDim (R ⧸ J) ≤ ringKrullDim (R ⧸ I) := by
  rw [ringKrullDim_quotient, ringKrullDim_quotient]
  exact Order.krullDim_le_of_strictMono
    (fun p => ⟨p.val, show I ≤ p.val.asIdeal from h.trans p.property⟩)
    (fun _ _ hlt => hlt)

theorem krullDim_mono (n : ℕ) : Monotone (krullDim n) := by
  intro S T h
  apply (krullDim_le_iff S _).mpr
  exact (quotientDim_antitone (vanishingIdeal_anti_mono h)).trans
    ((krullDim_le_iff T _).mp le_rfl)

theorem ringKrullDim_quotient_radical {R : Type*} [CommRing R] (I : Ideal R) :
    ringKrullDim (R ⧸ I) = ringKrullDim (R ⧸ I.radical) := by
  rw [ringKrullDim_quotient, ringKrullDim_quotient, PrimeSpectrum.zeroLocus_radical]

/-- The first prime of a chain determines a single quotient containing the whole chain. -/
theorem quotientDim_le_of_primes {R : Type*} [CommRing R] (I : Ideal R) (d : WithBot ℕ∞)
    (h : ∀ P : Ideal R, P.IsPrime → I ≤ P → ∃ J : Ideal R, J ≤ P ∧ ringKrullDim (R ⧸ J) ≤ d) :
    ringKrullDim (R ⧸ I) ≤ d := by
  rw [ringKrullDim_quotient, Order.krullDim]
  refine iSup_le fun l => ?_
  obtain ⟨J,hJ,hb⟩ := h l.head.val.asIdeal l.head.val.isPrime l.head.property
  rw [ringKrullDim_quotient, Order.krullDim] at hb
  let s : LTSeries (PrimeSpectrum.zeroLocus (R := R) J) :=
    LTSeries.mk l.length (fun i => ⟨(l i).val, show J ≤ (l i).val.asIdeal from
      hJ.trans (l.head_le i)⟩) (fun _ _ hi => l.strictMono hi)
  exact (le_iSup (fun p : LTSeries (PrimeSpectrum.zeroLocus (R := R) J) =>
    (p.length : WithBot ℕ∞)) s).trans hb

theorem quotientDim_eq_iSup_minimalPrimes {R : Type*} [CommRing R] (I : Ideal R) :
    ringKrullDim (R ⧸ I) = ⨆ P ∈ I.minimalPrimes, ringKrullDim (R ⧸ P) := by
  apply le_antisymm
  · apply quotientDim_le_of_primes
    intro P hp h
    obtain ⟨J,hJ,hJP⟩ := Ideal.exists_minimalPrimes_le h
    exact ⟨J,hJP,le_iSup₂_of_le J hJ le_rfl⟩
  · exact iSup₂_le fun _ hP => quotientDim_antitone hP.1.2

theorem krullDim_union_le {n d : ℕ} {S T : Set (Fin n → ℂ)}
    (hs : krullDim n S ≤ d) (ht : krullDim n T ≤ d) : krullDim n (S ∪ T) ≤ d := by
  rw [krullDim_le_iff] at hs ht ⊢
  apply quotientDim_le_of_primes
  intro P hp h
  have hm : vanishingIdeal ℂ S ⊓ vanishingIdeal ℂ T ≤ P := by
    apply le_trans _ h
    intro p hst x hx
    exact hx.elim (fun hx => hst.1 x hx) (fun hx => hst.2 x hx)
  rcases hp.inf_le.mp hm with hl | hr
  · exact ⟨_,hl,hs⟩
  · exact ⟨_,hr,ht⟩

theorem krullDim_finite_cover (X : Set Z412Alpha) (U : Fin 94 → Set Z412Alpha) (n : ℕ)
    (hc : ∀ x ∈ X, x = 0 ∨ ∃ i, x ∈ U i)
    (hb : ∀ i, (X ∩ U i).Nonempty → krullDim 70 (U i) ≤ n) : krullDim 70 X ≤ n := by
  classical
  let s := Finset.univ.filter (fun i => (X ∩ U i).Nonempty)
  have aux (t : Finset (Fin 94)) (ht : t ⊆ s) :
      krullDim 70 ({0} ∪ ⋃ i ∈ t, U i) ≤ n := by
    induction t using Finset.induction_on with
    | empty => simp [krullDim_zero_singleton]
    | @insert i t _ ih =>
      rw [Finset.set_biUnion_insert, ← Set.union_assoc, Set.union_right_comm]
      exact krullDim_union_le (ih (Finset.insert_subset_iff.mp ht).2)
        (hb i (Finset.mem_filter.mp (Finset.insert_subset_iff.mp ht).1).2)
  apply (krullDim_mono 70 _).trans (aux s le_rfl)
  intro x hx
  rcases hc x hx with h | ⟨i,hi⟩
  · exact Or.inl h
  · exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, x,hx,hi⟩, hi⟩)

/-! ## The height bound at the origin -/

/-- Set the first k coordinates to zero. The kernels give a chain ending
at the maximal ideal of the origin. -/
def truncateVars (n k : ℕ) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  aeval fun j : Fin n => if j.val < k then 0 else X j

theorem truncateVars_ker_lt (n k : ℕ) (hk : k < n) :
    RingHom.ker (truncateVars n k) < RingHom.ker (truncateVars n (k+1)) := by
  have hc : (truncateVars n (k+1)).comp (truncateVars n k) = truncateVars n (k+1) := by
    ext j
    simp only [AlgHom.comp_apply, truncateVars, aeval_X]
    by_cases hj : j.val < k
    · rw [ite_eq_left hj, map_zero, ite_eq_left (by omega : j.val < k+1)]
    · rw [ite_eq_right hj, aeval_X]
  constructor
  · intro p hp
    rw [RingHom.mem_ker] at hp ⊢
    exact (DFunLike.congr_fun hc p).symm.trans (by rw [AlgHom.comp_apply, hp, map_zero])
  · intro h
    let j : Fin n := ⟨k,hk⟩
    have hx : X j ∈ RingHom.ker (truncateVars n (k+1)) := by
      simp [RingHom.mem_ker, truncateVars, j]
    have hz := h hx
    simp [RingHom.mem_ker, truncateVars, j] at hz

theorem origin_ideal_eq (n : ℕ) :
    vanishingIdeal ℂ ({0} : Set (Fin n → ℂ)) =
      Ideal.span (Set.range (X : Fin n → MvPolynomial (Fin n) ℂ)) := by
  change _ = idealOfVars (Fin n) ℂ
  ext p
  rw [mem_vanishingIdeal_singleton_iff, ← pow_one (idealOfVars (Fin n) ℂ),
    mem_pow_idealOfVars_iff', aeval_eq_eval, eval_zero, constantCoeff_eq]
  simp [Finsupp.degree_eq_zero_iff]

theorem origin_height_ge (n : ℕ) :
    n ≤ (vanishingIdeal ℂ ({0} : Set (Fin n → ℂ))).height := by
  have aux (k : ℕ) (hk : k ≤ n) : (k : ℕ∞) ≤ (RingHom.ker (truncateVars n k)).height := by
    induction k with
    | zero => exact bot_le
    | succ k ih =>
      have hp : (RingHom.ker (truncateVars n k)).IsPrime := RingHom.ker_isPrime _
      have hq : (RingHom.ker (truncateVars n (k+1))).IsPrime := RingHom.ker_isPrime _
      rw [Nat.cast_succ]
      exact (add_le_add_left (ih (by omega)) 1).trans
        (Ideal.height_add_one_le_of_lt_of_isPrime (truncateVars_ker_lt n k hk))
  apply (aux n le_rfl).trans
  apply Ideal.height_mono
  have hc : (aeval (R := ℂ) (0 : Fin n → ℂ)).comp (truncateVars n n) =
      aeval (0 : Fin n → ℂ) := by
    ext j
    simp [truncateVars]
  intro p hp
  rw [mem_vanishingIdeal_singleton_iff, ← hc, AlgHom.comp_apply, RingHom.mem_ker.mp hp, map_zero]

theorem krullDim_zeroLocus_lower {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) ℂ)
    (hf : ∀ i, aeval (0 : Fin n → ℂ) (f i) = 0) :
    n - m ≤ krullDim n (zeroLocus ℂ (Ideal.span (Set.range f))) := by
  let S := zeroLocus ℂ (Ideal.span (Set.range f))
  have h₀ : Set.range f ⊆ vanishingIdeal ℂ ({0} : Set (Fin n → ℂ)) := by
    rintro _ ⟨i,rfl⟩
    exact (mem_vanishingIdeal_singleton_iff _ _).mpr (hf i)
  have hh := Ideal.height_le_ringKrullDim_quotient_add_encard (Set.range f) h₀
  have he : (Set.range f).encard ≤ (m : ℕ∞) := by
    simpa using Set.encard_image_le f Set.univ
  have hq : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range f)) ≤
      (krullDim n S : WithBot ℕ∞) := by
    rw [ringKrullDim_quotient_radical, ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    exact (krullDim_le_iff S _).mp le_rfl
  have hn : (n : WithBot ℕ∞) ≤ (krullDim n S : WithBot ℕ∞) + m := by
    rw [← WithBot.coe_natCast, ← WithBot.coe_natCast m]
    exact (WithBot.coe_le_coe.mpr (origin_height_ge n)).trans
      (hh.trans (add_le_add hq (WithBot.coe_le_coe.mpr he)))
  exact Nat.sub_le_iff_le_add.mpr (by exact_mod_cast hn)

theorem eval_z412Relation {R : Type*} [CommRing R] (x : Fin 168 → R) (i : Fin 70) :
    aeval x (z412Relation R i) = z412Quadrics (fun j => x (Fin.ofNat 168 j)) i := by
  rw [z412Relation_eq_bridgeQuadrics, z412Quadrics_eq_bridgeQuadrics]
  simp only [bridgeQuadrics, term412, oriented, map_sum, apply_ite (aeval x), map_neg,
    map_mul, aeval_X]

theorem z412ZeroSet_eq_zeroLocus :
    z412ZeroSet ℂ = zeroLocus ℂ (z412Ideal ℂ) := by
  rw [z412Ideal, zeroLocus_span]
  ext x
  simp only [z412ZeroSet, Set.mem_ofPred_eq, Set.forall_mem_range, eval_z412Relation]

def zeroDim (S : Set (Z412Half × Z412Half)) := krullDim 168 (flatten412 '' S)

theorem z412ZeroLocus_krullDim_ge_98 :
    168 - 70 ≤ krullDim 168 (flatten412 '' z412ZeroLocus) := by
  rw [flatten412_image_z412ZeroLocus, z412ZeroSet_eq_zeroLocus]
  apply krullDim_zeroLocus_lower (z412Relation ℂ)
  intro i
  rw [eval_z412Relation, z412Quadrics_eq_bridgeQuadrics]
  simp [bridgeQuadrics, term412, oriented]

/-! ## Determinantal loci and components -/

/-- Use minors after arbitrary left and right changes of basis. If the rank
exceeds k, the normal form supplies a minor equal to one. -/
theorem rank_le_iff_minors {K : Type*} [Field K] (M : Matrix (Fin 28) (Fin 28) K) (k : ℕ) :
    M.rank ≤ k ↔ ∀ (A B : Matrix (Fin 28) (Fin 28) K) (r : Fin (k+1) → Fin 28),
      ((A * M * B).submatrix r r).det = 0 := by
  constructor
  · intro h A B r
    by_contra hn
    have hl := ((A * M * B).rank_submatrix_le r r).trans
      ((Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans h))
    rw [Matrix.rank_of_det_mem_nonZeroDivisors (mem_nonZeroDivisors_iff_ne_zero.mpr hn),
      Fintype.card_fin] at hl
    omega
  · intro h
    by_contra! hk
    obtain ⟨A,B,e,_,_,he⟩ := M.exists_rank_normal_form
    let r (i : Fin (k+1)) := e.symm (Sum.inl (i.castLE hk))
    have hm : (A * M * B).submatrix r r = 1 := by
      rw [he]
      ext i j
      simp [r, Matrix.one_apply]
    have hz := h A B r
    rw [hm, Matrix.det_one] at hz
    exact one_ne_zero hz

def rankMinor (k : Fin 29) (A B : Matrix (Fin 28) (Fin 28) ℂ)
    (r : Fin (k.val + 1) → Fin 28) : MvPolynomial (Fin 70) ℂ :=
  ((A.map C * wedgeMatrix48 X * B.map C).submatrix r r).det

theorem eval_rankMinor (k : Fin 29) (A B : Matrix (Fin 28) (Fin 28) ℂ)
    (r : Fin (k.val + 1) → Fin 28) (x : Z412Alpha) :
    aeval x (rankMinor k A B r) = ((A * wedgeMatrix48 x * B).submatrix r r).det := by
  have hm (D : Matrix (Fin 28) (Fin 28) ℂ) :
      (D.map C).map (eval x) = D := by ext; simp
  have hw : (wedgeMatrix48 (X : Fin 70 → MvPolynomial (Fin 70) ℂ)).map (eval x) =
      wedgeMatrix48 x := by
    ext i j
    simp only [wedgeMatrix48, Matrix.of_apply, Matrix.map_apply, coefficient]
    split_ifs <;> simp
  rw [rankMinor, aeval_eq_eval, RingHom.map_det]
  change (((A.map C * wedgeMatrix48 X * B.map C).submatrix r r).map (eval x)).det = _
  rw [← Matrix.submatrix_map, Matrix.map_mul, Matrix.map_mul, hw, hm, hm]

/-- Zariski closedness, expressed by equality with the vanishing set of
the ideal of all functions vanishing on the rank locus. -/
theorem z412RankLocus_isClosed (k : Fin 29) :
    zeroLocus ℂ (vanishingIdeal ℂ (z412RankLocus ℂ k)) = z412RankLocus ℂ k := by
  refine le_antisymm ?_ (zeroLocus_vanishingIdeal_le _)
  intro x hx
  apply (rank_le_iff_minors _ _).mpr
  intro A B r
  rw [← eval_rankMinor k]
  apply hx
  intro y hy
  rw [eval_rankMinor]
  exact (rank_le_iff_minors _ _).mp hy A B r

def component (k : Fin 29) (S : Set Z412Alpha) : Prop :=
  ∃ P ∈ (vanishingIdeal ℂ (z412RankLocus ℂ k)).minimalPrimes, S = zeroLocus ℂ P

theorem component_subset (k : Fin 29) (S : Set Z412Alpha) (h : component k S) :
    S ⊆ z412RankLocus ℂ k := by
  obtain ⟨P,hP,rfl⟩ := h
  exact (zeroLocus_anti_mono hP.1.2).trans (z412RankLocus_isClosed k).le

theorem components_finite (k : Fin 29) : Set.Finite {S | component k S} := by
  exact (Ideal.finite_minimalPrimes_of_isNoetherianRing _
    (vanishingIdeal ℂ (z412RankLocus ℂ k))).image (zeroLocus ℂ) |>.subset
      (by rintro S ⟨P,hP,rfl⟩; exact ⟨P,hP,rfl⟩)

theorem krullDim_by_components (k : Fin 29) (n : ℕ)
    (h : ∀ S, component k S → krullDim 70 S ≤ n) :
    krullDim 70 (z412RankLocus ℂ k) ≤ n := by
  rw [krullDim_le_iff, quotientDim_eq_iSup_minimalPrimes]
  refine iSup₂_le fun P hP => ?_
  have hp := h (zeroLocus ℂ P) ⟨P,hP,rfl⟩
  have : P.IsPrime := hP.1.1
  rwa [krullDim_le_iff, MvPolynomial.IsPrime.vanishingIdeal_zeroLocus] at hp

/-! ## Geometric hypotheses that remain after fixing the coordinate rings -/

structure Z412CoreAGPremises where
  π : Z412Alpha → (Fin 7 → ℂ)
  chevalley_image : ∀ k, π '' z412RankLocus ℂ k = π '' z412CartanSlice k
  image_finite_cover : ∀ (X : Set Z412Alpha) (V : Finset (Fin 28) → Submodule ℂ (Fin 7 → ℂ))
    (n : ℕ), (∀ x ∈ X, ∃ S, ∃ c ∈ V S, cartanEmbed c = x) →
      (∀ S, Module.finrank ℂ (V S) ≤ n) → krullDim 7 (π '' X) ≤ n
  git_slice : ∀ k C, component k C → krullDim 70 C ≤ krullDim 7 (π '' C) + krullDim 70 (C ∩ π ⁻¹' {0})
  orbit : Fin 94 → Set Z412Alpha
  nullcone_classification : ∀ x, π x = 0 → x = 0 ∨ ∃ i, x ∈ orbit i
  orbit_dimension : ∀ i, krullDim 70 (orbit i) =
    ((z412Sl8ActionMatrix i).map (Int.cast : ℤ → ℂ)).rank
  component_invariant : ∀ k C i, component k C → (C ∩ orbit i).Nonempty → z412Rep i ∈ C
  bordered_minors : ∀ C, component 14 C → z412Rep orbit17Idx ∈ C →
    (wedgeMatrix48 (z412Rep orbit17Idx)).rank = 14 →
    wedgeMatrix48 (z412Rep orbit17Idx) * z412Orbit17Kernel.map (Int.cast : ℤ → ℂ) = 0 →
    14 ≤ (z412Orbit17Kernel.map (Int.cast : ℤ → ℂ)).rank →
    krullDim 70 C ≤ Module.finrank ℂ (LinearMap.ker (orbit17TangentMap ℂ))
  incidenceDim : ℕ
  corankBaseDim : Fin 71 → ℕ
  incidence_over_alpha : incidenceDim ≤ z412IncidenceBound (fun k => krullDim 70 (z412RankLocus ℂ k))
  incidence_over_base : ∀ c : Fin 71, 1 ≤ c.val → corankBaseDim c + (c.val - 1) ≤ incidenceDim
  projection : zeroDim z412ZeroLocus ≤ max 98
    (Finset.univ.sup fun c : Fin 71 => if c.val = 0 then 0 else corankBaseDim c + (14 + c.val))

def Z412CoreAGPremises.toZ412GeometricPremises (P : Z412CoreAGPremises) :
    Z412GeometricPremises where
  dim := krullDim 70
  dimZero := krullDim_zero_singleton
  ambient := krullDim_le_ambient 70
  component := component
  component_subset := component_subset
  dimension_by_components := krullDim_by_components
  π := P.π
  imageDim := krullDim 7
  image_mono := krullDim_mono 7
  chevalley_image := P.chevalley_image
  image_finite_cover := P.image_finite_cover
  git_slice := P.git_slice
  orbit := P.orbit
  nullcone_classification := P.nullcone_classification
  orbit_dimension := P.orbit_dimension
  component_invariant := P.component_invariant
  dimension_finite_cover := krullDim_finite_cover
  bordered_minors := P.bordered_minors
  incidenceDim := P.incidenceDim
  corankBaseDim := P.corankBaseDim
  incidence_over_alpha := P.incidence_over_alpha
  incidence_over_base := P.incidence_over_base
  zeroDim := zeroDim
  projection := P.projection
  equations_lower := z412ZeroLocus_krullDim_ge_98

theorem z412_complete_intersection_of_core_ag (P : Z412CoreAGPremises) :
    (∀ k : Fin 29, krullDim 70 (z412RankLocus ℂ k) ≤ 3 * k.val) ∧
    P.incidenceDim ≤ 83 ∧ zeroDim z412ZeroLocus = 98 :=
  z412_complete_intersection_of_git_premises P.toZ412GeometricPremises

end

end W4_CoupledCluster.CCZ412CoordBridge
