module

public import FormalChemResearch.CoupledCluster.Exterior.Tangent
public import FormalChemResearch.CoupledCluster.Incidence.Projection

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

noncomputable section
namespace FormalChemResearch.CoupledCluster.Exterior.Chart
open Matrix MvPolynomial Cartan Certificates Ordered
open Ordered.Projection (rowEmbedding label)
abbrev bridgeRowDigit := Projection.digits
abbrev z412ColEquiv : DoubleExc 4 8 ≃ Fin 168 := excIndexEquiv 4 8

def pairNumber (i : Fin 70) (u : Fin 6) : ℕ :=
  fieldAt 5 0xdeb38bdb7acd693de2f5a4b58b5672cded49cb7acc60fde2f183b58b45eecded07bb75a460dd56717b7349c1edc5651736f4941cdb4e4f7377acb16ade2ec5a758b3149cdecb52775a3168d566c523349ad48c564c4a2f492d28b4e4a4a37183167d45ec51f307ad47c45cc49ef072d27b3dca49eb16b107a41ab41e6f6a907939a941f7ac98a4de2e628f58b1883cdec520f75a18a2d566620b3499482c564618af491462b4e4418b71818a1d45e62073079481c45c6186f071461b3dc4186b169841a41a51066f69041939a31076c598a0d31462032b51480c3126182eb49460b2924182ac41840a2d051026a41040925031022c3982082ce5081ea39020724e3081a838820 (i.val * 6 + u.val)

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

def negativeBlock (j : Fin 168) : Bool := decide (j.val / 28 = 4)

theorem negativeBlock_swap (j : Fin 168) : negativeBlock (swapBlock j) = negativeBlock j := by
  revert j
  decide +kernel

def blockSign (R : Type*) [CommRing R] (j : Fin 168) : R :=
  signed (negativeBlock j) 1

def z412CoordBridge (R : Type*) [CommRing R] : (Fin 168 → R) ≃ₗ[R] (Fin 168 → R) :=
  LinearEquiv.ofInvolutive (show (Fin 168 → R) →ₗ[R] (Fin 168 → R) from
    { toFun := fun x j => blockSign R j * x (swapBlock j)
      map_add' := fun x y => by ext; simp [mul_add]
      map_smul' := fun a x => by ext; simp [mul_left_comm] }) (by
      intro x
      funext j
      change blockSign R j * (blockSign R (swapBlock j) * x (swapBlock (swapBlock j))) = x j
      rw [swapBlock_involutive j]
      unfold blockSign signed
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

open Projection (pairedTerm)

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
  simp only [ccdCoordinates_apply, blockSign, signed, h₁, h₂, h₃, h₄, Bool.false_eq_true,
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

theorem split_row (R : Type*) [CommRing R] (i : Fin 70) :
    ccdQuad R 4 8 (label i) = ∑ a, ∑ b, Projection.pairedTerm a b (fun c =>
      let e := quadFactors (d := 4) (RelEmbedding.refl _) (rowEmbedding i) a b c
      X e.1 * X e.2) := by
  simp only [label, ccdQuad, quadEmb_ofEmb, quadraticTerm, signed,
    Projection.pairedTerm, quadFactors, Bool.false_eq_true, ↓reduceIte]

theorem bridgeQuadrics_aeval (R : Type*) [CommRing R] {S : Type*} [CommRing S] [Algebra R S]
    (x : ℕ → S) (i : Fin 70) :
    bridgeQuadrics x i =
      aeval (ccdCoordinates S (fun j => x j.val)) (ccdQuad R 4 8 (label i)) := by
  rw [bridgeQuadrics, split_row, map_sum]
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

theorem bridgeQuadrics_eq_ccdQuad {R : Type*} [CommRing R] (x : ℕ → R) (i : Fin 70) :
    bridgeQuadrics x i =
      eval (ccdCoordinates R (fun j => x j.val)) (ccdQuad R 4 8 (label i)) := by
  rw [bridgeQuadrics_aeval R x, aeval_eq_eval]

def complementNegative (i : Fin 70) : Bool :=
  ((bridgeRowDigit i 0).val + (bridgeRowDigit i 1).val + (bridgeRowDigit i 2).val + (bridgeRowDigit i 3).val) % 2 == 1

def epsilon (R : Type*) [CommRing R] (i : Fin 70) : R :=
  if complementNegative i then -1 else 1

theorem complementNegative_count :
    (Finset.univ.filter fun i => complementNegative i).card = 32 := by decide +kernel

def exteriorPair (iu : Fin 70 × Fin 6) : Fin 28 × Fin 28 :=
  (bridgeSlot iu.1 iu.2, bridgeSlot iu.1 iu.2.rev)

def bridgeWedge {R : Type*} [CommRing R] (α : Fin 70 → R) : Matrix (Fin 28) (Fin 28) R :=
  .of fun i j => Certificates.coefficient α (wedgeCode i j)

theorem wedgeMatrix48_eq_bridgeWedge {R : Type*} [CommRing R] (α : Fin 70 → R) :
    wedgeMatrix48 α = bridgeWedge α := by
  ext i j
  unfold wedgeMatrix48 bridgeWedge
  simp only [Matrix.of_apply]
  exact congrArg (Certificates.coefficient α) (wedgeCode_eq i j).symm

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
    simp [g, bridgeWedge, Certificates.coefficient, hz]
  · rintro ⟨i,u⟩
    obtain ⟨hn,hi,hs⟩ := wedgeCode_pair i u
    simp only [f, g, exteriorPair, bridgeWedge, Matrix.of_apply, Certificates.coefficient, ite_eq_right hn, hi, hs,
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
      ∑ i, epsilon R i * α i.rev * bridgeQuadrics (fun j => flattenFn p (Fin.ofNat 168 j)) i := by
  simp only [wedge_pair_sum, bridgeQuadrics, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [term412, flatten_block, flatten_dual]

def flatZero (R : Type*) [CommRing R] := {x : Fin 168 → R |
  ∀ i, bridgeQuadrics (fun j => x (Fin.ofNat 168 j)) i = 0}

theorem z412_pairing_iff {R : Type*} [CommRing R] (p : Half R × Half R) :
    (∀ α : Fin 70 → R, ∑ a, dotProduct (p.1 a) (wedgeMatrix48 α *ᵥ p.2 a) = 0) ↔
      flattenEquiv R p ∈ flatZero R := by
  change _ ↔ ∀ i, bridgeQuadrics (fun j => flattenFn p (Fin.ofNat 168 j)) i = 0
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

theorem z412ZeroLocus_iff_bridgeQuadrics (p : Z412Half × Z412Half) :
    p ∈ z412ZeroLocus ↔ ∀ i, bridgeQuadrics (fun j => flatten412 p (Fin.ofNat 168 j)) i = 0 :=
  z412_pairing_iff p

theorem flatten412_image_z412ZeroLocus :
    flatten412 '' z412ZeroLocus = flatZero ℂ := by
  ext x
  obtain ⟨p,rfl⟩ := flatten412.surjective x
  rw [flatten412.injective.mem_set_image]
  exact z412_pairing_iff p

def zeroDim (S : Set (Z412Half × Z412Half)) := CCSD.krullDim (flatten412 '' S)

end FormalChemResearch.CoupledCluster.Exterior.Chart
