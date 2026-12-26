module

public import FormalChemResearch.CoupledCluster.Boundary.Linearization

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster.Ordered
open MvPolynomial Matrix

abbrev Vec := Fin 150 → ℤ
abbrev entry (x : Vec) (i : Col) : ℤ := x (excIndexEquiv 5 6 i)
def liftVec (x : Vec) (i : Col) : ℂ := entry x i

def evaluate (q : Row) (x : Vec) : ℤ :=
  ∑ i : Fin 3, ∑ j : Fin 3, quadraticTerm (entry x) (quadEmb q.1) (quadEmb q.2) i j

theorem evaluate_eq (q : Row) (x : Vec) :
    eval (liftVec x) (ccdQuad ℂ 5 6 q) = (evaluate q x : ℂ) := by
  simp only [ccdQuad, evaluate, map_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [quadraticTerm, signed, liftVec, apply_ite (eval (liftVec x))]

def syzygyValue (x : Vec) (i : Fin 5) (q : Row) : ℤ :=
  ∑ z : Fin 4 × Pair 6, if syzIndex (RelEmbedding.refl _) i (RelEmbedding.refl _) z = q then
    let j := i.succAbove z.1
    signed (holeParity i j ^^ particleParity z.2) (entry x (orderedEdge i j (i.succAbove_ne _), z.2))
    else 0

theorem syzygyValue_eq (x : Vec) (i : Fin 5) (q : Row) :
    relations (liftVec x) i q = (syzygyValue x i q : ℂ) := by
  simp only [relations, Matrix.of_apply, syzCoeff, syzCoeffGen, syzygyValue, map_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro z _
  split
  · unfold coeffTerm signed
    dsimp only
    split <;> simp [liftVec] <;> rfl
  · simp

def crossTerm (x y : Vec) (i j : Col) : ℤ := entry x i * entry y j + entry x j * entry y i

def directional (x y : Vec) (q : Row) : ℤ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    let f := quadFactors (quadEmb q.1) (quadEmb q.2) i j
    signed (decide (i=1) ^^ decide (j=1))
      (crossTerm x y (f false).1 (f false).2 + crossTerm x y (f true).1 (f true).2)

private theorem linear_sum {n : ℕ} {ι : Type} [Fintype ι] (x : Point n) (f : ι → Poly n) :
    linearPartAt x (∑ i, f i) = ∑ i, linearPartAt x (f i) := by
  simp only [linearPartAt, map_sum, Finset.sum_smul]
  rw [Finset.sum_comm]

private theorem linear_neg {n : ℕ} (x : Point n) (f : Poly n) :
    linearPartAt x (-f) = -linearPartAt x f := by
  simp [linearPartAt, Finset.sum_neg_distrib]

private theorem differentiate {n : ℕ} (e : Col → Fin n) (x y : Vec)
    (z w : Point n) (hz : ∀ a, z (e a) = (entry x a : ℂ))
    (hw : ∀ a, w (e a) = (entry y a : ℂ)) (q : Row) :
    linearPartAt z (rename e (ccdQuad ℂ 5 6 q)) w = (directional x y q : ℂ) := by
  simp only [ccdQuad, directional, map_sum, Int.cast_sum, linear_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [quadraticTerm, quadFactors, signed, Bool.false_eq_true, ite_false, ite_true]
  split <;> simp [linear_neg, linearPartAt_add, linearPartAt_mul, linearPartAt_X, hz, hw,
    crossTerm]

set_option maxRecDepth 8192 in
theorem directional_eq (x y : Vec) (q : Row) :
    (jac (atPoint (liftVec x)) *ᵥ (fun i => (y i : ℂ))) q = (directional x y q : ℂ) := by
  let z : Point (Nat.choose 5 2 * Nat.choose 6 2) := atPoint (liftVec x)
  have hz (e : Col) : z (excIndexEquiv 5 6 e) = (entry x e : ℂ) :=
    congrArg (liftVec x) ((excIndexEquiv 5 6).symm_apply_apply e)
  trans linearPartAt (n := Nat.choose 5 2 * Nat.choose 6 2) z (ccdPoly 5 6 q) (fun i => (y i : ℂ))
  · simp only [jac, mulVec, dotProduct, Matrix.of_apply, linearPartAt, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, z]
    rfl
  exact differentiate (excIndexEquiv 5 6) x y z (fun i => (y i : ℂ)) hz (fun _ => rfl) q

variable {k : ℕ}

theorem mod_det (A : Matrix (Fin k) (Fin k) ℤ)
    (h : ∀ i j, A i j % 10007 = if i = j then 1 else 0) :
    (A.map (Int.castRingHom ℂ)).det ≠ 0 := by
  have hm : (Int.castRingHom (ZMod 10007)).mapMatrix A = 1 := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply, Int.coe_castRingHom]
    by_cases e : i = j
    · rw [ite_eq_left e, ← Int.cast_one (R := ZMod 10007), ZMod.intCast_eq_intCast_iff', Nat.cast_ofNat, h,
        ite_eq_left e]
      decide
    · rw [ite_eq_right e, ← Int.cast_zero (R := ZMod 10007), ZMod.intCast_eq_intCast_iff', Nat.cast_ofNat, h,
        ite_eq_right e]
      decide
  have hd : A.det ≠ 0 := by
    intro he
    have hh := congrArg Matrix.det hm
    rw [← RingHom.map_det, he, map_zero, Matrix.det_one] at hh
    exact (by decide : (0 : ZMod 10007) ≠ 1) hh
  change ((Int.castRingHom ℂ).mapMatrix A).det ≠ 0
  rw [← RingHom.map_det]
  exact Int.cast_ne_zero.mpr hd

theorem rank_lower (x : Vec) (rows : Fin k → Row) (Y : Fin k → Vec)
    (h : ∀ i j, directional x (Y j) (rows i) % 10007 = if i = j then 1 else 0) :
    k ≤ (jac (atPoint (liftVec x))).rank := by
  let J := jac (atPoint (liftVec x))
  let B : Matrix (Fin 150) (Fin k) ℂ := Matrix.of fun i j => (Y j i : ℂ)
  let A : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j => directional x (Y j) (rows i)
  have eq : (J * B).submatrix rows id = A.map (Int.castRingHom ℂ) := by
    ext i j
    exact directional_eq x (Y j) (rows i)
  have hl := (J * B).rank_submatrix_le rows id
  rw [eq, rank_of_det_ne_zero (mod_det A h), Fintype.card_fin] at hl
  exact hl.trans (Matrix.rank_mul_le_left _ _)

theorem syzygy_minor (x : Vec) (a : Fin k → Fin 5) (b : Fin k → Row)
    (B : Matrix (Fin k) (Fin k) ℤ)
    (h : ∀ i j, (∑ l, syzygyValue x (a i) (b l) * B l j) % 10007 =
      if i = j then 1 else 0) :
    ((relations (liftVec x)).submatrix a b).det ≠ 0 := by
  let A : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j => syzygyValue x (a i) (b j)
  have e : (relations (liftVec x)).submatrix a b = A.map (Int.castRingHom ℂ) := by
    ext i j
    exact syzygyValue_eq _ _ _
  have hn := mod_det (A * B) h
  rw [Matrix.map_mul, Matrix.det_mul] at hn
  rw [e]
  exact left_ne_zero_of_mul hn

theorem component_dimension {l : ℕ} (hk : k ≤ 5) (hkl : k+l = 75)
    (x : Vec) (a : Fin k → Fin 5) (b : Fin k → Row)
    (hzero : ∀ q, evaluate q x = 0)
    (hsy : ((relations (liftVec x)).submatrix a b).det ≠ 0)
    (hjac : l ≤ (jac (atPoint (liftVec x))).rank) :
    ∃ P ∈ (vanishingIdeal ℂ (ccdZeroLocus 5 6)).minimalPrimes,
      atPoint (liftVec x) ∈ zeroLocus ℂ P ∧ CCSD.krullDim (zeroLocus ℂ P) = 75 + k := by
  have he (q : Row) : eval (liftVec x) (ccdQuad ℂ 5 6 q) = 0 := by
    rw [evaluate_eq, hzero, Int.cast_zero]
  obtain ⟨P,hP,hx,lo⟩ := local_lower hk _ he a b hsy
  have hi := @local_upper _ P hP.1.1 hP.1.2 hx
  refine ⟨P, hP, hx, le_antisymm ?_ lo⟩
  have ht : CCSD.krullDim (zeroLocus ℂ P) + l ≤ 150 := (Nat.add_le_add_left hjac _).trans hi
  omega


abbrev Missing := Fin 5 × Pair 6
def equationAt (a : Missing) : Row :=
  (quadOfEmb (Fin.succAboveOrderEmb a.1), quadOfEmb (complementEmb a.2))

theorem equationAt_surjective : Function.Surjective equationAt := by
  refine ((Fintype.bijective_iff_injective_and_card equationAt).mpr ⟨?_, ?_⟩).2
  · have hh : ∀ i j : Fin 5, quadOfEmb (Fin.succAboveOrderEmb i) =
        quadOfEmb (Fin.succAboveOrderEmb j) → i = j := by decide +kernel
    have hv : ∀ p q : Pair 6, quadOfEmb (complementEmb p) =
        quadOfEmb (complementEmb q) → p = q := by decide +kernel
    exact fun _ _ he => Prod.ext (hh _ _ (congrArg Prod.fst he)) (hv _ _ (congrArg Prod.snd he))
  · rw [Fintype.card_prod, card_pair, Fintype.card_fin, card_quadExc]
    decide

def evalAtMissing (x : Vec) (a : Missing) : ℤ :=
  ∑ i : Fin 3, ∑ j : Fin 3, quadraticTerm (entry x)
    (Fin.succAboveOrderEmb a.1) (complementEmb a.2) i j

theorem vanish (x : Vec) (h : ∀ a, evalAtMissing x a = 0) : ∀ q, evaluate q x = 0 := by
  intro q
  obtain ⟨a,rfl⟩ := equationAt_surjective q
  simpa only [evaluate, equationAt, quadEmb_ofEmb, evalAtMissing] using h a

def derivAtMissing (x y : Vec) (a : Missing) : ℤ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    let f := quadFactors (Fin.succAboveOrderEmb a.1) (complementEmb a.2) i j
    signed (decide (i=1) ^^ decide (j=1))
      (crossTerm x y (f false).1 (f false).2 + crossTerm x y (f true).1 (f true).2)

theorem certify (x : Vec) (rows : Fin k → Missing) (Y : Fin k → Vec)
    (h : ∀ i j, derivAtMissing x (Y j) (rows i) % 10007 = if i = j then 1 else 0) :
    k ≤ (jac (atPoint (liftVec x))).rank := by
  apply rank_lower x (equationAt ∘ rows) Y
  simpa only [Function.comp_apply, directional, equationAt, quadEmb_ofEmb, derivAtMissing] using h

end FormalChemResearch.CoupledCluster.Ordered
