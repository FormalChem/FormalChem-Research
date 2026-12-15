import Conjectures.CoupledCluster.CCBeH2N2TensorCert

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace W4_CoupledCluster.CCBeH2ActiveBridge

open Matrix Metric CCIntervalNorm CCIntervalNorm.PackedInt CCBeH2N2TensorCert
open CCFullCCSDTopology CCGlobalTopology CCMajorant
open scoped InnerProductSpace Matrix.Norms.L2Operator

/- The integral unit is 10⁻¹² hartree. The labels are the C₂ᵥ characters
A₁, B₂, A₁, B₁ encoded by two bits. The frozen 1a₁ orbital contributes
2(pq|cc) - (pc|cq) to h; its scalar energy cancels in the projection. -/
abbrev Orb := Fin 4
def character : Orb → ℕ := ![0,3,0,2]
def scale : ℤ := 1000000000000

structure BeH2ActiveIntegrals where
  h : Orb → Orb → ℤ
  g : Orb → Orb → Orb → Orb → ℤ
  symH : ∀ p q, h p q = h q p
  symG : ∀ p q r s, g p q r s = g q p r s ∧ g p q r s = g r s p q
  selH : ∀ p q, character p ≠ character q → h p q = 0
  selG : ∀ p q r s, character p ^^^ character q ≠ character r ^^^ character s →
    g p q r s = 0

abbrev Det := List ℕ
def ref : Det := [0,1,2,3]
def topDet : Det := [4,5,6,7]
def sd : Fin 6 → Det :=
  ![[1,2,3,4],[0,2,3,5],[2,3,4,5],[2,3,6,7],[0,1,4,5],[0,1,6,7]]
def other : Fin 20 → Det :=
  ![[1,2,3,6],[0,2,3,7],[0,1,3,4],[0,1,3,6],[0,1,2,5],[0,1,2,7],
    [2,3,4,7],[2,3,5,6],[1,3,4,6],[1,2,4,5],[1,2,4,7],[1,2,5,6],[1,2,6,7],
    [0,3,4,5],[0,3,4,7],[0,3,5,6],[0,3,6,7],[0,2,5,7],[0,1,4,7],[0,1,5,6]]
def ta : Det := [1,4,6,7]
def tb : Det := [0,5,6,7]
def triples : Fin 8 → Det :=
  ![ta,tb,[3,4,5,6],[3,4,6,7],[2,4,5,7],[2,5,6,7],[1,4,5,6],[0,4,5,7]]
def basis : List Det :=
  ref :: (List.ofFn sd ++ List.ofFn other ++ List.ofFn triples ++ [topDet])
def orb (p : ℕ) := Fin.ofNat 4 (p/2)
def rep (d : Det) := d.foldr (fun p r => character (orb p) ^^^ r) 0

theorem determinant_basis : basis.length = 36 ∧ basis.Nodup ∧
    (∀ d ∈ basis, d.length = 4 ∧ d.Pairwise (· < ·) ∧ (∀ p ∈ d, p < 8) ∧
      (d.filter (fun p => p % 2 == 1)).length = 2) ∧
    (∀ i, rep (sd i) = 0 ∧ ((sd i).filter (· ≥ 4)).length = if i.val < 2 then 1 else 2) ∧
    (∀ i, rep (other i) ≠ 0 ∧ ((other i).filter (· ≥ 4)).length = if i.val < 6 then 1 else 2) := by
  decide +kernel

def diff (a b : Det) := a.filter (· ∉ b)
def crosses (a b : Det) := (diff a b).foldr (fun p n => a.idxOf p + n) 0
def sign (a b : Det) : ℤ := (-1)^(crosses a b + crosses b a)
/-- Every determinant is oriented by exciting the reference with ordered
particles and reverse-ordered annihilators. -/
def phase (a b : Det) : ℤ := sign ref a * sign ref b * sign a b

variable (I : BeH2ActiveIntegrals)
def direct (p q r s : ℕ) :=
  if p%2 = r%2 ∧ q%2 = s%2 then I.g (orb p) (orb r) (orb q) (orb s) else 0
def anti (p q r s : ℕ) := direct I p q r s - direct I p q s r
def total (l : Det) (f : ℕ → ℤ) := (l.map f).sum
/-- Slater–Condon matrix in integral units. The character blocks are disjoint. -/
def entry (a b : Det) : ℤ :=
  if rep a = rep b then
    match diff a b, diff b a with
    | [], [] => total a fun p => I.h (orb p) (orb p) +
        total (a.filter (p < ·)) fun q => anti I p q p q
    | [p], [q] => phase a b * ((if p%2 = q%2 then I.h (orb p) (orb q) else 0) +
        total (a.filter (· ∈ b)) fun k => anti I p k q k)
    | [p,q], [r,s] => phase a b * anti I p q r s
    | _, _ => 0
  else 0

noncomputable def hartree (z : ℤ) : ℝ := (z : ℝ) / scale
noncomputable def hop (a b : Det) := hartree (entry I a b)
def det (i : Fin 36) := basis[i.val]!
noncomputable def beh2Ham : RMat 36 36 := fun i j => hop I (det i) (det j)

/- A path is a term in a product of commuting factors 1 + tᵢ τᵢ.
An occupied hole or particle can be used only once. The inverse factors
on the bra have the reverse transition and negative sign. -/
structure Path (n : ℕ) where
  d : Det
  s : ℤ
  ids : List (Fin n)
  deriving DecidableEq, Repr

variable {n : ℕ}
def addStep (bra : Bool) (D : Det) (i : Fin n) (p : Path n) : List (Path n) :=
  let u := if bra then diff D ref else diff ref D
  let v := if bra then diff ref D else diff D ref
  if u.all (· ∈ p.d) && v.all (· ∉ p.d) then
    let d := (List.range 8).filter fun a => (a ∈ p.d ∧ a ∉ u) ∨ a ∈ v
    [⟨d, (if bra then -1 else 1) * phase d p.d * p.s, i :: p.ids⟩]
  else []

def expand (l₀ : List (Fin n)) (bra : Bool) (f : Fin n → Det) (d : Det) : List (Path n) :=
  l₀.foldl (fun l i => l ++ l.flatMap (addStep bra (f i) i)) [⟨d,1,[]⟩]


def paths (bra : Bool) (f : Fin n → Det) (d : Det) :=
  expand (List.finRange n) bra f d

noncomputable section

def value (t : Fin n → ℝ) (ψ : Det → ℝ) (l : List (Path n)) :=
  (l.map (fun p => (p.s : ℝ) * (p.ids.map t).prod * ψ p.d)).sum

abbrev AllAmp := E 6 × (Fin 20 → ℝ)
def lift (t : E 6) : AllAmp := (t,0)

def applyExp (bra : Bool) (t : AllAmp) (ψ : Det → ℝ) (d : Det) : ℝ := by
  classical
  exact value t.2 (fun a => value t.1 ψ (paths bra sd a))
    (expand ((List.finRange 20).filter fun i => t.2 i ≠ 0) bra other d)

/-- Singles and doubles projection of exp(-T) H exp(T) on all 36 states.
Each of the two rank-one factors for a given excitation squares to zero
after subtracting the identity. The expansion terminates at degree four
since H lowers excitation rank by at most two. -/
def beh2CCSD (t : AllAmp) : AllAmp :=
  let proj := applyExp true t fun a => applyExp false t (hop I a) ref
  (WithLp.toLp 2 fun i => proj (sd i), fun i => proj (other i))

private theorem apply_lift (bra : Bool) (t : E 6) (ψ : Det → ℝ) (d : Det) :
    applyExp bra (lift t) ψ d = value t ψ (paths bra sd d) := by
  classical
  simp [applyExp, lift, expand, value, paths]

def ci (t : E 6) (a : Det) :=
  hop I a ref + (∑ j, hop I a (sd j) * t j) +
  hop I a (sd 2) * t 0 * t 1 +
  hop I a ta * t 0 * t 5 + hop I a tb * t 1 * t 5 +
  hop I a topDet * (t 2 * t 5 + t 3 * t 4 + t 0 * t 1 * t 5)

def beh2Poly6 (t : E 6) : E 6 := WithLp.toLp 2 fun i =>
  ci I t (sd i) - t i * ci I t ref +
  if i = 2 then t 0 * t 1 * ci I t ref - t 0 * ci I t (sd 1) - t 1 * ci I t (sd 0)
  else 0


private theorem ket : paths false sd ref =
    [⟨ref,1,[]⟩,⟨sd 0,1,[0]⟩,⟨sd 1,1,[1]⟩,⟨sd 2,1,[1,0]⟩,
     ⟨sd 2,1,[2]⟩,⟨sd 3,1,[3]⟩,⟨sd 4,1,[4]⟩,⟨topDet,1,[4,3]⟩,
     ⟨sd 5,1,[5]⟩,⟨ta,1,[5,0]⟩,⟨tb,1,[5,1]⟩,⟨topDet,1,[5,1,0]⟩,⟨topDet,1,[5,2]⟩] := by
  decide +kernel

private theorem bra : ∀ i, paths true sd (sd i) =
    if i = 2 then [⟨sd i,1,[]⟩,⟨sd 1,-1,[0]⟩,⟨sd 0,-1,[1]⟩,⟨ref,1,[1,0]⟩,⟨ref,-1,[i]⟩]
    else [⟨sd i,1,[]⟩,⟨ref,-1,[i]⟩] := by decide +kernel

private theorem ket_action (t : E 6) (a : Det) :
    applyExp false (lift t) (hop I a) ref = ci I t a := by
  rw [apply_lift, ket]
  simp [value, ci, Fin.sum_univ_succ]
  ring

private theorem forbidden (t : E 6) {a : Det} (h : rep a ≠ 0) : ci I t a = 0 := by
  have hz (b : Det) (hb : rep b = 0) : hop I a b = 0 := by
    simp [hop, hartree, entry, hb, h]
  have hs (j) := hz (sd j) (determinant_basis.2.2.2.1 j).1
  simp [ci, hs, hz ref (by decide), hz ta (by decide), hz tb (by decide),
    hz topDet (by decide)]

theorem beh2_symmetry_closure (t : E 6) : beh2CCSD I (lift t) = lift (beh2Poly6 I t) := by
  have h : ∀ i, ∀ p ∈ paths true sd (other i), rep p.d ≠ 0 := by decide +kernel
  simp only [beh2CCSD, ket_action]
  simp only [apply_lift]
  apply Prod.ext
  · ext i
    change value t (ci I t) (paths true sd (sd i)) = _
    rw [bra]
    by_cases hi : i = 2 <;> simp [lift, beh2Poly6, hi, value] <;> ring
  · funext i
    change value t (ci I t) (paths true sd (other i)) = 0
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    rw [forbidden I t (h i p hp), mul_zero]

theorem beh2_lift_zero {t : E 6} (ht : beh2Poly6 I t = 0) : beh2CCSD I (lift t) = 0 := by
  rw [beh2_symmetry_closure, ht]
  rfl


variable {m k : ℕ}

/- Unnormalised symmetric derivatives. The first input varies fastest.
Each occurrence of a monomial contributes once per permutation, including
repeated indices. -/
def numMat (Z : ZMat m n) (d : ℤ := scale) : RMat m n :=
  (d : ℝ)⁻¹ • realMatrix Z

def contract (t : E m) (v : Fin (m^k) → ℤ) : ℝ :=
  ∑ j, hartree (v j) * ∏ a : Fin k, t (finFunctionFinEquiv.symm j a)

def spike (f : Fin k → Fin m) (z : ℤ) (j : Fin (m^k)) :=
  if j = finFunctionFinEquiv f then z else 0

def pair (p q : Fin m) (z : ℤ) : Fin (m^2) → ℤ :=
  spike ![p,q] z + spike ![q,p] z

def triple (p q r : Fin m) (z : ℤ) : Fin (m^3) → ℤ :=
  spike ![p,q,r] z + spike ![p,r,q] z + spike ![q,p,r] z +
  spike ![q,r,p] z + spike ![r,p,q] z + spike ![r,q,p] z

def rowSum (f : Fin n → Fin m → ℤ) : Fin m → ℤ := fun j => sumZ fun i => f i j

private theorem sum_eq (f : Fin n → ℤ) : sumZ f = ∑ i, f i := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih]
    exact Fin.foldr_succ ..

private theorem hartree_add (a b : ℤ) : hartree (a+b) = hartree a + hartree b := by
  simp [hartree, add_div]

private theorem hartree_neg (a : ℤ) : hartree (-a) = -hartree a := by
  simp [hartree, neg_div]

private theorem hartree_zero : hartree 0 = 0 := by simp [hartree]

private theorem cadd (t : E m) (u v : Fin (m^k) → ℤ) :
    contract t (u + v) = contract t u + contract t v := by
  simp [contract, hartree_add, add_mul, Finset.sum_add_distrib]

private theorem csum (t : E m) (f : Fin n → Fin (m^k) → ℤ) :
    contract t (rowSum f) = ∑ i, contract t (f i) := by
  simp only [contract, rowSum, sum_eq, hartree, Int.cast_sum, Finset.sum_div,
    Finset.sum_mul]
  exact Finset.sum_comm

private theorem cspike (t : E m) (f : Fin k → Fin m) (z : ℤ) :
    contract t (spike f z) = hartree z * ∏ a, t (f a) := by
  unfold contract
  rw [Finset.sum_eq_single (finFunctionFinEquiv f)]
  · simp [spike]
  · intro j _ h
    simp [spike, h, hartree_zero]
  · simp

private theorem cpair (t : E m) (p q : Fin m) (z : ℤ) :
    contract t (pair p q z) = 2 * hartree z * t p * t q := by
  simp [pair, cadd, cspike, Fin.prod_univ_succ]
  ring

private theorem ctriple (t : E m) (p q r : Fin m) (z : ℤ) :
    contract t (triple p q r z) = 6 * hartree z * t p * t q * t r := by
  simp [triple, cadd, cspike, Fin.prod_univ_succ]
  ring

private theorem num_apply (Z : ZMat m n) (i j) :
    numMat Z scale i j = hartree (Z i j) := by
  simp [numMat, hartree, realMatrix, div_eq_inv_mul]

private theorem tapply (Z : ZMat m (m^k)) (t : E m) (i : Fin m) :
    tensorMap (k := k) (numMat Z) (fun _ => t) i = contract t (Z i) := by
  simp only [tensorMap_apply, num_apply, contract]


def src : ZMat 6 1 := fun i _ => entry I (sd i) ref
def lin : ZMat 6 6 := fun i j =>
  entry I (sd i) (sd j) + (if j = i then -entry I ref ref else 0) +
    (if i = 2 then (if j = 0 then -entry I (sd 1) ref else 0) +
      (if j = 1 then -entry I (sd 0) ref else 0) else 0)

def d2 : ZMat 6 (6^2) := fun i =>
  pair 0 1 (entry I (sd i) (sd 2)) + pair 0 5 (entry I (sd i) ta) +
  pair 1 5 (entry I (sd i) tb) + pair 2 5 (entry I (sd i) topDet) +
  pair 3 4 (entry I (sd i) topDet) +
  (rowSum fun j => pair i j (-entry I ref (sd j))) +
  if i = 2 then pair 0 1 (entry I ref ref) +
    (rowSum fun j => pair 0 j (-entry I (sd 1) (sd j))) +
    (rowSum fun j => pair 1 j (-entry I (sd 0) (sd j)))
  else 0

def d3 : ZMat 6 (6^3) := fun i =>
  triple 0 1 5 (entry I (sd i) topDet) + triple i 0 1 (-entry I ref (sd 2)) +
  if i = 2 then (rowSum fun j => triple 0 1 j (entry I ref (sd j))) +
    triple 0 0 1 (-entry I (sd 1) (sd 2)) + triple 1 0 1 (-entry I (sd 0) (sd 2)) +
    triple 0 0 5 (-entry I (sd 1) ta) + triple 0 1 5 (-entry I (sd 1) tb) +
    triple 1 0 5 (-entry I (sd 0) ta) + triple 1 1 5 (-entry I (sd 0) tb)
  else 0

def d4 : ZMat 6 6 := fun i _ => if i = 2 then 4 * entry I ref (sd 2) else 0

private theorem support_inj : Function.Injective support4 := by
  intro i j
  exact (show ∀ a b, support4 a = support4 b → a = b by decide +kernel) i j

private theorem pad_sum (z : Fin 6 → ℤ) (f : Fin (6^4) → ℝ) :
    (∑ j, (Function.extend support4 z (fun _ => 0) j : ℤ) * f j) =
    ∑ j, (z j : ℝ) * f (support4 j) := by
  classical
  symm
  refine Fintype.sum_of_injective support4 support_inj _ _ ?_ ?_
  · intro j hj
    rw [Function.extend_apply' _ _ _ hj]; simp
  · intro i
    rw [support_inj.extend_apply]

def raw2 : Deriv 6 2 := tensorMap (numMat (d2 I))
def raw3 : Deriv 6 3 := tensorMap (numMat (d3 I))
def raw4 : Deriv 6 4 := tensorMap (numMat (pad support4 (d4 I)))
def A := numMat (lin I)
def b := column (numMat (src I))

private theorem fourth_eval (t : E 6) (i) :
    raw4 I (fun _ => t) i =
      if i = 2 then 24 * hop I ref (sd 2) * (t 0)^2 * (t 1)^2 else 0 := by
  have he (j : Fin 6) : (∏ a : Fin 4, t (finFunctionFinEquiv.symm (support4 j) a)) =
      (t 0)^2 * (t 1)^2 := by
    have h : ∀ (l : Fin 6) (a : Fin 4), finFunctionFinEquiv.symm (support4 l) a =
        (![![1,1,0,0],![1,0,1,0],![0,1,1,0],![1,0,0,1],![0,1,0,1],![0,0,1,1]] :
          Fin 6 → Fin 4 → Fin 6) l a := by decide +kernel
    simp only [h]
    fin_cases j <;> simp [Fin.prod_univ_succ] <;> ring
  rw [raw4, tensorMap_apply]
  simp only [num_apply, hartree, div_eq_mul_inv, mul_assoc, pad]
  rw [pad_sum]
  simp only [he]
  by_cases hi : i = 2 <;> simp [d4, hi, hop, hartree]
  ring

private theorem linear_eval (t : E 6) (i) : matCLM (A I) t i =
    (∑ j, hop I (sd i) (sd j) * t j) - hop I ref ref * t i +
    if i = 2 then -(hop I (sd 1) ref * t 0) - hop I (sd 0) ref * t 1 else 0 := by
  change (∑ j, A I i j * t j) = _
  by_cases hi : i = 2 <;>
    simp [A, num_apply, lin, hi, hartree_add, apply_ite hartree, hartree_neg, hartree_zero,
      add_mul, Finset.sum_add_distrib, ite_mul, hop] <;> ring

private theorem pair_sum (v : Fin 6 → ℤ) (t : E 6) (i : Fin 6) :
    (∑ j, 2 * hartree (-v j) * t i * t j) = -(2 * t i * ∑ j, hartree (v j) * t j) := by
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hartree_neg]
  ring

private theorem triple_sum (v : Fin 6 → ℤ) (t : E 6) :
    (∑ j, 6 * hartree (v j) * t 0 * t 1 * t j) = 6 * t 0 * t 1 * ∑ j, hartree (v j) * t j := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem beh2_taylor (t : E 6) :
    beh2Poly6 I t = b I + matCLM (A I) t + ((2 : ℝ)⁻¹ • raw2 I (fun _ => t) +
      (6 : ℝ)⁻¹ • raw3 I (fun _ => t) + (24 : ℝ)⁻¹ • raw4 I (fun _ => t)) := by
  have h₁ : entry I ref ta = 0 := by rfl
  have h₂ : entry I ref tb = 0 := by rfl
  have h₃ : entry I ref topDet = 0 := by rfl
  have h₄ : entry I (sd 0) topDet = 0 := by rfl
  have h₅ : entry I (sd 1) topDet = 0 := by rfl
  ext i
  simp only [beh2Poly6, WithLp.ofLp_toLp, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, linear_eval, fourth_eval, raw2, raw3, tapply, b, column, num_apply, src]
  by_cases hi : i = 2 <;>
    simp only [d2, d3, hi, ↓reduceIte, cadd, cpair, ctriple, csum, pair_sum, triple_sum, ci, hop,
      h₁, h₂, h₃, h₄, h₅, hartree_zero, zero_mul, add_zero] <;>
    simp only [hartree_neg] <;> ring


def pre {k : ℕ} (e : E 6 ≃L[ℝ] E 6) (T : Deriv 6 k) : Deriv 6 k :=
  e.symm.toContinuousLinearMap.compContinuousMultilinearMap T

private theorem pre_apply {k : ℕ} (e : E 6 ≃L[ℝ] E 6) (T : Deriv 6 k) (v) :
    pre e T v = e.symm (T v) := rfl

theorem beh2_polynomial (e : E 6 ≃L[ℝ] E 6) (he : e.toContinuousLinearMap = matCLM (A I)) :
    beh2Poly6 I = polynomial (A I) (b I) (pre e (raw2 I)) (pre e (raw3 I)) (pre e (raw4 I)) := by
  funext t
  rw [beh2_taylor, polynomial, ← he]
  simp only [map_add, map_smul, pre_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]

/- Identify the factorial convention independently with the Fréchet
derivatives of the projected residual at zero. -/
def taylorSeries : FormalMultilinearSeries ℝ (E 6) (E 6)
  | 0 => ContinuousMultilinearMap.uncurry0 ℝ (E 6) (b I)
  | 1 => (continuousMultilinearCurryFin1 ℝ (E 6) (E 6)).symm (matCLM (A I))
  | 2 => (2 : ℝ)⁻¹ • raw2 I
  | 3 => (6 : ℝ)⁻¹ • raw3 I
  | 4 => (24 : ℝ)⁻¹ • raw4 I
  | _ + 5 => 0

private theorem series_at_zero :
    HasFiniteFPowerSeriesOnBall (beh2Poly6 I) (taylorSeries I) 0 5 1 := by
  apply HasFiniteFPowerSeriesOnBall.mk' _ (by simp)
  · intro t _
    rw [zero_add, beh2_taylor]
    simp [Finset.sum_range_succ, taylorSeries, add_assoc]
  · intro n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm]
    rfl

private theorem diagonal_derivative (j : ℕ) (t : E 6) :
    iteratedFDeriv ℝ j (beh2Poly6 I) 0 (fun _ => t) =
      (Nat.factorial j : ℝ) • taylorSeries I j (fun _ => t) := by
  rw [(series_at_zero I).toHasFPowerSeriesOnBall.iteratedFDeriv_eq_sum_of_completeSpace]
  simp [Fintype.card_perm, Nat.cast_smul_eq_nsmul]

theorem beh2_derivative_bridge (e : E 6 ≃L[ℝ] E 6)
    (he : e.toContinuousLinearMap = matCLM (A I)) :
    beh2Poly6 I = polynomial (A I) (b I)
      (pre e (iteratedFDeriv ℝ 2 (beh2Poly6 I) 0))
      (pre e (iteratedFDeriv ℝ 3 (beh2Poly6 I) 0))
      (pre e (iteratedFDeriv ℝ 4 (beh2Poly6 I) 0)) := by
  funext t
  nth_rw 1 [beh2_polynomial I e he]
  simp only [polynomial, pre_apply, diagonal_derivative]
  norm_num [taylorSeries, Nat.factorial, smul_smul]

set_option synthInstance.maxSize 4096
abbrev X := E 6
def curry2 : Deriv 6 2 →L[ℝ] Be274.Bilin X :=
  (ContinuousLinearMap.compL ℝ X _ _ (continuousMultilinearCurryFin1 ℝ X X).toContinuousLinearEquiv.toContinuousLinearMap).comp
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => X) X).toContinuousLinearEquiv.toContinuousLinearMap
def curry3 : Deriv 6 3 →L[ℝ] Be274.Trilin X :=
  (ContinuousLinearMap.compL ℝ X (Deriv 6 2) (Be274.Bilin X) curry2).comp
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 3 => X) X).toContinuousLinearEquiv.toContinuousLinearMap
def curry4 (T : Deriv 6 4) : Be274.Quadlin X := curry3.comp T.curryLeft

private theorem curry2_eq (T : Deriv 6 2) (x y : X) : curry2 T x y = T ![x,y] := by
  change T (Fin.cons x (Fin.snoc 0 y)) = _
  congr 1
  funext j
  fin_cases j <;> rfl

private theorem curry3_eq (T : Deriv 6 3) (x y z : X) : curry3 T x y z = T ![x,y,z] := by
  change curry2 (T.curryLeft x) y z = _
  rw [curry2_eq]
  rfl

private theorem curry4_eq (T : Deriv 6 4) (x : X) : curry4 T x x x x = T (fun _ => x) := by
  change curry3 (T.curryLeft x) x x x = _
  rw [curry3_eq, ContinuousMultilinearMap.curryLeft_apply]
  congr 1
  funext j
  fin_cases j <;> rfl

theorem beh2_ccsdResidual (e : X ≃L[ℝ] X) (he : e.toContinuousLinearMap = matCLM (A I))
    {U : Deriv 6 2} {V : Deriv 6 3} {W : Deriv 6 4}
    (h : beh2Poly6 I = polynomial (A I) (b I) U V W) (t : X) :
    beh2Poly6 I t = e (ccsdResidual (e.symm (b I)) (curry2 U) (curry3 V) (curry4 W) t) := by
  have h₂ : (![t,t] : Fin 2 → X) = fun _ => t := by funext i; fin_cases i <;> rfl
  have h₃ : (![t,t,t] : Fin 3 → X) = fun _ => t := by funext i; fin_cases i <;> rfl
  rw [h, polynomial, ccsdResidual, curry2_eq, curry3_eq, curry4_eq, h₃, h₂, ← he]
  simp only [map_add, map_smul, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, one_div, add_assoc]


/- Coordinates of the shifted bilinear map and the symmetric radial form. -/
abbrev Ix := Fin 6
def pos2 (i j : Ix) : Fin 36 := ⟨i.val + 6*j.val, by omega⟩
def pos3 (i j k : Ix) : Fin 216 := ⟨i.val + 6*j.val + 36*k.val, by omega⟩
def gaugeNum (M : ZMat 6 36) : ZMat 6 36 := fun i u =>
  let j := (finFunctionFinEquiv (m := 6) (n := 2)).symm u 0
  let k := (finFunctionFinEquiv (m := 6) (n := 2)).symm u 1
  58 * M i u + 171 * (M j (pos2 i k) + M k (pos2 j i))

def radialNum (M : ZMat 6 216) : ZMat 36 36 := fun u v =>
  let i := (Be274.rows u).1
  let j := (Be274.rows u).2
  let k := (Be274.rows v).1
  let l := (Be274.rows v).2
  M i (pos3 j k l) + M j (pos3 i k l) + M k (pos3 j i l) + M l (pos3 j k i)

private def two : Ix × Ix ≃ Fin (6^2) where
  toFun p := pos2 p.1 p.2
  invFun u := ((finFunctionFinEquiv (m := 6) (n := 2)).symm u 0,
    (finFunctionFinEquiv (m := 6) (n := 2)).symm u 1)
  left_inv := by rintro ⟨i,j⟩; revert i j; decide +kernel
  right_inv := by intro u; revert u; decide +kernel

private def three : Ix × Ix × Ix ≃ Fin (6^3) where
  toFun p := pos3 p.1 p.2.1 p.2.2
  invFun u := ((finFunctionFinEquiv (m := 6) (n := 3)).symm u 0,
    (finFunctionFinEquiv (m := 6) (n := 3)).symm u 1,
    (finFunctionFinEquiv (m := 6) (n := 3)).symm u 2)
  left_inv := by rintro ⟨i,j,k⟩; revert i j k; decide +kernel
  right_inv := by intro u; revert u; decide +kernel

private theorem two_apply (M : RMat 6 (6^2)) (x y : X) (i) :
    curry2 (tensorMap M) x y i = ∑ j, ∑ k, M i (pos2 j k) * (x j * y k) := by
  rw [curry2_eq, tensorMap_apply, ← two.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  change M i (pos2 j k) * (x (two.symm (two (j,k))).1 * y (two.symm (two (j,k))).2) = _
  rw [two.symm_apply_apply]

private theorem three_apply (M : RMat 6 (6^3)) (x : X) (i) :
    curry3 (tensorMap M) x x x i = ∑ j, ∑ k, ∑ l, M i (pos3 j k l) * (x j * x k * x l) := by
  rw [curry3_eq, tensorMap_apply, ← three.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => ?_
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  change M i (pos3 j k l) * (x (three.symm (three (j,k,l))).1 *
    x (three.symm (three (j,k,l))).2.1 * x (three.symm (three (j,k,l))).2.2) = _
  rw [three.symm_apply_apply]

private theorem inner_sum (x y : X) : ⟪x,y⟫_ℝ = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]


private theorem gauge_eval (M : ZMat 6 36) (d : ℤ) (x : X) :
    gaugeShift (curry2 (tensorMap (numMat M d))) (171/200) x x =
      tensorMap (k := 2) (numMat (gaugeNum M) (400*d)) (fun _ => x) := by
  let C := curry2 (tensorMap (numMat M d))
  have hd (i : Ix) : gaugeTranspose C x x i =
      (1/2 : ℝ) * ((∑ j, ∑ k, numMat M d j (pos2 i k) * x k * x j) +
        ∑ k, ∑ j, numMat M d k (pos2 j i) * x j * x k) := by
    have h := gaugeTranspose_inner C x x (EuclideanSpace.single i 1)
    rw [EuclideanSpace.inner_single_right, inner_sum, inner_sum] at h
    simpa [C, two_apply, PiLp.single_apply, ite_mul, mul_ite, Finset.sum_mul] using h
  have hg (i j k : Ix) : gaugeNum M i (pos2 j k) =
      58 * M i (pos2 j k) + 171 * (M j (pos2 i k) + M k (pos2 j i)) := by
    change 58 * M i (pos2 j k) + 171 * (M (two.symm (two (j,k))).1
      (pos2 i (two.symm (two (j,k))).2) + M (two.symm (two (j,k))).2
      (pos2 (two.symm (two (j,k))).1 i)) = _
    rw [two.symm_apply_apply]
  have hxx : (![x,x] : Fin 2 → X) = fun _ => x := by funext i; fin_cases i <;> rfl
  rw [← hxx, ← curry2_eq]
  ext i
  change (1-(171/200 : ℝ))* C x x i + (171/200 : ℝ)*gaugeTranspose C x x i = _
  rw [hd, Finset.sum_comm (f := fun k j => numMat M d k (pos2 j i) * x j * x k)]
  simp only [C, two_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp [numMat, realMatrix, hg, _root_.mul_inv_rev]
  ring

private def fourSum (f : Ix → Ix → Ix → Ix → ℝ) := ∑ i, ∑ j, ∑ k, ∑ l, f i j k l

private theorem radial_perm (f : Ix → Ix → Ix → Ix → ℝ) :
    fourSum (fun i j k l => f j i k l) = fourSum f ∧
    fourSum (fun i j k l => f k j i l) = fourSum f ∧
    fourSum (fun i j k l => f l j k i) = fourSum f := by
  unfold fourSum
  refine ⟨Finset.sum_comm, ?_, ?_⟩
  · rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem form_sum (H : RMat 36 36) (x : X) :
    Be274.form H x = fourSum fun i j k l =>
      x i * x j * (H (Be274.rows.symm (i,j)) (Be274.rows.symm (k,l)) * (x k * x l)) := by
  have rows_sum (f : Fin 36 → ℝ) : (∑ i, f i) =
      ∑ i, ∑ j, f (Be274.rows.symm (i,j)) := by
    have he := Be274.rows.symm.sum_comp f
    rw [Fintype.sum_prod_type] at he
    exact he.symm
  unfold Be274.form dotProduct
  rw [rows_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change _ * (∑ u, H (Be274.rows.symm (i,j)) u * Be274.square x u) = _
  rw [rows_sum]
  simp [Be274.square, Finset.mul_sum]

private theorem radial_eval (M : ZMat 6 216) (d : ℤ) (x : X) :
    ⟪curry3 (tensorMap (numMat M d)) x x x, x⟫_ℝ =
      Be274.form (numMat (radialNum M) (4*d)) x := by
  let f := fun i j k l => numMat M d i (pos3 j k l) * (x j * x k * x l) * x i
  have hp := radial_perm f
  have h : ⟪curry3 (tensorMap (numMat M d)) x x x, x⟫_ℝ = fourSum f := by
    simp only [fourSum, f, inner_sum, three_apply, Finset.sum_mul]
  rw [h, form_sum]
  calc
    _ = (fourSum f + fourSum (fun i j k l => f j i k l) +
        fourSum (fun i j k l => f k j i l) + fourSum (fun i j k l => f l j k i)) / 4 := by
          rw [hp.1, hp.2.1, hp.2.2]; ring
    _ = _ := by
      simp only [fourSum, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      simp [f, numMat, radialNum, realMatrix, _root_.mul_inv_rev]
      ring

theorem beh2_coordinates (M : ZMat 6 36) (N : ZMat 6 216) (d : ℤ) (P : RMat 6 (6^4)) :
    Be274.Coordinates (curry2 (tensorMap (numMat M d))) (curry3 (tensorMap (numMat N d)))
      (curry4 (tensorMap P)) (numMat (gaugeNum M) (400*d)) (numMat (radialNum N) (4*d)) P :=
  ⟨gauge_eval M d, radial_eval N d, curry4_eq _⟩


/- Exact arithmetic certificates. -/
def mm (P : ZMat m k) (Z : ZMat k n) : ZMat m n :=
  fun i j => sumZ fun l => P i l * Z l j

private theorem mm_eq (P : ZMat m k) (Z : ZMat k n) : mm P Z = P * Z := by
  ext i j
  exact sum_eq _

def gap (Z : ZMat m n) (d : ℤ) (B : ZMat m n) : ZMat m n :=
  fun i j => 100000000 * Z i j - d * B i j

def Near (Z : ZMat m n) (d : ℤ) (B : ZMat m n) (p : ℤ) : Prop :=
  squares (gap Z d B) ≤ (p*d)^2

instance (Z : ZMat m n) (d : ℤ) (B : ZMat m n) (p : ℤ) : Decidable (Near Z d B p) :=
  inferInstanceAs (Decidable (squares (gap Z d B) ≤ (p*d)^2))

private theorem sum_squares (Z : ZMat m n) :
    (squares Z : ℝ) = ∑ i, ∑ j, (Z i j : ℝ)^2 := by
  simp [squares, sum_eq, sq]

private theorem near_sound {Z : ZMat m n} {d p : ℤ} {B : ZMat m n}
    (hd : 0 < d) (hp : 0 ≤ p) (h : Near Z d B p) :
    frobeniusNorm (numMat Z d - ratMat B) ≤ p / 100000000 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp' : (0 : ℝ) ≤ p := by exact_mod_cast hp
  have he (i j) : (numMat Z d - ratMat B) i j =
      (gap Z d B i j : ℝ) / (100000000 * d) := by
    simp [gap, numMat, ratMat, realMatrix]
    field_simp
  have hz : (squares (gap Z d B) : ℝ) ≤ ((p : ℝ)*d)^2 := by
    unfold Near at h
    exact_mod_cast h
  rw [frobeniusNorm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  simp only [he, div_pow, ← Finset.sum_div, ← sum_squares]
  rw [div_le_iff₀ (by positivity)]
  exact hz.trans_eq (by ring)

private theorem pad_norm (Z B : ZMat 6 6) (d : ℤ) :
    frobeniusNorm (numMat (pad support4 Z) d - ratMat (pad support4 B)) =
      frobeniusNorm (numMat Z d - ratMat B) := by
  rw [frobeniusNorm_eq, frobeniusNorm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Eq.symm ?_
  simp only [numMat, realMatrix, ratMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
    pad, smul_eq_mul]
  refine Fintype.sum_of_injective support4 support_inj _ _ ?_ ?_
  · intro j hj
    rw [Function.extend_apply' _ _ _ hj, Function.extend_apply' _ _ _ hj]
    simp
  · intro j
    rw [support_inj.extend_apply, support_inj.extend_apply]

private theorem close {d : LinearData 6}
    (ha : Near (lin I) scale d.A 100) (hb : Near (src I) scale d.b 10) :
    CloseLinear d (A I) (b I) := by
  constructor
  · exact (near_sound (by decide) (by decide) ha).trans (by norm_num)
  · have h := near_sound (by decide) (by decide) hb
    rw [frobeniusNorm_eq] at h
    rw [EuclideanSpace.norm_eq]
    simp only [b, column, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    simp only [Fin.sum_univ_one, Matrix.sub_apply] at h
    exact h.trans (by norm_num)


namespace z262
def h : Orb → Orb → ℤ := ![
    ![-1658948095235, 0, 81438398156, 0],
    ![0, -1312708048032, 0, 0],
    ![81438398156, 0, -1099081297627, 0],
    ![0, 0, 0, -1106244723003]]
def g : Orb → Orb → Orb → Orb → ℤ := ![
  ![![![482412005277, 0, -48835658535, 0], ![0, 412297041326, 0, 0], ![-48835658535, 0, 290603196698, 0], ![0, 0, 0, 338291507450]],
    ![![0, 102402717928, 0, 0], ![102402717928, 0, 1396671775, 0], ![0, 1396671775, 0, 0], ![0, 0, 0, 0]],
    ![![-48835658535, 0, 25089268698, 0], ![0, -15603033923, 0, 0], ![25089268698, 0, 34303873103, 0], ![0, 0, 0, 25959341643]],
    ![![0, 0, 0, 30737759977], ![0, 0, 0, 0], ![0, 0, 0, 29206003203], ![30737759977, 0, 29206003203, 0]]],
  ![![![0, 102402717928, 0, 0], ![102402717928, 0, 1396671775, 0], ![0, 1396671775, 0, 0], ![0, 0, 0, 0]],
    ![![412297041326, 0, -15603033923, 0], ![0, 404121949848, 0, 0], ![-15603033923, 0, 334433063194, 0], ![0, 0, 0, 353528171088]],
    ![![0, 1396671775, 0, 0], ![1396671775, 0, 31961886842, 0], ![0, 31961886842, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 15398160971], ![0, 0, 0, 0], ![0, 15398160971, 0, 0]]],
  ![![![-48835658535, 0, 25089268698, 0], ![0, -15603033923, 0, 0], ![25089268698, 0, 34303873103, 0], ![0, 0, 0, 25959341643]],
    ![![0, 1396671775, 0, 0], ![1396671775, 0, 31961886842, 0], ![0, 31961886842, 0, 0], ![0, 0, 0, 0]],
    ![![290603196698, 0, 34303873103, 0], ![0, 334433063194, 0, 0], ![34303873103, 0, 462415699314, 0], ![0, 0, 0, 398626360514]],
    ![![0, 0, 0, 29206003203], ![0, 0, 0, 0], ![0, 0, 0, 57474505011], ![29206003203, 0, 57474505011, 0]]],
  ![![![0, 0, 0, 30737759977], ![0, 0, 0, 0], ![0, 0, 0, 29206003203], ![30737759977, 0, 29206003203, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 15398160971], ![0, 0, 0, 0], ![0, 15398160971, 0, 0]],
    ![![0, 0, 0, 29206003203], ![0, 0, 0, 0], ![0, 0, 0, 57474505011], ![29206003203, 0, 57474505011, 0]],
    ![![338291507450, 0, 25959341643, 0], ![0, 353528171088, 0, 0], ![25959341643, 0, 398626360514, 0], ![0, 0, 0, 449859041551]]]]
def mo : BeH2ActiveIntegrals := ⟨h,g, by decide +kernel, by decide +kernel,
  by decide +kernel, by decide +kernel⟩
def adj : ZMat 6 6 := ![
    ![9911330557083456776663210965819264408727510943262657496511, -589695878156103582811995496694329872723011909604583334418, -899051164453792979326506221528846820121762336021505575905, -211709938188798773395020333120489976941511326168412774215, 708347357884834289052926896409567143418165167038549439947, -62202653871455464212754389768725814860665616164421179383],
    ![-589695878156103582811995496694329872723011909604583334418, 9911330557083456776663210965819264408727510943262657496511, -899051164453792979326506221528846820121762336021505575905, -211709938188798773395020333120489976941511326168412774215, 708347357884834289052926896409567143418165167038549439947, -62202653871455464212754389768725814860665616164421179383],
    ![-899051164453792979326506221528846820121762336021505575905, -899051164453792979326506221528846820121762336021505575905, 3355305687393129003505697829677709879218097439661024732118, -191825817719633393895733825149212207511634634213035716963, -2452926172745793712764766962180056447891090293411046224662, 524964550873703113478731678591544918679561987492317129094],
    ![-211709938188798773395020333120489976941511326168412774215, -211709938188798773395020333120489976941511326168412774215, -191825817719633393895733825149212207511634634213035716963, 2802159326540333079493296564863514385977795706480946768493, 511584758145786899955660785218367378029874106619366593726, -1033925672619399013082253412120951496775703115478946474110],
    ![708347357884834289052926896409567143418165167038549439947, 708347357884834289052926896409567143418165167038549439947, -2452926172745793712764766962180056447891090293411046224662, 511584758145786899955660785218367378029874106619366593726, 20819583348058771597905954784730802739631246875531769143827, -4082023412952011327657930078145333186978593362711142801175],
    ![-62202653871455464212754389768725814860665616164421179383, -62202653871455464212754389768725814860665616164421179383, 524964550873703113478731678591544918679561987492317129094, -1033925672619399013082253412120951496775703115478946474110, -4082023412952011327657930078145333186978593362711142801175, 9956515871786776381422346546887631841832174160033526026938]]
def den : ℤ := 2705921242576351165119997299214517272391629567372710937051597898887137
end z262

namespace z265
def h : Orb → Orb → ℤ := ![
    ![-1658581753800, 0, 80187625255, 0],
    ![0, -1305052277241, 0, 0],
    ![80187625255, 0, -1097315271267, 0],
    ![0, 0, 0, -1103173424779]]
def g : Orb → Orb → Orb → Orb → ℤ := ![
  ![![![483638741514, 0, -48905741438, 0], ![0, 410520540323, 0, 0], ![-48905741438, 0, 289199401112, 0], ![0, 0, 0, 336588183508]],
    ![![0, 100683180151, 0, 0], ![100683180151, 0, 2133094983, 0], ![0, 2133094983, 0, 0], ![0, 0, 0, 0]],
    ![![-48905741438, 0, 24873353084, 0], ![0, -14574394417, 0, 0], ![24873353084, 0, 34110755608, 0], ![0, 0, 0, 26335751560]],
    ![![0, 0, 0, 30080838035], ![0, 0, 0, 0], ![0, 0, 0, 29139032583], ![30080838035, 0, 29139032583, 0]]],
  ![![![0, 100683180151, 0, 0], ![100683180151, 0, 2133094983, 0], ![0, 2133094983, 0, 0], ![0, 0, 0, 0]],
    ![![410520540323, 0, -14574394417, 0], ![0, 402784760694, 0, 0], ![-14574394417, 0, 335087319217, 0], ![0, 0, 0, 353789098104]],
    ![![0, 2133094983, 0, 0], ![2133094983, 0, 32610372401, 0], ![0, 32610372401, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 15516948688], ![0, 0, 0, 0], ![0, 15516948688, 0, 0]]],
  ![![![-48905741438, 0, 24873353084, 0], ![0, -14574394417, 0, 0], ![24873353084, 0, 34110755608, 0], ![0, 0, 0, 26335751560]],
    ![![0, 2133094983, 0, 0], ![2133094983, 0, 32610372401, 0], ![0, 32610372401, 0, 0], ![0, 0, 0, 0]],
    ![![289199401112, 0, 34110755608, 0], ![0, 335087319217, 0, 0], ![34110755608, 0, 461638479730, 0], ![0, 0, 0, 398647599830]],
    ![![0, 0, 0, 29139032583], ![0, 0, 0, 0], ![0, 0, 0, 58015623837], ![29139032583, 0, 58015623837, 0]]],
  ![![![0, 0, 0, 30080838035], ![0, 0, 0, 0], ![0, 0, 0, 29139032583], ![30080838035, 0, 29139032583, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 15516948688], ![0, 0, 0, 0], ![0, 15516948688, 0, 0]],
    ![![0, 0, 0, 29139032583], ![0, 0, 0, 0], ![0, 0, 0, 58015623837], ![29139032583, 0, 58015623837, 0]],
    ![![336588183508, 0, 26335751560, 0], ![0, 353789098104, 0, 0], ![26335751560, 0, 398647599830, 0], ![0, 0, 0, 449859041551]]]]
def mo : BeH2ActiveIntegrals := ⟨h,g, by decide +kernel, by decide +kernel,
  by decide +kernel, by decide +kernel⟩
def adj : ZMat 6 6 := ![
    ![8821559144414938959720626997361811743446998179850477312545, -512689565364912842318206116445076646233766650323500115090, -805699857558514321619822278952916615665879067745684981965, -183375527043541603693715166838715694442356119269878359340, 736476558538178027624246226565377212564282328872100855120, -81889040358478069052038581951348712623650968769621036700],
    ![-512689565364912842318206116445076646233766650323500115090, 8821559144414938959720626997361811743446998179850477312545, -805699857558514321619822278952916615665879067745684981965, -183375527043541603693715166838715694442356119269878359340, 736476558538178027624246226565377212564282328872100855120, -81889040358478069052038581951348712623650968769621036700],
    ![-805699857558514321619822278952916615665879067745684981965, -805699857558514321619822278952916615665879067745684981965, 2998624913064091028987768420978224106127488639711581427865, -176526041123776742753569526193251204909893588353387618210, -2388396004279818244102256276389136543496558983529735097395, 527619527303360076367279037997397846364574539350082853525],
    ![-183375527043541603693715166838715694442356119269878359340, -183375527043541603693715166838715694442356119269878359340, -176526041123776742753569526193251204909893588353387618210, 2484252757021938805323314571425967471596066970376325100465, 510146088430642785308247647437730820042532991225321018505, -944016450105269507935139516190264334974819401832277716300],
    ![736476558538178027624246226565377212564282328872100855120, 736476558538178027624246226565377212564282328872100855120, -2388396004279818244102256276389136543496558983529735097395, 510146088430642785308247647437730820042532991225321018505, 20670225998604009679697537089347741188533835830637587827435, -4220481332371740862962900555272237592048468126615636799950],
    ![-81889040358478069052038581951348712623650968769621036700, -81889040358478069052038581951348712623650968769621036700, 527619527303360076367279037997397846364574539350082853525, -944016450105269507935139516190264334974819401832277716300, -4220481332371740862962900555272237592048468126615636799950, 9311165493725905691145766873789279728250231689597654010725]]
def den : ℤ := 2419065338561383194334774807947210092907508732188919262590187250956475
end z265

namespace z270
def h : Orb → Orb → ℤ := ![
    ![-1658052002181, 0, 77958808931, 0],
    ![0, -1292089783705, 0, 0],
    ![77958808931, 0, -1094470018960, 0],
    ![0, 0, 0, -1098037510896]]
def g : Orb → Orb → Orb → Orb → ℤ := ![
  ![![![485863437611, 0, -49034801268, 0], ![0, 407320016010, 0, 0], ![-49034801268, 0, 286818053379, 0], ![0, 0, 0, 333629273892]],
    ![![0, 97693584427, 0, 0], ![97693584427, 0, 3397909627, 0], ![0, 3397909627, 0, 0], ![0, 0, 0, 0]],
    ![![-49034801268, 0, 24509770593, 0], ![0, -12763049018, 0, 0], ![24509770593, 0, 33764303101, 0], ![0, 0, 0, 26956942644]],
    ![![0, 0, 0, 28949086149], ![0, 0, 0, 0], ![0, 0, 0, 28998230880], ![28949086149, 0, 28998230880, 0]]],
  ![![![0, 97693584427, 0, 0], ![97693584427, 0, 3397909627, 0], ![0, 3397909627, 0, 0], ![0, 0, 0, 0]],
    ![![407320016010, 0, -12763049018, 0], ![0, 400632644397, 0, 0], ![-12763049018, 0, 336349472459, 0], ![0, 0, 0, 354350185777]],
    ![![0, 3397909627, 0, 0], ![3397909627, 0, 33773030979, 0], ![0, 33773030979, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 15734801020], ![0, 0, 0, 0], ![0, 15734801020, 0, 0]]],
  ![![![-49034801268, 0, 24509770593, 0], ![0, -12763049018, 0, 0], ![24509770593, 0, 33764303101, 0], ![0, 0, 0, 26956942644]],
    ![![0, 3397909627, 0, 0], ![3397909627, 0, 33773030979, 0], ![0, 33773030979, 0, 0], ![0, 0, 0, 0]],
    ![![286818053379, 0, 33764303101, 0], ![0, 336349472459, 0, 0], ![33764303101, 0, 460285985561, 0], ![0, 0, 0, 398702929739]],
    ![![0, 0, 0, 28998230880], ![0, 0, 0, 0], ![0, 0, 0, 58951964053], ![28998230880, 0, 58951964053, 0]]],
  ![![![0, 0, 0, 28949086149], ![0, 0, 0, 0], ![0, 0, 0, 28998230880], ![28949086149, 0, 28998230880, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 15734801020], ![0, 0, 0, 0], ![0, 15734801020, 0, 0]],
    ![![0, 0, 0, 28998230880], ![0, 0, 0, 0], ![0, 0, 0, 58951964053], ![28998230880, 0, 58951964053, 0]],
    ![![333629273892, 0, 26956942644, 0], ![0, 354350185777, 0, 0], ![26956942644, 0, 398702929739, 0], ![0, 0, 0, 449859041551]]]]
def mo : BeH2ActiveIntegrals := ⟨h,g, by decide +kernel, by decide +kernel,
  by decide +kernel, by decide +kernel⟩
def innerP : ZMat 4 4 := ![
    ![117624899, -9164061, -109315755, 26207698],
    ![-9164061, 100911775, 27802118, -41053870],
    ![-109315755, 27802118, 1041255936, -228882612],
    ![26207698, -41053870, -228882612, 419570985]]
end z270

namespace z274
def h : Orb → Orb → ℤ := ![
    ![-1657716469876, 0, 76046225471, 0],
    ![0, -1281541017792, 0, 0],
    ![76046225471, 0, -1092292724532, 0],
    ![0, 0, 0, -1093916878845]]
def g : Orb → Orb → Orb → Orb → ℤ := ![
  ![![![487825603299, 0, -49151222130, 0], ![0, 404526673604, 0, 0], ![-49151222130, 0, 284876969835, 0], ![0, 0, 0, 331151235459]],
    ![![0, 95182843504, 0, 0], ![95182843504, 0, 4440098149, 0], ![0, 4440098149, 0, 0], ![0, 0, 0, 0]],
    ![![-49151222130, 0, 24215492201, 0], ![0, -11227452596, 0, 0], ![24215492201, 0, 33463439913, 0], ![0, 0, 0, 27445139014]],
    ![![0, 0, 0, 28010726557], ![0, 0, 0, 0], ![0, 0, 0, 28856974255], ![28010726557, 0, 28856974255, 0]]],
  ![![![0, 95182843504, 0, 0], ![95182843504, 0, 4440098149, 0], ![0, 4440098149, 0, 0], ![0, 0, 0, 0]],
    ![![404526673604, 0, -11227452596, 0], ![0, 399002727004, 0, 0], ![-11227452596, 0, 337520968934, 0], ![0, 0, 0, 354918849890]],
    ![![0, 4440098149, 0, 0], ![4440098149, 0, 34782121772, 0], ![0, 34782121772, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 15927404030], ![0, 0, 0, 0], ![0, 15927404030, 0, 0]]],
  ![![![-49151222130, 0, 24215492201, 0], ![0, -11227452596, 0, 0], ![24215492201, 0, 33463439913, 0], ![0, 0, 0, 27445139014]],
    ![![0, 4440098149, 0, 0], ![4440098149, 0, 34782121772, 0], ![0, 34782121772, 0, 0], ![0, 0, 0, 0]],
    ![![284876969835, 0, 33463439913, 0], ![0, 337520968934, 0, 0], ![33463439913, 0, 459148661665, 0], ![0, 0, 0, 398767072040]],
    ![![0, 0, 0, 28856974255], ![0, 0, 0, 0], ![0, 0, 0, 59733375634], ![28856974255, 0, 59733375634, 0]]],
  ![![![0, 0, 0, 28010726557], ![0, 0, 0, 0], ![0, 0, 0, 28856974255], ![28010726557, 0, 28856974255, 0]],
    ![![0, 0, 0, 0], ![0, 0, 0, 15927404030], ![0, 0, 0, 0], ![0, 15927404030, 0, 0]],
    ![![0, 0, 0, 28856974255], ![0, 0, 0, 0], ![0, 0, 0, 59733375634], ![28856974255, 0, 59733375634, 0]],
    ![![331151235459, 0, 27445139014, 0], ![0, 354918849890, 0, 0], ![27445139014, 0, 398767072040, 0], ![0, 0, 0, 449859041551]]]]
def mo : BeH2ActiveIntegrals := ⟨h,g, by decide +kernel, by decide +kernel,
  by decide +kernel, by decide +kernel⟩
def adj : ZMat 6 6 := ![
    ![5648882226328776914170193834867453711009739104117283560144, -296599060334217327929438945422184753556009701826938317440, -538498534618907085318226323461006471814607411247348963324, -103153600513092322397543418098569802230647146646201246388, 821822249871965454934375432272521325839294047828579373808, -147114420806546669236769350164155471023864583004577922144],
    ![-296599060334217327929438945422184753556009701826938317440, 5648882226328776914170193834867453711009739104117283560144, -538498534618907085318226323461006471814607411247348963324, -103153600513092322397543418098569802230647146646201246388, 821822249871965454934375432272521325839294047828579373808, -147114420806546669236769350164155471023864583004577922144],
    ![-538498534618907085318226323461006471814607411247348963324, -538498534618907085318226323461006471814607411247348963324, 1968343017153373461405617028924428914649666675637084224736, -131279089077707557705817016795659695850334478892909325204, -2199816323526655318925860056391647647013409589113406000776, 539050568136667709385407563315359586627459931835984613360],
    ![-103153600513092322397543418098569802230647146646201246388, -103153600513092322397543418098569802230647146646201246388, -131279089077707557705817016795659695850334478892909325204, 1573281149550676642984713378866799215844106929519992249224, 508825558050704257129300372150457010274727493112636337576, -674827557023645880106791188385217860589724305652850456816],
    ![821822249871965454934375432272521325839294047828579373808, 821822249871965454934375432272521325839294047828579373808, -2199816323526655318925860056391647647013409589113406000776, 508825558050704257129300372150457010274727493112636337576, 20324353701509511661154613982318752069755313728225921977904, -4729303452833504252708854185407515785997001038445873891488],
    ![-147114420806546669236769350164155471023864583004577922144, -147114420806546669236769350164155471023864583004577922144, 539050568136667709385407563315359586627459931835984613360, -674827557023645880106791188385217860589724305652850456816, -4729303452833504252708854185407515785997001038445873891488, 7193165714614453030298973563930213810023304535923578380624]]
def den : ℤ := 1573465273163476441446889844084917397714009596257581736695680093596464
def innerP : ZMat 4 4 := ![
    ![118209490, -9662486, -129297268, 32377449],
    ![-9662486, 99735600, 34351138, -43248376],
    ![-129297268, 34351138, 1275654368, -297694893],
    ![32377449, -43248376, -297694893, 456640421]]
end z274

def Y₂ (P : ZMat 6 6) (d : ℤ) := numMat (mm P (d2 I)) d
def Y₃ (P : ZMat 6 6) (d : ℤ) := numMat (mm P (d3 I)) d
def Y₄ (P : ZMat 6 6) (d : ℤ) := numMat (pad support4 (mm P (d4 I))) d

private theorem mm_pad (P Z : ZMat 6 6) :
    pad support4 (mm P Z) = mm P (pad support4 Z) := by
  ext i j
  by_cases h : j ∈ Set.range support4
  · obtain ⟨a,rfl⟩ := h
    simp only [pad, mm, support_inj.extend_apply]
  · simp only [pad, mm, sum_eq, Function.extend_apply' _ _ _ h, mul_zero, Finset.sum_const_zero]

private theorem linear_mul {P : ZMat 6 6} {d : ℤ} (hd : 0 < d)
    (hp : ∀ i j, mm (lin I) P i j = if i = j then d else 0) (Z : ZMat 6 n) :
    A I * numMat (mm P Z) d = numMat Z := by
  have hi : realMatrix (lin I) * realMatrix P = (d : ℝ) • (1 : RMat 6 6) := by
    rw [← realMatrix_mul, ← mm_eq]
    ext i j
    simp [realMatrix, hp, Matrix.one_apply]
  have h : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [A, numMat, numMat, numMat, mm_eq, realMatrix_mul, Matrix.smul_mul, Matrix.mul_smul,
    ← Matrix.mul_assoc, hi, Matrix.smul_mul, Matrix.one_mul, inv_smul_smul₀ h]

private theorem act_tensor {B : RMat m m} {U V : RMat m (m^k)}
    (h : B * U = V) (v : Fin k → E m) :
    matCLM B (tensorMap U v) = tensorMap V v := by
  subst V
  ext i
  exact congrFun (Matrix.mulVec_mulVec (pureTensor v).ofLp B U) i

theorem normalized_polynomial {P : ZMat 6 6} {d : ℤ} (hd : 0 < d)
    (hp : ∀ i j, mm (lin I) P i j = if i = j then d else 0) :
    beh2Poly6 I = polynomial (A I) (b I) (tensorMap (Y₂ I P d))
      (tensorMap (Y₃ I P d)) (tensorMap (Y₄ I P d)) := by
  funext t
  rw [beh2_taylor, polynomial]
  have h₄ : A I * Y₄ I P d = numMat (pad support4 (d4 I)) := by
    rw [Y₄, mm_pad]
    exact linear_mul I hd hp _
  simp only [map_add, map_smul, Y₂, Y₃, act_tensor (k := 2) (linear_mul I hd hp (d2 I)),
    act_tensor (k := 3) (linear_mul I hd hp (d3 I)), act_tensor (k := 4) h₄, raw2, raw3, raw4]

private theorem near4 {Z B : ZMat 6 6} {d p : ℤ} (hd : 0 < d) (hp : 0 ≤ p)
    (h : Near Z d B p) : frobeniusNorm
      (numMat (pad support4 Z) d - ratMat (pad support4 B)) ≤ p / 100000000 := by
  rw [pad_norm]
  exact near_sound hd hp h


namespace z262

private theorem adj_ok : ∀ i j, mm (lin mo) adj i j = if i = j then den else 0 := by
  have h : checkMul (fun i j => if i = j then den else 0 : ZMat 6 6)
      (lin mo) adj = true := by decide +kernel
  rw [mm_eq, ← (checkMul_iff ..).mp h]
  exact fun _ _ => rfl

theorem linear : CloseLinear Be262.data (A mo) (b mo) :=
  close mo (by decide +kernel) (by decide +kernel)

private theorem e₂ : Near (mm adj (d2 mo)) den Be262.C2 100 := by
  decide +kernel
private theorem e₃ : Near (mm adj (d3 mo)) den Be262.C3 100 := by
  decide +kernel
private theorem e₄ : Near (mm adj (d4 mo)) den Be262.C4small 100 := by
  decide +kernel

theorem root :
    Isolated (beh2Poly6 mo) (26/100) (94/100) ∧
      ∃ t ∈ closedBall (0 : X) (26/100), beh2Poly6 mo t = 0 ∧ beh2CCSD mo (lift t) = 0 := by
  have h := normalized_polynomial mo (by decide) adj_ok
  have hi : Isolated (beh2Poly6 mo) (26/100) (94/100) := by
    rw [h]
    exact (Be262.quartic (M₂ := Y₂ mo adj den) (M₃ := Y₃ mo adj den) (M₄ := Y₄ mo adj den)
      linear ((near_sound (by decide) (by decide) e₂).trans (by norm_num))
      ((near_sound (by decide) (by decide) e₃).trans (by norm_num))
      ((near4 (by decide) (by decide) e₄).trans (by norm_num))).2
  refine ⟨hi, ?_⟩
  obtain ⟨t,ht,hz,_⟩ := hi
  exact ⟨t,ht,hz,beh2_lift_zero mo hz⟩

end z262

namespace z265

private theorem adj_ok : ∀ i j, mm (lin mo) adj i j = if i = j then den else 0 := by
  have h : checkMul (fun i j => if i = j then den else 0 : ZMat 6 6)
      (lin mo) adj = true := by decide +kernel
  rw [mm_eq, ← (checkMul_iff ..).mp h]
  exact fun _ _ => rfl

theorem linear : CloseLinear Be265.data (A mo) (b mo) :=
  close mo (by decide +kernel) (by decide +kernel)

private theorem e₂ : Near (mm adj (d2 mo)) den Be265.C2 100 := by
  decide +kernel
private theorem e₃ : Near (mm adj (d3 mo)) den Be265.C3 100 := by
  decide +kernel
private theorem e₄ : Near (mm adj (d4 mo)) den Be265.C4small 100 := by
  decide +kernel

theorem root :
    Isolated (beh2Poly6 mo) (32/100) (81/100) ∧
      ∃ t ∈ closedBall (0 : X) (32/100), beh2Poly6 mo t = 0 ∧ beh2CCSD mo (lift t) = 0 := by
  have h := normalized_polynomial mo (by decide) adj_ok
  have hi : Isolated (beh2Poly6 mo) (32/100) (81/100) := by
    rw [h]
    exact (Be265.quartic (M₂ := Y₂ mo adj den) (M₃ := Y₃ mo adj den) (M₄ := Y₄ mo adj den)
      linear ((near_sound (by decide) (by decide) e₂).trans (by norm_num))
      ((near_sound (by decide) (by decide) e₃).trans (by norm_num))
      ((near4 (by decide) (by decide) e₄).trans (by norm_num))).2
  refine ⟨hi, ?_⟩
  obtain ⟨t,ht,hz,_⟩ := hi
  exact ⟨t,ht,hz,beh2_lift_zero mo hz⟩

end z265

namespace z274

private theorem adj_ok : ∀ i j, mm (lin mo) adj i j = if i = j then den else 0 := by
  have h : checkMul (fun i j => if i = j then den else 0 : ZMat 6 6)
      (lin mo) adj = true := by decide +kernel
  rw [mm_eq, ← (checkMul_iff ..).mp h]
  exact fun _ _ => rfl

theorem linear : CloseLinear Be274.data (A mo) (b mo) :=
  close mo (by decide +kernel) (by decide +kernel)

/- Materialize each derivative once before permuting the four indices.
The comparison checks all entries, including structural zeros. -/
private def sameTable (U V : ZMat 6 n) :=
  (List.finRange 6).all fun i => (List.finRange n).all fun j => decide (U i j = V i j)
private theorem table_sound {U V : ZMat 6 n} (h : sameTable U V = true) : U = V :=
  Matrix.ext (by simpa [sameTable, List.all_eq_true] using h)

private def table2 : ZMat 6 (6^2) := unpack 40 ![
    0x10325a1e59000000000000000000000000000000000000000000000000000d0b23893b000000000000000000000000000000000000000000000000000b46b62cd30000000000000000000000000000000000000000000000000026786f6736000000000010325a1e590d0b23893b0b46b62cd326786f67360000000000,
    0x10325a1e59000000000000000000000000000000000000000000000000000d0b23893b000000000000000000000000000000000000000000000000000b46b62cd30000000000000000000010325a1e590d0b23893b0b46b62cd3000000000026786f6736000000000000000000000000000000000000000026786f67360000000000,
    0x76ab1cbfc10325a1e5902114d0aca02114d0aca0000000000076ab1cbfc00000000000d0b23893b0d7004f75f0d7004f75f000000000010325a1e590d0b23893b168d6c59a526786f673726786f6737000000000002114d0aca0d7004f75f26786f6737168d6c59a5afa82abf5c000000000002114d0aca0d7004f75f26786f6737afa82abf5c168d6c59a5,
    0x76ab1cbfd10325a1e5802114d0aca02114d0aca000000000000000000000000000000000000000000000000000000000000076ab1cbfd00000000001a164712750b46b62cd30000000000000000000010325a1e5800000000000b46b62cd300000000000000000000000000000002114d0aca00000000000000000000000000000000000000001bd0c5f52402114d0aca0000000000000000000000000000001bd0c5f5240000000000,
    0x76ab1cbfd00000000000d0b23893a0d7004f75f0d7004f75f076ab1cbfd2064b43cb100000000000b46b62cd3000000000000000000000000000000000000000000000000000000000000000000000000000000000d0b23893a0b46b62cd300000000000000000000000000000000000000000d7004f75f00000000000000000000000000000000000000002c52addce00d7004f75f0000000000000000000000000000002c52addce00000000000,
    0xed56397f910325a1e590d0b23893b000000000018a58bbf5418a58bbf5410325a1e5900000000000b46b62cd20000000000000000000000000000000d0b23893b0b46b62cd2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018a58bbf540000000000000000000000000000000000000000000000000018a58bbf5400000000000000000000000000000000000000000000000000]
private theorem table2_eq : d2 mo = table2 := by
  apply table_sound
  decide +kernel

private def table3 : ZMat 6 (6^3) := unpack 39 ![
    0x168d6c59a500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a35b16694000000000000000000000000000000000000000b46b62cd28000000000,
    0x5a35b16694000000000000000000000000000000000000000b46b62cd280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d1ad8b34a00000000000000000000000000000000000000000000000000000000000000000000,
    0x40c96879600000000000000000000000000000000000000008192d0f2c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000342c8e24e800000000000000000000000000000000000000068591c49d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010325a1e580000000000000000000000000000000000000000000000000342c8e24e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000133c37b39b400000000010325a1e581a1647127400000000026786f6736ccf0dece6d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008192d0f2c00000000000000000000000000000000000000000000000001a1647127400000000000000000000000000000000000000000000000000000000000000000000000000000040c968796068591c49d000000000099e1bd9cdb33c37b39b40000000000000000000000000000000000000026786f67368000000000,
    0x40c96879600000000000000000000000000000000000000008192d0f2c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d1ad8b34c0000000000000000000000000000000000000005a35b16698000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040c9687960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d1ad8b34c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008192d0f2c0000000000168d6c59a6000000000000000000000000000000000000000000000000000000000000000000002064b43cb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000168d6c59a6000000000000000000000000000000000000000000000000000000000000000000002064b43cb000000000005a35b16698000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x342c8e24e800000000000000000000000000000000000000068591c49d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d1ad8b34c0000000000000000000000000000000000000005a35b166980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000342c8e24e80000000000000000000000000000000000000000000000000b46b62cd30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068591c49d0b46b62cd30000000000000000000000000000000000000000000000000000000000000000000000000000001a1647127400000000000000000000000000000000000000000000000005a35b166980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a164712742d1ad8b34c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x0]
private theorem table3_eq : d3 mo = table3 := by
  apply table_sound
  decide +kernel

private theorem e₂ : Near (gaugeNum (mm adj (d2 mo))) (400*den) Be274.C2g 10000 := by
  rw [table2_eq]
  decide +kernel
private theorem e₃ : Near (radialNum (mm adj (d3 mo))) (4*den) Be274.Q 10000 := by
  rw [table3_eq]
  decide +kernel
private theorem e₄ : Near (mm adj (d4 mo)) den Be274.C4small 10000 := by
  decide +kernel

theorem root :
    ∃ t ∈ ball (0 : X) (78/100), beh2Poly6 mo t = 0 ∧ beh2CCSD mo (lift t) = 0 := by
  have h := normalized_polynomial mo (by decide) adj_ok
  have hc := beh2_coordinates (mm adj (d2 mo)) (mm adj (d3 mo)) den (Y₄ mo adj den)
  obtain ⟨e,he,t,ht,hr⟩ := Be274.one_sided linear hc
    ((near_sound (by decide) (by decide) e₂).trans (by norm_num))
    ((near_sound (by decide) (by decide) e₃).trans (by norm_num))
    ((near4 (by decide) (by decide) e₄).trans (by norm_num))
  have hz := beh2_ccsdResidual mo e he h t
  unfold Y₂ Y₃ at hz
  rw [hr, map_zero] at hz
  exact ⟨t,ht,hz,beh2_lift_zero mo hz⟩

end z274


/- Split the same six equations into two singles and four doubles. -/
def joinAmp (xy : E 2 × E 4) : X :=
  WithLp.toLp 2 ![xy.1 0, xy.1 1, xy.2 0, xy.2 1, xy.2 2, xy.2 3]
def di (i : Fin 4) : Ix := i.succ.succ
def singles : Singles := fun xy => WithLp.toLp 2 fun i =>
  beh2Poly6 I (joinAmp xy) (i.castLE (by decide))
def doubles : Doubles := fun xy => WithLp.toLp 2 fun i =>
  beh2Poly6 I (joinAmp xy) (di i)

private theorem smooth_poly : ContDiff ℝ 1 (fun xy => beh2Poly6 I (joinAmp xy)) := by
  have hj : ContDiff ℝ 1 joinAmp := by
    rw [contDiff_piLp]
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.comp contDiff_snd
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.comp contDiff_snd
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.comp contDiff_snd
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.comp contDiff_snd
  have h (n : ℕ) (T : Deriv 6 n) (c : ℝ) :
      ContDiff ℝ 1 (fun xy => c • T (fun _ => joinAmp xy)) := by
    have ht : ContDiff ℝ 1 (fun xy => T (fun _ => joinAmp xy)) :=
      T.contDiff.comp (contDiff_pi.mpr fun _ => hj)
    exact ht.const_smul c
  simp_rw [beh2_taylor]
  exact (contDiff_const.add ((matCLM (A I)).contDiff.comp hj)).add
    (((h 2 (raw2 I) _).add (h 3 (raw3 I) _)).add (h 4 (raw4 I) _))

theorem smooth₁ : ContDiff ℝ 1 (singles I) := by
  rw [contDiff_piLp]
  exact fun i => (contDiff_piLp 2 |>.mp (smooth_poly I)) (i.castLE (by decide))

theorem smooth₂ : ContDiff ℝ 1 (doubles I) := by
  rw [contDiff_piLp]
  exact fun i => (contDiff_piLp 2 |>.mp (smooth_poly I)) (di i)

def extra (i : Fin 4) (v : ℤ) : ℤ := if i = 0 then v else 0

/-- Coefficients of 1, a, b, a², ab, b², a²b, ab², a²b² in F₂(x,0). -/
def constantRows (u : Fin 9) : ZMat 4 1 := fun i _ =>
  let D := sd (di i)
  ![entry I D ref, entry I D (sd 0) - extra i (entry I (sd 1) ref),
    entry I D (sd 1) - extra i (entry I (sd 0) ref), -extra i (entry I (sd 1) (sd 0)),
    entry I D (sd 2) + extra i (entry I ref ref - entry I (sd 1) (sd 1) - entry I (sd 0) (sd 0)),
    -extra i (entry I (sd 0) (sd 1)), extra i (entry I ref (sd 0) - entry I (sd 1) (sd 2)),
    extra i (entry I ref (sd 1) - entry I (sd 0) (sd 2)), extra i (entry I ref (sd 2))] u

/-- Coefficients of 1, a, b, ab in the doubles Jacobian at y = 0. -/
def linearRows (u : Fin 4) : ZMat 4 4 := fun i j =>
  let D := sd (di i)
  let J := sd (di j)
  let diag := fun v : ℤ => if j = i then v else 0
  let last := fun v : ℤ => if j = 3 then v else 0
  ![entry I D J - diag (entry I ref ref),
    last (entry I D ta) - diag (entry I ref (sd 0)) - extra i (entry I (sd 1) J),
    last (entry I D tb) - diag (entry I ref (sd 1)) - extra i (entry I (sd 0) J),
    last (entry I D topDet) - diag (entry I ref (sd 2)) +
      extra i (entry I ref J - last (entry I (sd 1) tb + entry I (sd 0) ta))] u

def curvature : ZMat 4 (4^2) := fun i =>
  pair 0 3 (entry I (sd (di i)) topDet) + pair 1 2 (entry I (sd (di i)) topDet) +
  rowSum fun j => pair i j (-entry I ref (sd (di j)))

def bPowers : Fin 9 → List (Fin 2) := ![[],[0],[1],[0,0],[0,1],[1,1],[0,0,1],[0,1,1],[0,0,1,1]]
def aPowers : Fin 4 → List (Fin 2) := ![[],[0],[1],[0,1]]
def mono (x : E 2) (p : List (Fin 2)) := (p.map x.ofLp).prod
def series (w : Fin k → List (Fin 2)) (Z : Fin k → ZMat 4 n) (x : E 2) : RMat 4 n :=
  ∑ u, mono x (w u) • numMat (Z u)

def innerB (x : E 2) := column (series bPowers (constantRows I) x)
def innerA (x : E 2) := series aPowers (linearRows I) x
def innerC : Deriv 4 2 := tensorMap (numMat (curvature I))

private theorem split_sum (v : Ix → ℝ) : (∑ i, v i) = v 0 + (v 1 + ∑ i, v (di i)) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; rfl

private theorem join_di (x : E 2) (y : E 4) (i) : joinAmp (x,y) (di i) = y i := by
  fin_cases i <;> rfl

private theorem linear_row (i) (x : E 2) (y : E 4) :
    matCLM (innerA I x) y i = ∑ j, (innerA I x) i j * y j := rfl

private theorem hartree_sub (u v : ℤ) : hartree (u-v) = hartree u - hartree v := by
  simp [hartree, sub_div]

private theorem inner_linear (i : Fin 4) (x : E 2) (y : E 4) :
    matCLM (innerA I x) y i =
    let D := sd (di i)
    let row := fun a => ∑ j, hop I a (sd (di j)) * y j
    row D - hop I ref ref * y i +
    x 0 * (hop I D ta * y 3 - hop I ref (sd 0) * y i - (if i = 0 then row (sd 1) else 0)) +
    x 1 * (hop I D tb * y 3 - hop I ref (sd 1) * y i - (if i = 0 then row (sd 0) else 0)) +
    x 0 * x 1 * (hop I D topDet * y 3 - hop I ref (sd 2) * y i +
      if i = 0 then row ref - (hop I (sd 1) tb + hop I (sd 0) ta) * y 3 else 0) := by
  rw [linear_row]
  simp only [innerA, series, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, num_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  have hs (u : Fin 4) (f : Fin 4 → ℝ) :
      (∑ j, mono x (aPowers u) * f j * y j) = mono x (aPowers u) * ∑ j, f j * y j := by
    simp only [mul_assoc, Finset.mul_sum]
  simp only [hs]
  rw [Fin.sum_univ_four]
  by_cases hi : i = 0 <;>
    simp [aPowers, mono, linearRows, extra, hi, hartree_add, hartree_sub, apply_ite hartree,
      hartree_zero, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, hop]

theorem doubles_quadratic (x : E 2) (y : E 4) :
    doubles I (x,y) = innerB I x + matCLM (innerA I x) y +
      (2 : ℝ)⁻¹ • innerC I (fun _ => y) := by
  have h₁ : entry I ref ta = 0 := by rfl
  have h₂ : entry I ref tb = 0 := by rfl
  have h₃ : entry I ref topDet = 0 := by rfl
  have h₄ : entry I (sd 0) topDet = 0 := by rfl
  have h₅ : entry I (sd 1) topDet = 0 := by rfl
  have h₆ : entry I (sd 1) ta = 0 := by rfl
  have h₇ : entry I (sd 0) tb = 0 := by rfl
  have ha : joinAmp (x,y) 0 = x 0 := rfl
  have hb : joinAmp (x,y) 1 = x 1 := rfl
  have hc : joinAmp (x,y) 2 = y 0 := rfl
  have hd : joinAmp (x,y) 3 = y 1 := rfl
  have he : joinAmp (x,y) 4 = y 2 := rfl
  have hf : joinAmp (x,y) 5 = y 3 := rfl
  ext i
  have hi' : di i = 2 ↔ i = 0 := (show ∀ j, di j = 2 ↔ j = 0 by decide) i
  have hs : (∑ j, 2 * hartree (-entry I ref (sd (di j))) * y i * y j) =
      -(2 * y i * ∑ j, hartree (entry I ref (sd (di j))) * y j) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hartree_neg]
    ring
  simp only [doubles, beh2Poly6, WithLp.ofLp_toLp, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, inner_linear, ci, split_sum, hi', ha, hb, hc, hd, he, hf, join_di,
    innerC, tapply, curvature, cadd, cpair, csum, hs, hop, h₁,h₂,h₃,h₄,h₅,h₆,h₇,
    hartree_zero, zero_mul, add_zero]
  have hv : innerB I x i = ∑ u, mono x (bPowers u) * hartree (constantRows I u i 0) := by
    simp [innerB, series, column, Matrix.sum_apply, num_apply]
  rw [hv]
  by_cases hi : i = 0 <;>
    simp [hi, bPowers, mono, constantRows, extra, Fin.sum_univ_succ, hartree_neg, hartree_add,
      hartree_sub, hartree_zero] <;> ring


/- Bounds are in units of 10⁻⁷. Products have denominator 10²⁰.
For the constant monomial of A we bound PA - 1. -/
def residualNum (P : ZMat 4 4) (Z T : ZMat 4 n) : ZMat 4 n :=
  fun i j => mm P Z i j - 100000000000000000000 * T i j

def Small (P : ZMat 4 4) (Z T : ZMat 4 n) (c : ℕ) :=
  squares (residualNum P Z T) ≤ ((c : ℤ)*10000000000000)^2

instance (P : ZMat 4 4) (Z T : ZMat 4 n) (c : ℕ) : Decidable (Small P Z T c) :=
  inferInstanceAs (Decidable (squares (residualNum P Z T) ≤ ((c : ℤ)*10000000000000)^2))

private theorem small_sound {P : ZMat 4 4} {Z T : ZMat 4 n} {c : ℕ}
    (h : Small P Z T c) : ‖ratMat P * numMat Z - realMatrix T‖ ≤ (c : ℝ)/10000000 := by
  have he (i j) : (ratMat P * numMat Z - realMatrix T) i j =
      (residualNum P Z T i j : ℝ) / 100000000000000000000 := by
    rw [ratMat, numMat, Matrix.smul_mul, Matrix.mul_smul, ← realMatrix_mul]
    simp [residualNum, mm_eq, realMatrix, scale]
    ring
  have hz : (squares (residualNum P Z T) : ℝ) ≤ ((c : ℝ)*10000000000000)^2 := by
    unfold Small at h
    exact_mod_cast h
  apply opNorm_le_of_sum_sq _ (by positivity)
  simp only [he, div_pow, ← Finset.sum_div, ← sum_squares]
  rw [div_le_iff₀ (by positivity)]
  exact hz.trans_eq (by ring)

private theorem mono_norm (x : E 2) (p : List (Fin 2)) :
    ‖mono x p‖ ≤ ‖x‖^p.length := by
  induction p with
  | nil => simp [mono]
  | cons i p ih =>
    simp only [mono, List.map_cons, List.prod_cons, List.length_cons, pow_succ', norm_mul]
    exact mul_le_mul (PiLp.norm_apply_le _ _) ih (norm_nonneg _) (norm_nonneg _)

def upper (ρ : ℝ) (w : Fin k → List (Fin 2)) (c : Fin k → ℕ) :=
  ∑ u, ρ^(w u).length * ((c u : ℝ)/10000000)

private theorem series_bound [NeZero k] {w : Fin k → List (Fin 2)}
    (h₀ : w 0 = []) {x : E 2} {ρ : ℝ} (hx : x ∈ ball 0 ρ)
    {P : ZMat 4 4} {Z : Fin k → ZMat 4 n} {T : ZMat 4 n} {c : Fin k → ℕ}
    (hz : ∀ u, Small P (Z u) (if u = 0 then T else 0) (c u)) :
    ‖ratMat P * series w Z x - realMatrix T‖ ≤ upper ρ w c := by
  have hnorm := (mem_ball_zero_iff.mp hx).le
  have hc : realMatrix T =
      ∑ u, mono x (w u) • realMatrix (if u = 0 then T else 0) := by
    rw [Finset.sum_eq_single 0]
    · simp [mono, h₀]
    · intro u _ hu
      simp [hu, realMatrix]
    · simp
  rw [hc, series, Matrix.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [Matrix.mul_smul, ← smul_sub, norm_smul]
  exact mul_le_mul ((mono_norm _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hnorm _))
    (small_sound (hz u)) (norm_nonneg _) (pow_nonneg ((norm_nonneg _).trans hnorm) _)

private theorem col_norm (M : RMat 4 1) : ‖column M‖ ≤ ‖M‖ := by
  let x : E 1 := EuclideanSpace.single 0 (1 : ℝ)
  have h : matCLM M x = column M := by
    ext i
    change ∑ j, M i j * x j = M i 0
    simp [x]
  rw [← h]
  change ‖matCLM M x‖ ≤ ‖matCLM M‖
  simpa [x] using (matCLM M).le_opNorm x

private theorem pre_bound {A₀ P : RMat 4 4} {δ : ℝ} {e : E 4 ≃L[ℝ] E 4}
    (hd : ‖matCLM (1 - P*A₀)‖ ≤ δ) (he : e.toContinuousLinearMap = matCLM A₀)
    (v : E 4) : (1-δ)*‖e.symm v‖ ≤ ‖matCLM P v‖ := by
  have h : matCLM A₀ (e.symm v) = v := by rw [← he]; exact e.apply_symm_apply _
  have hr : matCLM (1-P*A₀) (e.symm v) = e.symm v - matCLM P v := by
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (1-P*A₀) (e.symm v) = _
    rw [map_sub, map_one, map_mul]
    change e.symm v - matCLM P (matCLM A₀ (e.symm v)) = _
    rw [h]
  have hh := ((matCLM (1-P*A₀)).le_opNorm (e.symm v)).trans
    (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  rw [hr] at hh
  linarith only [hh, norm_le_norm_sub_add (e.symm v) (matCLM P v)]


private theorem bounded {ρ : ℝ} {M : QuarticMajorant} (P : ZMat 4 4) (c : Fin 9 → ℕ)
    (u : Fin 4 → ℕ) (v : ℕ)
    (hb : ∀ j, Small P (constantRows I j) 0 (c j))
    (ha : ∀ j, Small P (linearRows I j) (if j = 0 then 1 else 0) (u j))
    (hq : Small P (curvature I) 0 v)
    (hd : upper ρ aPowers u < 1)
    (hβ : upper ρ bPowers c ≤ (1 - upper ρ aPowers u) * M.β₀)
    (hμ : (v : ℝ)/10000000 ≤ (1 - upper ρ aPowers u) * M.M₂)
    (x : E 2) (hx : x ∈ ball 0 ρ) : BoundedAt (fun y => doubles I (x,y)) 0 M := by
  let δ := upper ρ aPowers u
  have hd' : ‖matCLM (1 - ratMat P * innerA I x)‖ ≤ δ := by
    have h := series_bound (w := aPowers) rfl hx ha
    have h₁ : realMatrix (1 : ZMat 4 4) = (1 : RMat 4 4) := by
      ext i j; simp [realMatrix, Matrix.one_apply]
    rw [h₁, norm_sub_rev] at h
    exact h
  obtain ⟨e,he,_⟩ := approximate_inverse _ _ hd' hd
  have h₀ {n : ℕ} : realMatrix (0 : ZMat 4 n) = (0 : RMat 4 n) := by
    ext i j; simp [realMatrix]
  have pb : ‖matCLM (ratMat P) (innerB I x)‖ ≤ upper ρ bPowers c := by
    have h := series_bound (w := bPowers) (T := (0 : ZMat 4 1)) rfl hx
      (Z := constantRows I) (P := P) (c := c) (by simpa using hb)
    rw [h₀, sub_zero] at h
    have hcol : matCLM (ratMat P) (innerB I x) =
        column (ratMat P * series bPowers (constantRows I) x) := by rfl
    rw [hcol]
    exact (col_norm _).trans h
  have pc : ‖tensorMap (k := 2) (ratMat P * numMat (curvature I))‖ ≤ (v : ℝ)/10000000 := by
    have h := small_sound hq
    rw [h₀, sub_zero] at h
    exact (norm_tensorMap_le _).trans h
  let U := e.symm.toContinuousLinearMap.compContinuousMultilinearMap (innerC I)
  refine ⟨e,innerB I x,U,0,0,?_,?_,?_,?_,?_⟩
  · exact le_of_mul_le_mul_left ((pre_bound hd' he _).trans (pb.trans hβ)) (sub_pos.mpr hd)
  · apply ContinuousMultilinearMap.opNorm_le_bound M.hM₂
    intro z
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hd)
    rw [← mul_assoc]
    refine (pre_bound hd' he (innerC I z)).trans ?_
    rw [innerC, act_tensor (V := ratMat P * numMat (curvature I)) rfl]
    exact ((tensorMap _).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (pc.trans hμ) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  · rw [norm_zero]; exact M.hM₃
  · rw [norm_zero]; exact M.hM₄
  · intro t
    have hU : e (U (fun _ => t)) = innerC I (fun _ => t) := e.apply_symm_apply _
    have he' : e t = matCLM (innerA I x) t := DFunLike.congr_fun he t
    simp [doubles_quadratic, map_smul, hU, he']


def CircleNet (R r a : ℝ) : Prop :=
  ∃ p : Fin 4096 → E 2,
    (∀ i, p i ∈ sphere (0 : E 2) R) ∧
    (∀ x ∈ sphere (0 : E 2) R, ∃ i, dist x (p i) ≤ R/1024) ∧
    ∀ i, ∀ y ∈ closedBall (0 : E 4) r, doubles I (p i,y) = 0 → a ≤ angle (singles I) (p i) y

def CircleLip (R r L : ℝ) : Prop :=
  ∀ x ∈ sphere (0 : E 2) R, ∀ u ∈ sphere (0 : E 2) R,
    ∀ y ∈ closedBall (0 : E 4) r, ∀ v ∈ closedBall (0 : E 4) r,
      doubles I (x,y) = 0 → doubles I (u,v) = 0 →
        |angle (singles I) x y - angle (singles I) u v| ≤ L*dist x u

namespace z270

theorem inner : ∀ x ∈ ball (0 : E 2) (21/10000),
    BoundedAt (fun y => doubles mo (x,y)) 0 (decimal 3010 10000 0 0 (by decide)) := by
  apply bounded mo innerP ![2989490,1559328,1559328,399415,7238534,399415,1349305,1349305,399415]
    ![1,5365012,5365012,4516103] 9905893 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  all_goals norm_num [upper, bPowers, aPowers, decimal, Fin.sum_univ_succ]

theorem nested (net : CircleNet mo (2/1000) (4/10) (1/10000000))
    (lip : CircleLip mo (2/1000) (4/10) (6/1000)) :
    CoupledRoot (singles mo) (doubles mo) (2/1000) (4/10) :=
  beh2_z270_nested ⟨(smooth₁ mo).contDiffOn, (smooth₂ mo).contDiffOn, inner, net, lip⟩

end z270

namespace z274

theorem inner : ∀ x ∈ ball (0 : E 2) (71/10000),
    BoundedAt (fun y => doubles mo (x,y)) 0 (decimal 3840 12300 0 0 (by decide)) := by
  apply bounded mo innerP ![3777390,1866171,1866171,432048,8346431,432048,1473994,1473994,432048]
    ![1,6395057,6395057,5398886] 12098893 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  all_goals norm_num [upper, bPowers, aPowers, decimal, Fin.sum_univ_succ]

theorem nested (net : CircleNet mo (7/1000) (65/100) (15/10000000))
    (lip : CircleLip mo (7/1000) (65/100) (26/1000)) :
    CoupledRoot (singles mo) (doubles mo) (7/1000) (65/100) :=
  beh2_z274_nested ⟨(smooth₁ mo).contDiffOn, (smooth₂ mo).contDiffOn, inner, net, lip⟩

end z274

end
end W4_CoupledCluster.CCBeH2ActiveBridge
