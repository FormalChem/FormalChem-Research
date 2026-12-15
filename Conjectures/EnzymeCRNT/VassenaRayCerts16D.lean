import Conjectures.EnzymeCRNT.VassenaPolyEngine

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Conjectures.EnzymeCRNT.VassenaRayCerts16D

open VassenaBoundary15D VassenaGPlus16D VassenaReduction16D VassenaFaceCore16D
open VassenaPolyEngine

/-- A face and the two varying parameter indices, using the prime indices of
`paramsEnv`. The varying coordinates take precedence over the fixed zeros. -/
structure Face where
  x : ℕ
  y : ℕ
  zeros : List ℕ

def face65535 : Face := ⟨3, 5, []⟩
def face65533 : Face := ⟨5, 19, [3]⟩
def face65405 : Face := ⟨5, 47, [3, 19]⟩
def face49021 : Face := ⟨11, 23, [3, 19, 47]⟩
def face49005 : Face := ⟨13, 31, [3, 19, 47, 11]⟩
def face47981 : Face := ⟨17, 41, [3, 19, 47, 11, 31]⟩
def face48765 : Face := ⟨13, 31, [3, 19, 47, 23]⟩
def face47741 : Face := ⟨11, 13, [3, 19, 47, 23, 31]⟩
def face47725 : Face := ⟨17, 41, [3, 19, 47, 23, 31, 11]⟩

def Face.rates {α : Type} [OfNat α 0] (face : Face) (r : ℕ → α) (x y : α) (q : ℕ) : α :=
  if q == face.x then x else if q == face.y then y else if face.zeros.contains q then 0 else r q

/-- Parametrization accepted by `AffinePairCoefficients`. -/
noncomputable def Face.params (face : Face) (p : Params) (x y : ℝ) : Params :=
  let r := face.rates (paramsEnv p) x y
  ⟨r 2, r 3, r 5, r 7, r 11, r 13, r 17, r 19, r 23, r 29, r 31, r 37, r 41, r 43, r 47, r 53⟩

private def rayEnv (p : Params) (dx dy : ℝ) (q : ℕ) : ℝ :=
  if q == 59 then dx else if q == 61 then dy else paramsEnv p q

private theorem rayEnv_nonneg {p : Params} (hp : CorePositive p) {dx dy : ℝ}
    (hx : 0 ≤ dx) (hy : 0 ≤ dy) (q : ℕ) : 0 ≤ rayEnv p dx dy q := by
  unfold rayEnv
  split
  · exact hx
  split
  · exact hy
  exact paramsEnv_nonneg hp q

private theorem eval_paramsVars_ray (p : Params) (dx dy : ℝ) (q : ℕ) :
    eval (rayEnv p dx dy) (paramsVars q) = paramsEnv p q := by
  unfold paramsVars
  split <;> try (rw [eval_var _ (by norm_num)]; rfl)
  have hz : paramsVars q = (0 : Poly) := by
    unfold paramsVars
    split <;> simp_all
  have he := eval_paramsVars p q
  rw [hz] at he
  exact he

private theorem realCoefficients (face : Face) (p : Params) (u v : ℝ) :
    coefficients (face.rates (paramsEnv p) u v) =
      ⟨c1 (face.params p u v), c2 (face.params p u v), c3 (face.params p u v),
        c4 (face.params p u v), P5 (face.params p u v), P6 (face.params p u v),
        N6 (face.params p u v)⟩ := by
  rw [← coefficients_params]
  rfl

private def subPair {α : Type} [Sub α] (x y : Coefficients α) : Coefficients α :=
  ⟨x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3, x.c4 - y.c4,
    x.P5 - y.P5, x.P6 - y.P6, x.N6 - y.N6⟩

private noncomputable def slopes {φ : ℝ → ℝ → Params} (a : AffinePairCoefficients φ)
    (dx dy : ℝ) : Coefficients ℝ :=
  ⟨a.c1.slope dx dy, a.c2.slope dx dy, a.c3.slope dx dy, a.c4.slope dx dy,
    a.P5.slope dx dy, a.P6.slope dx dy, a.N6.slope dx dy⟩

private theorem slope_eq_sub {φ : ℝ → ℝ → Params} {f : Params → ℝ}
    (a : AffineCoefficient φ f) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    f (φ x y) - f (φ 0 0) = a.slope x y := by
  rw [a.eq_affine x y hx hy, AffineCoefficient.slope]
  ring

private def d0Reduced {α : Type} [Sub α] [Mul α] [Pow α ℕ] (k : Coefficients α) : α :=
  k.c4 * (k.c2 * k.c3 - k.c1 * k.c4) - k.P5 * k.c2 ^ (2 : ℕ)

private def hReduced {α : Type} [Sub α] [Mul α] [Pow α ℕ]
    (k : Coefficients α) : α :=
  let g := k.P6 - k.N6
  (k.c4 * k.P5 - k.c3 * g) * (k.c2 * k.c3 - k.c1 * k.c4) -
    (k.c2 * k.P5 - k.c1 * g) ^ (2 : ℕ)

private def conditionalReduced {α : Type} [Add α] [Sub α] [Mul α] [OfNat α 2] [OfNat α 6]
    [Pow α ℕ] (k : Coefficients α) : α :=
  hReduced k - k.c1 ^ (2 : ℕ) * k.N6 * (k.P6 - 6 * k.N6)

open Lean in
run_cmd
  let origin := `Conjectures.EnzymeCRNT.VassenaFaceCore16D
  let here ← getCurrNamespace
  for name in [`resultantD, `resultantH] do
    modifyEnv fun env => addAlias env (here ++ name)
      (mkPrivateNameCore origin (origin ++ name))

private theorem d0Leading_eq {φ : ℝ → ℝ → Params} (a : AffinePairCoefficients φ) (x y : ℝ) :
    d0Leading a x y = (slopes a x y).c1 * d0Reduced (slopes a x y) := by
  unfold d0Leading resultantD slopes d0Reduced
  dsimp only
  ring

private theorem hLeading_eq {φ : ℝ → ℝ → Params} (a : AffinePairCoefficients φ) (x y : ℝ) :
    hLeading a x y = (slopes a x y).c1 * hReduced (slopes a x y) := by
  unfold hLeading resultantH resultantD hReduced slopes
  dsimp only
  ring

private theorem dc1_nonneg {φ : ℝ → ℝ → Params} (a : AffinePairCoefficients φ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ (slopes a x y).c1 :=
  add_nonneg (mul_nonneg hx a.c1_x_pos.le) (mul_nonneg hy a.c1_y_pos.le)

-- Submit the Bool reflexivity proof directly. The kernel checks the closed
-- sparse calculation while type-checking the enclosing theorem.
open Lean Elab Tactic in
local elab "replay_sparse" : tactic => do
  let goal ← getMainGoal
  goal.assign (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))

set_option maxRecDepth 120000
set_option maxHeartbeats 0

private def gradingAxes : List ℕ := [2, 3, 5, 7, 13, 19, 59, 61]

private def gradedSlopes (face : Face) : Coefficients Graded :=
  let rates := gradedParamsVars gradingAxes
  subPair (coefficients (face.rates rates (Graded.var 59 true) (Graded.var 61 true)))
    (coefficients (face.rates rates 0 0))

private theorem eval_gradedSlopes (face : Face) (p : Params)
    (a : AffinePairCoefficients (face.params p)) {dx dy : ℝ}
    (hx : 0 ≤ dx) (hy : 0 ≤ dy) :
    (gradedSlopes face).map (Graded.eval (rayEnv p dx dy) (rayEnv p dx dy)) = slopes a dx dy := by
  let env := rayEnv p dx dy
  have h0 : (0 : Graded).eval env env = 0 := rfl
  have h59 : (Graded.var 59 true).eval env env = dx :=
    (Graded.eval_var env env (by norm_num) true).trans rfl
  have h61 : (Graded.var 61 true).eval env env = dy :=
    (Graded.eval_var env env (by norm_num) true).trans rfl
  have hr (u v : Graded) (q : ℕ) :
      (face.rates (gradedParamsVars gradingAxes) u v q).eval env env =
        face.rates (paramsEnv p) (u.eval env env) (v.eval env env) q := by
    unfold Face.rates
    split <;> [rfl; skip]
    split <;> [rfl; skip]
    split
    · exact h0
    · exact (eval_gradedParamsVars env gradingAxes q).trans (eval_paramsVars_ray p dx dy q)
  have hcoeffs (u v : Graded) :
      (coefficients (face.rates (gradedParamsVars gradingAxes) u v)).map (Graded.eval env env) =
        coefficients (face.rates (paramsEnv p) (u.eval env env) (v.eval env env)) := by
    rw [Graded.eval_coefficients]
    simp_rw [hr]
  have hsub (k l : Coefficients Graded) :
      (subPair k l).map (Graded.eval env env) =
        subPair (k.map (Graded.eval env env)) (l.map (Graded.eval env env)) := by
    simp only [subPair, Coefficients.map, Graded.eval_sub]
  change (gradedSlopes face).map (Graded.eval env env) = _
  unfold gradedSlopes
  rw [hsub, hcoeffs, hcoeffs, h59, h61, h0, realCoefficients, realCoefficients]
  simp only [subPair, slopes, slope_eq_sub a.c1 hx hy, slope_eq_sub a.c2 hx hy,
    slope_eq_sub a.c3 hx hy, slope_eq_sub a.c4 hx hy, slope_eq_sub a.P5 hx hy,
    slope_eq_sub a.P6 hx hy, slope_eq_sub a.N6 hx hy]

private theorem n6_cert (face : Face) (p : Params) (hp : CorePositive p)
    (a : AffinePairCoefficients (face.params p)) {dx dy : ℝ}
    (hx : 0 ≤ dx) (hy : 0 ≤ dy) (cert : (gradedSlopes face).N6.allNonneg = true) :
    0 ≤ a.N6.slope dx dy := by
  have hh := congrArg Coefficients.N6 (eval_gradedSlopes face p a hx hy)
  change (gradedSlopes face).N6.eval (rayEnv p dx dy) (rayEnv p dx dy) = a.N6.slope dx dy at hh
  rw [← hh]
  exact Graded.eval_nonneg _ _ (rayEnv_nonneg hp hx hy) (rayEnv_nonneg hp hx hy) _ cert

private def d0Products (k : Coefficients Graded) : Products :=
  [(k.c4.blocks, (k.c2 * k.c3 - k.c1 * k.c4).blocks), ((-k.P5).blocks, (k.c2 ^ (2 : ℕ)).blocks)]

private theorem eval_d0Products (env : Env) (k : Coefficients Graded) :
    evalProducts env env (d0Products k) = d0Reduced (k.map (Graded.eval env env)) := by
  change Graded.eval env env k.c4 * Graded.eval env env (k.c2 * k.c3 - k.c1 * k.c4) +
    (Graded.eval env env (-k.P5) * Graded.eval env env (k.c2 ^ (2 : ℕ)) + 0) = _
  simp only [Graded.eval_mul, Graded.eval_sub, Graded.eval_neg, Graded.eval_pow,
    d0Reduced, Coefficients.map, add_zero]
  ring

private def checkKeys (ps : Products) (ks : List ℕ) : Bool :=
  ks.all fun k => allNonneg (cauchySumAt k ps)

private def productCheck (ps : Products) : Bool := checkKeys ps (indexedCauchyKeys ps)

private theorem checkAppend (ps : Products) (xs ys : List ℕ)
    (hx : checkKeys ps xs = true) (hy : checkKeys ps ys = true) :
    checkKeys ps (xs ++ ys) = true := by
  simp only [checkKeys, List.all_append] at *
  rw [hx, hy]; rfl

private theorem checkAll (ps : Products) (ks : List ℕ) (he : indexedCauchyKeys ps = ks)
    (h : checkKeys ps ks = true) : productCheck ps = true := by
  rwa [productCheck, he]

open Lean Meta in
private def checkBatches (ps : Expr) (keys : List Nat) : MetaM Expr := do
  let yes := mkConst ``Bool.true
  let mut tail := toExpr ([] : List Nat)
  let mut proof ← mkEqRefl yes
  for i in (List.range ((keys.length + 7) / 8)).reverse do
    let xs := toExpr ((keys.drop (8 * i)).take 8)
    let part ← mkAuxTheorem (← mkEq (mkApp2 (mkConst ``checkKeys) ps xs) yes) (← mkEqRefl yes)
    proof := mkApp5 (mkConst ``checkAppend) ps xs tail part proof
    tail ← mkAppM ``List.append #[xs, tail]
  return mkApp4 (mkConst ``checkAll) ps tail (← mkEqRefl tail) proof

set_option Elab.async false

-- Materialize the input factors before checking the coefficient slices. The
-- emitted value is used only after its equation to the specification checks.
local macro "product_candidate% " t:term : term =>
  `(by_elab return Lean.toExpr ($t : VassenaPolyEngine.Products))

open Lean Meta Elab Tactic in
local elab "replay_equality" : tactic => do
  let goal ← getMainGoal
  let some (_, _, rhs) := (← goal.getType).eq? | throwError "Expected a closed equation"
  goal.assign (← mkEqRefl rhs)

private theorem d0_cert_slices (face : Face) (p : Params) (hp : CorePositive p)
    (a : AffinePairCoefficients (face.params p)) {dx dy : ℝ} (hx : 0 ≤ dx) (hy : 0 ≤ dy)
    (cert : productCheck (d0Products (gradedSlopes face)) = true) :
    0 ≤ d0Leading a dx dy := by
  rw [d0Leading_eq]
  apply mul_nonneg (dc1_nonneg a hx hy)
  have h := evalProducts_nonneg_indexed _ _ (rayEnv_nonneg hp hx hy) (rayEnv_nonneg hp hx hy) _ cert
  rwa [eval_d0Products, eval_gradedSlopes face p a hx hy] at h

private def products65535 : Products := product_candidate% (d0Products (gradedSlopes face65535))

private theorem products65535_eq : d0Products (gradedSlopes face65535) = products65535 := by
  replay_equality

private theorem checked65535 : productCheck products65535 = true := by_elab
  checkBatches (Lean.mkConst ``products65535) (indexedCauchyKeys products65535)

theorem d0Leading_65535 (p : Params) (hp : CorePositive p)
    (a : AffinePairCoefficients (face65535.params p)) :
    ∀ dx dy : ℝ, 0 ≤ dx → 0 ≤ dy → 0 < dx + dy → 0 ≤ d0Leading a dx dy :=
  fun _ _ hx hy _ => d0_cert_slices face65535 p hp a hx hy
    (products65535_eq.symm ▸ checked65535)

private def products65533 : Products := product_candidate% (d0Products (gradedSlopes face65533))

private theorem products65533_eq : d0Products (gradedSlopes face65533) = products65533 := by
  replay_equality

private theorem checked65533 : productCheck products65533 = true := by_elab
  checkBatches (Lean.mkConst ``products65533) (indexedCauchyKeys products65533)

theorem d0Leading_65533 (p : Params) (hp : CorePositive p)
    (a : AffinePairCoefficients (face65533.params p)) :
    ∀ dx dy : ℝ, 0 ≤ dx → 0 ≤ dy → 0 < dx + dy → 0 ≤ d0Leading a dx dy :=
  fun _ _ hx hy _ => d0_cert_slices face65533 p hp a hx hy
    (products65533_eq.symm ▸ checked65533)

private def products65405 : Products := product_candidate% (d0Products (gradedSlopes face65405))

private theorem products65405_eq : d0Products (gradedSlopes face65405) = products65405 := by
  replay_equality

private theorem checked65405 : productCheck products65405 = true := by_elab
  checkBatches (Lean.mkConst ``products65405) (indexedCauchyKeys products65405)

theorem d0Leading_65405 (p : Params) (hp : CorePositive p)
    (a : AffinePairCoefficients (face65405.params p)) :
    ∀ dx dy : ℝ, 0 ≤ dx → 0 ≤ dy → 0 < dx + dy → 0 ≤ d0Leading a dx dy :=
  fun _ _ hx hy _ => d0_cert_slices face65405 p hp a hx hy
    (products65405_eq.symm ▸ checked65405)

private def products49021 : Products := product_candidate% (d0Products (gradedSlopes face49021))

private theorem products49021_eq : d0Products (gradedSlopes face49021) = products49021 := by
  replay_equality

private theorem checked49021 : productCheck products49021 = true := by_elab
  checkBatches (Lean.mkConst ``products49021) (indexedCauchyKeys products49021)

theorem d0Leading_49021 (p : Params) (hp : CorePositive p)
    (a : AffinePairCoefficients (face49021.params p)) :
    ∀ dx dy : ℝ, 0 ≤ dx → 0 ≤ dy → 0 < dx + dy → 0 ≤ d0Leading a dx dy :=
  fun _ _ hx hy _ => d0_cert_slices face49021 p hp a hx hy
    (products49021_eq.symm ▸ checked49021)

private def products49005 : Products := product_candidate% (d0Products (gradedSlopes face49005))

private theorem products49005_eq : d0Products (gradedSlopes face49005) = products49005 := by
  replay_equality

private theorem checked49005 : productCheck products49005 = true := by_elab
  checkBatches (Lean.mkConst ``products49005) (indexedCauchyKeys products49005)

theorem d0Leading_49005 (p : Params) (hp : CorePositive p)
    (a : AffinePairCoefficients (face49005.params p)) :
    ∀ dx dy : ℝ, 0 ≤ dx → 0 ≤ dy → 0 < dx + dy → 0 ≤ d0Leading a dx dy :=
  fun _ _ hx hy _ => d0_cert_slices face49005 p hp a hx hy
    (products49005_eq.symm ▸ checked49005)

private def products48765 : Products := product_candidate% (d0Products (gradedSlopes face48765))

private theorem products48765_eq : d0Products (gradedSlopes face48765) = products48765 := by
  replay_equality

private theorem checked48765 : productCheck products48765 = true := by_elab
  checkBatches (Lean.mkConst ``products48765) (indexedCauchyKeys products48765)

theorem d0Leading_48765 (p : Params) (hp : CorePositive p)
    (a : AffinePairCoefficients (face48765.params p)) :
    ∀ dx dy : ℝ, 0 ≤ dx → 0 ≤ dy → 0 < dx + dy → 0 ≤ d0Leading a dx dy :=
  fun _ _ hx hy _ => d0_cert_slices face48765 p hp a hx hy
    (products48765_eq.symm ▸ checked48765)

private def hProducts (k : Coefficients Graded) : Products :=
  let g := k.P6 - k.N6
  let z := k.c2 * k.P5 - k.c1 * g
  [((k.c4 * k.P5 - k.c3 * g).blocks, (k.c2 * k.c3 - k.c1 * k.c4).blocks),
    ((-z).blocks, z.blocks)]

private def conditionalProducts (k : Coefficients Graded) : Products :=
  hProducts k ++
    [((-(k.c1 ^ (2 : ℕ) * k.N6)).blocks, (k.P6 - 6 * k.N6).blocks)]

private theorem eval_hProducts (env : Env) (k : Coefficients Graded) :
    evalProducts env env (hProducts k) = hReduced (k.map (Graded.eval env env)) := by
  let g := k.P6 - k.N6
  let z := k.c2 * k.P5 - k.c1 * g
  change Graded.eval env env (k.c4 * k.P5 - k.c3 * g) *
    Graded.eval env env (k.c2 * k.c3 - k.c1 * k.c4) +
    (Graded.eval env env (-z) * Graded.eval env env z + 0) = _
  simp only [hReduced, Coefficients.map, z, g, Graded.eval_sub, Graded.eval_mul, Graded.eval_neg,
    add_zero]
  ring

private theorem evalProducts_append (env : Env) (p q : Products) :
    evalProducts env env (p ++ q) = evalProducts env env p + evalProducts env env q := by
  simp [evalProducts]

private theorem eval_conditionalProducts (env : Env) (k : Coefficients Graded) :
    evalProducts env env (conditionalProducts k) = conditionalReduced (k.map (Graded.eval env env)) := by
  rw [conditionalProducts, evalProducts_append, eval_hProducts]
  change _ + (Graded.eval env env (-(k.c1 ^ (2 : ℕ) * k.N6)) *
    Graded.eval env env (k.P6 - 6 * k.N6) + 0) = _
  simp only [conditionalReduced, Coefficients.map, Graded.eval_neg, Graded.eval_pow,
    Graded.eval_sub, Graded.eval_mul, Graded.eval_six, add_zero]
  ring

private theorem h_cert_slices (face : Face) (p : Params) (hp : CorePositive p)
    (a : AffinePairCoefficients (face.params p)) {dx dy : ℝ}
    (hx : 0 ≤ dx) (hy : 0 ≤ dy) (hb : 6 * a.N6.slope dx dy ≤ a.P6.slope dx dy)
    (cert : productCheck (conditionalProducts (gradedSlopes face)) = true)
    (hn : 0 ≤ a.N6.slope dx dy) : 0 ≤ hLeading a dx dy := by
  rw [hLeading_eq]
  apply mul_nonneg (dc1_nonneg a hx hy)
  have h := evalProducts_nonneg_indexed _ _ (rayEnv_nonneg hp hx hy) (rayEnv_nonneg hp hx hy) _ cert
  rw [eval_conditionalProducts, eval_gradedSlopes face p a hx hy] at h
  have hn' := mul_nonneg (mul_nonneg (sq_nonneg (a.c1.slope dx dy)) hn) (sub_nonneg.mpr hb)
  exact hn'.trans (sub_nonneg.mp h)

private def products47981 : Products := product_candidate% (conditionalProducts (gradedSlopes face47981))

private theorem products47981_eq : conditionalProducts (gradedSlopes face47981) = products47981 := by
  replay_equality

private theorem checked47981 : productCheck products47981 = true := by_elab
  checkBatches (Lean.mkConst ``products47981) (indexedCauchyKeys products47981)

theorem hLeading_47981 (p : Params) (hp : CorePositive p)
    (a : AffinePairCoefficients (face47981.params p)) :
    ∀ dx dy : ℝ, 0 ≤ dx → 0 ≤ dy → 0 < dx + dy →
      6 * a.N6.slope dx dy ≤ a.P6.slope dx dy → 0 ≤ hLeading a dx dy :=
  fun _ _ hx hy _ hb => h_cert_slices face47981 p hp a hx hy hb
    (products47981_eq.symm ▸ checked47981) (n6_cert face47981 p hp a hx hy (by replay_sparse))

private def products47725 : Products := product_candidate% (conditionalProducts (gradedSlopes face47725))

private theorem products47725_eq : conditionalProducts (gradedSlopes face47725) = products47725 := by
  replay_equality

private theorem checked47725 : productCheck products47725 = true := by_elab
  checkBatches (Lean.mkConst ``products47725) (indexedCauchyKeys products47725)

theorem hLeading_47725 (p : Params) (hp : CorePositive p)
    (a : AffinePairCoefficients (face47725.params p)) :
    ∀ dx dy : ℝ, 0 ≤ dx → 0 ≤ dy → 0 < dx + dy →
      6 * a.N6.slope dx dy ≤ a.P6.slope dx dy → 0 ≤ hLeading a dx dy :=
  fun _ _ hx hy _ hb => h_cert_slices face47725 p hp a hx hy hb
    (products47725_eq.symm ▸ checked47725) (n6_cert face47725 p hp a hx hy (by replay_sparse))

private structure BaseFactors (α : Type) where
  h2 : α
  h1 : α
  h0 : α
  j2 : α
  j1 : α
  j0 : α

/-- The two factors in the orientation of face 47741. Here the cubic is on
the right branch and the quadratic is on the left branch. -/
private def baseFactors {α : Type} [Add α] [Mul α] (r : ℕ → α) (dx dy : α) : BaseFactors α :=
  let l := r 7 + r 17 + r 41 + r 43
  let m := r 7 * r 43
  let v := r 53 + r 5
  ⟨l + v, m + v * l, v * m + r 5 * r 17 * r 43,
   dx + dy, dx * r 37 + dy * (r 2 + r 29), dy * r 2 * r 29⟩

private def baseCoefficients {α : Type} [Add α] [Mul α] [OfNat α 0]
    (k : BaseFactors α) : Coefficients α :=
  ⟨k.j2, k.j1 + k.h2 * k.j2, k.j0 + k.h2 * k.j1 + k.h1 * k.j2,
    k.h2 * k.j0 + k.h1 * k.j1 + k.h0 * k.j2,
    k.h1 * k.j0 + k.h0 * k.j1, k.h0 * k.j0, 0⟩

private noncomputable def baseReal (p : Params) (dx dy : ℝ) : Coefficients ℝ :=
  baseCoefficients (baseFactors (paramsEnv p) dx dy)

private def gradedBase : Coefficients Graded :=
  baseCoefficients (baseFactors (gradedParamsVars gradingAxes) (Graded.var 59 true) (Graded.var 61 true))

private theorem eval_gradedBase (p : Params) (dx dy : ℝ) :
    gradedBase.map (Graded.eval (rayEnv p dx dy) (rayEnv p dx dy)) = baseReal p dx dy := by
  let env := rayEnv p dx dy
  have h0 : (0 : Graded).eval env env = 0 := rfl
  have h59 : (Graded.var 59 true).eval env env = dx :=
    (Graded.eval_var env env (by norm_num) true).trans rfl
  have h61 : (Graded.var 61 true).eval env env = dy :=
    (Graded.eval_var env env (by norm_num) true).trans rfl
  change gradedBase.map (Graded.eval env env) = _
  simp only [gradedBase, baseReal, baseCoefficients, baseFactors, Coefficients.map,
    Graded.eval_add, Graded.eval_mul, h0, eval_gradedParamsVars, env, eval_paramsVars_ray]
  rw [show (Graded.var 59 true).eval (rayEnv p dx dy) (rayEnv p dx dy) = dx from h59,
      show (Graded.var 61 true).eval (rayEnv p dx dy) (rayEnv p dx dy) = dy from h61]

/-- The fifth Hurwitz determinant on face 47741 for the cubic times the
quadratic, with the sextic coefficient set to zero. -/
noncomputable def exceptionalBase (p : Params) (dx dy : ℝ) : ℝ :=
  (baseReal p dx dy).c1 * hReduced (baseReal p dx dy)

/-- The cubic Hurwitz gap and the quadratic coefficients give a direct factor
formula for the degree-five Hurwitz determinant. The formula works at zero
quadratic constant coefficient as well. -/
private theorem baseProduct_nonneg (k : BaseFactors ℝ)
    (ha : 0 < k.h2) (hb : 0 ≤ k.h1) (hc : 0 ≤ k.h0) (hgap : 0 ≤ k.h2 * k.h1 - k.h0)
    (hd : 0 ≤ k.j2) (he : 0 ≤ k.j1) (hf : 0 ≤ k.j0) :
    0 ≤ hReduced (baseCoefficients k) := by
  obtain ⟨a, b, c, d, e, f⟩ := k
  dsimp only at ha hb hc hgap hd he hf
  let q := a * f ^ 2 + (a * b - 3 * c) * f * d + b * c * d ^ 2
  have hq : 0 ≤ q := by
    apply nonneg_of_mul_nonneg_right _ ha
    calc
      0 ≤ (a * f - c * d) ^ 2 + (a * b - c) * (a * f * d + c * d ^ 2) := by
        positivity
      _ = a * q := by dsimp [q]; ring
  let r := f * (f - b * d) ^ 2 + d * (a * f - c * d) ^ 2 + e * q +
    b * f * e ^ 2 + c * e ^ 3 + a * c * e ^ 2 * d
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hid : hReduced (baseCoefficients (⟨a, b, c, d, e, f⟩ : BaseFactors ℝ)) =
      e * (a * b - c) * r := by
    simp only [hReduced, baseCoefficients, r, q]
    ring
  rw [hid]
  exact mul_nonneg (mul_nonneg he hgap) hr

private theorem baseReduced_nonneg (p : Params) (hp : CorePositive p)
    {dx dy : ℝ} (hx : 0 ≤ dx) (hy : 0 ≤ dy) :
    0 ≤ hReduced (baseReal p dx dy) := by
  let l := p.c + p.f7 + p.x8 + p.x9
  let m := p.c * p.x9
  let v := p.y12 + p.b10
  have hl : 0 < l := by dsimp [l]; linarith [hp.c, hp.f7, hp.x8, hp.x9]
  have hm : 0 < m := mul_pos hp.c hp.x9
  have hv : 0 < v := add_pos_of_pos_of_nonneg hp.y12 hp.b10
  have hel : p.f7 ≤ l := by dsimp [l]; linarith [hp.c, hp.x8, hp.x9]
  have hxl : p.x9 ≤ l := by dsimp [l]; linarith [hp.c, hp.f7, hp.x8]
  have hl2 : 0 ≤ l ^ 2 - p.f7 * p.x9 := by
    rw [sq, sub_nonneg]
    exact mul_le_mul hel hxl hp.x9.le hl.le
  have hgap : 0 < (l + v) * (m + v * l) - (v * m + p.b10 * p.f7 * p.x9) := by
    calc
      0 < l * m + v ^ 2 * l + p.y12 * l ^ 2 + p.b10 * (l ^ 2 - p.f7 * p.x9) := by
        have h0 := mul_pos hl hm
        have h1 := mul_nonneg (sq_nonneg v) hl.le
        have h2 := mul_nonneg hp.y12.le (sq_nonneg l)
        have h3 := mul_nonneg hp.b10 hl2
        linarith
      _ = _ := by dsimp only [v]; ring
  apply baseProduct_nonneg
  · exact add_pos hl hv
  · exact (add_pos hm (mul_pos hv hl)).le
  · exact add_nonneg (mul_pos hv hm).le (mul_nonneg (mul_nonneg hp.b10 hp.f7) hp.x9.le)
  · exact hgap.le
  · exact add_nonneg hx hy
  · exact add_nonneg (mul_nonneg hx hp.v6.le)
      (mul_nonneg hy (add_pos hp.a hp.u3).le)
  · exact mul_nonneg (mul_nonneg hy hp.a.le) hp.u3.le

theorem exceptionalBase_nonneg (p : Params) (hp : CorePositive p)
    {dx dy : ℝ} (hx : 0 ≤ dx) (hy : 0 ≤ dy) : 0 ≤ exceptionalBase p dx dy :=
  mul_nonneg (add_nonneg hx hy) (baseReduced_nonneg p hp hx hy)

/-- The conditional leading coefficient used by the exceptional certificate. -/
noncomputable def exceptionalConditionalLeading (p : Params)
    (a : AffinePairCoefficients (face47741.params p)) (dx dy : ℝ) : ℝ :=
  hLeading a dx dy - a.c1.slope dx dy ^ 3 * a.N6.slope dx dy *
    (a.P6.slope dx dy - 6 * a.N6.slope dx dy)

private def negateProducts (ps : Products) : Products :=
  ps.map fun (u, v) => ((-(⟨u⟩ : Graded)).blocks, v)

private theorem eval_negateProducts (env : Env) (ps : Products) :
    evalProducts env env (negateProducts ps) = -evalProducts env env ps := by
  induction ps with
  | nil => exact neg_zero.symm
  | cons t ps ih =>
    obtain ⟨u, v⟩ := t
    change Graded.eval env env (-(⟨u⟩ : Graded)) * evalBlocks env env v +
      evalProducts env env (negateProducts ps) =
      -(evalBlocks env env u * evalBlocks env env v + evalProducts env env ps)
    rw [Graded.eval_neg, ih]
    change -evalBlocks env env u * evalBlocks env env v + -evalProducts env env ps = _
    ring

private def exceptionalProducts : Products :=
  conditionalProducts (gradedSlopes face47741) ++ negateProducts (hProducts gradedBase)

private def products47741 : Products := product_candidate% exceptionalProducts

private theorem products47741_eq : exceptionalProducts = products47741 := by replay_equality

private theorem checked47741 : productCheck products47741 = true := by_elab
  checkBatches (Lean.mkConst ``products47741) (indexedCauchyKeys products47741)

private theorem exceptionalReduced_diff (p : Params) (hp : CorePositive p)
    (a : AffinePairCoefficients (face47741.params p)) {dx dy : ℝ}
    (hx : 0 ≤ dx) (hy : 0 ≤ dy) :
    0 ≤ conditionalReduced (slopes a dx dy) - hReduced (baseReal p dx dy) := by
  have cert : productCheck exceptionalProducts = true := products47741_eq.symm ▸ checked47741
  have h := evalProducts_nonneg_indexed _ _ (rayEnv_nonneg hp hx hy) (rayEnv_nonneg hp hx hy) _ cert
  rw [exceptionalProducts, evalProducts_append, eval_conditionalProducts, eval_negateProducts,
    eval_hProducts, eval_gradedSlopes face47741 p a hx hy, eval_gradedBase, ← sub_eq_add_neg] at h
  exact h

theorem exceptionalConditionalLeading_sub_base_nonneg (p : Params) (hp : CorePositive p)
    (a : AffinePairCoefficients (face47741.params p)) {dx dy : ℝ}
    (hx : 0 ≤ dx) (hy : 0 ≤ dy) :
    0 ≤ exceptionalConditionalLeading p a dx dy - exceptionalBase p dx dy := by
  have ha : (slopes a dx dy).c1 = (baseReal p dx dy).c1 := by
    rw [show (slopes a dx dy).c1 = a.c1.slope dx dy from rfl, ← slope_eq_sub a.c1 hx hy]
    open VassenaFaceCore16D.Imported VassenaGPlus16D.BoundaryCalculations in
    simp [face47741, Face.params, Face.rates, baseReal, baseCoefficients, baseFactors,
      VassenaReduction16D.c1, paramsEnv, leftBranch, rightBranch, H₂, Branch.l]
    ring
  rw [exceptionalConditionalLeading, hLeading_eq, exceptionalBase, ← ha]
  convert mul_nonneg (dc1_nonneg a hx hy) (exceptionalReduced_diff p hp a hx hy) using 1
  simp only [conditionalReduced, slopes]
  ring

theorem hLeading_47741 (p : Params) (hp : CorePositive p)
    (a : AffinePairCoefficients (face47741.params p)) :
    ∀ dx dy : ℝ, 0 ≤ dx → 0 ≤ dy → 0 < dx + dy →
      6 * a.N6.slope dx dy ≤ a.P6.slope dx dy → 0 ≤ hLeading a dx dy := by
  intro dx dy hx hy _ hb
  have h₀ := exceptionalBase_nonneg p hp hx hy
  have h₁ := exceptionalConditionalLeading_sub_base_nonneg p hp a hx hy
  have hn := n6_cert face47741 p hp a hx hy (by replay_sparse)
  have h₂ := mul_nonneg (mul_nonneg (pow_nonneg (dc1_nonneg a hx hy) 3) hn) (sub_nonneg.mpr hb)
  have h₃ := h₀.trans (sub_nonneg.mp h₁)
  unfold exceptionalConditionalLeading at h₃
  exact h₂.trans (sub_nonneg.mp h₃)

end Conjectures.EnzymeCRNT.VassenaRayCerts16D
