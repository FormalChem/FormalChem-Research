import Conjectures.EnzymeCRNT.VassenaBoundary15D
import Conjectures.EnzymeCRNT.VassenaGPlus16D
import Conjectures.EnzymeCRNT.VassenaReduction16D
import Conjectures.EnzymeCRNT.VassenaFaceCore16D
import Conjectures.EnzymeCRNT.VassenaPolyEngine
import Conjectures.EnzymeCRNT.VassenaRayCerts16D
import Conjectures.EnzymeCRNT.VassenaLeafCerts16D

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Conjectures.EnzymeCRNT.VassenaHalfTree16D

attribute [local irreducible] Matrix.det

open VassenaBoundary15D VassenaGPlus16D VassenaReduction16D VassenaFaceCore16D
open VassenaPolyEngine VassenaRayCerts16D VassenaLeafCerts16D
open VassenaFaceCore16D.Imported VassenaGPlus16D.BoundaryCalculations

-- The coefficient formulas use only addition and multiplication. Track the
-- affine dependence on the two varying rates while treating all fixed rates as constants.
private inductive RateExpr where
  | fixed (value : ℝ)
  | x
  | y
  | add (left right : RateExpr)
  | mul (left right : RateExpr)

private instance : OfNat RateExpr 0 := ⟨.fixed 0⟩
private instance : Add RateExpr := ⟨.add⟩
private instance : Mul RateExpr := ⟨.mul⟩

private def RateExpr.isConstant : RateExpr → Bool
  | .fixed _ => true
  | .x | .y => false
  | .add a b | .mul a b => a.isConstant && b.isConstant

private def RateExpr.isAffine : RateExpr → Bool
  | .fixed _ | .x | .y => true
  | .add a b => a.isAffine && b.isAffine
  | .mul a b => (a.isConstant && b.isAffine) || (a.isAffine && b.isConstant)

private noncomputable def RateExpr.eval (x y : ℝ) : RateExpr → ℝ
  | .fixed value => value
  | .x => x
  | .y => y
  | .add a b => a.eval x y + b.eval x y
  | .mul a b => a.eval x y * b.eval x y

private theorem RateExpr.eval_affine (e : RateExpr) (x y : ℝ) :
    (e.isConstant = true → e.eval x y = e.eval 0 0) ∧
    (e.isAffine = true → e.eval x y = e.eval 0 0 +
      x * (e.eval 1 0 - e.eval 0 0) + y * (e.eval 0 1 - e.eval 0 0)) := by
  induction e generalizing x y with
  | fixed | x | y => simp [isConstant, isAffine, eval]
  | add a b ha hb =>
    simp only [isConstant, isAffine, eval, Bool.and_eq_true_iff]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [(ha x y).1 h.1, (hb x y).1 h.2]
    · rw [(ha x y).2 h.1, (hb x y).2 h.2]
      ring
  | mul a b ha hb =>
    simp only [isConstant, isAffine, eval, Bool.and_eq_true_iff, Bool.or_eq_true_iff]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [(ha x y).1 h.1, (hb x y).1 h.2]
    · rcases h with ⟨ha₀, hb₁⟩ | ⟨ha₁, hb₀⟩
      · rw [(ha x y).1 ha₀, (ha 1 0).1 ha₀, (ha 0 1).1 ha₀, (hb x y).2 hb₁]
        ring
      · rw [(hb x y).1 hb₀, (hb 1 0).1 hb₀, (hb 0 1).1 hb₀, (ha x y).2 ha₁]
        ring

private def faceExpressions (face : Face) (p : Params) : Coefficients RateExpr :=
  coefficients (face.rates (fun q => .fixed (paramsEnv p q)) .x .y)

private theorem faceExpressions_eval (face : Face) (p : Params) (x y : ℝ) :
    (faceExpressions face p).map (RateExpr.eval x y) =
      ⟨c1 (face.params p x y), c2 (face.params p x y), c3 (face.params p x y),
        c4 (face.params p x y), P5 (face.params p x y), P6 (face.params p x y),
        N6 (face.params p x y)⟩ := by
  have hr (q : ℕ) : (face.rates (fun i => RateExpr.fixed (paramsEnv p i)) .x .y q).eval x y =
      face.rates (paramsEnv p) x y q := by
    unfold Face.rates
    split <;> [rfl; skip]
    split <;> [rfl; skip]
    split <;> rfl
  have hadd (a b : RateExpr) : (a + b).eval x y = a.eval x y + b.eval x y := rfl
  have hmul (a b : RateExpr) : (a * b).eval x y = a.eval x y * b.eval x y := rfl
  refine Eq.trans ?_ (coefficients_params (face.params p x y))
  simp only [faceExpressions, coefficients, Coefficients.map, hadd, hmul, hr]
  rfl

private noncomputable def affineCoefficient {φ : ℝ → ℝ → Params} (f : Params → ℝ)
    (e : RateExpr) (haffine : e.isAffine = true) (heval : ∀ x y : ℝ, e.eval x y = f (φ x y)) :
    AffineCoefficient φ f :=
  ⟨f (φ 1 0) - f (φ 0 0), f (φ 0 1) - f (φ 0 0),
    fun x y _ _ => by simpa only [heval] using (e.eval_affine x y).2 haffine⟩

private noncomputable def affinePair (face : Face) (p : Params)
    (haffine : let k := faceExpressions face p
      k.c2.isAffine = true ∧ k.c3.isAffine = true ∧ k.c4.isAffine = true ∧ k.P5.isAffine = true ∧
        k.P6.isAffine = true ∧ k.N6.isAffine = true)
    (hc1 : ∀ x y : ℝ, c1 (face.params p x y) = c1 (face.params p 0 0) + x + y) :
    AffinePairCoefficients (face.params p) := by
  let k := faceExpressions face p
  have hk (x y : ℝ) := faceExpressions_eval face p x y
  obtain ⟨h2, h3, h4, h5, h6, hn⟩ := haffine
  exact ⟨⟨1, 1, fun x y _ _ => by simpa only [mul_one] using hc1 x y⟩,
    affineCoefficient c2 k.c2 h2 (fun x y => congrArg Coefficients.c2 (hk x y)),
    affineCoefficient c3 k.c3 h3 (fun x y => congrArg Coefficients.c3 (hk x y)),
    affineCoefficient c4 k.c4 h4 (fun x y => congrArg Coefficients.c4 (hk x y)),
    affineCoefficient P5 k.P5 h5 (fun x y => congrArg Coefficients.P5 (hk x y)),
    affineCoefficient P6 k.P6 h6 (fun x y => congrArg Coefficients.P6 (hk x y)),
    affineCoefficient N6 k.N6 hn (fun x y => congrArg Coefficients.N6 (hk x y)),
    zero_lt_one, zero_lt_one⟩

local macro "prove_affine_pair" face:ident : tactic => `(tactic|
  refine (affinePair $face:ident _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_) <;> intros <;> unfold $face:ident <;>
    simp [Face.params, Face.rates, paramsEnv, c1, leftBranch, rightBranch, H₂, Branch.l] <;> ring)

private noncomputable def affine65535 (p : Params) :
    AffinePairCoefficients (face65535.params p) := by prove_affine_pair face65535

private noncomputable def affine65533 (p : Params) :
    AffinePairCoefficients (face65533.params p) := by prove_affine_pair face65533

private noncomputable def affine65405 (p : Params) :
    AffinePairCoefficients (face65405.params p) := by prove_affine_pair face65405

private noncomputable def affine49021 (p : Params) :
    AffinePairCoefficients (face49021.params p) := by prove_affine_pair face49021

private noncomputable def affine49005 (p : Params) :
    AffinePairCoefficients (face49005.params p) := by prove_affine_pair face49005

private noncomputable def affine47981 (p : Params) :
    AffinePairCoefficients (face47981.params p) := by prove_affine_pair face47981

private noncomputable def affine48765 (p : Params) :
    AffinePairCoefficients (face48765.params p) := by prove_affine_pair face48765

private noncomputable def affine47741 (p : Params) :
    AffinePairCoefficients (face47741.params p) := by prove_affine_pair face47741

private noncomputable def affine47725 (p : Params) :
    AffinePairCoefficients (face47725.params p) := by prove_affine_pair face47725

private theorem n6_nonneg {p : Params} (hp : CorePositive p) : 0 ≤ N6 p := by
  rcases hp with ⟨ha, hc, hu3, hv6, hx9, hy12, hb4, hb10, he1, he4, hf7, hf10, hu2, hv5, hx8, hy11⟩
  unfold N6
  positivity

private theorem n6_le_p6_of_band {p : Params} (hp : CorePositive p)
    (hband : 6 * N6 p ≤ P6 p) : N6 p ≤ P6 p := by
  linarith only [n6_nonneg hp, hband]

private theorem cubic_leaf (p : Params) (hp : CorePositive p) (hb4 : p.b4 = 0)
    (hb10 : p.b10 = 0) (hband : 6 * N6 p ≤ P6 p) : N6 p ≤ R p (uPlus p) := by
  have h := cubic_product_R_uPlus_ge_four_N6 p hp hb4 hb10 (n6_le_p6_of_band hp hband)
  linarith only [n6_nonneg hp, h]

private theorem zero_n6_leaf (p : Params) (hp : CorePositive p) (hb4 : p.b4 = 0)
    (hf10 : p.f10 = 0) (he4 : p.e4 = 0) : N6 p ≤ R p (uPlus p) := by
  rw [show N6 p = 0 by simp [N6, hb4, hf10, he4]]
  exact (gPlus_interlacing_corePositive p hp).2.2.2.2.2.2.le

private abbrev BoundaryEstimate : Prop :=
  ∀ p : Params, CorePositive p → P6 p = 6 * N6 p → 0 ≤ D0Plus p

private theorem band47981 (hboundary : BoundaryEstimate) (p : Params) (hp : CorePositive p)
    (hb4 : p.b4 = 0) (hf10 : p.f10 = 0) (hy11 : p.y11 = 0) (he1 : p.e1 = 0)
    (hv5 : p.v5 = 0) (hband : 6 * N6 p ≤ P6 p) : N6 p ≤ R p (uPlus p) := by
  have hparams : face47981.params p p.f7 p.x8 = p := by
    cases p
    simp_all [face47981, Face.params, Face.rates, paramsEnv]
  have hcore (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : CorePositive (face47981.params p x y) :=
    ⟨hp.a, hp.c, hp.u3, hp.v6, hp.x9, hp.y12, le_rfl, hp.b10, le_rfl, hp.e4,
      hx, le_rfl, hp.u2, le_rfl, hy, le_rfl⟩
  rw [← hparams] at hband ⊢
  refine affine_pair_reduction_HRay (affine47981 p) hcore hp.f7 hp.x8 hband ?_ ?_
    (fun x y hx hy => hboundary _ (hcore x y hx hy)) (hLeading_47981 p hp _)
  · intro y hy hb
    have h := hcore 0 y le_rfl hy
    exact leaf47917_R_uPlus_ge_N6 _ h ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (n6_le_p6_of_band h hb)
  · intro x hx hb
    exact leaf43885_R_uPlus_ge_N6 _ (hcore x 0 hx le_rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hb

private theorem band47725 (hboundary : BoundaryEstimate) (p : Params) (hp : CorePositive p)
    (hb4 : p.b4 = 0) (hf10 : p.f10 = 0) (hy11 : p.y11 = 0) (hu2 : p.u2 = 0)
    (hv5 : p.v5 = 0) (he1 : p.e1 = 0) (hband : 6 * N6 p ≤ P6 p) : N6 p ≤ R p (uPlus p) := by
  have hparams : face47725.params p p.f7 p.x8 = p := by
    cases p
    simp_all [face47725, Face.params, Face.rates, paramsEnv]
  have hcore (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : CorePositive (face47725.params p x y) :=
    ⟨hp.a, hp.c, hp.u3, hp.v6, hp.x9, hp.y12, le_rfl, hp.b10, le_rfl, hp.e4,
      hx, le_rfl, le_rfl, le_rfl, hy, le_rfl⟩
  rw [← hparams] at hband ⊢
  refine affine_pair_reduction_HRay (affine47725 p) hcore hp.f7 hp.x8 hband ?_ ?_
    (fun x y hx hy => hboundary _ (hcore x y hx hy)) (hLeading_47725 p hp _)
  · intro y hy hb
    have h := hcore 0 y le_rfl hy
    exact leaf47661_R_uPlus_ge_N6 _ h ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (n6_le_p6_of_band h hb)
  · intro x hx hb
    exact leaf43629_R_uPlus_ge_N6 _ (hcore x 0 hx le_rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hb

private theorem band47741 (hboundary : BoundaryEstimate) (p : Params) (hp : CorePositive p)
    (hb4 : p.b4 = 0) (hf10 : p.f10 = 0) (hy11 : p.y11 = 0) (hu2 : p.u2 = 0)
    (hv5 : p.v5 = 0) (hband : 6 * N6 p ≤ P6 p) : N6 p ≤ R p (uPlus p) := by
  have hparams : face47741.params p p.e1 p.e4 = p := by
    cases p
    simp_all [face47741, Face.params, Face.rates, paramsEnv]
  have hcore (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : CorePositive (face47741.params p x y) :=
    ⟨hp.a, hp.c, hp.u3, hp.v6, hp.x9, hp.y12, le_rfl, hp.b10, hx, hy,
      hp.f7, le_rfl, le_rfl, le_rfl, hp.x8, le_rfl⟩
  rw [← hparams] at hband ⊢
  refine affine_pair_reduction_HRay (affine47741 p) hcore hp.e1 hp.e4 hband ?_ ?_
    (fun x y hx hy => hboundary _ (hcore x y hx hy)) (hLeading_47741 p hp _)
  · intro y hy hb
    exact band47725 hboundary _ (hcore 0 y le_rfl hy) rfl rfl rfl rfl rfl rfl hb
  · intro x hx _
    exact zero_n6_leaf _ (hcore x 0 hx le_rfl) rfl rfl rfl

private theorem band49005 (hboundary : BoundaryEstimate) (p : Params) (hp : CorePositive p)
    (hb4 : p.b4 = 0) (hf10 : p.f10 = 0) (hy11 : p.y11 = 0) (he1 : p.e1 = 0)
    (hband : 6 * N6 p ≤ P6 p) : N6 p ≤ R p (uPlus p) := by
  have hparams : face49005.params p p.e4 p.v5 = p := by
    cases p
    simp_all [face49005, Face.params, Face.rates, paramsEnv]
  have hcore (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : CorePositive (face49005.params p x y) :=
    ⟨hp.a, hp.c, hp.u3, hp.v6, hp.x9, hp.y12, le_rfl, hp.b10, le_rfl, hx,
      hp.f7, le_rfl, hp.u2, hy, hp.x8, le_rfl⟩
  rw [← hparams] at hband ⊢
  refine affine_pair_reduction_D0Ray (affine49005 p) hcore hp.e4 hp.v5 hband ?_ ?_
    (fun x y hx hy => hboundary _ (hcore x y hx hy)) (d0Leading_49005 p hp _)
  · intro y hy _
    exact zero_n6_leaf _ (hcore 0 y le_rfl hy) rfl rfl rfl
  · intro x hx hb
    exact band47981 hboundary _ (hcore x 0 hx le_rfl) rfl rfl rfl rfl rfl hb

private theorem band48765 (hboundary : BoundaryEstimate) (p : Params) (hp : CorePositive p)
    (hb4 : p.b4 = 0) (hf10 : p.f10 = 0) (hy11 : p.y11 = 0) (hu2 : p.u2 = 0)
    (hband : 6 * N6 p ≤ P6 p) : N6 p ≤ R p (uPlus p) := by
  have hparams : face48765.params p p.e4 p.v5 = p := by
    cases p
    simp_all [face48765, Face.params, Face.rates, paramsEnv]
  have hcore (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : CorePositive (face48765.params p x y) :=
    ⟨hp.a, hp.c, hp.u3, hp.v6, hp.x9, hp.y12, le_rfl, hp.b10, hp.e1, hx,
      hp.f7, le_rfl, le_rfl, hy, hp.x8, le_rfl⟩
  rw [← hparams] at hband ⊢
  refine affine_pair_reduction_D0Ray (affine48765 p) hcore hp.e4 hp.v5 hband ?_ ?_
    (fun x y hx hy => hboundary _ (hcore x y hx hy)) (d0Leading_48765 p hp _)
  · intro y hy _
    exact zero_n6_leaf _ (hcore 0 y le_rfl hy) rfl rfl rfl
  · intro x hx hb
    exact band47741 hboundary _ (hcore x 0 hx le_rfl) rfl rfl rfl rfl rfl hb

private theorem band49021 (hboundary : BoundaryEstimate) (p : Params) (hp : CorePositive p)
    (hb4 : p.b4 = 0) (hf10 : p.f10 = 0) (hy11 : p.y11 = 0)
    (hband : 6 * N6 p ≤ P6 p) : N6 p ≤ R p (uPlus p) := by
  have hparams : face49021.params p p.e1 p.u2 = p := by
    cases p
    simp_all [face49021, Face.params, Face.rates, paramsEnv]
  have hcore (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : CorePositive (face49021.params p x y) :=
    ⟨hp.a, hp.c, hp.u3, hp.v6, hp.x9, hp.y12, le_rfl, hp.b10, hx, hp.e4,
      hp.f7, le_rfl, hy, hp.v5, hp.x8, le_rfl⟩
  rw [← hparams] at hband ⊢
  refine affine_pair_reduction_D0Ray (affine49021 p) hcore hp.e1 hp.u2 hband ?_ ?_
    (fun x y hx hy => hboundary _ (hcore x y hx hy)) (d0Leading_49021 p hp _)
  · intro y hy hb
    exact band49005 hboundary _ (hcore 0 y le_rfl hy) rfl rfl rfl rfl hb
  · intro x hx hb
    exact band48765 hboundary _ (hcore x 0 hx le_rfl) rfl rfl rfl rfl hb

private theorem band65405 (hboundary : BoundaryEstimate) (p : Params) (hp : CorePositive p)
    (hb4 : p.b4 = 0)
    (hf10 : p.f10 = 0) (hband : 6 * N6 p ≤ P6 p) : N6 p ≤ R p (uPlus p) := by
  have hparams : face65405.params p p.b10 p.y11 = p := by
    cases p
    simp_all [face65405, Face.params, Face.rates, paramsEnv]
  have hcore (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : CorePositive (face65405.params p x y) :=
    ⟨hp.a, hp.c, hp.u3, hp.v6, hp.x9, hp.y12, le_rfl, hx, hp.e1, hp.e4,
      hp.f7, le_rfl, hp.u2, hp.v5, hp.x8, hy⟩
  rw [← hparams] at hband ⊢
  refine affine_pair_reduction_D0Ray (affine65405 p) hcore hp.b10 hp.y11 hband ?_ ?_
    (fun x y hx hy => hboundary _ (hcore x y hx hy)) (d0Leading_65405 p hp _)
  · intro y hy hb
    exact cubic_leaf _ (hcore 0 y le_rfl hy) rfl rfl hb
  · intro x hx hb
    exact band49021 hboundary _ (hcore x 0 hx le_rfl) rfl rfl rfl hb

private theorem band65533 (hboundary : BoundaryEstimate) (p : Params) (hp : CorePositive p)
    (hb4 : p.b4 = 0) (hband : 6 * N6 p ≤ P6 p) : N6 p ≤ R p (uPlus p) := by
  have hparams : face65533.params p p.b10 p.f10 = p := by
    cases p
    simp_all [face65533, Face.params, Face.rates, paramsEnv]
  have hcore (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : CorePositive (face65533.params p x y) :=
    ⟨hp.a, hp.c, hp.u3, hp.v6, hp.x9, hp.y12, le_rfl, hx, hp.e1, hp.e4,
      hp.f7, hy, hp.u2, hp.v5, hp.x8, hp.y11⟩
  rw [← hparams] at hband ⊢
  refine affine_pair_reduction_D0Ray (affine65533 p) hcore hp.b10 hp.f10 hband ?_ ?_
    (fun x y hx hy => hboundary _ (hcore x y hx hy)) (d0Leading_65533 p hp _)
  · intro y hy hb
    exact cubic_leaf _ (hcore 0 y le_rfl hy) rfl rfl hb
  · intro x hx hb
    exact band65405 hboundary _ (hcore x 0 hx le_rfl) rfl rfl hb

/-- Assemble the band estimate from the affine faces, using branch symmetry at the root. -/
theorem band_R_uPlus_ge_N6_of_boundary
    (hboundary : ∀ p : Params, CorePositive p → P6 p = 6 * N6 p → 0 ≤ D0Plus p)
    (p : Params) (hp : CorePositive p) (hband : 6 * N6 p ≤ P6 p) :
    N6 p ≤ R p (uPlus p) := by
  have hparams : face65535.params p p.b4 p.b10 = p := by cases p; rfl
  have hcore (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : CorePositive (face65535.params p x y) :=
    ⟨hp.a, hp.c, hp.u3, hp.v6, hp.x9, hp.y12, hx, hy, hp.e1, hp.e4,
      hp.f7, hp.f10, hp.u2, hp.v5, hp.x8, hp.y11⟩
  rw [← hparams] at hband ⊢
  refine affine_pair_reduction_D0Ray (affine65535 p) hcore hp.b4 hp.b10 hband ?_ ?_
    (fun x y hx hy => hboundary _ (hcore x y hx hy)) (d0Leading_65535 p hp _)
  · intro y hy hb
    exact band65533 hboundary _ (hcore 0 y le_rfl hy) rfl hb
  · intro x hx hb
    let q := face65535.params p x 0
    obtain ⟨_, _, _, _, _, hP6, _, hN6⟩ := swapParams_coefficients q
    obtain ⟨hR, _, _, huPlus, _, _⟩ := swapParams_faceQuantities q (uPlus q)
    have hswap := band65533 hboundary (swapParams q) (hcore x 0 hx le_rfl).swap rfl
      (by rwa [hN6, hP6])
    simpa only [hN6, huPlus, hR] using hswap

private theorem w0_nonneg {p : Params} (hp : CorePositive p) : 0 ≤ W0 p := by
  rcases hp with ⟨ha, hc, hu3, hv6, hx9, hy12, hb4, hb10, he1, he4, hf7, hf10, hu2, hv5, hx8, hy11⟩
  simp only [W0, W0Formula, paramsEnv]
  positivity

theorem R_uPlus_ge_N6_of_band_poly
    (hband_poly : ∀ p : Params, CorePositive p →
      0 ≤ D0Plus p + VassenaPolyEngine.W0 p * (P6 p - 6 * N6 p))
    (p : Params) (hp : CorePositive p) (hc6 : 0 ≤ c6 p) :
    N6 p ≤ R p (uPlus p) := by
  rcases le_total (6 * N6 p) (P6 p) with hband | hcomplement
  · refine band_R_uPlus_ge_N6_of_boundary ?_ p hp hband
    intro q hq heq
    simpa only [heq, sub_self, mul_zero, add_zero] using hband_poly q hq
  · have hterm := mul_nonpos_of_nonneg_of_nonpos (w0_nonneg hp) (sub_nonpos.mpr hcomplement)
    have hD : 0 ≤ D0Plus p := by linarith only [hterm, hband_poly p hp]
    exact (sub_nonneg.mp hc6).trans (R_uPlus_ge_of_D0Plus_nonneg_corePositive p hp hD)

private theorem det_G_red_eq_c6 (p : Params) : (G_red p).det = c6 p := by
  have hconst : charPolyComplex p 0 = (c6 p : ℂ) := by
    simpa using charPolyComplex_imaginary p 0
  rw [charPolyComplex_zero] at hconst
  exact Complex.ofReal_injective hconst

theorem vassena_conjecture_3_1_of_band_poly
    (hband_poly : ∀ p : Params, CorePositive p →
      0 ≤ D0Plus p + VassenaPolyEngine.W0 p * (P6 p - 6 * N6 p))
    (p : Params) (hp : AllPositive p) (hdet : 0 < (G_red p).det) :
    ∀ s : ℂ, charPolyComplex p s = 0 → s.re < 0 := by
  have hc6 : 0 < c6 p := det_G_red_eq_c6 p ▸ hdet
  refine hurwitz_of_hybrid_ge_along_v6_homotopy p hp hc6 ?_
  intro t ht
  exact R_uPlus_ge_N6_of_band_poly hband_poly (scaleV6 p t)
    (AllPositive.corePositive (scaleV6_allPositive p hp ht.1))
    (c6_scaleV6_pos p hp hc6 ⟨ht.1.le, ht.2⟩).le

theorem vassena_conjecture_3_1_eigenvalue_of_band_poly
    (hband_poly : ∀ p : Params, CorePositive p →
      0 ≤ D0Plus p + VassenaPolyEngine.W0 p * (P6 p - 6 * N6 p))
    (p : Params) (hp : AllPositive p) (hdet : 0 < (G_red p).det) :
    ∀ μ : ℂ, Module.End.HasEigenvalue ((G_red p).map Complex.ofReal).toLin' μ → μ.re < 0 := by
  intro μ hμ
  have hroot := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp hμ
  rw [Matrix.charpoly_toLin', Polynomial.IsRoot] at hroot
  apply vassena_conjecture_3_1_of_band_poly hband_poly p hp hdet μ
  rw [charPolyComplex_eq_eval₂, ← Polynomial.eval_map, ← Matrix.charpoly_map]
  exact hroot

end Conjectures.EnzymeCRNT.VassenaHalfTree16D
