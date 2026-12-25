module

public import FormalChemResearch.BeIonization.Certificate.Bernstein

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace BeIonization.RadialRiccati

structure RiccatiCert where
  ell : ℕ
  tau : ℚ
  cuts : List ℚ
  tailAlpha : ℚ
  knots : List (ℚ × ℚ)
  deriving Repr, DecidableEq

open BeIonization.Bernstein

abbrev Poly := List ℚ
abbrev Knot := ℚ × ℚ

def scale (s : ℚ) (p : Poly) : Poly := p.map (s * ·)

def polyDerivative (p : Poly) : Poly :=
  p.tail.zipIdx.map (fun (a, k) => ((k + 1 : ℕ) : ℚ) * a)

local infixl:65 " +ₚ " => addPoly
local infixl:70 " *ₚ " => mulPoly

def riccatiSegmentPoly (cert : RiccatiCert) (left right : Knot) : Poly :=
  let a : Poly := [1 / 2, 0, 1]
  let q := cert.cuts.foldr (fun c p => [-c, 1] *ₚ p) [1]
  let qp := polyDerivative q
  let slope := (right.2 - left.2) / (right.1 - left.1)
  let z := [left.2 - slope * left.1, slope]
  let potential := scale (-4) a +ₚ scale (-2 * cert.tau) (0 :: a) +ₚ [0, 0, 0, -1]
  let first := scale (2 * ((cert.ell : ℚ) + 1)) (qp +ₚ z *ₚ q)
  let second := polyDerivative qp +ₚ scale 2 (z *ₚ qp) +ₚ ([slope] +ₚ z *ₚ z) *ₚ q
  potential *ₚ q *ₚ q +ₚ scale (-1) (a *ₚ a *ₚ q *ₚ (first +ₚ (0 :: second)))

def riccatiTailPoly (cert : RiccatiCert) : Poly :=
  let a : Poly := [1 / 2, 0, 1]
  let l : ℚ := cert.ell
  scale (-4) (0 :: a) +ₚ scale (-2 * cert.tau) (0 :: 0 :: a) +ₚ [0, 0, 0, 0, -1] +ₚ
    scale (l * (l + 1) - cert.tailAlpha * (cert.tailAlpha - 1)) (a *ₚ a)

def endRadius (s : RiccatiCert) : ℚ := (s.knots.getLastD (0, 0)).1

def cutValue (s : RiccatiCert) (c : ℚ) : ℚ :=
  -((s.ell : ℚ) + 1) / c - (s.cuts.map (fun d => if d = c then 0 else 1 / (c - d))).sum

def structureAndJunctions (s : RiccatiCert) : Prop :=
  2 ≤ s.knots.length ∧ s.cuts.IsChain (· < ·) ∧
  (s.knots.map Prod.fst).IsChain (· < ·) ∧
  s.knots.head? = some (0, -4 / ((s.ell : ℚ) + 1) + (s.cuts.map (1 / ·)).sum) ∧
  (∀ c ∈ s.cuts, 0 < c ∧ c < endRadius s ∧ (c, cutValue s c) ∈ s.knots) ∧
  (s.knots.getLastD (0, 0)).2 = (s.tailAlpha - ((s.ell : ℚ) + 1)) / endRadius s -
    (s.cuts.map (fun c => 1 / (endRadius s - c))).sum

instance (s : RiccatiCert) : Decidable (structureAndJunctions s) := by
  unfold structureAndJunctions
  infer_instance

def RiccatiCertValid (s : RiccatiCert) : Prop :=
  structureAndJunctions s ∧
  (∀ pair ∈ s.knots.zip s.knots.tail, ∀ r : ℝ,
    (pair.1.1 : ℝ) ≤ r → r ≤ (pair.2.1 : ℝ) →
    0 ≤ evalPolyReal (riccatiSegmentPoly s pair.1 pair.2) r) ∧
  (∀ r : ℝ, (endRadius s : ℝ) ≤ r → 0 ≤ evalPolyReal (riccatiTailPoly s) r)

def checkRiccatiCert (s : RiccatiCert) : Bool :=
  decide (structureAndJunctions s) &&
    ((s.knots.zip s.knots.tail).all (fun (lo, hi) =>
      checkBernstein1D (riccatiSegmentPoly s lo hi) lo.1 hi.1) &&
    (shiftPoly (riccatiTailPoly s) (endRadius s)).all (fun a => decide (0 ≤ a)))

theorem riccatiCertValid_of_check (cert : RiccatiCert) (h : checkRiccatiCert cert = true) :
    RiccatiCertValid cert := by
  simp only [checkRiccatiCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, ?_, shiftPoly_nonneg _ _ (fun a ha => h.2.2 a ha)⟩
  exact fun p hp => checkBernstein1D_sound _ _ _ (h.2.1 p hp)

end BeIonization.RadialRiccati
