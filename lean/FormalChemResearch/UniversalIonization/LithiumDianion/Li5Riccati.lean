module

public import FormalChemResearch.UniversalIonization.HeliumDianion.Bernstein
public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5Parameters

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.LithiumDianion

open AtomicIonization.HeliumDianion.Bernstein

/-- For r below the last knot, the logarithmic derivative is
    (ℓ + 1)/r + ∑ c, 1/(r-c) + z(r), where z interpolates the knot values with an optional quadratic bend.
    For r beyond the last knot, the logarithmic derivative is tailAlpha/r. -/
structure RiccatiCert where
  ell : ℚ
  tau : ℚ
  cuts : List ℚ
  tailAlpha : ℚ
  knots : List (ℚ × ℚ)
  /-- Coefficient of (r-left)*(r-right), keyed by the left endpoint. -/
  bends : List (ℚ × ℚ) := []

abbrev Poly := List ℚ
abbrev Knot := ℚ × ℚ

-- Dense multiplication may leave zero coefficients above the degree of the residual.
def compactPoly : Poly → Poly
  | [] => []
  | a :: p =>
    match compactPoly p with
    | [] => if a = 0 then [] else [a]
    | b :: q => a :: b :: q

private theorem compactPoly_eval (p : Poly) (r : ℝ) :
    evalPolyReal (compactPoly p) r = evalPolyReal p r := by
  unfold evalPolyReal
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases h : compactPoly p with
    | nil =>
      have hz : horner (fun q : ℚ => (q : ℝ)) r p = 0 := by
        simpa only [h, horner] using ih.symm
      by_cases ha : a = 0 <;> simp [compactPoly, h, ha, horner, hz]
    | cons b q =>
      have he : horner (fun q : ℚ => (q : ℝ)) r (b :: q) =
          horner (fun q : ℚ => (q : ℝ)) r p := by
        simpa only [h] using ih
      simp only [compactPoly, h]
      change (a : ℝ) + r * horner (fun q : ℚ => (q : ℝ)) r (b :: q) =
        (a : ℝ) + r * horner (fun q : ℚ => (q : ℝ)) r p
      rw [he]

def scalePoly (s : ℚ) (p : Poly) := p.map (s * ·)
def derivPoly (p : Poly) := p.tail.zipIdx.map (fun (a,k) => ((k+1 : ℕ) : ℚ) * a)
local infixl:65 " +ₚ " => addPoly
local infixl:70 " *ₚ " => mulPoly

def segmentBend (s : RiccatiCert) (l : ℚ) : ℚ :=
  ((s.bends.find? fun p => p.1 == l).getD (l,0)).2

def correctionCoeffs (l u : ℚ × ℚ) (c : ℚ) : List ℚ :=
  let slope := (u.2-l.2)/(u.1-l.1)
  [l.2-slope*l.1+c*l.1*u.1, slope-c*(l.1+u.1), c]

def correctionDerivative (l u : ℚ × ℚ) (c : ℚ) : List ℚ :=
  [(u.2-l.2)/(u.1-l.1)-c*(l.1+u.1), 2*c]

theorem li5_correction_endpoints (l u : ℚ × ℚ) (c : ℚ) (hl : l.1 < u.1) :
    evalPolyReal (correctionCoeffs l u c) l.1 = l.2 ∧
    evalPolyReal (correctionCoeffs l u c) u.1 = u.2 := by
  have hne : (u.1:ℝ)-l.1 ≠ 0 := sub_ne_zero.mpr ((Rat.cast_lt.mpr hl : (l.1:ℝ)<u.1).ne')
  simp only [correctionCoeffs, evalPolyReal, horner]
  push_cast
  constructor <;> field_simp <;> ring

private theorem quadratic_derivative (a b c : ℚ) (r : ℝ) :
    HasDerivAt (evalPolyReal [a,b,c]) (evalPolyReal [b,2*c] r) r := by
  have he : evalPolyReal [a,b,c] = fun t : ℝ => (a:ℝ)+t*((b:ℝ)+t*(c:ℝ)) := by
    funext t
    simp [evalPolyReal,horner]
  rw [he]
  have h := ((hasDerivAt_id r).mul (((hasDerivAt_id r).mul_const (c:ℝ)).const_add (b:ℝ))).const_add (a:ℝ)
  apply h.congr_deriv
  simp [evalPolyReal,horner]
  ring

theorem li5_correction_derivative (l u : ℚ × ℚ) (c : ℚ) (r : ℝ) :
    HasDerivAt (evalPolyReal (correctionCoeffs l u c))
      (evalPolyReal (correctionDerivative l u c) r) r :=
  quadratic_derivative _ _ _ _

/-- Residual of -u'' + 2(V - τ/a + ℓ(ℓ+1)/(2r²))u, after taking
    the logarithmic derivative and multiplying by r a² times the square of
    the cut polynomial. Here a = 5/2 + r² and the Coulomb term is -15/(2ra). -/
def riccatiSegmentPoly (cert : RiccatiCert) (left right : Knot) : Poly :=
  let a : Poly := [5/2, 0, 1]
  let p := cert.cuts.foldr (fun c p => [-c, 1] *ₚ p) [1]
  let pd := derivPoly p
  let bend := segmentBend cert left.1
  let z := correctionCoeffs left right bend
  let screenSlope := (li5ScreenRat right.1 - li5ScreenRat left.1) / (right.1 - left.1)
  let g := [li5ScreenRat left.1 - screenSlope * left.1 - cert.tau, screenSlope]
  let potential := scalePoly (-15) a +ₚ scalePoly 2 ((0 :: a) *ₚ g) +ₚ [0, 0, 0, -1]
  let first := scalePoly (2 * ((cert.ell : ℚ) + 1)) (pd +ₚ z *ₚ p)
  let second := derivPoly pd +ₚ scalePoly 2 (z *ₚ pd) +ₚ (correctionDerivative left right bend +ₚ z *ₚ z) *ₚ p
  potential *ₚ p *ₚ p +ₚ scalePoly (-1) (a *ₚ a *ₚ p *ₚ (first +ₚ (0 :: second)))

def riccatiTailPoly (cert : RiccatiCert) : Poly :=
  let a : Poly := [5/2, 0, 1]
  let ell : ℚ := cert.ell
  scalePoly (-15) (0 :: a) +ₚ scalePoly (2 * (li5ScreenRat (cert.knots.getLastD (0, 0)).1 - cert.tau)) (0 :: 0 :: a) +ₚ
    [0, 0, 0, 0, -1] +ₚ
    scalePoly (ell * (ell + 1) - cert.tailAlpha * (cert.tailAlpha - 1)) (a *ₚ a)

def endRadius (s : RiccatiCert) : ℚ := (s.knots.getLastD (0, 0)).1

def cutValue (s : RiccatiCert) (c : ℚ) :=
  -((s.ell : ℚ) + 1) / c - (s.cuts.map (fun d => if d = c then 0 else 1 / (c - d))).sum

def riccatiStructure (s : RiccatiCert) : Prop :=
  0 ≤ s.ell ∧ 2 ≤ s.knots.length ∧ s.cuts.IsChain (· < ·) ∧
  (s.knots.map Prod.fst).IsChain (· < ·) ∧ 11/2 ≤ endRadius s ∧
  s.knots.head? = some (0, -3 / ((s.ell : ℚ) + 1) + (s.cuts.map (1 / ·)).sum) ∧
  (∀ c ∈ s.cuts, 0 < c ∧ c < endRadius s ∧ (c, cutValue s c) ∈ s.knots) ∧
  (s.knots.getLastD (0,0)).2 = (s.tailAlpha - ((s.ell : ℚ) + 1)) / endRadius s -
    (s.cuts.map (fun c => 1 / (endRadius s - c))).sum

instance (s : RiccatiCert) : Decidable (riccatiStructure s) := by
  unfold riccatiStructure
  infer_instance

def riccatiSegments (s : RiccatiCert) : List (Knot × Knot) :=
  s.knots.zip s.knots.tail

def RiccatiCertValid (s : RiccatiCert) : Prop :=
  riccatiStructure s ∧
  (∀ pair ∈ riccatiSegments s,
    (∀ p ∈ li5ScreenKnots, p.1 ≤ pair.1.1 ∨ pair.2.1 ≤ p.1) ∧
    (∀ r : ℝ, (pair.1.1 : ℝ) ≤ r → r ≤ (pair.2.1 : ℝ) →
      0 ≤ evalPolyReal (riccatiSegmentPoly s pair.1 pair.2) r)) ∧
  (∀ r : ℝ, (endRadius s : ℝ) ≤ r → 0 ≤ evalPolyReal (riccatiTailPoly s) r)

def checkRiccatiSegment (cert : RiccatiCert) (pair : Knot × Knot) : Bool :=
  li5ScreenKnots.all (fun p => decide (p.1 ≤ pair.1.1 ∨ pair.2.1 ≤ p.1)) &&
    checkBernstein1D (compactPoly (riccatiSegmentPoly cert pair.1 pair.2)) pair.1.1 pair.2.1

def checkRiccatiTail (cert : RiccatiCert) : Bool :=
  checkShiftTail (riccatiTailPoly cert) (endRadius cert)

def checkRiccatiCert (cert : RiccatiCert) : Bool :=
  decide (riccatiStructure cert) &&
    ((riccatiSegments cert).all (checkRiccatiSegment cert) && checkRiccatiTail cert)

theorem li5RiccatiValid_of_check (cert : RiccatiCert) (h : checkRiccatiCert cert = true) :
    RiccatiCertValid cert := by
  simp only [checkRiccatiCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, ?_, checkShiftTail_sound _ _ h.2.2⟩
  intro pair hp
  have hs := h.2.1 pair hp
  simp only [checkRiccatiSegment, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
  refine ⟨hs.1, ?_⟩
  intro r hlo hhi
  rw [← compactPoly_eval]
  exact checkBernstein1D_sound _ _ _ hs.2 r hlo hhi

end AtomicIonization.LithiumDianion
