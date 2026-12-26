module

public import FormalChemResearch.UniversalIonization.HeliumDianion.Bernstein
public import FormalChemResearch.UniversalIonization.HeliumDianion.He4Screen

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.HeliumDianion

open Bernstein

/-- For r below the last knot, the logarithmic derivative is
    (ℓ + 1)/r + ∑ c, 1/(r-c) + z(r), where z is affine on each knot interval.
    For r beyond the last knot, the logarithmic derivative is tailAlpha/r. -/
structure RiccatiCert where
  ell : ℕ
  tau : ℚ
  cuts : List ℚ
  tailAlpha : ℚ
  knots : List (ℚ × ℚ)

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

/-- Residual of -u'' + 2(V - τ/a + ℓ(ℓ+1)/(2r²))u, after taking
    the logarithmic derivative and multiplying by r a² times the square of
    the cut polynomial. Here a = 4 + r² and the Coulomb term is -8/(ra). -/
def riccatiSegmentPoly (cert : RiccatiCert) (left right : Knot) : Poly :=
  let a : Poly := [4, 0, 1]
  let p := cert.cuts.foldr (fun c p => [-c, 1] *ₚ p) [1]
  let pd := derivPoly p
  let slope := (right.2 - left.2) / (right.1 - left.1)
  let z := [left.2 - slope * left.1, slope]
  let screenSlope := (he4ScreenRat right.1 - he4ScreenRat left.1) / (right.1 - left.1)
  let g := [he4ScreenRat left.1 - screenSlope * left.1 - cert.tau, screenSlope]
  let potential := scalePoly (-16) a +ₚ scalePoly 2 ((0 :: a) *ₚ g) +ₚ [0, 0, 0, -1]
  let first := scalePoly (2 * ((cert.ell : ℚ) + 1)) (pd +ₚ z *ₚ p)
  let second := derivPoly pd +ₚ scalePoly 2 (z *ₚ pd) +ₚ ([slope] +ₚ z *ₚ z) *ₚ p
  potential *ₚ p *ₚ p +ₚ scalePoly (-1) (a *ₚ a *ₚ p *ₚ (first +ₚ (0 :: second)))

def riccatiTailPoly (cert : RiccatiCert) : Poly :=
  let a : Poly := [4, 0, 1]
  let ell : ℚ := cert.ell
  scalePoly (-16) (0 :: a) +ₚ scalePoly (2 * (-133/20 - cert.tau)) (0 :: 0 :: a) +ₚ
    [0, 0, 0, 0, -1] +ₚ
    scalePoly (ell * (ell + 1) - cert.tailAlpha * (cert.tailAlpha - 1)) (a *ₚ a)

def endRadius (s : RiccatiCert) : ℚ := (s.knots.getLastD (0, 0)).1

def cutValue (s : RiccatiCert) (c : ℚ) :=
  -((s.ell : ℚ) + 1) / c - (s.cuts.map (fun d => if d = c then 0 else 1 / (c - d))).sum

def riccatiStructure (s : RiccatiCert) : Prop :=
  2 ≤ s.knots.length ∧ s.cuts.IsChain (· < ·) ∧
  (s.knots.map Prod.fst).IsChain (· < ·) ∧ 11/2 ≤ endRadius s ∧
  s.knots.head? = some (0, -2 / ((s.ell : ℚ) + 1) + (s.cuts.map (1 / ·)).sum) ∧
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
    (∀ p ∈ he4ScreenKnots, p.1 ≤ pair.1.1 ∨ pair.2.1 ≤ p.1) ∧
    (∀ r : ℝ, (pair.1.1 : ℝ) ≤ r → r ≤ (pair.2.1 : ℝ) →
      0 ≤ evalPolyReal (riccatiSegmentPoly s pair.1 pair.2) r)) ∧
  (∀ r : ℝ, (endRadius s : ℝ) ≤ r → 0 ≤ evalPolyReal (riccatiTailPoly s) r)

def checkInterval (p : Poly) (lo hi : ℚ) : ℕ → Bool
  | 0 => checkBernstein1D p lo hi
  | depth + 1 =>
    checkBernstein1D p lo hi ||
      (checkInterval p lo ((lo + hi) / 2) depth &&
       checkInterval p ((lo + hi) / 2) hi depth)

private theorem checkInterval_sound (depth : ℕ) (p : Poly) (lo hi : ℚ)
    (h : checkInterval p lo hi depth = true)
    (r : ℝ) (hlo : (lo : ℝ) ≤ r) (hhi : r ≤ (hi : ℝ)) :
    0 ≤ evalPolyReal p r := by
  induction depth generalizing lo hi with
  | zero => exact checkBernstein1D_sound p lo hi h r hlo hhi
  | succ depth ih =>
    simp only [checkInterval, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with hs | ⟨hl, hr⟩
    · exact checkBernstein1D_sound p lo hi hs r hlo hhi
    · by_cases hm : r ≤ (((lo + hi) / 2 : ℚ) : ℝ)
      · exact ih lo _ hl hlo hm
      · exact ih _ hi hr (le_of_not_ge hm) hhi

def checkRiccatiSegment (cert : RiccatiCert) (pair : Knot × Knot) : Bool :=
  he4ScreenKnots.all (fun p => decide (p.1 ≤ pair.1.1 ∨ pair.2.1 ≤ p.1)) &&
    checkInterval (compactPoly (riccatiSegmentPoly cert pair.1 pair.2)) pair.1.1 pair.2.1 2

def checkRiccatiTail (cert : RiccatiCert) : Bool :=
  checkShiftTail (riccatiTailPoly cert) (endRadius cert)

def checkRiccatiCert (cert : RiccatiCert) : Bool :=
  decide (riccatiStructure cert) &&
    ((riccatiSegments cert).all (checkRiccatiSegment cert) && checkRiccatiTail cert)

theorem riccatiCertValid_of_check (cert : RiccatiCert) (h : checkRiccatiCert cert = true) :
    RiccatiCertValid cert := by
  simp only [checkRiccatiCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, ?_, checkShiftTail_sound _ _ h.2.2⟩
  intro pair hp
  have hs := h.2.1 pair hp
  simp only [checkRiccatiSegment, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
  refine ⟨hs.1, ?_⟩
  intro r hlo hhi
  rw [← compactPoly_eval]
  exact checkInterval_sound 2 _ _ _ hs.2 r hlo hhi

end AtomicIonization.HeliumDianion
