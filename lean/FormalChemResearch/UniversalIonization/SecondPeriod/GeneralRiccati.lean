module

public import FormalChemResearch.UniversalIonization.SecondPeriod.Bernstein

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.SecondPeriod.GeneralRiccati

/-- Exact rational 1D Riccati supersolution certificate for the reduced radial
    operator q_{ℓ,τ} with a(r) = beta + r² and V_τ(r) = -Z*beta/(r a) - τ/a - r²/(2a²).
    Supersolution on (0, R_end):
      y(r) = (ℓ + 1)/r + ∑_{c ∈ cuts} 1/(r - c) + z(r)
    where z is continuous through `knots = [(r₀, z₀), ..., (r_m, z_m)]`. It is
    affine in r, or affine in 1/r on segments starting at r ≥ 1 if enabled,
    with r₀ = 0 < r₁ < ... < r_m = R_end, and every cut c ∈ cuts appears as a knot.
    On [R_end, ∞), y(r) = tailAlpha / r. -/
structure RiccatiCert (Z : ℕ) (beta : ℚ) where
  /-- Angular momentum quantum number ℓ. -/
  ell : ℕ
  /-- Spectral threshold τ ∈ ℚ. -/
  tau : ℚ
  /-- Strictly increasing positive interior cuts c₁ < ⋯ < c_k. -/
  cuts : List ℚ
  /-- Algebraic tail exponent α ∈ ℚ on [R_end, ∞). -/
  tailAlpha : ℚ
  /-- Strictly increasing knot list [(r₀, z₀), ..., (r_m, z_m)] with r₀ = 0, r_m = R_end. -/
  knots : List (ℚ × ℚ)
  /-- Interpolate in the inverse radius on segments starting at r ≥ 1. -/
  reciprocal : Bool := false
  deriving Repr, DecidableEq



open AtomicIonization.SecondPeriod.Bernstein

variable {Z : ℕ} {beta : ℚ}

abbrev Poly := List ℚ
abbrev Knot := ℚ × ℚ
def scale (s : ℚ) (p : Poly) := p.map (s * ·)
def deriv (p : Poly) := p.tail.zipIdx.map (fun (a,k) => ((k+1 : ℕ) : ℚ)*a)
local infixl:65 " +ₚ " => addPoly
local infixl:70 " *ₚ " => mulPoly

def riccatiSegmentPoly (cert : RiccatiCert Z beta) (left right : Knot) : Poly :=
  let a : Poly := [beta,0,1]
  let q := cert.cuts.foldr (fun c p => [-c,1] *ₚ p) [1]
  let qp := deriv q
  let potential := scale (-2 * Z * beta) a +ₚ scale (-2*cert.tau) (0::a) +ₚ [0,0,0,-1]
  let L := 2*((cert.ell : ℚ)+1)
  if cert.reciprocal && decide (1 ≤ left.1) then
    let slope := (right.1*right.2-left.1*left.2)/(right.1-left.1)
    let intercept := left.1*(left.2-slope)
    let rz := [intercept,slope]
    let first := scale L ((0::qp) +ₚ rz *ₚ q)
    let second := (0::0::deriv qp) +ₚ scale 2 (0::(rz *ₚ qp)) +ₚ
      ([-intercept] +ₚ rz *ₚ rz) *ₚ q
    (0::potential) *ₚ q *ₚ q +ₚ scale (-1) (a *ₚ a *ₚ q *ₚ (first +ₚ second))
  else
    let slope := (right.2-left.2)/(right.1-left.1)
    let z := [left.2-slope*left.1,slope]
    let first := scale L (qp +ₚ z *ₚ q)
    let second := deriv qp +ₚ scale 2 (z *ₚ qp) +ₚ ([slope] +ₚ z *ₚ z) *ₚ q
    potential *ₚ q *ₚ q +ₚ scale (-1) (a *ₚ a *ₚ q *ₚ (first +ₚ (0::second)))

def riccatiTailPoly (cert : RiccatiCert Z beta) : Poly :=
  let a : Poly := [beta,0,1]
  let l : ℚ := cert.ell
  scale (-2 * Z * beta) (0::a) +ₚ scale (-2*cert.tau) (0::0::a) +ₚ [0,0,0,0,-1] +ₚ
    scale (l*(l+1)-cert.tailAlpha*(cert.tailAlpha-1)) (a *ₚ a)

def endRadius (s : RiccatiCert Z beta) : ℚ := (s.knots.getLastD (0,0)).1

def cutValue (s : RiccatiCert Z beta) (c : ℚ) :=
  -((s.ell : ℚ)+1)/c - (s.cuts.map (fun d => if d = c then 0 else 1/(c-d))).sum

def structureAndJunctions (s : RiccatiCert Z beta) : Prop :=
  0 < beta ∧ 2 ≤ s.knots.length ∧ s.cuts.IsChain (· < ·) ∧
  (s.knots.map Prod.fst).IsChain (· < ·) ∧
  s.knots.head? = some (0, -(Z : ℚ)/((s.ell : ℚ)+1) + (s.cuts.map (1 / ·)).sum) ∧
  (∀ c ∈ s.cuts, 0 < c ∧ c < endRadius s ∧ (c, cutValue s c) ∈ s.knots) ∧
  (s.knots.getLastD (0,0)).2 = (s.tailAlpha-((s.ell : ℚ)+1))/endRadius s -
    (s.cuts.map (fun c => 1/(endRadius s-c))).sum

instance (s : RiccatiCert Z beta) : Decidable (structureAndJunctions s) := by
  unfold structureAndJunctions
  infer_instance

def RiccatiCertValid (s : RiccatiCert Z beta) : Prop :=
  structureAndJunctions s ∧
  (∀ pair ∈ s.knots.zip s.knots.tail, ∀ r : ℝ, (pair.1.1 : ℝ) ≤ r → r ≤ (pair.2.1 : ℝ) →
    0 ≤ evalPolyReal (riccatiSegmentPoly s pair.1 pair.2) r) ∧
  (∀ r : ℝ, (endRadius s : ℝ) ≤ r → 0 ≤ evalPolyReal (riccatiTailPoly s) r)

def checkRiccatiCert (s : RiccatiCert Z beta) : Bool :=
  decide (structureAndJunctions s) &&
    ((s.knots.zip s.knots.tail).all (fun (lo,hi) =>
      checkBernstein1D (riccatiSegmentPoly s lo hi) lo.1 hi.1) &&
    checkShiftTail (riccatiTailPoly s) (endRadius s))

theorem riccatiCertValid_of_check (cert : RiccatiCert Z beta) (h : checkRiccatiCert cert = true) :
    RiccatiCertValid cert := by
  simp only [checkRiccatiCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, ?_, checkShiftTail_sound _ _ h.2.2⟩
  exact fun p hp => checkBernstein1D_sound _ _ _ (h.2.1 p hp)

end AtomicIonization.SecondPeriod.GeneralRiccati
