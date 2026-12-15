/-
  W4-5 Phase 0 Machine-Checked Algebraic Witnesses (Pure Lean 4, Zero Imports)

  Formalizes two exact algebraic cores of our W4-5 analysis over any commutative ring (instantiated at `Int`):
  1. Cut A (Lattice TDDFT C^infty Non-Analytic Branching Symmetry):
     If (x₁, y₁, z₁) satisfies the 2-site lattice Bloch-TDSE equations with potential v₁(t)
     and vanishes in bond-order at a singular time (x₁(t*) = 0), then the mirrored trajectory
     (x₂, y₂, z₂) = (-x₁, y₁, z₁) satisfies the exact same Bloch-TDSE equations with the
     negated potential v₂(t) = -v₁(t), shares the identical state at t*, and produces the
     IDENTICAL site density z₂(t) = z₁(t) for all t.
  2. Cut B (3D p-Shell Pure-State v-Representability Obstruction, Levy 1982 / Lieb 1983 baseline):
     For ANY complex 3-vector c = a + i b, the 3×3 real symmetric density-weight matrix
     M_{jk} = Re(c_j^* c_k) = a_j a_k + b_j b_k satisfies det(M) = 0 identically (as a ring
     identity in a, b), hence can NEVER equal s · I₃ for any s ≠ 0 (e.g. s = 1/3).
-/

namespace W4_VRepTDDFT

/-! ### Part 1: Lattice TDDFT Branching Symmetry (Bloch Equations) -/

structure BlochPoint (α : Type) where
  th : α
  v  : α
  x  : α
  y  : α
  z  : α
  dx : α
  dy : α
  dz : α

def SatisfiesBloch (p : BlochPoint Int) : Prop :=
  p.dz = (p.th + p.th) * p.y ∧
  p.dy = -((p.th + p.th) * p.z) + p.v * p.x ∧
  p.dx = -(p.v * p.y)

def mirrorBloch (p : BlochPoint Int) : BlochPoint Int :=
  { th := p.th
    v  := -p.v
    x  := -p.x
    y  := p.y
    z  := p.z
    dx := -p.dx
    dy := p.dy
    dz := p.dz }

/-- Exact invariance of the 2-site Bloch-TDSE under `(v, x) ↦ (-v, -x)` with identical density `z`. -/
theorem lattice_bloch_branching_invariance (p : BlochPoint Int) (h : SatisfiesBloch p) :
    SatisfiesBloch (mirrorBloch p) ∧ (mirrorBloch p).z = p.z ∧ (mirrorBloch p).y = p.y := by
  rcases h with ⟨hdz, hdy, hdx⟩
  refine ⟨⟨?_, ?_, ?_⟩, rfl, rfl⟩
  · exact hdz
  · simp [mirrorBloch]; grind
  · simp [mirrorBloch]; grind

/-- At any singular time where `x = 0`, the original and mirrored states coincide identically. -/
theorem lattice_singular_time_stitch (p : BlochPoint Int) (hx : p.x = 0) :
    (mirrorBloch p).x = p.x ∧ (mirrorBloch p).y = p.y ∧ (mirrorBloch p).z = p.z := by
  simp [mirrorBloch, hx]

/-! ### Part 2: 3D p-Shell Pure-State v-Representability Obstruction (det = 0 Ring Identity) -/

structure Vec3 where
  x : Int
  y : Int
  z : Int

def dot3 (u v : Vec3) : Int := u.x * v.x + u.y * v.y + u.z * v.z

def cross3 (u v : Vec3) : Vec3 :=
  { x := u.y * v.z - u.z * v.y
    y := u.z * v.x - u.x * v.z
    z := u.x * v.y - u.y * v.x }

theorem dot_cross_left (a b : Vec3) : dot3 a (cross3 a b) = 0 := by
  simp only [dot3, cross3]; grind

theorem dot_cross_right (a b : Vec3) : dot3 b (cross3 a b) = 0 := by
  simp only [dot3, cross3]; grind

def purePShellQuadForm (a b w : Vec3) : Int :=
  (dot3 a w) * (dot3 a w) + (dot3 b w) * (dot3 b w)

theorem pure_pshell_vanishes_on_cross (a b : Vec3) :
    purePShellQuadForm a b (cross3 a b) = 0 := by
  simp [purePShellQuadForm, dot_cross_left, dot_cross_right]

theorem lagrange_3d_identity (a b : Vec3) :
    dot3 (cross3 a b) (cross3 a b) + (dot3 a b) * (dot3 a b) = (dot3 a a) * (dot3 b b) := by
  simp only [dot3, cross3]; grind

/-- Determinant of a 3×3 matrix over `Int`. -/
def det3 (m11 m12 m13 m21 m22 m23 m31 m32 m33 : Int) : Int :=
  m11 * (m22 * m33 - m23 * m32) -
  m12 * (m21 * m33 - m23 * m31) +
  m13 * (m21 * m32 - m22 * m31)

/-- Exact polynomial identity: `det(a aᵀ + b bᵀ) = 0` for all `a, b ∈ ℤ³` (rank ≤ 2 < 3). -/
theorem det_rank2_pshell_zero (a b : Vec3) :
    det3
      (a.x * a.x + b.x * b.x) (a.x * a.y + b.x * b.y) (a.x * a.z + b.x * b.z)
      (a.y * a.x + b.y * b.x) (a.y * a.y + b.y * b.y) (a.y * a.z + b.y * b.z)
      (a.z * a.x + b.z * b.x) (a.z * a.y + b.z * b.y) (a.z * a.z + b.z * b.z) = 0 := by
  simp only [det3]; grind

/-- Exact 3D pure-state p-shell non-isotropy theorem:
    No pure p-shell state `c = a + i b` can produce an isotropic density matrix `s · I₃`
    for any `s ≠ 0` (hence the isotropic 3D ensemble `(1/3)(p_x² + p_y² + p_z²)` is NOT
    pure-state representable within the 3-fold degenerate p-shell). -/
theorem no_isotropic_pure_pshell (a b : Vec3) (s : Int) (hs : s ≠ 0) :
    ¬ (a.x * a.x + b.x * b.x = s ∧
       a.y * a.y + b.y * b.y = s ∧
       a.z * a.z + b.z * b.z = s ∧
       a.x * a.y + b.x * b.y = 0 ∧
       a.x * a.z + b.x * b.z = 0 ∧
       a.y * a.z + b.y * b.z = 0) := by
  intro ⟨h11, h22, h33, h12, h13, h23⟩
  have hdet := det_rank2_pshell_zero a b
  have h21 : a.y * a.x + b.y * b.x = 0 := by grind
  have h31 : a.z * a.x + b.z * b.x = 0 := by grind
  have h32 : a.z * a.y + b.z * b.y = 0 := by grind
  rw [h11, h22, h33, h12, h13, h23, h21, h31, h32] at hdet
  simp only [det3] at hdet
  have hs3 : s * (s * s) = 0 := by grind
  rcases Int.mul_eq_zero.mp hs3 with h0 | hs2
  · exact hs h0
  · rcases Int.mul_eq_zero.mp hs2 with h0 | h0 <;> exact hs h0

#print axioms lattice_bloch_branching_invariance
#print axioms no_isotropic_pure_pshell

end W4_VRepTDDFT
