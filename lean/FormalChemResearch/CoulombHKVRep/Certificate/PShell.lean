module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Pure `p`-shell obstruction and lattice Bloch branching certificates

For any complex `3`-vector `c`, the real symmetric density-weight matrix
`M_{jk} = Re(c_j^* c_k)` has determinant zero and is never a nonzero scalar multiple of the
identity: a pure `p`-shell state cannot produce an isotropic density matrix. The two-site
lattice Bloch equations are invariant under `(v, x) ↦ (-v, -x)` at a singular bond-order time,
and a `C^∞` non-analytic switch-on exhibits sign branching with identical prehistory and
density. The integer algebraic witnesses are also certified.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix BigOperators ContDiff

namespace FormalChemResearch.CoulombHKVRep.Certificate.PShell

/-! ### Pure `p`-shell density matrix -/

/-- The real symmetric density-weight matrix `M_{jk} = Re(c_j^* c_k)` of a pure `p`-shell
state. -/
def purePShellMatrix (c : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => (star (c i) * c j).re

private theorem pure_entry (c : Fin 3 → ℂ) (i j : Fin 3) :
    purePShellMatrix c i j = (c i).re * (c j).re + (c i).im * (c j).im := by
  simp [purePShellMatrix, Complex.mul_re]

/-- The pure `p`-shell density matrix is symmetric. -/
theorem purePShellMatrix_symm (c : Fin 3 → ℂ) : (purePShellMatrix c).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, pure_entry, mul_comm]

/-- The pure `p`-shell density matrix has zero determinant (rank at most two). -/
theorem det_purePShellMatrix_eq_zero (c : Fin 3 → ℂ) : (purePShellMatrix c).det = 0 := by
  simp only [Matrix.det_fin_three, pure_entry]
  ring

/-- No pure `p`-shell state has an isotropic density matrix. -/
theorem no_isotropic_pure_pshell_complex (c : Fin 3 → ℂ) (s : ℝ) (hs : s ≠ 0) :
    purePShellMatrix c ≠ s • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  intro h
  have hd := det_purePShellMatrix_eq_zero c
  simp [h, hs] at hd

/-- Use the cross product when nonzero. A null vector of the two rows
completed by a zero row gives a common perpendicular in the collinear case. -/
theorem purePShellQuadForm_degenerate (c : Fin 3 → ℂ) :
    ∃ w : Fin 3 → ℝ, w ≠ 0 ∧ ∑ i, ∑ j, w i * purePShellMatrix c i j * w j = 0 := by
  let a := fun i => (c i).re
  let b := fun i => (c i).im
  have perp : ∃ w ≠ (0 : Fin 3 → ℝ), a ⬝ᵥ w = 0 ∧ b ⬝ᵥ w = 0 := by
    by_cases h : a ⨯₃ b = 0
    · let M : Matrix (Fin 3) (Fin 3) ℝ := ![a, b, 0]
      have hd : M.det = 0 := by rw [Matrix.det_fin_three]; simp [M]
      obtain ⟨w, hw, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
      exact ⟨w, hw, congrFun hMw 0, congrFun hMw 1⟩
    · exact ⟨_, h, dot_self_cross _ _, dot_cross_self _ _⟩
  obtain ⟨w, hw, ha, hb⟩ := perp
  refine ⟨w, hw, ?_⟩
  calc
    _ = (a ⬝ᵥ w)^2 + (b ⬝ᵥ w)^2 := by
      simp [pure_entry, dotProduct, Fin.sum_univ_three, a, b]
      ring
    _ = 0 := by simp [ha, hb]

/-! ### Lattice Bloch branching -/

/-- Time-dependent site potential difference `v` and constant hopping `h`. -/
def BlochOn (I : Set ℝ) (h : ℝ) (v x y z : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt x (-(v t * y t)) t ∧
    HasDerivAt y (-(2*h*z t) + v t*x t) t ∧ HasDerivAt z (2*h*y t) t

/-- Exact sign branching of the lattice Bloch equations at a singular bond-order time. -/
theorem lattice_bloch_branching_real {I : Set ℝ} {h t₀ : ℝ} {v x y z : ℝ → ℝ}
    (sol : BlochOn I h v x y z) (hx : x t₀ = 0) :
    BlochOn I h (-v) (-x) y z ∧ ((-x) t₀, y t₀, z t₀) = (x t₀, y t₀, z t₀) := by
  refine ⟨fun t ht => ?_, by simp [hx]⟩
  obtain ⟨dx, dy, dz⟩ := sol t ht
  exact ⟨by simpa using dx.neg, by simpa using dy, dz⟩

/-- A clock coordinate makes the smooth switch-on an autonomous vector field.
The hopping is one and the initial Bloch vector is `(0,1,0)`. -/
private noncomputable def switchedField (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![1, -(expNegInvGlue (q 0) * q 2), -(2 * q 3) + expNegInvGlue (q 0) * q 1, 2 * q 2]

private theorem switchedField_smooth : ContDiff ℝ ∞ switchedField := by
  have hv : ContDiff ℝ ∞ (fun q : Fin 4 → ℝ => expNegInvGlue (q 0)) :=
    expNegInvGlue.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0)
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [switchedField] <;> fun_prop

/-- Both trajectories solve the ODE on a common open time interval, with
identical prehistory and density. Their smooth potentials differ at every
positive time and the switch-on is nonanalytic at the stitching time. -/
theorem lattice_bloch_smooth_switch :
    ContDiff ℝ ∞ expNegInvGlue ∧ ¬ AnalyticAt ℝ expNegInvGlue 0 ∧
    (∀ t > 0, expNegInvGlue t ≠ (-expNegInvGlue) t) ∧
    ∃ ε > (0 : ℝ), ∃ x y z : ℝ → ℝ,
      let I := Set.Ioo (-ε) ε
      (x 0, y 0, z 0) = (0, 1, 0) ∧
      (∀ t ∈ I, t ≤ 0 → x t = (-x) t ∧ expNegInvGlue t = (-expNegInvGlue) t) ∧
      ContDiffOn ℝ ∞ x I ∧ ContDiffOn ℝ ∞ y I ∧ ContDiffOn ℝ ∞ z I ∧
      BlochOn I 1 expNegInvGlue x y z ∧ BlochOn I 1 (-expNegInvGlue) (-x) y z := by
  refine ⟨expNegInvGlue.contDiff, expNegInvGlue.not_analyticAt_zero, fun t ht => ?_, ?_⟩
  · change expNegInvGlue t ≠ -expNegInvGlue t
    linarith [expNegInvGlue.pos_of_pos ht]
  let init : Fin 4 → ℝ := ![0, 0, 1, 0]
  obtain ⟨q, hq0, ε, hε, hq⟩ :=
    (switchedField_smooth.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).contDiffAt
      (x := init) |>.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  let I := Set.Ioo (-ε) ε
  have hzero : 0 ∈ I := ⟨neg_lt_zero.mpr hε, hε⟩
  have ode (t : ℝ) (ht : t ∈ I) : HasDerivAt q (switchedField (q t)) t :=
    hq t (by simpa [I] using ht)
  have coord (t : ℝ) (ht : t ∈ I) (i : Fin 4) := hasDerivAt_pi.mp (ode t ht) i
  have clk (t : ℝ) (ht : t ∈ I) : HasDerivAt (fun s => q s 0) 1 t := coord t ht 0
  have clockEq : I.EqOn (fun s => q s 0) id :=
    isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
      (fun t ht => (clk t ht).differentiableAt.differentiableWithinAt)
      differentiable_id.differentiableOn
      (fun t ht => (clk t ht).deriv.trans (by simp)) hzero (by simp [hq0, init])
  have sol : BlochOn I 1 expNegInvGlue (fun t => q t 1) (fun t => q t 2) (fun t => q t 3) := by
    intro t ht
    have time : q t 0 = t := clockEq ht
    exact ⟨by simpa [switchedField, time] using coord t ht 1,
      by simpa [switchedField, time] using coord t ht 2,
      by simpa [switchedField] using coord t ht 3⟩
  have smooth : ContDiffOn ℝ ∞ q I := by
    apply contDiffOn_infty.mpr
    intro n
    have hd : DifferentiableOn ℝ q I :=
      fun t ht => (ode t ht).differentiableAt.differentiableWithinAt
    induction n with
    | zero => simpa using hd.continuousOn
    | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨hd, by simp, ?_⟩
      exact (switchedField_smooth.of_le (show (n : ℕ∞ω) ≤ ∞ by simp)
        |>.comp_contDiffOn ih).congr (fun t ht => (ode t ht).deriv)
  have sc (i : Fin 4) := (contDiffOn_pi.mp smooth) i
  have hx0 : q 0 1 = 0 := by simp [hq0, init]
  refine ⟨ε, hε, _, _, _, ?_, ?_, sc 1, sc 2, sc 3, sol,
    (lattice_bloch_branching_real sol hx0).1⟩
  · simp [hq0, init]
  · intro t ht ht0
    have subI : Set.Icc t 0 ⊆ I := fun s hs =>
      ⟨lt_of_lt_of_le ht.1 hs.1, lt_of_le_of_lt hs.2 hε⟩
    have heq := constant_of_has_deriv_right_zero ((sc 1).continuousOn.mono subI)
      (fun s hs => by
        have hh := (sol s (subI (Set.mem_Icc_of_Ico hs))).1
        simpa [expNegInvGlue.zero_of_nonpos hs.2.le] using
          hh.hasDerivWithinAt (s := Set.Ici s))
      0 (Set.right_mem_Icc.mpr ht0)
    change q t 1 = -(q t 1) ∧ expNegInvGlue t = -(expNegInvGlue t)
    simp [← heq, hx0, expNegInvGlue.zero_of_nonpos ht0]

/-! ### Integer algebraic witnesses -/

/-- A point of the integer lattice Bloch system with time, potential, state, and derivative. -/
structure BlochPoint (α : Type) where
  th : α
  v : α
  x : α
  y : α
  z : α
  dx : α
  dy : α
  dz : α

/-- The integer two-site Bloch equations. -/
def SatisfiesBloch (p : BlochPoint Int) : Prop :=
  p.dz = (p.th + p.th) * p.y ∧
  p.dy = -((p.th + p.th) * p.z) + p.v * p.x ∧
  p.dx = -(p.v * p.y)

/-- Mirroring `(v, x, dx) ↦ (-v, -x, -dx)` preserves the density `z`. -/
def mirrorBloch (p : BlochPoint Int) : BlochPoint Int :=
  { th := p.th
    v := -p.v
    x := -p.x
    y := p.y
    z := p.z
    dx := -p.dx
    dy := p.dy
    dz := p.dz }

/-- Exact invariance of the two-site Bloch equations under `(v, x) ↦ (-v, -x)`. -/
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

/-- Integer three-vector. -/
structure Vec3 where
  x : Int
  y : Int
  z : Int

/-- Integer dot product. -/
def dot3 (u v : Vec3) : Int := u.x * v.x + u.y * v.y + u.z * v.z

/-- Integer cross product. -/
def cross3 (u v : Vec3) : Vec3 :=
  { x := u.y * v.z - u.z * v.y
    y := u.z * v.x - u.x * v.z
    z := u.x * v.y - u.y * v.x }

theorem dot_cross_left (a b : Vec3) : dot3 a (cross3 a b) = 0 := by
  simp only [dot3, cross3]; grind

theorem dot_cross_right (a b : Vec3) : dot3 b (cross3 a b) = 0 := by
  simp only [dot3, cross3]; grind

/-- Integer pure `p`-shell quadratic form. -/
def purePShellQuadForm (a b w : Vec3) : Int :=
  (dot3 a w) * (dot3 a w) + (dot3 b w) * (dot3 b w)

theorem pure_pshell_vanishes_on_cross (a b : Vec3) :
    purePShellQuadForm a b (cross3 a b) = 0 := by
  simp [purePShellQuadForm, dot_cross_left, dot_cross_right]

theorem lagrange_3d_identity (a b : Vec3) :
    dot3 (cross3 a b) (cross3 a b) + (dot3 a b) * (dot3 a b) = (dot3 a a) * (dot3 b b) := by
  simp only [dot3, cross3]; grind

/-- Determinant of a `3 × 3` integer matrix. -/
def det3 (m11 m12 m13 m21 m22 m23 m31 m32 m33 : Int) : Int :=
  m11 * (m22 * m33 - m23 * m32) -
  m12 * (m21 * m33 - m23 * m31) +
  m13 * (m21 * m32 - m22 * m31)

/-- Exact polynomial identity `det(a aᵀ + b bᵀ) = 0` for all `a, b ∈ ℤ³`. -/
theorem det_rank2_pshell_zero (a b : Vec3) :
    det3
      (a.x * a.x + b.x * b.x) (a.x * a.y + b.x * b.y) (a.x * a.z + b.x * b.z)
      (a.y * a.x + b.y * b.x) (a.y * a.y + b.y * b.y) (a.y * a.z + b.y * b.z)
      (a.z * a.x + b.z * b.x) (a.z * a.y + b.z * b.y) (a.z * a.z + b.z * b.z) = 0 := by
  simp only [det3]; grind

/-- Exact 3D pure-state `p`-shell non-isotropy theorem over `ℤ`. -/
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

end FormalChemResearch.CoulombHKVRep.Certificate.PShell
