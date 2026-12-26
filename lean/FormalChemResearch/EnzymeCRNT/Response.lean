module

public import FormalChemResearch.EnzymeCRNT.Dual

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual
open Chemlib.Kinetics

structure Params where
  a : ℝ
  b4 : ℝ
  b10 : ℝ
  c : ℝ
  e1 : ℝ
  e4 : ℝ
  f7 : ℝ
  f10 : ℝ
  u2 : ℝ
  u3 : ℝ
  v5 : ℝ
  v6 : ℝ
  x8 : ℝ
  x9 : ℝ
  y11 : ℝ
  y12 : ℝ

def Params.Positive (p : Params) :=
  0 < p.a ∧ 0 < p.b4 ∧ 0 < p.b10 ∧ 0 < p.c ∧ 0 < p.e1 ∧ 0 < p.e4 ∧
  0 < p.f7 ∧ 0 < p.f10 ∧ 0 < p.u2 ∧ 0 < p.u3 ∧ 0 < p.v5 ∧ 0 < p.v6 ∧
  0 < p.x8 ∧ 0 < p.x9 ∧ 0 < p.y11 ∧ 0 < p.y12

def response (p : Params) (d : State) : Flux :=
  ![p.a*d 0 + p.e1*d 3, p.u2*d 5, p.u3*d 5, p.b4*d 1 + p.e4*d 3,
    p.v5*d 6, p.v6*d 6, p.c*d 2 + p.f7*d 4, p.x8*d 7, p.x9*d 7,
    p.b10*d 1 + p.f10*d 4, p.y11*d 8, p.y12*d 8]

def HasResponse (f : State → Flux) (x : State) (p : Params) :=
  ∀ d : State, ∀ j, HasDerivAt (fun t : ℝ => f (x + t • d) j) (response p d j) 0

def MonotoneRates (f : State → Flux) :=
  ∀ x, IsPos x → IsPos (f x) ∧ ∃ p, p.Positive ∧ HasResponse f x p

def partials (k : Flux) (x : State) : Params :=
  ⟨k 0*x 3, k 3*x 3, k 9*x 4, k 6*x 4, k 0*x 0, k 3*x 1, k 6*x 2, k 9*x 1,
    k 1, k 2, k 4, k 5, k 7, k 8, k 10, k 11⟩

theorem partials_positive {k : Flux} {x : State} (hk : PosRates k) (hx : IsPos x) :
    (partials k x).Positive := by
  unfold Params.Positive partials
  exact ⟨mul_pos (hk _) (hx _), mul_pos (hk _) (hx _), mul_pos (hk _) (hx _),
    mul_pos (hk _) (hx _), mul_pos (hk _) (hx _), mul_pos (hk _) (hx _),
    mul_pos (hk _) (hx _), mul_pos (hk _) (hx _), hk _, hk _, hk _, hk _, hk _, hk _, hk _, hk _⟩

theorem line_deriv (x d : State) (i : Fin 9) :
    HasDerivAt (fun t : ℝ => (x + t • d) i) (d i) 0 := by
  simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (d i)).const_add (x i))

theorem mass_response (k : Flux) (x : State) : HasResponse (massAction k) x (partials k x) := by
  intro d j
  simp_rw [mass_flux]
  have h := line_deriv x d
  fin_cases j <;> simp [response, partials]
  · convert ((h 0).mul (h 3)).const_mul (k 0) using 1; simp; ring
  · exact (h 5).const_mul (k 1)
  · exact (h 5).const_mul (k 2)
  · convert ((h 1).mul (h 3)).const_mul (k 3) using 1; simp; ring
  · exact (h 6).const_mul (k 4)
  · exact (h 6).const_mul (k 5)
  · convert ((h 2).mul (h 4)).const_mul (k 6) using 1; simp; ring
  · exact (h 7).const_mul (k 7)
  · exact (h 7).const_mul (k 8)
  · convert ((h 1).mul (h 4)).const_mul (k 9) using 1; simp; ring
  · exact (h 8).const_mul (k 10)
  · exact (h 8).const_mul (k 11)

def G_red (p : Params) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0,0,-p.u3,0,p.y12,0;
     0,0,0,p.v6,0,-p.x9;
     p.a,0,-(p.a+p.e1+p.u2+p.u3),-p.e1,0,0;
     -p.b4,-p.b4,-p.e4,-p.b4-p.e4-p.v5-p.v6,-p.b4,0;
     -p.b10,-p.b10,0,-p.b10,-p.b10-p.f10-p.y11-p.y12,-p.f10;
     0,p.c,0,0,-p.f7,-(p.c+p.f7+p.x8+p.x9)]

def jacobian (f : State → Flux) (x : State) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => deriv (fun t : ℝ => project (ode f (x + t • liftState 0 (Pi.single j 1))) i) 0

theorem reduced_response {f : State → Flux} {x : State} {p : Params}
    (h : HasResponse f x p) (d : State) (i : Fin 6) :
    HasDerivAt (fun t : ℝ => project (ode f (x + t • d)) i)
      (project (production (response p d)) i) 0 := by
  have a := h d
  fin_cases i <;> simp [project, ode, production]
  · exact (((a 1).add (a 11)).sub (a 0)).add (((a 0).sub (a 1)).sub (a 2))
  · exact (((a 5).add (a 7)).sub (a 6)).add (((a 6).sub (a 7)).sub (a 8))
  · exact ((a 0).sub (a 1)).sub (a 2)
  · exact ((a 3).sub (a 4)).sub (a 5)
  · exact ((a 9).sub (a 10)).sub (a 11)
  · exact ((a 6).sub (a 7)).sub (a 8)

set_option maxHeartbeats 1000000 in
theorem jacobian_eq {f : State → Flux} {x : State} {p : Params}
    (h : HasResponse f x p) : jacobian f x = G_red p := by
  ext i j
  unfold jacobian
  rw [(reduced_response h _ i).deriv]
  fin_cases i <;> fin_cases j <;>
    norm_num [project, production, response, liftState, Pi.single_apply, G_red] <;> ring

theorem mass_jacobian (k : Flux) (x : State) :
    jacobian (massAction k) x = G_red (partials k x) := jacobian_eq (mass_response k x)
