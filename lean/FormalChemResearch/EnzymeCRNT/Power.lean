module

public import FormalChemResearch.EnzymeCRNT.Steady

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual
open Chemlib.Kinetics

-- Each binding flux is twice either exit flux at the unit state.
def pair (a b x y : ℝ) := 2 * (x ^ (a/2) * y ^ (b/2))
def slope (a b x y : ℝ) := a * x ^ (a/2-1) * y ^ (b/2)
def singleSlope (a x : ℝ) := a * x ^ (a-1)

def powerRates (p : Params) (x : State) : Flux :=
  ![pair p.a p.e1 (x 0) (x 3), x 5 ^ p.u2, x 5 ^ p.u3,
    pair p.b4 p.e4 (x 1) (x 3), x 6 ^ p.v5, x 6 ^ p.v6,
    pair p.c p.f7 (x 2) (x 4), x 7 ^ p.x8, x 7 ^ p.x9,
    pair p.b10 p.f10 (x 1) (x 4), x 8 ^ p.y11, x 8 ^ p.y12]

def powerPartials (p : Params) (x : State) : Params :=
  ⟨slope p.a p.e1 (x 0) (x 3), slope p.b4 p.e4 (x 1) (x 3),
   slope p.b10 p.f10 (x 1) (x 4), slope p.c p.f7 (x 2) (x 4),
   slope p.e1 p.a (x 3) (x 0), slope p.e4 p.b4 (x 3) (x 1),
   slope p.f7 p.c (x 4) (x 2), slope p.f10 p.b10 (x 4) (x 1),
   singleSlope p.u2 (x 5), singleSlope p.u3 (x 5), singleSlope p.v5 (x 6),
   singleSlope p.v6 (x 6), singleSlope p.x8 (x 7), singleSlope p.x9 (x 7),
   singleSlope p.y11 (x 8), singleSlope p.y12 (x 8)⟩

variable {x : State}

theorem single_deriv (hx : IsPos x) (d : State) (i : Fin 9) (a : ℝ) :
    HasDerivAt (fun t : ℝ => (x + t • d) i ^ a) (singleSlope a (x i) * d i) 0 := by
  convert (line_deriv x d i).rpow_const (p := a) (.inl (by simpa using (hx i).ne')) using 1
  simp [singleSlope]
  ring

theorem pair_deriv (hx : IsPos x) (d : State) (i j : Fin 9) (a b : ℝ) :
    HasDerivAt (fun t : ℝ => pair a b ((x + t • d) i) ((x + t • d) j))
      (slope a b (x i) (x j) * d i + slope b a (x j) (x i) * d j) 0 := by
  unfold pair
  convert ((single_deriv hx d i (a/2)).mul (single_deriv hx d j (b/2))).const_mul 2 using 1
  simp [slope, singleSlope]
  ring

theorem power_response (p : Params) (hx : IsPos x) :
    HasResponse (powerRates p) x (powerPartials p x) := by
  intro d j
  fin_cases j
  · exact pair_deriv hx d 0 3 p.a p.e1
  · exact single_deriv hx d 5 p.u2
  · exact single_deriv hx d 5 p.u3
  · exact pair_deriv hx d 1 3 p.b4 p.e4
  · exact single_deriv hx d 6 p.v5
  · exact single_deriv hx d 6 p.v6
  · exact pair_deriv hx d 2 4 p.c p.f7
  · exact single_deriv hx d 7 p.x8
  · exact single_deriv hx d 7 p.x9
  · exact pair_deriv hx d 1 4 p.b10 p.f10
  · exact single_deriv hx d 8 p.y11
  · exact single_deriv hx d 8 p.y12

theorem monotone_realization {p : Params} (hp : p.Positive) :
    MonotoneRates (powerRates p) ∧ ode (powerRates p) 1 = 0 ∧ HasResponse (powerRates p) 1 p := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a,b,d,c,e,g,f,l,u,w,v,z,s,t,y,q⟩ := hp
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    have h3 := hx 3
    have h4 := hx 4
    have h5 := hx 5
    have h6 := hx 6
    have h7 := hx 7
    have h8 := hx 8
    refine ⟨?_, powerPartials p x, ?_, power_response p hx⟩
    · intro j
      fin_cases j <;> norm_num [powerRates, pair] <;> positivity
    · simp only [Params.Positive, powerPartials, slope, singleSlope]
      repeat' first | constructor | positivity
  · rw [ode, steady_flux]
    norm_num [powerRates, pair]
  · simpa [powerPartials, slope, singleSlope] using
      power_response (x := 1) p (fun _ => zero_lt_one)
