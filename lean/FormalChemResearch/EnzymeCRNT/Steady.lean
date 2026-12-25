module

public import FormalChemResearch.EnzymeCRNT.Response

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual
open Chemlib.Kinetics

def compatible (p : Params) : Prop :=
  p.u3*p.b4*(p.y11+p.y12)*p.e1 = p.y12*p.e4*(p.u2+p.u3)*p.b10 ∧
  p.v6*p.b4*(p.x8+p.x9)*p.f10 = p.x9*p.f7*(p.v5+p.v6)*p.b10

theorem steady_flux (v : Flux) : production v = 0 ↔
    v 0 = v 1 + v 2 ∧ v 3 = v 4 + v 5 ∧ v 6 = v 7 + v 8 ∧ v 9 = v 10 + v 11 ∧
    v 2 = v 11 ∧ v 5 = v 8 := by
  constructor
  · intro h
    have e (i) := congrFun h i
    have h0 := e 0
    have h2 := e 2
    have h5 := e 5
    have h6 := e 6
    have h7 := e 7
    have h8 := e 8
    norm_num [production] at h0 h2 h5 h6 h7 h8
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hu,hv,hx,hy,ha,hc⟩
    funext i
    fin_cases i <;> norm_num [production] <;> linarith

theorem steady_constraints {k : Flux} {x : State} (hx : IsPos x)
    (h : ode (massAction k) x = 0) : compatible (partials k x) := by
  rw [ode, steady_flux, mass_flux] at h
  simp at h
  obtain ⟨hu,hv,hx',hy,ha,hc⟩ := h
  simp only [compatible, partials]
  constructor
  · apply mul_right_cancel₀ (hx 1).ne'
    linear_combination
      k 2*k 3*x 1*(k 10+k 11)*hu - k 11*k 3*x 1*(k 1+k 2)*hy +
      k 3*x 1*(k 1+k 2)*(k 10+k 11)*ha
  · apply mul_right_cancel₀ (hx 1).ne'
    linear_combination
      k 5*k 9*x 1*(k 7+k 8)*hv - k 8*k 9*x 1*(k 4+k 5)*hx' +
      k 9*x 1*(k 4+k 5)*(k 7+k 8)*hc

def constants (p : Params) : Flux :=
  ![p.a*p.e4/p.b4, p.u2, p.u3, p.e4, p.v5, p.v6,
    p.c*p.f10/p.b10, p.x8, p.x9, p.f10, p.y11, p.y12]

def state (p : Params) : State :=
  ![p.e1*p.b4/(p.a*p.e4), 1, p.f7*p.b10/(p.c*p.f10), p.b4/p.e4, p.b10/p.f10,
    p.e1*p.b4/(p.e4*(p.u2+p.u3)), p.b4/(p.v5+p.v6),
    p.f7*p.b10/(p.f10*(p.x8+p.x9)), p.b10/(p.y11+p.y12)]

theorem mass_realization {p : Params} (hp : p.Positive) :
    PosRates (constants p) ∧ IsPos (state p) ∧ partials (constants p) (state p) = p := by
  obtain ⟨a,b,d,c,e,g,f,l,u,w,v,z,s,t,y,q⟩ := hp
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [constants] <;> positivity
  · intro i
    fin_cases i <;> norm_num [state] <;> positivity
  · cases p
    simp [partials, constants, state] at *
    repeat' first | constructor | field_simp

theorem mass_steady {p : Params} (hp : p.Positive) (h : compatible p) :
    ode (massAction (constants p)) (state p) = 0 := by
  obtain ⟨a,b,d,c,e,g,f,l,u,w,v,z,s,t,y,q⟩ := hp
  rw [ode, steady_flux, mass_flux]
  norm_num [constants, state]
  obtain ⟨h₁,h₂⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · field_simp
  · field_simp
  · field_simp
  · field_simp
  · field_simp
    linear_combination h₁
  · field_simp
    linear_combination h₂

theorem mass_steady_iff (p : Params) :
    (∃ k x, PosRates k ∧ IsPos x ∧ partials k x = p ∧ ode (massAction k) x = 0) ↔
    p.Positive ∧ compatible p := by
  constructor
  · rintro ⟨k,x,hk,hx,rfl,h⟩
    exact ⟨partials_positive hk hx, steady_constraints hx h⟩
  · rintro ⟨hp,h⟩
    obtain ⟨hk,hx,he⟩ := mass_realization hp
    exact ⟨_,_,hk,hx,he,mass_steady hp h⟩

theorem mass_steady_not_surjective :
    ∃ p : Params, p.Positive ∧ ¬ ∃ k x, PosRates k ∧ IsPos x ∧ partials k x = p ∧
      ode (massAction k) x = 0 := by
  refine ⟨⟨1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1⟩, ?_⟩
  rw [mass_steady_iff]
  norm_num [Params.Positive, compatible]
