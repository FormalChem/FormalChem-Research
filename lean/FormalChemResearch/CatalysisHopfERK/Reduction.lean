module

public import FormalChemResearch.CatalysisHopfERK.Kinetics

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

/-- The deleted channel is the only rate which can vanish. -/
def Active (k : Rates (Fin 18)) : Prop := 0 ≤ k 4 ∧ ∀ i, i ≠ 4 → 0 < k i

/-- Bound concentrations and free substrate concentrations scaled by free phosphatase. -/
def scaled (x : State) : State :=
  ![x 0*x 2, 0, 0, x 3, x 4, x 5, x 6, x 7, x 8*x 2, x 9*x 2, x 10, x 11*x 2]

structure Relations (k : Rates (Fin 18)) (u : ℝ) (v : State) : Prop where
  a : k 6 * v 11 = (k 7 + k 8) * v 3
  b : k 15 * v 8 = (k 16 + k 17) * v 5
  c : k 13 * u * v 9 = (k 12 + k 14) * v 7
  d : k 0 * u * v 0 = (k 1 + k 2) * v 10
  e : k 5 * v 6 = k 4 * u * v 8 + k 17 * v 5
  f : k 11 * v 4 = k 10 * v 9 + k 14 * v 7
  g : k 8 * v 3 = k 9 * v 4 + k 14 * v 7
  h : k 2 * v 10 = k 17 * v 5 + k 3 * v 6
  j : k 3 * v 6 = k 9 * v 4

variable {k : Rates (Fin 18)} {u : ℝ} {x y : State}

theorem scale_balance (h : Balance k x) (hu : x 1 = u * x 2) :
    Relations k u (scaled x) := by
  obtain ⟨a,b,c,d,e,f,g,h,j⟩ := h
  rw [hu] at c d e
  constructor <;> norm_num [scaled] <;> linarith

theorem Relations.difference (a : Relations k u x) (b : Relations k u y) (p q : ℝ) :
    Relations k u (fun i => x i * p - y i * q) := by
  constructor
  · linear_combination p * a.a - q * b.a
  · linear_combination p * a.b - q * b.b
  · linear_combination p * a.c - q * b.c
  · linear_combination p * a.d - q * b.d
  · linear_combination p * a.e - q * b.e
  · linear_combination p * a.f - q * b.f
  · linear_combination p * a.g - q * b.g
  · linear_combination p * a.h - q * b.h
  · linear_combination p * a.j - q * b.j

theorem Relations.zero (a : Relations k u x) (hk : Active k) (hu : 0 < u) (h4 : x 4 = 0) :
    x 0 = 0 ∧ x 3 = 0 ∧ x 5 = 0 ∧ x 6 = 0 ∧ x 7 = 0 ∧
    x 8 = 0 ∧ x 9 = 0 ∧ x 10 = 0 ∧ x 11 = 0 := by
  obtain ⟨hn,hk⟩ := hk
  have k0 := hk 0 (by decide)
  have k2 := hk 2 (by decide)
  have k3 := hk 3 (by decide)
  have k6 := hk 6 (by decide)
  have k8 := hk 8 (by decide)
  have k10 := hk 10 (by decide)
  have k12 := hk 12 (by decide)
  have k13 := hk 13 (by decide)
  have k14 := hk 14 (by decide)
  have k15 := hk 15 (by decide)
  have k16 := hk 16 (by decide)
  have k17 := hk 17 (by decide)

  have h6 : x 6 = 0 := by
    apply (mul_eq_zero.mp (show k 3 * x 6 = 0 by rw [a.j,h4,mul_zero])).resolve_left k3.ne'
  have h8 : x 8 = 0 := by
    have eq : (k 4*u*(k 16+k 17)+k 17*k 15)*x 8 = 0 := by
      linear_combination -(k 16+k 17)*a.e + k 17*a.b + (k 16+k 17)*k 5*h6
    exact (mul_eq_zero.mp eq).resolve_left (by positivity)
  have h5 : x 5 = 0 := by
    have eq := a.b
    rw [h8,mul_zero] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left (by positivity)
  have h9 : x 9 = 0 := by
    have eq : (k 10*(k 12+k 14)+k 14*k 13*u)*x 9 = 0 := by
      linear_combination -(k 12+k 14)*a.f + k 14*a.c + (k 12+k 14)*k 11*h4
    exact (mul_eq_zero.mp eq).resolve_left (by positivity)
  have h7 : x 7 = 0 := by
    have eq := a.c
    rw [h9,mul_zero] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left (by positivity)
  have h3 : x 3 = 0 := by
    have eq := a.g
    simp [h4,h7] at eq
    exact eq.resolve_left k8.ne'
  have h10 : x 10 = 0 := by
    have eq := a.h
    simp [h5,h6] at eq
    exact eq.resolve_left k2.ne'
  have h0 : x 0 = 0 := by
    have eq := a.d
    rw [h10,mul_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_left (by positivity)
  have h11 : x 11 = 0 := by
    have eq := a.a
    simp [h3] at eq
    exact eq.resolve_left k6.ne'
  exact ⟨h0,h3,h5,h6,h7,h8,h9,h10,h11⟩

end CatalysisHopfERK.ERK
