"""Build the exact, real-valued contact block and cost statement for the witness."""
from fractions import Fraction as F
import json
from cover import PROBE, NAME, Q

def real(z):
    v=F(z)
    return f'({v.numerator}/{v.denominator})'

def vector(items):
    return '!['+', '.join(items)+']'

def candidate(e):
    w=json.loads(PROBE.read_text())['witnesses'][NAME]
    rows=w['blocks'][0]['factors']
    knots=[f'⟨{real(F(x,Q))}, {real(F(h,Q))}⟩' for x,h in zip(e.k,e.h)]
    data=vector(vector(vector(real(z) for z in row[i:i+3]) for i in range(1,13,3)) for row in rows)
    return f"""
def widths : Fin 4 → ℝ := {vector(map(real,w['p']))}

def coefficients : Fin 7 → Fin 4 → Fin 3 → ℝ := {data}

def contact : Fin 7 → ℝ := {vector(real(row[0]) for row in rows)}

def block : MellinBlock (Fin 4 × Fin 3) where
  mode := .base
  rank := 7
  v0 := contact
  v := fun i j => coefficients i j.1 j.2

def witness : MellinCertSpec where
  nE := 4
  nY := 0
  p := widths
  a := Fin.elim0
  p_pos := by intro i; fin_cases i <;> norm_num [widths]
  a_pos := by intro i; exact Fin.elim0 i
  nBE := 1
  nBY := 0
  E := fun _ => block
  Y := Fin.elim0

def firstKnot : Knot := {knots[0]}
def knots : List Knot := [{', '.join(knots[1:])}]
def alpha : ℝ := {real(w['alpha'])}
def budget : ℝ := {real(e.cost)}

theorem ordered : chain firstKnot knots := by
  norm_num [firstKnot,knots,chain]

theorem contact_cost : c0 witness = {real(w['c0'])} := by
  have hzero : (∑ b, ∑ l, ((witness.Y b).v0 l)^2) = 0 := by
    have : IsEmpty (Fin witness.nBY) := inferInstanceAs (IsEmpty (Fin 0))
    simp
  rw [c0,hzero,add_zero]
  change (∑ _ : Fin 1, ∑ l : Fin 7, (contact l)^2) = _
  norm_num [contact,Fin.sum_univ_succ]

theorem budget_ok :
    alpha + c0 witness + 4*Real.pi*(∫ x in Ioi (0:ℝ), x^2*(profile firstKnot knots x/x)) ≤
      budget := by
  apply exact_cost witness alpha budget ordered (by norm_num [firstKnot])
  rw [contact_cost]
  norm_num [budget,alpha,moment,firstKnot,knots]

theorem margin : budget < {real(e.goal)} := by
  norm_num [budget]
"""
