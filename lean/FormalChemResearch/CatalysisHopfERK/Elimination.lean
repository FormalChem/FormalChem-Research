module

public import FormalChemResearch.CatalysisHopfERK.Counting

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

open Polynomial Filter

structure TopTerm (p : ℝ[X]) (n : ℕ) : Prop where
  le : p.natDegree ≤ n
  pos : 0 < p.coeff n

namespace TopTerm

variable {p q : ℝ[X]} {m n : ℕ}

theorem degree_eq (h : TopTerm p n) : p.natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero h.le h.pos.ne'

theorem leading (h : TopTerm p n) : 0 < p.leadingCoeff := by
  rw [leadingCoeff,h.degree_eq]
  exact h.pos

theorem mul (hp : TopTerm p m) (hq : TopTerm q n) : TopTerm (p*q) (m+n) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hp.le hq.le), ?_⟩
  rw [coeff_mul_add_eq_of_natDegree_le hp.le hq.le]
  exact mul_pos hp.pos hq.pos

theorem add (hp : TopTerm p n) (hq : TopTerm q n) : TopTerm (p+q) n := by
  refine ⟨(natDegree_add_le _ _).trans (max_le hp.le hq.le), ?_⟩
  rw [coeff_add]
  exact add_pos hp.pos hq.pos

theorem plus (hp : TopTerm p n) (hq : q.natDegree < n) : TopTerm (p+q) n := by
  refine ⟨(natDegree_add_le _ _).trans (max_le hp.le hq.le), ?_⟩
  rw [coeff_add,coeff_eq_zero_of_natDegree_lt hq, add_zero]
  exact hp.pos

theorem minus (hp : TopTerm p n) (hq : q.natDegree < n) : TopTerm (p-q) n := by
  refine ⟨(natDegree_sub_le _ _).trans (max_le hp.le hq.le), ?_⟩
  rw [coeff_sub,coeff_eq_zero_of_natDegree_lt hq, sub_zero]
  exact hp.pos

theorem const {x : ℝ} (h : 0 < x) : TopTerm (C x) 0 := by
  exact ⟨by simp, by simpa⟩

theorem var : TopTerm X 1 := ⟨by simp, by simp⟩

end TopTerm

structure Curve where
  α : ℝ[X]
  β : ℝ[X]
  η : ℝ[X]

namespace Curve

variable (v : Curve)

def d := X * v.β - v.α
def n (r : ℝ) := C r * v.β - v.α

def eliminant (s f r : ℝ) : ℝ[X] :=
  v.η * (X - C r) * v.d +
    C f * X * (v.α + v.β) * (X - C r) * v.n r -
    C s * X * v.d * v.n r

structure Regular (m : ℕ) : Prop where
  a : v.α.natDegree ≤ m
  b : TopTerm v.β m
  e : TopTerm v.η (m+1)
  ap : ∀ u : ℝ, 0 ≤ u → 0 < v.α.eval u
  bp : ∀ u : ℝ, 0 ≤ u → 0 < v.β.eval u
  ep : ∀ u : ℝ, 0 ≤ u → 0 < v.η.eval u

variable {v} {m : ℕ}

theorem Regular.d_top (h : v.Regular m) : TopTerm v.d (m+1) := by
  rw [d,mul_comm]
  exact (h.b.mul TopTerm.var).minus (Nat.lt_succ_of_le h.a)

theorem Regular.degree (h : v.Regular m) (s f r : ℝ) :
    TopTerm (v.eliminant s f r) (m+1+1+(m+1)) := by
  have hn : (v.n r).natDegree ≤ m :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le (a := r) (f := v.β)).trans h.b.le) h.a)
  have hx : TopTerm (X - C r) 1 := TopTerm.var.minus (by simp)
  have hu := h.d_top.le
  have ha := h.a
  have hb := h.b.le
  apply TopTerm.minus
  · apply (h.e.mul hx |>.mul h.d_top).plus
    have hab := natDegree_add_le (p := v.α) (q := v.β)
    have hr := hx.le
    have hf := natDegree_C_mul_le (a := f) (f := (X : ℝ[X]))
    have h1 := natDegree_mul_le (p := C f * X) (q := v.α + v.β)
    have h2 := natDegree_mul_le (p := C f * X * (v.α + v.β)) (q := X - C r)
    simp only [natDegree_X] at hf
    exact lt_of_le_of_lt natDegree_mul_le (by omega)
  · have hs := natDegree_C_mul_le (a := s) (f := (X : ℝ[X]))
    have hsd := natDegree_mul_le (p := C s * X) (q := v.d)
    exact lt_of_le_of_lt natDegree_mul_le (by simp only [natDegree_X] at hs; omega)

end Curve

end CatalysisHopfERK.ERK
