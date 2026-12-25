module

public import FormalChemResearch.RefinedBMV.Tail.Transfer
public import FormalChemResearch.RefinedBMV.Certificates.Moves

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Newton
open Certificate Finset Real
noncomputable section

def pair (xs ys : List ℝ) (t u : ℝ) (i j : ℕ) := basis xs i t * basis ys j u

def Spaced (xs ys : List ℝ) (m : Move) : Prop :=
  (m.left = m.j ∧ m.right = m.j ∧ Adjacent xs (m.k-1) 2) ∨
  (m.left = m.j+1 ∧ m.right = m.j-1 ∧ Adjacent xs (m.k-1) (6/5) ∧
    Adjacent ys (m.j-1) (6/5))

theorem pair_bound {xs ys : List ℝ} {m : Move} (hv : valid m = true) (hs : Spaced xs ys m)
    {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    pair xs ys t u m.k m.j ^ 2 ≤
      2 * pair xs ys t u (m.k-1) m.left * pair xs ys t u (m.k+1) m.right := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  have e : m.k-1+1=m.k := by omega
  have f : m.k-1+2=m.k+1 := by omega
  unfold pair
  rcases hs with ⟨hl,hr,h⟩|⟨hl,hr,h,g⟩
  · have p := h t ht
    rw [e,f] at p
    rw [hl,hr,mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_right p (sq_nonneg (basis ys m.j u))]
  · have p := diagonal_transfer h g ht hu
    rw [e,f,show m.j-1+1=m.j by omega,show m.j-1+2=m.j+1 by omega] at p
    rw [hl,hr]
    linarith

abbrev Table := ℕ → ℕ → ℝ

def atom (i j : ℕ) (v : ℝ) : Table := fun k l => if i=k ∧ j=l then v else 0

def total (xs ys : List ℝ) (t u : ℝ) (p : Table) :=
  ∑ i ∈ range xs.length, ∑ j ∈ range ys.length, p i j * pair xs ys t u i j

theorem total_atom {xs ys : List ℝ} (t u : ℝ) {i j : ℕ} (hi : i < xs.length)
    (hj : j < ys.length) (v : ℝ) :
    total xs ys t u (atom i j v) = v * pair xs ys t u i j := by
  simp [total,atom,ite_and,ite_mul,hi,hj]

theorem total_add (xs ys : List ℝ) (t u : ℝ) (p q : Table) :
    total xs ys t u (p+q) = total xs ys t u p + total xs ys t u q := by
  simp [total,add_mul,sum_add_distrib]

theorem total_sub (xs ys : List ℝ) (t u : ℝ) (p q : Table) :
    total xs ys t u (p-q) = total xs ys t u p - total xs ys t u q := by
  simp [total,sub_mul,sum_sub_distrib]

structure Allocation where
  move : Move
  leftDegree : ℕ
  rightDegree : ℕ

def Fits (xs ys : List ℝ) (q : Allocation) : Prop :=
  let m := q.move
  valid m = true ∧ Spaced xs ys m ∧ m.k+1 < xs.length ∧ m.left < ys.length ∧
    m.right < ys.length ∧ m.j < ys.length ∧ q.leftDegree+q.rightDegree = 2*m.orderField

def change (x : Fin 4 → ℝ) (q : Allocation) : Table :=
  let m := q.move
  atom (m.k-1) m.left (m.a * monomial x ![m.ls,m.lv,m.lw,q.leftDegree]) +
  atom (m.k+1) m.right (m.b * monomial x ![m.rs,m.rv,m.rw,q.rightDegree]) -
  atom m.k m.j (m.c * monomial x ![m.s,m.v,m.w,m.orderField])

theorem total_change {xs ys : List ℝ} {q : Allocation} (h : Fits xs ys q)
    {x : Fin 4 → ℝ} (hx : ∀ i, 0 ≤ x i) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    0 ≤ total xs ys t u (change x q) := by
  obtain ⟨hv,hs,hk,hl,hr,hj,hd⟩ := h
  have hp (i j : ℕ) : 0 ≤ pair xs ys t u i j :=
    mul_nonneg (basis_nonneg _ _ ht) (basis_nonneg _ _ hu)
  rw [change,total_sub,total_add,total_atom t u (by omega) hl,total_atom t u hk hr,
    total_atom t u (by omega) hj]
  linarith only [transfer_of_valid hv hd hx (hp _ _) (hp _ _) (pair_bound hv hs ht hu)]

theorem residual_nonneg {ι : Type} {s : Finset ι} {a b : ι → ℝ} (c : ι → ℝ) {xs ys : List ℝ}
    (ha : ∀ z ∈ s, a z ∈ xs) (hb : ∀ z ∈ s, b z ∈ ys)
    {x : Fin 4 → ℝ} (hx : ∀ i, 0 ≤ x i) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (qs : List Allocation) (hf : ∀ q ∈ qs, Fits xs ys q)
    (h : ∀ i < xs.length, ∀ j < ys.length,
      (qs.map (change x)).sum i j ≤ cell s c a b xs ys i j) :
    0 ≤ ∑ z ∈ s, c z * exp (a z*t) * exp (b z*u) := by
  have p : 0 ≤ total xs ys t u (qs.map (change x)).sum := by
    clear h
    induction qs with
    | nil => simp [total]
    | cons q qs ih =>
      rw [List.map_cons,List.sum_cons,total_add]
      exact add_nonneg (total_change (hf q (by simp)) hx ht hu)
        (ih fun z hz => hf z (by simp [hz]))
  rw [two_axes c ha hb]
  refine p.trans (sum_le_sum fun i hi => sum_le_sum fun j hj => ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (h i (mem_range.mp hi) j (mem_range.mp hj))
    (mul_nonneg (basis_nonneg _ _ ht) (basis_nonneg _ _ hu))

end
end FormalChemResearch.RefinedBMV.Newton
