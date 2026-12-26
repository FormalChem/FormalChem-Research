module

public import FormalChemResearch.RefinedBMV.Tail.Residual

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Newton
open Certificate
noncomputable section

abbrev Axis := List (ℕ × ℕ)

def value (M : ℝ) (r : ℕ × ℕ) := r.1 * M + r.2

def run (a b d : ℕ) : ℕ → Axis
  | 0 => []
  | n+1 => (a,b) :: run a (b+d) d n

theorem run_eval (M : ℝ) (a b d n : ℕ) :
    (run a b d n).map (value M) = progression (a*M+b) d n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [run,List.map_cons,ih,progression,Nat.cast_add,← add_assoc]
    rfl

def starts (axis : Axis) (a b d n : ℕ) := decide (axis.take n = run a b d n)

theorem starts_bound {axis : Axis} {a b d n : ℕ} (h : starts axis a b d n = true)
    (hd : 0 < d) (M : ℝ) (k : ℕ) (hk : k+2 < n) {c : ℝ} (hc : (k:ℝ)+2 ≤ c*(k+1)) :
    Adjacent (axis.map (value M)) k c := by
  have e := congrArg (List.map (value M)) (List.take_append_drop n axis)
  rw [List.map_append,of_decide_eq_true h,run_eval] at e
  rw [← e]
  exact regular_bound _ _ (by exact_mod_cast hd) k n hk _ hc

def shape (xs ys : Axis) (m : Move) : Bool :=
  decide (m.k+1 < xs.length ∧ m.left < ys.length ∧ m.right < ys.length ∧ m.j < ys.length) &&
  ((decide (m.left=m.j ∧ m.right=m.j ∧ m.shiftField < m.k) &&
    starts (xs.drop m.shiftField) 5 275 5 (m.k+2-m.shiftField)) ||
   (decide (m.left=m.j+1 ∧ m.right=m.j-1 ∧ m.k=5 ∧ 5 ≤ m.j) &&
    starts xs 0 20 5 7 && starts ys 0 0 1 (m.j+2)))

/-- Horizontal moves follow the neighboring powers of M. Diagonal moves
preserve the power since the two changes in the indices cancel. -/
def allocation (m : Move) : Allocation :=
  let d := if m.left = m.j then min 1 m.orderField else 0
  ⟨m,m.orderField-d,m.orderField+d⟩

theorem allocation_degree (m : Move) :
    (allocation m).leftDegree + (allocation m).rightDegree = 2*m.orderField := by
  simp only [allocation]
  split <;> omega

theorem shape_sound {xs ys : Axis} {m : Move} (hv : valid m = true)
    (h : shape xs ys m = true) (M : ℝ) :
    Fits (xs.map (value M)) (ys.map (value M)) (allocation m) := by
  simp only [shape,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hk,hl,hr,hj⟩,hs⟩ := h
  simp only [Fits,allocation,List.length_map]
  refine ⟨hv,?_,hk,hl,hr,hj,allocation_degree m⟩
  rcases hs with ⟨⟨el,er,he⟩,hs⟩|⟨⟨⟨el,er,he,hj'⟩,hx⟩,hy⟩
  · refine Or.inl ⟨el,er,?_⟩
    have p := starts_bound hs (by decide) M (m.k-1-m.shiftField) (by omega)
      (c := 2) (by linarith [Nat.cast_nonneg (α := ℝ) (m.k-1-m.shiftField)])
    have q := p.prefix (by norm_num) ((xs.take m.shiftField).map (value M))
    rw [← List.map_append,List.take_append_drop,List.length_map,List.length_take,
      min_eq_left (by omega),show m.shiftField+(m.k-1-m.shiftField)=m.k-1 by omega] at q
    exact q
  · refine Or.inr ⟨el,er,starts_bound hx (by decide) M _ (by omega) ?_,
      starts_bound hy (by decide) M _ (by omega) ?_⟩
    · rw [he]
      norm_num
    · have e : (4:ℝ) ≤ (m.j-1:ℕ) := by exact_mod_cast (by omega : 4 ≤ m.j-1)
      linarith

def tailMoves (ms : List Move) := (ms.filter atTail).map allocation

theorem allocations {xs ys : Axis} {ms : List Move} {n p : ℕ} (hv : Verified ms n p)
    (h : (ms.filter atTail).all (shape xs ys) = true) (M : ℝ) :
    ∀ q ∈ tailMoves ms, Fits (xs.map (value M)) (ys.map (value M)) q := by
  intro q hq
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hq
  exact shape_sound (member_valid hv (List.mem_filter.mp hm).1) (List.all_eq_true.mp h m hm) M

end
end FormalChemResearch.RefinedBMV.Newton
