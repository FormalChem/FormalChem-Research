module

public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5Screen
public import FormalChemResearch.UniversalIonization.HeliumDianion.He4Geometry

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.LithiumDianion

abbrev Li5Point := EuclideanSpace ℝ (Fin 3)
abbrev Li5Config := Fin 5 → Li5Point

noncomputable section

def li5Radius (x : Li5Config) (i : Fin 5) := ‖x i‖

def li5Pair (x : Li5Config) (i j : Fin 5) :=
  (5/2 + li5Radius x i ^ 2 + li5Radius x j ^ 2) / ‖x i - x j‖

def li5Moment (b d lam r : ℝ) :=
  if r < b then 0 else lam * (r-b)^2 - lam/(2*d)

def li5Pairs : List (Fin 5 × Fin 5) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def li5ZeroBarta (x : Li5Config) : ℝ :=
  (li5Pairs.map fun (i,j) => li5Pair x i j).sum
    + li5Moment (23/20) (22189/6250) (2407/10000) (li5Radius x 0)
    + li5Moment 2 (126409/200000) (5161/10000) (li5Radius x 1)
    + ∑ i, (-3 * li5Radius x i - li5Screen (li5Radius x i))

private theorem core_bound (b d lam r : ℝ) (hd : 0 < d) (hl : 0 < lam) :
    -(6*b + 9/lam + lam/(2*d)) ≤ li5Moment b d lam r - 6*r := by
  unfold li5Moment
  split_ifs with h
  · have := div_pos (show (0:ℝ) < 9 by norm_num) hl
    have := div_pos hl (show 0 < 2*d by positivity)
    linarith
  · have hs := mul_nonneg hl.le (sq_nonneg (r-b-3/lam))
    have he : lam*(r-b-3/lam)^2 = lam*(r-b)^2 - 6*r + 6*b + 9/lam := by
      field_simp
      ring
    rw [he] at hs
    linarith

theorem li5_outer_bound (x : Li5Config) (hsort : Monotone (li5Radius x))
    (hx : Function.Injective x) :
    (15/13 : ℝ) * (li5Radius x 2 + li5Radius x 3 + li5Radius x 4) ≤
      (li5Radius x 2^2 + li5Radius x 3^2) / ‖x 2 - x 3‖ +
      (li5Radius x 2^2 + li5Radius x 4^2) / ‖x 2 - x 4‖ +
      (li5Radius x 3^2 + li5Radius x 4^2) / ‖x 3 - x 4‖ :=
  HeliumDianion.he4Outer_bound (fun i => x i.succ)
    (fun _ _ h => hsort (Fin.succ_le_succ_iff.mpr h)) (hx.comp (Fin.succ_injective _))

theorem li5_geometry_tail (x : Li5Config) (hsort : Monotone (li5Radius x))
    (hx : Function.Injective x) (hmax : 700 ≤ li5Radius x 4) :
    1387731064932250853 / 33584398143309520 ≤ li5ZeroBarta x ∧
    (77/2 : ℝ) ≤ 1387731064932250853 / 33584398143309520 := by
  refine ⟨?_, by norm_num⟩
  have hdist (i j : Fin 5) (h : i ≠ j) := norm_pos_iff.mpr (sub_ne_zero.mpr (hx.ne h))
  have pair (i j : Fin 5) (h : i ≠ j) :
      (li5Radius x i^2+li5Radius x j^2)/‖x i-x j‖ ≤ li5Pair x i j := by
    unfold li5Pair
    apply div_le_div_of_nonneg_right _ (hdist i j h).le
    linarith
  have cross (i j : Fin 5) (h : i ≠ j) :
      li5Radius x j - li5Radius x i ≤ li5Pair x i j :=
    (HeliumDianion.he4Triangle_base _ _ _ (hdist i j h) (norm_sub_le _ _)).trans (pair i j h)
  have innerPair : 0 ≤ li5Pair x 0 1 := by unfold li5Pair; positivity
  have hout := li5_outer_bound x hsort hx
  have h0 := core_bound (23/20) (22189/6250) (2407/10000) (li5Radius x 0) (by norm_num) (by norm_num)
  have h1 := core_bound 2 (126409/200000) (5161/10000) (li5Radius x 1) (by norm_num) (by norm_num)
  have ht := li5Screen_tail _ ((by norm_num : (20:ℝ) ≤ 700).trans hmax)
  simp only [li5ZeroBarta, li5Pairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.sum_univ_succ, Fin.succ_zero_eq_one]
  change _ ≤ li5Pair x 0 1 + (li5Pair x 0 2 + (li5Pair x 0 3 + (li5Pair x 0 4 +
    (li5Pair x 1 2 + (li5Pair x 1 3 + (li5Pair x 1 4 + (li5Pair x 2 3 +
    (li5Pair x 2 4 + (li5Pair x 3 4 + 0))))))))) + _ + _ +
    ((-3*li5Radius x 0 - li5Screen (li5Radius x 0)) + ((-3*li5Radius x 1 - li5Screen (li5Radius x 1)) +
    ((-3*li5Radius x 2 - li5Screen (li5Radius x 2)) + ((-3*li5Radius x 3 - li5Screen (li5Radius x 3)) +
    ((-3*li5Radius x 4 - li5Screen (li5Radius x 4)) + 0)))))
  linarith only [hout, pair 2 3 (by decide), pair 2 4 (by decide), pair 3 4 (by decide),
    innerPair, cross 0 2 (by decide), cross 0 3 (by decide), cross 0 4 (by decide),
    cross 1 2 (by decide), cross 1 3 (by decide), cross 1 4 (by decide), h0, h1, ht, hmax,
    li5Screen_nonpos (li5Radius x 0), li5Screen_nonpos (li5Radius x 1),
    li5Screen_nonpos (li5Radius x 2), li5Screen_nonpos (li5Radius x 3),
    show 0 ≤ li5Radius x 2 from norm_nonneg _, show 0 ≤ li5Radius x 3 from norm_nonneg _]

theorem li5_geometry_tail_of_max (x : Li5Config) (hx : Function.Injective x)
    (h : ∃ i, 700 ≤ li5Radius x i) :
    1387731064932250853 / 33584398143309520 ≤ li5ZeroBarta (x ∘ Tuple.sort (li5Radius x)) := by
  let e := Tuple.sort (li5Radius x)
  let y := x ∘ e
  have hm : Monotone (li5Radius y) := Tuple.monotone_sort (li5Radius x)
  obtain ⟨i,hi⟩ := h
  have h' : 700 ≤ li5Radius y (e.symm i) := by
    change 700 ≤ li5Radius x (e (e.symm i))
    simpa using hi
  exact (li5_geometry_tail y hm (hx.comp e.injective)
    (h'.trans (hm (show e.symm i ≤ 4 by omega)))).1

end
end AtomicIonization.LithiumDianion
