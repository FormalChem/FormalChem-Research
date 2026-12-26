module

public import FormalChemResearch.UniversalIonization.HeliumDianion.OuterThree
public import FormalChemResearch.UniversalIonization.HeliumDianion.He4Screen
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.HeliumDianion

noncomputable section

abbrev He4Point := EuclideanSpace ℝ (Fin 3)
abbrev He4Config := Fin 4 → He4Point

def he4Radius (x : He4Config) (i : Fin 4) : ℝ := ‖x i‖

def he4Pair (x : He4Config) (i j : Fin 4) : ℝ :=
  (4 + he4Radius x i ^ 2 + he4Radius x j ^ 2) / ‖x i - x j‖

def he4Moment (r : ℝ) : ℝ :=
  if r < 37/20 then -r / (2 * (39/25) * (37/20))
  else (r - 37/20)^2 - 1 / (2 * (39/25))

def he4MomentForce (a : ℝ) : ℝ :=
  if a < 37/20 then -1 / (2 * (39/25) * (37/20)) else 2 * (a - 37/20)

def he4Pairs : List (Fin 4 × Fin 4) :=
  [(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]

def he4SortedPotential (x : He4Config) : ℝ :=
  ((he4Pairs.map (fun (i,j) => he4Pair x i j)).sum +
    (3/10 : ℝ) * he4Moment (he4Radius x 0)) +
    ∑ i, (-2 * he4Radius x i - he4Screen (he4Radius x i))

/-- The symmetric four-electron potential uses the smallest electron radius
    in the exterior moment term and each unordered repulsion pair once. -/
def he4GeomPotential (x : He4Config) : ℝ :=
  (1/2 : ℝ) * (∑ i, ∑ j, he4Pair x i j) +
    (3/10 : ℝ) * he4Moment (he4Radius x (Tuple.sort (he4Radius x) 0)) +
    ∑ i, (-2 * he4Radius x i - he4Screen (he4Radius x i))

private theorem pair_comm (x : He4Config) (i j : Fin 4) : he4Pair x i j = he4Pair x j i := by
  unfold he4Pair
  rw [norm_sub_rev]
  ring

private theorem pair_self (x : He4Config) (i : Fin 4) : he4Pair x i i = 0 := by
  simp [he4Pair]

theorem he4GeomPotential_sort (x : He4Config) :
    he4GeomPotential x = he4SortedPotential (x ∘ Tuple.sort (he4Radius x)) := by
  let e := Tuple.sort (he4Radius x)
  let y := x ∘ e
  have hp (i j : Fin 4) : he4Pair y i j = he4Pair x (e i) (e j) := rfl
  have hn (i : Fin 4) : he4Radius y i = he4Radius x (e i) := rfl
  have hpair : (∑ i, ∑ j, he4Pair y i j) = ∑ i, ∑ j, he4Pair x i j := by
    simp only [hp]
    simp_rw [Equiv.sum_comp e]
    exact Equiv.sum_comp e (fun i => ∑ j, he4Pair x i j)
  have hrad : (∑ i, (-2 * he4Radius y i - he4Screen (he4Radius y i))) =
      ∑ i, (-2 * he4Radius x i - he4Screen (he4Radius x i)) := by
    simp only [hn]
    exact Equiv.sum_comp e (fun i => -2 * he4Radius x i - he4Screen (he4Radius x i))
  change _ = he4SortedPotential y
  unfold he4GeomPotential he4SortedPotential
  rw [← hpair, ← hrad]
  change _ + (3/10 : ℝ) * he4Moment (he4Radius y 0) + _ = _
  simp only [Fin.sum_univ_four, pair_self, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, he4Pairs]
  rw [pair_comm y 1 0, pair_comm y 2 0, pair_comm y 2 1,
    pair_comm y 3 0, pair_comm y 3 1, pair_comm y 3 2]
  ring

theorem he4Moment_tangent (a r : ℝ) :
    he4Moment a + he4MomentForce a * (r-a) ≤ he4Moment r := by
  unfold he4Moment he4MomentForce
  split <;> rename_i ha <;> split <;> rename_i hr <;> norm_num at *
  · linarith
  · nlinarith only [sq_nonneg (r - 37/20), hr]
  · have hmul := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hr.le)
    nlinarith only [hmul, sq_nonneg (a - 37/20), hr]
  · nlinarith only [sq_nonneg (r - a)]

private theorem moment_complete_square (r : ℝ) :
    -5 * (37/20 : ℝ) - 25 / (4 * (3/10)) - (3/10) / (2 * (39/25)) ≤
      (3/10 : ℝ) * he4Moment r - 5 * r := by
  by_cases h : r < (37/20 : ℝ)
  · simp only [he4Moment, ite_eq_left h]
    norm_num at *
    linarith only [h]
  · simp only [he4Moment, ite_eq_right h]
    have sq := sq_nonneg (r - (37/20 : ℝ) - 5 / (2 * (3/10)))
    norm_num at *
    nlinarith only [sq]

theorem he4Triangle_base (r s d : ℝ) (hd : 0 < d) (hds : d ≤ r+s) :
    (r^2+s^2)/d ≥ s-r := by
  have hs : 0 < r+s := hd.trans_le hds
  calc
    (r^2+s^2)/d ≥ (r^2+s^2)/(r+s) :=
      div_le_div_of_nonneg_left (by positivity) hd hds
    _ ≥ s-r := by
      apply (le_div_iff₀ hs).2
      nlinarith only [sq_nonneg r]

private theorem rational_outer_constant : (15/13 : ℝ) ≤ 2 / Real.sqrt 3 := by
  have h : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  apply (le_div_iff₀ h).2
  have hsq : Real.sqrt (3 : ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
  by_contra! hn
  have hh := mul_pos (sub_pos.mpr hn) (show 0 < (15/13 : ℝ)*Real.sqrt 3 + 2 by positivity)
  nlinarith only [hh, hsq]

theorem he4Outer_bound (x : He4Config) (hsort : Monotone (he4Radius x))
    (hx : Function.Injective x) :
    (15/13 : ℝ) * (he4Radius x 1 + he4Radius x 2 + he4Radius x 3) ≤
      (he4Radius x 1^2 + he4Radius x 2^2) / ‖x 1-x 2‖ +
      (he4Radius x 1^2 + he4Radius x 3^2) / ‖x 1-x 3‖ +
      (he4Radius x 2^2 + he4Radius x 3^2) / ‖x 2-x 3‖ := by
  have hp (i : Fin 4) (hi : 0 < i) : 0 < he4Radius x i := by
    apply norm_pos_iff.mpr
    intro hxi
    have h0 := hsort hi.le
    simp only [he4Radius, hxi, norm_zero, norm_le_zero_iff] at h0
    exact hi.ne (hx (h0.trans hxi.symm))
  have hn (i j : Fin 4) (h : i ≠ j) : x i ≠ x j := fun e => h (hx e)
  refine (mul_le_mul_of_nonneg_right rational_outer_constant (by
    unfold he4Radius; positivity)).trans ?_
  exact outerThree (x 1) (x 2) (x 3) (hp 1 (by decide)) (hp 2 (by decide))
    (hp 3 (by decide)) (hn 1 2 (by decide)) (hn 1 3 (by decide)) (hn 2 3 (by decide))

theorem he4_geometry_tail (x : He4Config) (hsort : Monotone (he4Radius x))
    (hx : Function.Injective x) (hmax : 400 < he4Radius x 3) :
    25 ≤ he4SortedPotential x := by
  have hd (i j : Fin 4) (h : i ≠ j) : 0 < ‖x i - x j‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun e => h (hx e)))
  have htri (i j : Fin 4) : ‖x i - x j‖ ≤ he4Radius x i + he4Radius x j :=
    norm_sub_le _ _
  have hin (j : Fin 4) (hj : 0 ≠ j) :
      he4Radius x j - he4Radius x 0 ≤ he4Pair x 0 j := by
    refine (he4Triangle_base _ _ _ (hd 0 j hj) (htri 0 j)).trans ?_
    unfold he4Pair
    rw [div_le_div_iff_of_pos_right (hd 0 j hj)]
    linarith
  have hout := he4Outer_bound x hsort hx
  have hpair (i j : Fin 4) (h : i ≠ j) :
      (he4Radius x i ^ 2 + he4Radius x j ^ 2) / ‖x i - x j‖ ≤ he4Pair x i j := by
    unfold he4Pair
    rw [div_le_div_iff_of_pos_right (hd i j h)]
    linarith
  have h1 := hin 1 (by decide)
  have h2 := hin 2 (by decide)
  have h3 := hin 3 (by decide)
  have h12 := hpair 1 2 (by decide)
  have h13 := hpair 1 3 (by decide)
  have h23 := hpair 2 3 (by decide)
  have hm := moment_complete_square (he4Radius x 0)
  have hg0 := he4Screen_nonpos (he4Radius x 0)
  have hg1 := he4Screen_nonpos (he4Radius x 1)
  have hg2 := he4Screen_nonpos (he4Radius x 2)
  have hg3 := he4Screen_nonpos (he4Radius x 3)
  have hn1 : 0 ≤ he4Radius x 1 := norm_nonneg _
  have hn2 : 0 ≤ he4Radius x 2 := norm_nonneg _
  norm_num [he4SortedPotential, he4Pairs, Fin.sum_univ_four] at *
  linarith only [hmax, h1, h2, h3, h12, h13, h23, hm, hg0, hg1, hg2, hg3, hn1, hn2, hout]

end

end AtomicIonization.HeliumDianion
