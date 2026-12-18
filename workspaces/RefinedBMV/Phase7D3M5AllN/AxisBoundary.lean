import AxisH
import AxisV
import ResidualCheck

namespace RefinedBMV.Phase7H.Newton.Code
open AddMonoidAlgebra
noncomputable section
set_option maxHeartbeats 500000

private theorem split_product (d : Axis) (p : Plane) (k : ℕ) (r : ℝ)
    (rs : List ℝ) (g : ℝ → ℝ) :
    observe (fun a => d.coord a^k * (((r::rs).map (d.coord a - ·)).prod * g (d.other a))) p =
    observe (fun a => d.coord a^(k+1) * ((rs.map (d.coord a - ·)).prod * g (d.other a))) p -
    r * observe (fun a => d.coord a^k * ((rs.map (d.coord a - ·)).prod * g (d.other a))) p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp [observe]
  | single m x =>
    simp only [observe_single, List.map_cons, List.prod_cons, pow_succ]
    ring
  | add a b ha hb =>
    rw [observe_add, ha, hb, observe_add _ a b, observe_add _ a b]
    ring

private theorem prod_zero (d : Axis) (p : Plane) (g : ℝ → ℝ)
    (h : ∀ k < 4, d.moment g k p = 0) (rs : List ℝ) (k : ℕ) (hk : k+rs.length < 4) :
    observe (fun a => d.coord a^k * ((rs.map (d.coord a - ·)).prod * g (d.other a))) p = 0 := by
  induction rs generalizing k with
  | nil => simpa [Axis.moment] using h k (by simpa using hk)
  | cons r rs ih =>
    rw [List.length_cons] at hk
    rw [split_product, ih _ (by omega), ih _ (by omega), mul_zero, sub_zero]

theorem pivot_zero (q : Chart) (k : BoundaryIndex) (n s v w : ℝ)
    (xs ys : List ℝ) {i j : ℕ} (h : i < 4 ∨ j < 4) :
    pivot xs ys (atomList (source q k n s v w)) i j = 0 := by
  rw [observe_pivot]
  let z := gaps (input n) (scalar s) (scalar v) (scalar w) q
  rcases h with hi|hj
  · have ha := prod_zero .horiz (source q k n s v w) (fun a => factor ys a j)
      (fun _ hlt => Axis.moment_zero (d:=.horiz) (n:=n) (p:=source q k n s v w)
        (AxisH.row (input n) z.1 z.2.1 z.2.2 k) _ hlt)
      (xs.take i) 0 (by rw [List.length_take]; omega)
    simpa only [Axis.coord, Axis.other, pow_zero, one_mul, factor] using ha
  · have ha := prod_zero .vert (source q k n s v w) (fun a => factor xs a i)
      (fun _ hlt => Axis.moment_zero (d:=.vert) (n:=n) (p:=source q k n s v w)
        (AxisV.row (input n) z.1 z.2.1 z.2.2 k) _ hlt)
      (ys.take j) 0 (by rw [List.length_take]; omega)
    simpa only [Axis.coord, Axis.other, pow_zero, one_mul, mul_one, factor, mul_comm] using ha

def away (d : Donor) : Bool := 5 ≤ d.k && 4 ≤ d.l && 4 ≤ d.leftY && 4 ≤ d.rightY

theorem away_from_axes (q : Chart) (k : BoundaryIndex) :
    stages.all (fun j => (selectRecord (tables q k) j).moves.all away) = true := by
  cases q <;> cases k <;> decide +kernel

theorem residual_zero {stage : ℕ} (hs : stage ∈ stages) (q : Chart) (k : BoundaryIndex)
    (n M s v w : ℝ) {i j : ℕ} (h : i < 4 ∨ j < 4) :
    let r := selectRecord (tables q k) stage
    residual (r.xs.map (rateValue M)) (r.ys.map (rateValue M))
      (atomList (source q k n s v w)) r.moves M s v w i j = 0 := by
  intro r
  have ha : r.moves.all away = true := List.all_eq_true.mp (away_from_axes q k) stage hs
  have he (ds : List Donor) (hd : ds.all away = true) :
      (ds.map fun d => d.charge M s v w i j).sum = 0 := by
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hd
      have hh := hd.1
      simp only [away, Bool.and_eq_true, decide_eq_true_eq] at hh
      rw [List.map_cons, List.sum_cons, ih hd.2, Donor.charge]
      simp only [delta, ite_eq_right (show ¬(i = d.k-1 ∧ j = d.leftY) by omega),
        ite_eq_right (show ¬(i = d.k+1 ∧ j = d.rightY) by omega),
        ite_eq_right (show ¬(i = d.k ∧ j = d.l) by omega), zero_add, sub_zero]
  rw [residual, pivot_zero q k _ _ _ _ _ _ h, he _ ha, sub_zero]

/-- Only interior entries require subdivision witnesses. -/
def Interior (stage : ℕ) : Prop :=
  ∀ q k, let r := selectRecord (tables q k) stage
    ∀ i < r.xs.length, ∀ j < r.ys.length, 4 ≤ i → 4 ≤ j →
      ∃ c : Certificate, c.check (remainder stage q k i j) = true

theorem stage_of_interior {stage : ℕ} (hj : stage ∈ stages) (h : Interior stage)
    {M : ℝ} (hM : 0 ≤ M) : Stage stage (order stage M) M := by
  intro q k
  refine ⟨fun s v w _ _ _ => covered hj q k M s v w, ?_⟩
  intro i hi j hj' e s v w hs hv hw
  by_cases hb : i < 4 ∨ j < 4
  · exact le_of_eq (residual_zero hj q k _ _ _ _ _ hb).symm
  rw [List.length_map] at hi hj'
  obtain ⟨c,hc⟩ := h q k i hi j hj' (by omega) (by omega)
  have he := c.nonneg _ hc hM hs hv hw
  rw [remainder_val] at he
  exact he

#print axioms pivot_zero
#print axioms residual_zero
#print axioms stage_of_interior

end
end RefinedBMV.Phase7H.Newton.Code
