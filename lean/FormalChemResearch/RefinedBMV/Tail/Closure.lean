module

public import FormalChemResearch.RefinedBMV.Tail.Grid
public import FormalChemResearch.RefinedBMV.Tail.Identity0
public import FormalChemResearch.RefinedBMV.Tail.Identity1
public import FormalChemResearch.RefinedBMV.Tail.Identity2
public import FormalChemResearch.RefinedBMV.Tail.Identity3
public import FormalChemResearch.RefinedBMV.Tail.Identity4
public import FormalChemResearch.RefinedBMV.Tail.Identity5

public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Radix Clearing Newton Real

theorem active_sum (M t u : ℝ) (xs ys : Axis) (a : ℕ) (ha : active xs ys a = true) :
    plane M xs ys t u (fun i j => cost M xs ys i j a) =
      cleared (51+M) (exp (5*t)) (exp (5*u)) (exp ((51+M)*t)) (exp ((51+M)*u)) a := by
  simp only [active,Bool.and_eq_true] at ha
  simp only [cost]
  rw [weight_sum M xs ys t u _ ha.2]
  have h := List.contains_iff_mem.mp ha.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact identity014 _ _ _ _ _
  · exact identity023 _ _ _ _ _
  · exact identity032 _ _ _ _ _
  · exact identity041 _ _ _ _ _
  · exact identity104 _ _ _ _ _
  · exact identity113 _ _ _ _ _
  · exact identity122 _ _ _ _ _
  · exact identity131 _ _ _ _ _
  · exact identity140 _ _ _ _ _
  · exact identity203 _ _ _ _ _
  · exact identity212 _ _ _ _ _
  · exact identity221 _ _ _ _ _
  · exact identity230 _ _ _ _ _
  · exact identity302 _ _ _ _ _
  · exact identity311 _ _ _ _ _
  · exact identity320 _ _ _ _ _
  · exact identity401 _ _ _ _ _
  · exact identity410 _ _ _ _ _

theorem chart_sound {q : Fin 7} {i : Fin 6} {xs ys : Axis} {g : Grid}
    (id : ∀ (w : Weight) (G : Gaps) (s v z : ℝ),
      let p := chart G q s v z
      row (scale w p.1 p.2.1 p.2.2) i = homogeneous w s v z g)
    (hsup : supportTest xs ys g = true) (h : Verified xs ys g)
    {n : ℕ} (hn : 51 ≤ n) : ClearedBound n q i := by
  intro hp r z hr hz s v w hs hv hw
  let M : ℝ := n-51
  have hM : 0 ≤ M := sub_nonneg.mpr (by exact_mod_cast hn)
  have h₁ : 0 < r := by linarith
  have h₂ : 0 < z := by linarith
  have e := grid_nonneg h hM (Real.log_nonneg hr.le) (Real.log_nonneg hz.le) hs hv hw
  rw [homogeneous_sum (active_sum M (log r) (log z) xs ys) hsup] at e
  rw [show 51+M = (n:ℝ) by unfold M;ring,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log h₁,
    Real.exp_log h₂] at e
  dsimp only
  rw [id]
  simpa only [show (5:ℝ) = ↑(5:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log h₁,Real.exp_log h₂] using e

end FormalChemResearch.RefinedBMV.Sweep
