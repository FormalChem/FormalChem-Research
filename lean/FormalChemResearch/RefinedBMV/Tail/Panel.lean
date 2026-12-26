module

public import FormalChemResearch.RefinedBMV.Tail.Twist

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Radix Newton Clearing Real Finset

structure Slot where
  s : ℕ
  v : ℕ
  w : ℕ
  t : Twist
  l : Linear

abbrev Panel := List Slot

def supported (xs ys : Axis) (p : Panel) :=
  p.all fun z => z.l.all fun u => available xs ys z.t u.2

noncomputable section

def sample (p : Panel) (f : Twist → Weight) (s v w : ℝ) :=
  (p.map fun z => form (f z.t) z.l * s^z.s * v^z.v * w^z.w).sum

def scaled (N b c Y : ℝ) (z : Weight) (t : Twist) : Weight := fun a => scalar t N b c Y * z a

theorem form_shift (M x y : ℝ) (xs ys : Axis) (t : Twist) (l : Linear)
    (h : (l.all fun u => available xs ys t u.2) = true) :
    plane M xs ys x y (fun i j => form (adjusted M xs ys i j t) l) =
      form (scaled (51+M) (exp (5*x)) (exp (5*y)) (exp ((51+M)*y))
        (cleared (51+M) (exp (5*x)) (exp (5*y)) (exp ((51+M)*x)) (exp ((51+M)*y))) t) l := by
  induction l with
  | nil => simp [form,plane,integrate]
  | cons a l ih =>
    rcases a with ⟨c,a⟩
    simp only [List.all_cons,Bool.and_eq_true] at h
    simp only [form]
    rw [plane_add,plane_mul,weighted_sum M x y xs ys t a h.1,ih h.2]
    rfl

theorem sample_sum (M x y s v w : ℝ) (xs ys : Axis) (p : Panel)
    (h : supported xs ys p = true) :
    plane M xs ys x y (fun i j => sample p (adjusted M xs ys i j) s v w) =
      sample p (scaled (51+M) (exp (5*x)) (exp (5*y)) (exp ((51+M)*y))
        (cleared (51+M) (exp (5*x)) (exp (5*y)) (exp ((51+M)*x)) (exp ((51+M)*y)))) s v w := by
  induction p with
  | nil => simp [sample,plane,integrate]
  | cons z p ih =>
    simp only [supported,List.all_cons,Bool.and_eq_true] at h
    specialize ih h.2
    simp only [sample,List.map_cons,List.sum_cons] at ih ⊢
    rw [plane_add,plane_right,plane_right,plane_right,form_shift M x y xs ys z.t z.l h.1,ih]

theorem plane_total (M x y : ℝ) (xs ys : Axis) (p : Table) :
    plane M xs ys x y p = total (xs.map (value M)) (ys.map (value M)) x y p := by
  simp only [plane,integrate,total,pair,List.length_map,sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem nonneg_charges {M x y : ℝ} {xs ys : Axis} {p : List Allocation} {z : Fin 4 → ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : ∀ i, 0 ≤ z i)
    (hf : ∀ a ∈ p, Fits (xs.map (value M)) (ys.map (value M)) a) :
    0 ≤ plane M xs ys x y (p.map (change z)).sum := by
  rw [plane_total]
  induction p with
  | nil => simp [total]
  | cons a p ih =>
    rw [List.map_cons,List.sum_cons,total_add]
    exact add_nonneg (total_change (hf a (by simp)) hz hx hy)
      (ih fun b hb => hf b (List.mem_cons_of_mem _ hb))

def Interior (xs ys : Axis) (p : Panel) (qs : List Allocation) (i j : ℕ) :=
  ∀ M s v w : ℝ, 0 ≤ M → 0 ≤ s → 0 ≤ v → 0 ≤ w →
    (qs.map (change ![s,v,w,M])).sum i j ≤ sample p (adjusted M xs ys i j) s v w

def Matches (q : Fin 7) (i : Fin 6) (p : Panel) :=
  ∀ (G : Gaps) (z : Weight) (s v w : ℝ),
    let r := chart G q s v w
    row (scale z r.1 r.2.1 r.2.2) i = sample p (scaled G.n G.b G.c G.y z) s v w

theorem panel_sound {q : Fin 7} {i : Fin 6} {xs ys : Axis} {p : Panel}
    (hm : Matches q i p) (h : supported xs ys p = true)
    (hf : ∀ M, ∀ a ∈ tailMoves (moves q i), Fits (xs.map (value M)) (ys.map (value M)) a)
    (hr : ∀ k < xs.length, ∀ l < ys.length, Interior xs ys p (tailMoves (moves q i)) k l)
    {n : ℕ} (hn : 51 ≤ n) : ClearedBound n q i := by
  intro hp r z hr' hz s v w hs hv hw
  let M : ℝ := n-51
  have hM : 0 ≤ M := sub_nonneg.mpr (by exact_mod_cast hn)
  have hx := log_nonneg hr'.le
  have hy := log_nonneg hz.le
  have he : 0 ≤ plane M xs ys (log r) (log z)
      (fun k l => sample p (adjusted M xs ys k l) s v w) := by
    refine (nonneg_charges (xs := xs) (ys := ys) (M := M) (z := ![s,v,w,M])
      hx hy (by intro a; fin_cases a <;> simp [hs,hv,hw,hM]) (hf M)).trans ?_
    unfold plane integrate
    exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
      (sum_le_sum fun l hl => mul_le_mul_of_nonneg_right
        (hr k (mem_range.mp hk) l (mem_range.mp hl) M s v w hM hs hv hw)
        (basis_nonneg _ _ hy)) (basis_nonneg _ _ hx)
  have h₁ : 0 < r := by linarith
  have h₂ : 0 < z := by linarith
  rw [sample_sum _ _ _ _ _ _ _ _ _ h,show 51+M = (n:ℝ) by unfold M;ring,
    Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log h₁,Real.exp_log h₂] at he
  dsimp only
  rw [hm]
  simpa only [gaps,show (5:ℝ) = ↑(5:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log h₁,Real.exp_log h₂] using he

end
end FormalChemResearch.RefinedBMV.Sweep
