import Stage7CClosure.Sign80Rolle

noncomputable section
namespace Stage7C.Sign80.Lobatto
open Polynomial PerdewSunSchurPSD6
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def node (m : ℕ) (i : Fin (m+1)) : ℝ := (1 + Real.cos (i.val*Real.pi/m))/2
def coord (a b : ℝ) (m : ℕ) (i : Fin (m+1)) := a + (b-a)*node m i
def arg (a b x : ℝ) := (x-a)/(b-a)

variable {m : ℕ} {a b x r M : ℝ}

theorem node_mem (i : Fin (m+1)) : node m i ∈ Set.Icc (0:ℝ) 1 := by
  unfold node
  exact ⟨by linarith only [Real.neg_one_le_cos (i.val*Real.pi/m)],
    by linarith only [Real.cos_le_one (i.val*Real.pi/m)]⟩

theorem coord_mem (hab : a < b) (i : Fin (m+1)) : coord a b m i ∈ Set.Icc a b := by
  have ht := sub_pos.mpr hab
  unfold coord
  exact ⟨le_add_of_nonneg_right (mul_nonneg ht.le (node_mem i).1),
    by linarith only [mul_le_of_le_one_right ht.le (node_mem i).2]⟩

theorem arg_mem (hab : a < b) (hx : x ∈ Set.Icc a b) : arg a b x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hab).le,
    (div_le_one (sub_pos.mpr hab)).mpr (by linarith only [hx.2])⟩

theorem arg_coord (hab : a < b) (i : Fin (m+1)) : arg a b (coord a b m i) = node m i := by
  rw [arg,coord,add_sub_cancel_left,mul_div_cancel_left₀ _ (sub_pos.mpr hab).ne']

def cardinal (v : Fin (m+1) → ℝ) (x : ℝ) (i : Fin (m+1)) :=
  ∏ j ∈ Finset.univ.erase i, |x-v j|/|v i-v j|

def factor (m : ℕ) := if m == 16 then 4 else 5

structure Good (m : ℕ) : Prop where
  distinct : Function.Injective (node m)
  product : ∀ y ∈ Set.Icc (0:ℝ) 1, |∏ j, (y-node m j)| ≤ (factor m:ℝ)/4^(m+1)
  norm : ∀ y ∈ Set.Icc (0:ℝ) 1, (∑ i, cardinal (node m) y i) ≤ 4

theorem cardinal_coord (hab : a < b) (i : Fin (m+1)) :
    |(Lagrange.basis Finset.univ (coord a b m) i).eval x| =
      cardinal (node m) (arg a b x) i := by
  simp only [cardinal,Lagrange.basis,Lagrange.basisDivisor,eval_prod,eval_mul,
    eval_C,eval_sub,eval_X,Finset.abs_prod,abs_mul,abs_inv]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h (u : ℝ) : x - (a + (b-a)*u) = (b-a)*(arg a b x-u) := by
    rw [arg,mul_sub,mul_div_cancel₀ _ (sub_pos.mpr hab).ne']
    ring
  have e (u v : ℝ) : a + (b-a)*u - (a+(b-a)*v) = (b-a)*(u-v) := by ring
  rw [coord,coord,e,h,abs_mul,abs_mul,← div_eq_inv_mul,
    mul_div_mul_left _ _ (abs_pos.mpr (sub_pos.mpr hab).ne').ne']

theorem approx (good : Good m) (hab : a < b) (hr : 0 < r) (hM : 0 ≤ M)
    {f : ℝ → ℝ} (hf : AnalyticBound f a b r M)
    {P : ℝ[X]} (hp : P.natDegree ≤ m) {e : ℝ} (he : 0 ≤ e)
    (hv : ∀ i, |f (coord a b m i) - P.eval (coord a b m i)| ≤ e)
    (hx : x ∈ Set.Icc a b) :
    |f x - P.eval x| ≤ (factor m:ℝ) * M * ((b-a)/(4*r))^(m+1) + 4*e := by
  let v := coord a b m
  let z := fun i => f (v i) - P.eval (v i)
  let Q := Lagrange.interpolate Finset.univ v z
  have hi : Function.Injective v := by
    intro i j h
    exact good.distinct ((arg_coord hab i).symm.trans
      ((congrArg (arg a b) h).trans (arg_coord hab j)))
  have hQ : Q.natDegree ≤ m := by
    have h := Lagrange.degree_interpolate_le z (hi.injOn (s := (Finset.univ : Finset (Fin (m+1)))))
    simpa [Q] using natDegree_le_of_degree_le h
  have hP : (P+Q).natDegree ≤ m := (natDegree_add_le _ _).trans (max_le hp hQ)
  have hmatch (i) : (P+Q).eval (v i) = f (v i) := by
    rw [eval_add,show Q.eval (v i) = z i from Lagrange.eval_interpolate_at_node _ hi.injOn
      (Finset.mem_univ i)]
    exact add_sub_cancel _ _
  have h₁ := exact_error hab hr hM hi (coord_mem hab) hf hP hmatch hx
  have hprod : |∏ i, (x-v i)| ≤ (b-a)^(m+1) * ((factor m:ℝ)/4^(m+1)) := by
    have hw (i) : x-v i = (b-a)*(arg a b x-node m i) := by
      rw [arg,mul_sub,mul_div_cancel₀ _ (sub_pos.mpr hab).ne']
      unfold v coord
      ring
    simp_rw [hw]
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,abs_mul,
      abs_of_nonneg (pow_nonneg (sub_pos.mpr hab).le _)]
    exact mul_le_mul_of_nonneg_left (good.product _ (arg_mem hab hx))
      (pow_nonneg (sub_pos.mpr hab).le _)
  have h₂ : |Q.eval x| ≤ 4*e := by
    rw [show Q = Lagrange.interpolate Finset.univ v z from rfl,Lagrange.interpolate_apply,
      eval_finsetSum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((le_trans ?_
      (mul_le_mul_of_nonneg_right (good.norm _ (arg_mem hab hx)) he)))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [eval_mul,eval_C,abs_mul,cardinal_coord hab,mul_comm]
    exact mul_le_mul_of_nonneg_left (hv i) (Finset.prod_nonneg fun _ _ => by positivity)
  rw [eval_add] at h₁
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left hprod (by positivity))
  have h₄ : M/r^(m+1) * ((b-a)^(m+1) * ((factor m:ℝ)/4^(m+1))) = (factor m:ℝ)*M*((b-a)/(4*r))^(m+1) := by
    rw [div_pow,mul_pow]
    ring
  rw [h₄] at h₃
  exact le_trans (le_of_eq (congrArg abs (show f x-P.eval x = f x-(P.eval x+Q.eval x)+Q.eval x by ring)))
    ((abs_add_le _ _).trans (add_le_add h₃ h₂))

end Stage7C.Sign80.Lobatto
