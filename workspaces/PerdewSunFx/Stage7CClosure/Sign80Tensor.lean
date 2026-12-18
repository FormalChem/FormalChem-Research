import Stage7CClosure.Sign80Lagrange
import Stage7CClosure.Interior

noncomputable section
namespace Stage7C.Sign80.Lobatto
open Polynomial PerdewSunSchurPSD6
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def Degree (m : ℕ) (f : ℝ → ℝ) := ∃ p : ℝ[X], p.natDegree ≤ m ∧ ∀ x, p.eval x = f x

variable {m n : ℕ} {a b c d t u e M rt ru : ℝ} {f g : ℝ → ℝ}

theorem Degree.add (hf : Degree m f) (hg : Degree m g) : Degree m (fun x => f x + g x) := by
  obtain ⟨p,hp,h⟩ := hf
  obtain ⟨q,hq,k⟩ := hg
  exact ⟨p+q,(natDegree_add_le _ _).trans (max_le hp hq),fun x => by rw [eval_add,h,k]⟩

theorem Degree.sum {F : ℕ → ℝ → ℝ} (k : ℕ) (h : ∀ i < k, Degree m (F i)) :
    Degree m (fun x => ∑ i ∈ Finset.range k, F i x) := by
  induction k with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).add (h k (by omega))

theorem basis_degree (a b z : ℝ) (i : ℕ) (hi : i < m+1) :
    Degree m (fun x => z*bernstein1D m i (arg a b x)) := by
  let V := (X-Polynomial.C a)*Polynomial.C (b-a)⁻¹
  have hv : V.natDegree ≤ 1 := by
    refine natDegree_mul_le.trans ?_
    simp only [natDegree_C,add_zero]
    exact (natDegree_sub_le _ _).trans (by simp)
  have hv' : (1 - V).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (max_le (by simp) hv)
  refine ⟨Polynomial.C (z*m.choose i) * V^i * (1-V)^(m-i),?_,?_⟩
  · refine natDegree_mul_le.trans ((add_le_add natDegree_mul_le le_rfl).trans ?_)
    rw [natDegree_C,natDegree_pow,natDegree_pow]
    nlinarith [Nat.sub_add_cancel (show i ≤ m by omega)]
  · intro x
    simp only [V,eval_mul,eval_C,eval_pow,eval_sub,eval_one,eval_X,bernstein1D,arg,div_eq_mul_inv]
    ring

def surface (m n : ℕ) (v : ℕ → ℕ → ℝ) (a b c d t u : ℝ) :=
  ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (n+1),
    v i j * bernstein1D m i (arg a b t) * bernstein1D n j (arg c d u)

theorem time_degree (v : ℕ → ℕ → ℝ) (w : Sample) (hm : 7 ≤ m) (n : ℕ) (a b c d u : ℝ) :
    Degree m (fun x => w.hat x u + surface m n v a b c d x u) := by
  apply Degree.add
  · refine ⟨Polynomial.C ((w.sd:ℝ)*u + w.yd) + X^6 *
      (Polynomial.C ((w.ss:ℝ)*u)*X + Polynomial.C (w.ys:ℝ)),?_,?_⟩
    · refine (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; exact Nat.zero_le _) (natDegree_mul_le.trans ?_))
      refine (add_le_add le_rfl (natDegree_add_le _ _)).trans ?_
      refine (add_le_add le_rfl (max_le_max natDegree_mul_le le_rfl)).trans ?_
      rw [natDegree_pow,natDegree_X,natDegree_C,natDegree_C]
      omega
    · intro x
      simp only [eval_add,eval_C,eval_mul,eval_pow,eval_X,Sample.hat]
      ring
  · unfold surface
    apply Degree.sum
    intro i hi
    apply Degree.sum
    intro j _
    simp_rw [mul_right_comm (v i j) (bernstein1D m i _) (bernstein1D n j _)]
    exact basis_degree _ _ _ _ hi

theorem radius_degree (v : ℕ → ℕ → ℝ) (w : Sample) (hn : 1 ≤ n) (m : ℕ) (a b c d t : ℝ) :
    Degree n (fun x => w.hat t x + surface m n v a b c d t x) := by
  apply Degree.add
  · refine ⟨Polynomial.C ((w.sd:ℝ)+t^7*w.ss) * X + Polynomial.C ((w.yd:ℝ)+t^6*w.ys),?_,?_⟩
    · refine (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (by rw [natDegree_C]; exact Nat.zero_le _))
      rw [natDegree_C,natDegree_X,zero_add]; exact hn
    · intro x
      simp only [eval_add,eval_C,eval_mul,eval_X,Sample.hat]
      ring
  · unfold surface
    apply Degree.sum
    intro i _
    apply Degree.sum
    intro j hj
    exact basis_degree _ _ _ _ hj

def cost (m : ℕ) (a b r M : ℝ) := (factor m:ℝ)*M*((b-a)/(4*r))^(m+1)

theorem one_error (hm : Good m) (hab : a < b) (hr : 0 < rt) (hM : 0 ≤ M)
    (hf : AnalyticBound f a b rt M) (hg : Degree m g)
    (he : 0 ≤ e) (hv : ∀ i, |f (coord a b m i)-g (coord a b m i)| ≤ e)
    (ht : t ∈ Set.Icc a b) : |f t-g t| ≤ cost m a b rt M + 4*e := by
  obtain ⟨P,hp,h⟩ := hg
  rw [← h]
  exact approx hm hab hr hM hf hp he (fun i => by rw [h]; exact hv i) ht

theorem tensor_error {F G : ℝ → ℝ → ℝ}
    (hm : Good m) (hn : Good n) (hab : a < b) (hcd : c < d)
    (hrt : 0 < rt) (hru : 0 < ru) (hM : 0 ≤ M) (he : 0 ≤ e)
    (htA : ∀ y ∈ Set.Icc c d, AnalyticBound (fun x => F x y) a b rt M)
    (huA : ∀ x ∈ Set.Icc a b, AnalyticBound (F x) c d ru M)
    (htP : ∀ y, Degree m (fun x => G x y)) (huP : ∀ x, Degree n (G x))
    (hv : ∀ i j, |F (coord a b m i) (coord c d n j) - G (coord a b m i) (coord c d n j)| ≤ e)
    (ht : t ∈ Set.Icc a b) (hu : u ∈ Set.Icc c d) :
    |F t u - G t u| ≤ cost m a b rt M + 4*(cost n c d ru M + 4*e) := by
  refine one_error (f := fun x => F x u) (g := fun x => G x u) hm hab hrt hM (htA u hu) (htP u) ?_ ?_ ht
  · have := sub_pos.mpr hcd
    unfold cost
    positivity
  · intro i
    exact one_error hn hcd hru hM (huA _ (coord_mem hab i)) (huP _) he (hv i) hu

end Stage7C.Sign80.Lobatto
