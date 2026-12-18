import Stage7CClosure.SignTangent
import Stage7CClosure.SignWeights
import Stage7CClosure.AdaptiveWide

noncomputable section
namespace Stage7C.Adaptive
open PerdewSunSchurPSD6 Full Dyad General
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def higherLoss (t : ℝ) := 47000000000*t^2 + 68000000000000000*(t^2)^2

def factor (k l : ℕ) : ℝ := (numerator k l : ℝ) / denominator k
def higherError (i j : EI) :=
  sizeE i j * (rateE j.1/rateE i.1)^2 * factor i.2.val j.2.val

theorem second_up (i j : Fin 8) (k l : Fin 7) :
    Up (E (some (i,k)) (some (j,l)) * higherError (i,k) (j,l))
      (secondN i.val k.val j.val l.val) := by
  have h := ((weighted_up i j k l).mul (pref_up j)).mul (ratio_bound i j).two
  have hm {x : ℝ} {n : ℕ} (hx : Up x n) (a b : ℕ) (hb : 0 < (b:ℝ)) :
      Up (x * (a/b : ℝ)) (up (n*a) b) := by
    have ht := dpos
    refine ⟨mul_nonneg hx.1 (by positivity), (mul_le_mul_of_nonneg_right hx.2
      (by positivity : 0 ≤ (a/b : ℝ))).trans ?_⟩
    have hu := up_spec (n*a) b hb
    rw [Nat.cast_mul] at hu
    unfold Dyad.val
    field_simp
    linarith
  simp only [higherError,sizeE,factor,secondN,← mul_assoc]
  exact hm h _ _ (by unfold denominator; split <;> positivity)

theorem second_sum : (∑ i : EI, ∑ j : EI, E (some i) (some j) * higherError i j) ≤
    68000000000000000 := by
  have h : Up (∑ i : EI, ∑ j : EI, E (some i) (some j) * higherError i j) (total second 8) := by
    simp only [Fintype.sum_prod_type]
    exact Up.sum fun i => Up.sum fun k => Up.sum fun j => Up.sum fun l => second_up i j k l
  simpa only [nat_val,Nat.cast_ofNat] using (h.weaken second_ok).2

theorem factor_zero (l : Fin 7) : lagZero (l.val+2)/2 = lagZero l.val * factor 0 l.val := by
  have hc : each (fun k => coeffN (k+2) 0 * denominator 0 == coeffN k 0 * numerator 0 k * 2)
      7 = true := by decide +kernel
  have h := congrArg (Nat.cast (R := ℝ)) (beq_iff_eq.mp (each_lt hc l.isLt))
  push_cast at h
  have hd : 0 < (denominator 0:ℝ) := by norm_num [denominator]
  unfold lagZero factor
  field_simp
  linarith

theorem higher_error {t : ℝ} (ht : 0 < t) (htMax : t ≤ 1/900) (u : ℝ) (i j : EI) :
    |hermiteEntry6 rateE 1 t u (some i) (some j) - (field0 t u i j + first t u i j)| ≤
      higherError i j * (t^2)^2 * t^3 := by
  have hp : 0 < rateE i.1 := certificate.p_pos i.1
  have hy : 0 < rateE j.1 := certificate.p_pos j.1
  rw [hermiteEntry6,one_pow,mul_one]
  by_cases h : i.2 = 0
  · have he := two_orders_tangent hp (mul_pos hy (pow_pos ht 2)) u j.2.val (by omega)
    rw [s6Pi32_mul_sq hy ht, mul_div_right_comm, factor_zero] at he
    simp only [field0,first,slopeTerm,higherError,sizeE,h,Fin.val_zero,
      show (0:Fin 7) ≠ 1 by decide,↓reduceIte,zero_add]
    rw [show ∀ a b c : ℝ, a - (b + (0-c)) = a+c-b by intros; ring]
    exact he.trans_eq (by ring)
  by_cases h1 : i.2 = 1
  · simp [field0,first,slopeTerm,higherError,h1,factor,numerator]
  have hk : 2 ≤ i.2.val := by omega
  have hb := (div_le_div_of_nonneg_right (rateE_range j.1).2 hp.le).trans
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (rateE_range i.1).1)
  have hr : rateE j.1/rateE i.1*t^2 ≤ 1/40 :=
    (mul_le_mul hb (pow_le_pow_left₀ ht.le htMax 2) (sq_nonneg _) (by norm_num)).trans (by norm_num)
  simp only [field0,first,Fin.val_eq_zero_iff,h,h1,↓reduceIte,sub_zero,add_zero]
  refine (pair_small ht u i.1 j.1 _ _ (by omega) i.2.val le_rfl).trans ?_
  have he : factor i.2.val j.2.val = (1/40:ℝ)^(i.2.val-2) := by
    simp [factor,numerator,denominator,show i.2.val ≠ 0 by omega,show i.2.val ≠ 1 by omega]
  have hs : 0 ≤ sizeE i j := mul_nonneg (zero_cap _).1 (s6Pi32_nonneg hy.le)
  have hw := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr (i.2.val-2))
    (show 0 ≤ sizeE i j * (rateE j.1/rateE i.1*t^2)^2 * t^3 by positivity)
  rw [higherError,he]
  rw [mul_assoc _ ((rateE j.1/rateE i.1)^i.2.val),← mul_pow]
  conv_lhs => rw [show i.2.val = 2+(i.2.val-2) by omega, pow_add]
  unfold sizeE at hw ⊢
  rw [show 2+(i.2.val-2) = i.2.val by omega]
  linarith only [hw]

theorem higher_pairs {t u : ℝ} (ht : 0 < t) (htMax : t ≤ 1/900) :
    (∑ i : EI, ∑ j : EI, field blocksE eIndex t (some i) j *
      hermiteEntry6 rateE 1 t u (some i) (some j)) ≤
    (∑ i : EI, ∑ j : EI, field blocksE eIndex t (some i) j * field0 t u i j) + higherLoss t*t^3 := by
  rw [higherLoss,add_mul,← add_assoc]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (first_sum t u ht))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right second_sum (sq_nonneg _)) (by positivity)))
  simp only [Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [← mul_add,mul_assoc (E _ _) _ ((t^2)^2),mul_assoc (E _ _) _ (t^3)]
  exact transfer (field_abs _ _ _ _ _) (higher_error ht htMax u i j)

theorem higher_hermite {t u : ℝ} {k : ℕ} (ht : 0 < t) (htMax : t ≤ 1/900) (h : Ebound t u k) :
    t * (∑ b, cBlockRealNonDirect (certificate.E b) (hermiteEntry6 rateE) 1 t u) ≤
      (k + higherLoss t)*t^3 := by
  rw [show (∑ b, cBlockRealNonDirect (certificate.E b) (hermiteEntry6 rateE) 1 t u) =
    ∑ b : Fin blocksE.length, cBlockRealNonDirect (decode eIndex (block blocksE b.val))
      (hermiteEntry6 rateE) 1 t u by rfl,matrix_eq _ _ _ ht,Fintype.sum_option,add_mul]
  refine (add_le_add (le_refl _) (higher_pairs ht htMax)).trans ?_
  rw [← add_assoc]
  refine add_le_add (le_trans (le_of_eq ?_) h) le_rfl
  rw [Finset.sum_comm (f := fun i j : EI => field blocksE eIndex t (some i) j * field0 t u i j),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fintype.sum_prod_type,field0,Fin.val_eq_zero_iff,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,General.column,add_mul,Finset.sum_mul,hermiteEntry6]

end Stage7C.Adaptive
