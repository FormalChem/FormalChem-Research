import Stage7CClosure.AdaptiveWeights
import Stage7CClosure.AdaptiveGaussian

noncomputable section
namespace Stage7C.Adaptive
open PerdewSunSchurPSD6 Full Dyad General
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def slopeTerm (t u : ℝ) (i : Fin 8) (j : EI) :=
  hermitePair6 (rateE i) (rateE j.1*t^2) 1 j.2.val u

def first (t u : ℝ) (i j : EI) :=
  (if i.2 = 1 then slopeTerm t u i.1 j else 0) - (if i.2 = 0 then slopeTerm t u i.1 j else 0)

def coeff2 (k : Fin 7) : ℝ := if k = 0 then 64 else if k = 1 then 0 else if k.val = 2 then 1 else 1/1000

def error2 (i j : EI) :=
  sizeE i j * (rateE j.1/rateE i.1)^2 * coeff2 i.2

theorem ratio_bound (i j : Fin 8) : Up (rateE j/rateE i) (div (p j.val) (p i.val)) :=
  (p_up j).div (p_lo i) (by rw [p_eq]; exact certificate.p_pos i)

theorem quadratic_up (i j : Fin 8) (k l : Fin 7) :
    Up (E (some (i,k)) (some (j,l)) * error2 (i,k) (j,l))
      (quadraticN i.val k.val j.val l.val) := by
  have h := ((weighted_up i j k l).mul (pref_up j)).mul (ratio_bound i j).two
  have he : ∀ {x : ℝ} {n : ℕ}, Up x n → Up (x*64) (64*n) := by
    rintro x n ⟨hx,hn⟩
    refine ⟨by positivity,(mul_le_mul_of_nonneg_right hn (by norm_num : (0:ℝ) ≤ 64)).trans_eq ?_⟩
    simp only [val,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have hd : ∀ {x : ℝ} {n : ℕ}, Up x n → Up (x*(1/1000)) (up n 1000) := by
    rintro x n ⟨hx,hn⟩
    refine ⟨by positivity,(mul_le_mul_of_nonneg_right hn (by norm_num : (0:ℝ) ≤ 1/1000)).trans ?_⟩
    have hh := up_spec n 1000 (by norm_num)
    push_cast at hh
    have ht := dpos
    unfold val
    field_simp
    linarith
  simp only [error2,sizeE,coeff2,quadraticN,← mul_assoc,Fin.val_eq_zero_iff,
    show k.val = 1 ↔ k = 1 from ⟨fun h => Fin.ext h,fun h => by rw [h]; rfl⟩]
  split_ifs
  · exact he h
  · simp [Up,val]
  · simpa only [mul_one,Dyad.sq] using h
  · exact hd h

theorem quad_sum : (∑ i : EI, ∑ j : EI, E (some i) (some j) * error2 i j) ≤
    180000000000000000 := by
  have h : Up (∑ i : EI, ∑ j : EI, E (some i) (some j) * error2 i j) (total quad 8) := by
    simp only [Fintype.sum_prod_type]
    exact Up.sum fun i => Up.sum fun k => Up.sum fun j => Up.sum fun l => quadratic_up i j k l
  simpa only [nat_val,Nat.cast_ofNat] using (h.weaken quadratic_ok).2

theorem pair_small {t : ℝ} (ht : 0 < t) (u : ℝ) (i j : Fin 8) (k l : ℕ) (h : k+l ≤ 12)
    (m : ℕ) (hm : m ≤ k) :
    |hermitePair6 (rateE i) (rateE j*t^2) k l u| ≤
      lagZero (k+l) * s6Pi32 (rateE j) * (rateE j/rateE i)^m * (t^2)^m * t^3 := by
  let p := rateE i
  let q := rateE j*t^2
  have hp : 0 < p := certificate.p_pos i
  have hy : 0 < rateE j := certificate.p_pos j
  have hq : 0 < q := mul_pos hy (pow_pos ht 2)
  have h₁ : q/(p+q) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h₂ : p/(p+q) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hq1 : p*q/(p+q) ≤ q := by rw [mul_div_right_comm]; exact mul_le_of_le_one_left hq.le h₂
  have he := single_upper (by positivity) hq1 (u := u) h
  rw [s6Pi32_mul_sq hy ht] at he
  have hw : (q/(p+q))^k * (p/(p+q))^l ≤ (q/p)^m := by
    refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) h₂)).trans ?_
    exact (pow_le_pow_of_le_one (by positivity) h₁ hm).trans
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hq.le hp (le_add_of_nonneg_right hq.le)) _)
  rw [hermitePair6,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (q/(p+q))^k * (p/(p+q))^l)]
  refine (mul_le_mul hw he (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold q p
  ring

theorem tiny {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/5000) (i j : Fin 8) :
    rateE j/rateE i * t^2 ≤ 1/1000 := by
  have hv := (div_le_div_of_nonneg_right (rateE_range j).2 (certificate.p_pos i).le).trans
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (rateE_range i).1)
  exact (mul_le_mul hv (pow_le_pow_left₀ ht.le ht' 2) (sq_nonneg _) (by norm_num)).trans (by norm_num)

theorem error_bound {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/5000) (u : ℝ) (i j : EI) :
    |hermiteEntry6 rateE 1 t u (some i) (some j) - (field0 t u i j + first t u i j)| ≤
      error2 i j * (t^2)^2 * t^3 := by
  have hp : 0 < rateE i.1 := certificate.p_pos i.1
  have hy : 0 < rateE j.1 := certificate.p_pos j.1
  rw [hermiteEntry6,one_pow,mul_one]
  by_cases h : i.2 = 0
  · have he := two_orders hp (mul_pos hy (pow_pos ht 2)) u j.2.val (by omega)
    rw [s6Pi32_mul_sq hy ht] at he
    simp only [field0,first,slopeTerm,coeff2,error2,sizeE,h,Fin.val_zero,
      show (0:Fin 7) ≠ 1 by decide,↓reduceIte,zero_add]
    rw [show ∀ a b c : ℝ, a - (b + (0-c)) = a+c-b by intros; ring]
    exact he.trans_eq (by ring)
  · by_cases h1 : i.2 = 1
    · simp [field0,first,slopeTerm,coeff2,error2,h1]
    have hk : 2 ≤ i.2.val := by omega
    simp only [field0,first,coeff2,error2,sizeE,Fin.val_eq_zero_iff,h,h1,↓reduceIte,
      sub_zero,add_zero]
    split
    · rw [mul_one]
      exact pair_small ht u i.1 j.1 _ _ (by omega) 2 hk
    · refine (pair_small ht u i.1 j.1 _ _ (by omega) 3 (by omega)).trans ?_
      have hl := (zero_cap (i.2.val+j.2.val)).1
      have he := s6Pi32_nonneg hy.le
      have z := mul_le_mul_of_nonneg_left (tiny ht ht' i.1 j.1)
        (show 0 ≤ lagZero (i.2.val+j.2.val)*s6Pi32 (rateE j.1) *
          (rateE j.1/rateE i.1)^2 * (t^2)^2 * t^3 by positivity)
      linarith only [z]

end Stage7C.Adaptive
