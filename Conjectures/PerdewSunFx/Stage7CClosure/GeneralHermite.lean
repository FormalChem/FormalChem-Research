import Stage7CClosure.GeneralLength
import Stage7CClosure.GeneralGaussian
import Stage7CClosure.FullHermite

noncomputable section
namespace Stage7C.General
open PerdewSunSchurPSD6 Full Dyad
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def column (t : ℝ) (j : EI) :=
  field blocksE eIndex t none j + ∑ i : Fin 8, field blocksE eIndex t (some (i,0)) j

theorem grouped (t : ℝ) (b : Block) (j : ℕ) :
    |entry b 0 j t + ∑ i : Fin 8, entry b (here i.val 0) j t| ≤ val (projected b j) := by
  let θ := (b.freq : ℝ)/8 * Real.log t
  have he : entry b 0 j t + ∑ i : Fin 8, entry b (here i.val 0) j t =
      (Real.cos θ * (leftE false b j : ℝ) - Real.sin θ * (leftE true b j : ℝ)) / 2^104 := by
    simp only [entry,leftE,Signed.isum_fin,Int.cast_add,Finset.sum_sub_distrib,
      ← Finset.mul_sum,← Finset.sum_div,θ]
    simp only [← mul_div_assoc]
    ring
  rw [he]
  exact projected_bound θ _ _

theorem column_up (t : ℝ) (j : Fin 8) (l : Fin 7) :
    Up |column t (j,l)| (total (fun b => projected (block blocksE b) (here j.val l.val)) blocksE.length) := by
  unfold column field Full.matrix
  rw [Finset.sum_comm (f := fun i : Fin 8 => fun b : Fin blocksE.length =>
    entry (block blocksE b.val) (slot eIndex (some (i,0))) (eIndex (j,l)+1) t),
    ← Finset.sum_add_distrib]
  refine ⟨abs_nonneg _,(Finset.abs_sum_le_sum_abs _ _).trans ?_⟩
  exact (Up.sum (g := fun b => projected (block blocksE b) (here j.val l.val))
    (fun b : Fin blocksE.length => ⟨abs_nonneg _,grouped t (block blocksE b.val) (here j.val l.val)⟩)).2

theorem leading_bound {t : ℝ} (ht : 0 < t) (u : ℝ) :
    (∑ j : EI, column t j * hermiteSingle6 (rateE j.1*t^2) j.2.val u) ≤ 53900*t^3 := by
  rw [Fintype.sum_prod_type]
  have h : (∑ j : Fin 8, ∑ l : Fin 7,
      |column t (j,l)| * lagZero l.val * s6Pi32 (rateE j)) ≤ 53900 := by
    have hh := (Up.sum (g := fun j => total (leadingN j) 7) (fun j : Fin 8 =>
      Up.sum (g := leadingN j.val) (fun l : Fin 7 =>
        ((column_up t j l).mul (zero_cap _)).mul (pref_up j)))).weaken leading_weight
    simpa only [nat_val,Nat.cast_ofNat] using hh.2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (pow_pos ht 3).le)
  simp only [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
  have hx : 0 < rateE j := certificate.p_pos j
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  have hs := single_upper (mul_pos hx (pow_pos ht 2)) le_rfl (u := u) (by omega : l.val ≤ 12)
  rw [s6Pi32_mul_sq hx ht] at hs
  exact (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans_eq (by ring)

def errFactor (high : Bool) (k : ℕ) : ℝ :=
  if high then (if 2 ≤ k then 1 else 0) else (if k = 0 then 8 else if k = 1 then 1 else 0)

def sizeE (i j : EI) :=
  lagZero (i.2.val+j.2.val) * s6Pi32 (rateE j.1)

def priceE (high : Bool) (i j : EI) :=
  E (some i) (some j) * sizeE i j * errFactor high i.2.val

theorem weighted (high : Bool) (i j : Fin 8) (k l : Fin 7) :
    Up (priceE high (i,k) (j,l)) (errorN high i.val k.val j.val l.val) := by
  have h := (weighted_up i j k l).mul (pref_up j)
  have hz : Up 0 0 := by simp [Up,val]
  have he : ∀ {x : ℝ} {n : ℕ}, Up x n → Up (x*8) (8*n) := by
    rintro x n ⟨hx,hn⟩
    refine ⟨by positivity,(mul_le_mul_of_nonneg_right hn (by norm_num : (0:ℝ) ≤ 8)).trans_eq ?_⟩
    simp only [val,Nat.cast_mul,Nat.cast_ofNat]
    ring
  simp only [priceE,sizeE,errFactor,errorN,← mul_assoc]
  split_ifs <;> first | exact he h | simpa only [mul_one] using h | simpa only [mul_zero] using hz

theorem cost_up (high : Bool) : Up (∑ i : EI, ∑ j : EI, priceE high i j) (weightN high) := by
  simp only [Fintype.sum_prod_type,weightN]
  exact Up.sum fun i => Up.sum fun k => Up.sum fun j => Up.sum fun l => weighted high i j k l

def field0 (t u : ℝ) (i j : EI) :=
  if i.2.val = 0 then hermiteSingle6 (rateE j.1*t^2) j.2.val u else 0

def shift (t : ℝ) := 20000*t^2

theorem pair_bound {t : ℝ} (ht : 0 < t) (u : ℝ) (i j : EI) :
    |hermiteEntry6 rateE 1 t u (some i) (some j) - field0 t u i j| ≤
      sizeE i j * (errFactor false i.2.val * shift t + errFactor true i.2.val * (shift t)^2) * t^3 := by
  let p := rateE i.1
  let q := rateE j.1*t^2
  have hp : 0 < p := certificate.p_pos i.1
  have hy : 0 < rateE j.1 := certificate.p_pos j.1
  have hq : 0 < q := mul_pos hy (pow_pos ht 2)
  have hv : q/(p+q) ≤ shift t := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (rateE_range j.1).2
      (sq_nonneg t)) (by positivity : 0 ≤ p+q)).trans ?_
    have hh : 1/25 ≤ p+q := (rateE_range i.1).1.trans (le_add_of_nonneg_right hq.le)
    refine (div_le_div_of_nonneg_left (by positivity) (by norm_num) hh).trans_eq ?_
    unfold shift; ring
  have h₁ : q/(p+q) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h₂ : p/(p+q) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h₃ : s6Pi32 q = t^3*s6Pi32 (rateE j.1) := s6Pi32_mul_sq hy ht
  rw [hermiteEntry6,one_pow,mul_one]
  by_cases h : i.2.val = 0
  · simp only [field0,h,errFactor,Bool.false_eq_true,↓reduceIte,show ¬2 ≤ 0 by decide,
      zero_mul,add_zero,sizeE,zero_add]
    have hm := vary_rate hp hq u j.2.val (by omega)
    rw [h₃] at hm
    exact hm.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 8))
      (mul_nonneg (zero_cap _).1 (mul_nonneg (pow_pos ht 3).le (s6Pi32_nonneg hy.le)))).trans_eq (by ring))
  · simp only [field0,h,↓reduceIte,sub_zero,hermitePair6]
    have hq1 : p*q/(p+q) ≤ q := by rw [mul_div_right_comm]; exact mul_le_of_le_one_left hq.le h₂
    have he := single_upper (by positivity) hq1 (u := u) (by omega : i.2.val+j.2.val ≤ 12)
    rw [h₃] at he
    have hw : (q/(p+q))^i.2.val * (p/(p+q))^j.2.val ≤
        errFactor false i.2.val * shift t + errFactor true i.2.val * (shift t)^2 := by
      refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) h₂)).trans ?_
      by_cases h1 : i.2.val = 1
      · simpa [errFactor,h1] using hv
      · have h2 : 2 ≤ i.2.val := by omega
        simpa [errFactor,h,h1,h2] using
          (pow_le_pow_of_le_one (by positivity) h₁ h2).trans (pow_le_pow_left₀ (by positivity) hv 2)
    rw [abs_mul,abs_of_nonneg (by positivity :
      0 ≤ (q/(p+q))^i.2.val * (p/(p+q))^j.2.val)]
    refine (mul_le_mul hw he (abs_nonneg _) ((show 0 ≤ (q/(p+q))^i.2.val * (p/(p+q))^j.2.val by positivity).trans hw)).trans_eq ?_
    unfold sizeE; ring

def loss (t : ℝ) := 400000000*shift t + 24000000000*(shift t)^2

theorem pair_sum {t : ℝ} (ht : 0 < t) (u : ℝ) :
    (∑ i : EI, ∑ j : EI, field blocksE eIndex t (some i) j *
      hermiteEntry6 rateE 1 t u (some i) (some j)) ≤
    (∑ i : EI, ∑ j : EI, field blocksE eIndex t (some i) j * field0 t u i j) + loss t*t^3 := by
  have h₁ : (∑ i : EI, ∑ j : EI, priceE false i j) ≤ 400000000 := by
    simpa only [nat_val,Nat.cast_ofNat] using ((cost_up false).weaken low_weight).2
  have h₂ : (∑ i : EI, ∑ j : EI, priceE true i j) ≤ 24000000000 := by
    simpa only [nat_val,Nat.cast_ofNat] using ((cost_up true).weaken high_weight).2
  have hs : 0 ≤ shift t := by unfold shift; positivity
  refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_right h₁ hs) (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))) (pow_pos ht 3).le))
  simp only [Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hh := transfer (show |field blocksE eIndex t (some i) j| ≤ E (some i) (some j)
    from field_abs _ _ _ _ _) (pair_bound ht u i j)
  unfold priceE
  convert hh using 1
  ring

theorem e_le_all {t : ℝ} (ht : 0 < t) (u : ℝ) :
    t * (∑ b, cBlockRealNonDirect (certificate.E b) (hermiteEntry6 rateE) 1 t u) ≤
      (53900 + loss t)*t^3 := by
  rw [show (∑ b, cBlockRealNonDirect (certificate.E b) (hermiteEntry6 rateE) 1 t u) =
    ∑ b : Fin blocksE.length, cBlockRealNonDirect (decode eIndex (block blocksE b.val))
      (hermiteEntry6 rateE) 1 t u by rfl,matrix_eq _ _ _ ht,Fintype.sum_option,add_mul]
  refine (add_le_add (le_refl _) (pair_sum ht u)).trans ?_
  rw [← add_assoc]
  refine add_le_add (le_trans (le_of_eq ?_) (leading_bound ht u)) le_rfl
  rw [Finset.sum_comm (f := fun i j : EI => field blocksE eIndex t (some i) j * field0 t u i j),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fintype.sum_prod_type,field0,Fin.val_eq_zero_iff,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,column,add_mul,Finset.sum_mul,hermiteEntry6]

end Stage7C.General
