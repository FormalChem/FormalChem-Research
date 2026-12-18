import Stage7CClosure.AdaptiveNear
import Stage7CClosure.AdaptiveNearWeights
import Stage7CClosure.AdaptiveLinear

noncomputable section
namespace Stage7C.Adaptive
open PerdewSunSchurPSD6 Full Dyad General
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def changeE (t : ℝ) (i : Fin 8) (j : EI) :=
  field blocksE eIndex t (some (i,1)) j - field blocksE eIndex t (some (i,0)) j

theorem diff_up (t : ℝ) (i j : Fin 8) (l : Fin 7) :
    Up |changeE t i (j,l)| (diffN i.val j.val l.val) := by
  unfold changeE field Full.matrix
  rw [← Finset.sum_sub_distrib]
  refine ⟨abs_nonneg _, (Finset.abs_sum_le_sum_abs _ _).trans ?_⟩
  unfold diffN
  refine (Up.sum (g := fun a =>
    let b := block blocksE a
    lengthBound (diff false b i.val j.val l.val) (diff true b i.val j.val l.val) * 2^248)
    (fun a : Fin blocksE.length => ⟨abs_nonneg _,?_⟩)).2
  let B := block blocksE a.val
  have h := projected_bound ((B.freq:ℝ)/8*Real.log t)
    (diff false B i.val j.val l.val) (diff true B i.val j.val l.val)
  refine le_trans (le_of_eq ?_) h
  congr 1
  simp only [entry,slot,eIndex,here,diff,Int.cast_sub,Fin.val_zero,Fin.val_one,B]
  ring

theorem first_sum (t u : ℝ) (ht : 0 < t) :
    (∑ i : EI, ∑ j : EI, field blocksE eIndex t (some i) j * first t u i j) ≤
      47000000000*t^2*t^3 := by
  have h : (∑ i : Fin 8, ∑ j : EI,
      |changeE t i j| * lagZero (j.2.val+1) * s6Pi32 (rateE j.1) * (rateE j.1/rateE i)) ≤
      47000000000 := by
    simp only [Fintype.sum_prod_type]
    have hh := Up.sum (g := lin) (fun i : Fin 8 =>
      Up.sum (g := fun j => total (linearN i.val j) 7) (fun j : Fin 8 =>
        Up.sum (g := linearN i.val j.val) (fun l : Fin 7 =>
          (((diff_up t i j l).mul (zero_cap _)).mul (pref_up j)).mul (ratio_bound i j))))
    simpa only [nat_val,Nat.cast_ofNat] using (hh.weaken linear_ok).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (sq_nonneg _)) (pow_pos ht 3).le)
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [first,mul_sub,mul_ite,mul_zero,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,← sub_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  have hs := pair_small ht u i j.1 1 j.2.val (by omega) 1 le_rfl
  rw [pow_one,pow_one,add_comm 1] at hs
  refine (mul_le_mul_of_nonneg_left hs (abs_nonneg (changeE t i j))).trans_eq ?_
  ring

theorem grouped_up (t : ℝ) (i j : Fin 8) :
    Up |∑ l : Fin 7, changeE t i (j,l)*lagZero (l.val+1)| (Adaptive.grouped i.val j.val) := by
  unfold changeE field Full.matrix
  simp only [← Finset.sum_sub_distrib,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine ⟨abs_nonneg _, (Finset.abs_sum_le_sum_abs _ _).trans ?_⟩
  unfold Adaptive.grouped
  refine (Up.sum (g := fun a =>
    let b := block blocksE a
    lengthBound (Adaptive.next false b i.val j.val) (Adaptive.next true b i.val j.val) * 2^236)
    (fun a : Fin blocksE.length => ⟨abs_nonneg _,?_⟩)).2
  let B := block blocksE a.val
  let X := Adaptive.next false B i.val j.val
  let Y := Adaptive.next true B i.val j.val
  let θ := (B.freq:ℝ)/8*Real.log t
  have hh : (∑ l : Fin 7, (entry B (here i.val 1) (here j.val l.val) t -
      entry B (here i.val 0) (here j.val l.val) t)*lagZero (l.val+1)) =
      (Real.cos θ * (X:ℝ)-Real.sin θ * (Y:ℝ))/2^104 / 4096 := by
    simp only [entry,lagZero,X,Y,Adaptive.next,Signed.isum_fin,Int.cast_natCast,Int.cast_mul,
      diff,Int.cast_sub,Finset.sum_div,Finset.mul_sum,← Finset.sum_sub_distrib,θ]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  change |∑ l : Fin 7, (entry B (here i.val 1) (here j.val l.val) t -
      entry B (here i.val 0) (here j.val l.val) t)*lagZero (l.val+1)| ≤
    val (lengthBound X Y * 2^236)
  rw [hh,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4096)]
  refine (div_le_div_of_nonneg_right (projected_bound θ X Y) (by norm_num : (0:ℝ) ≤ 4096)).trans_eq ?_
  norm_num [val,D]
  ring

theorem first_near {t u : ℝ} (ht : 0 < t) (ht' : t ≤ 1/5000) (hu : 0 < u)
    (hx : t*u ≤ 1/1000) :
    (∑ i : EI, ∑ j : EI, field blocksE eIndex t (some i) j * first t u i j) ≤
      5000000000*t^2*t^3 := by
  have h : (∑ i : Fin 8, ∑ j : EI, |changeE t i j| * lagZero (j.2.val+1) *
      s6Pi32 (rateE j.1) * (rateE j.1/rateE i)) ≤ 47000000000 := by
    simp only [Fintype.sum_prod_type]
    have hh := Up.sum (g := lin) (fun i : Fin 8 =>
      Up.sum (g := fun j => total (linearN i.val j) 7) (fun j : Fin 8 =>
        Up.sum (g := linearN i.val j.val) (fun l : Fin 7 =>
          (((diff_up t i j l).mul (zero_cap _)).mul (pref_up j)).mul (ratio_bound i j))))
    simpa only [nat_val,Nat.cast_ofNat] using (hh.weaken linear_ok).2
  have h0 : (∑ i : Fin 8, ∑ j : Fin 8, |∑ l : Fin 7, changeE t i (j,l)*lagZero (l.val+1)| *
      s6Pi32 (rateE j) * (rateE j/rateE i)) ≤ 3000000000 := by
    have hh := Up.sum (g := near) (fun i : Fin 8 =>
      Up.sum (g := fun j => mul (mul (Adaptive.grouped i.val j) (prefactor j)) (div (p j) (p i.val)))
        (fun j : Fin 8 => ((grouped_up t i j).mul (pref_up j)).mul (ratio_bound i j)))
    simpa only [nat_val,Nat.cast_ofNat] using (hh.weaken near_ok).2
  have h1 : (∑ i : Fin 8, ∑ j : EI, changeE t i j * base1 t i j) ≤ 3000000000*t^2*t^3 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h0
      (sq_nonneg t)) (pow_pos ht 3).le)
    simp only [Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    simp only [base1,← mul_assoc,← Finset.sum_mul]
    have ha : 0 < rateE j := certificate.p_pos j
    have hb : 0 < rateE i := certificate.p_pos i
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
        (s6Pi32_nonneg ha.le)) (by positivity)) (sq_nonneg t)) (by positivity)
  refine le_trans ?_ ((add_le_add h1 (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (sq_nonneg t))
      (pow_pos ht 3).le) (by norm_num : (0:ℝ) ≤ 25))).trans ?_)
  · rw [Fintype.sum_prod_type]
    simp only [Finset.sum_mul,Finset.sum_div,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [first,mul_sub,mul_ite,mul_zero,Finset.sum_sub_distrib,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,← sub_mul]
    have he := transfer (le_refl |changeE t i j|) (slope_error ht ht' hu hx i j)
    refine he.trans_eq ?_
    unfold base1
    ring
  · linarith only [pow_pos ht 5]

def pairLoss (t m : ℝ) := m*t^2 + 180000000000000000*(t^2)^2

def FirstBound (t u m : ℝ) :=
  (∑ i : EI, ∑ j : EI, field blocksE eIndex t (some i) j * first t u i j) ≤ m*t^2*t^3

theorem pairs {t u m : ℝ} (ht : 0 < t) (ht' : t ≤ 1/5000) (hf : FirstBound t u m) :
    (∑ i : EI, ∑ j : EI, field blocksE eIndex t (some i) j *
      hermiteEntry6 rateE 1 t u (some i) (some j)) ≤
    (∑ i : EI, ∑ j : EI, field blocksE eIndex t (some i) j * field0 t u i j) + pairLoss t m*t^3 := by
  rw [pairLoss,add_mul,← add_assoc]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl hf) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right quad_sum (sq_nonneg _)) (pow_pos ht 3).le))
  simp only [Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [← mul_add,mul_assoc (E _ _) _ ((t^2)^2),mul_assoc (E _ _) _ (t^3)]
  exact transfer (field_abs _ _ _ _ _) (error_bound ht ht' u i j)

def Ebound (t u : ℝ) (k : ℕ) :=
  (∑ j : EI, column t j * hermiteSingle6 (rateE j.1*t^2) j.2.val u) ≤ (k:ℝ)*t^3

theorem combineE {t u m : ℝ} {k : ℕ} (ht : 0 < t) (ht' : t ≤ 1/5000) (hf : FirstBound t u m) (h : Ebound t u k) :
    t * (∑ b, cBlockRealNonDirect (certificate.E b) (hermiteEntry6 rateE) 1 t u) ≤
      (k + pairLoss t m)*t^3 := by
  rw [show (∑ b, cBlockRealNonDirect (certificate.E b) (hermiteEntry6 rateE) 1 t u) =
    ∑ b : Fin blocksE.length, cBlockRealNonDirect (decode eIndex (block blocksE b.val))
      (hermiteEntry6 rateE) 1 t u by rfl,matrix_eq _ _ _ ht,Fintype.sum_option,add_mul]
  refine (add_le_add (le_refl _) (pairs ht ht' hf)).trans ?_
  rw [← add_assoc]
  refine add_le_add (le_trans (le_of_eq ?_) h) le_rfl
  rw [Finset.sum_comm (f := fun i j : EI => field blocksE eIndex t (some i) j * field0 t u i j),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fintype.sum_prod_type,field0,Fin.val_eq_zero_iff,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,General.column,add_mul,Finset.sum_mul,hermiteEntry6]

end Stage7C.Adaptive
