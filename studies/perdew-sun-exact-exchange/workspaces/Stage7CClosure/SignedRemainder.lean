import Stage7CClosure.SignedCost
import Stage7CClosure.RefinedInterval

noncomputable section
namespace Stage7C.Dyad
open PerdewSunSchurPSD6
set_option maxHeartbeats 1200000

def rightSum {ι : Type} [Fintype ι] (W K : Option ι → Option ι → ℝ) :=
  (∑ j : ι, W none (some j) * K none (some j)) +
    ∑ i : ι, ∑ j : ι, W (some i) (some j) * K (some i) (some j)

theorem right_le {ι : Type} [Fintype ι] {n : ℕ} (F : Fin n → CBlock ι)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) {t u : ℝ} (ht : 0 < t) :
    t * (∑ b, cBlockRealNonDirect (F b) K 1 t u) ≤
      rightSum (fun i j => ∑ b, cBlockAbsWeight (F b) i j)
        (fun i j => |K 1 t u i j|) := by
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (abs_cBlockRealNonDirect_le (F b) K (u := u) ht)) ht.le)).trans_eq ?_
  simp only [mul_inv_cancel_left₀ ht.ne',Finset.sum_add_distrib,rightSum,Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem gauss_rest_up {g a b c : ℕ} {t u : ℝ} (hg : StripAt g t)
    (ha : 0 < val a) (ht : val a < t) (ht' : t ≤ val b) (hu : val c ≤ u) :
    Up (rightSum E (absE t u)) (gaussRest g a b c) := by
  obtain ⟨l,r,hG,hl,hlt,htr⟩ := hg.valid
  simp only [rightSum,Fintype.sum_prod_type]
  have hp := ha.trans ht
  unfold gaussRest
  refine Up.add (Up.sum fun j => ?_) (Up.sum fun i => ?_)
  · have hy : 0 < rateE j := certificate.p_pos j
    have hb : Up (s6Pi32 (rateE j * t^2)) (mul (prefactor j) (cube b)) := by
      rw [s6Pi32_mul_sq hy hp, mul_comm]
      exact (pref_up j).mul (Up.three (show Up t b from ⟨hp.le,ht'⟩))
    have hl := (p_lo j).mul (Lo.two (show Lo t a from ht.le))
    refine ((contact_up j).mul (gauss_up hb hl hu)).restrict
      (Finset.sum_nonneg fun _ _ => entry_nonneg _ _ _ _) ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [e_symm none, mul_assoc]
    exact mul_le_mul_of_nonneg_left (single_le (mul_pos hy (pow_pos hp 2)) u (by omega))
      (e_up _ _).1
  · rw [Finset.sum_comm]
    apply Up.sum
    intro j
    have hx : 0 < rateE i := certificate.p_pos i
    have hy : 0 < rateE j * t^2 := mul_pos (certificate.p_pos j) (pow_pos hp 2)
    refine (((interaction_up i j hl hlt htr).weaken
      (of_decide_eq_true (each_lt (each_lt hG i.isLt) j.isLt))).mul (composite_up i j ha ht ht' hu)).restrict
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => entry_nonneg _ _ _ _) ?_
    simp only [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
    change E _ _ * |hermitePair6 (rateE i * 1^2) (rateE j*t^2) k.val l.val u| ≤ _
    rw [one_pow, mul_one, hermitePair6, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ (rateE j*t^2 / (rateE i + rateE j*t^2))^k.val *
        (rateE i / (rateE i + rateE j*t^2))^l.val)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (single_le (by positivity : 0 < rateE i * (rateE j*t^2) / (rateE i + rateE j*t^2))
        u (by omega : k.val+l.val ≤ 12)) (by positivity)) (e_up _ _).1).trans_eq ?_
    ring

theorem yuk_rest_up {a b c d : ℕ} {t u : ℝ} (ha : 0 < val a) (ht : val a < t)
    (ht' : t ≤ val b) (hu : val c ≤ u) (hu' : u ≤ val d) (hu0 : 0 < u) :
    Up (u * rightSum Y (absY t u)) (yukSingle a b c + mul d (yukRest a b c)) := by
  rw [rightSum,mul_add,Finset.mul_sum]
  unfold yukSingle yukRest
  have hd : Up u d := ⟨hu0.le,hu'⟩
  refine Up.add (Up.sum fun j => ?_) (hd.mul (Up.sum fun i => Up.sum fun j => ?_))
  · rw [mul_left_comm]
    refine (y_weight_up none (some j)).mul ?_
    have h0 : 0 < rateY j * t := mul_pos (certificate.y_pos j) (ha.trans ht)
    change Up (u * |PerdewSunSchurPSD.yukawaSingle (rateY j*t) u|) _
    rw [yukawaSingle_abs_eq h0 hu0,neg_mul,← mul_div_assoc,mul_comm u, mul_div_mul_right _ _ hu0.ne', mul_div_right_comm]
    exact (((y_up j).mul (show Up t b from ⟨(ha.trans ht).le,ht'⟩)).two.div pi4_lo pi4_pos).mul
      (((y_lo j).mul (show Lo t a from ht.le)).mul (show Lo u c from hu)).taper
  · refine (y_weight_up (some i) (some j)).mul ?_
    have hx : 0 < rateY i := certificate.y_pos i
    have hl := (y_lo j).mul (show Lo t a from ht.le)
    have hr := (y_up j).mul (show Up t b from ⟨(ha.trans ht).le,ht'⟩)
    have hs : 0 < val (y i + lowMul (y j) a) := by
      rw [val,Nat.cast_add,add_div]
      exact add_pos_of_pos_of_nonneg ((y_eq i).symm ▸ hx : 0 < val (y i)) (nn _)
    have hw := ((y_up i).two.mul hr.two).div (pi4_lo.mul ((y_lo i).add hl)) (four_mul_pos hs)
    have he := (((y_lo i).min hl).mul (show Lo u c from hu)).taper
    have hφ := phi_up (hw.mul he) ((sep_lo (y_eq i) hl hr).mul (show Lo u c from hu))
    change Up |PerdewSunSchurPSD.yukawaPair (rateY i * 1) (rateY j*t) u| _
    rw [mul_one,PerdewSunSchurPSD.yukawaPair,neg_mul,abs_of_nonneg hφ.1]
    exact hφ

theorem rest_le {g a b c d : ℕ} {t u : ℝ} (hg : StripAt g t) (ha : 0 < val a)
    (ht : val a < t) (ht' : t ≤ val b) (hu : val c ≤ u) (hu' : u ≤ val d) (hu0 : 0 < u) :
    t*u*complexNonDirectKernel certificate t u ≤ val (rest g a b c d) := by
  rw [complexNonDirectKernel,mul_comm t,mul_assoc,mul_add,mul_add]
  have h1 := mul_le_mul_of_nonneg_left (right_le certificate.E (hermiteEntry6 certificate.p)
    (u := u) (ha.trans ht)) hu0.le
  have h2 := mul_le_mul_of_nonneg_left (right_le certificate.Y (yukawaEntry6 certificate.y)
    (u := u) (ha.trans ht)) hu0.le
  exact (add_le_add h1 h2).trans (((show Up u d from ⟨hu0.le,hu'⟩).mul
    (gauss_rest_up hg ha ht ht' hu)).add (yuk_rest_up ha ht ht' hu hu' hu0)).2

end Stage7C.Dyad
