import Stage7CClosure.RefinedSum
import Stage7CClosure.InteriorInterval

noncomputable section
namespace Stage7C.Dyad
open PerdewSunSchurPSD PerdewSunSchurPSD6
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1024

theorem diff_le {x y : ℕ} {a b : ℝ} (hx : Lo a x) (hy : Up b y) :
    val (x-y) ≤ |a-b| := by
  rcases le_total y x with h | h
  · refine le_trans ?_ (le_abs_self _)
    rw [val,Nat.cast_sub h,sub_div]
    exact sub_le_sub hx hy.2
  · rw [Nat.sub_eq_zero_of_le h,val,Nat.cast_zero,zero_div]
    exact abs_nonneg _

theorem sep_lo {x l r : ℕ} {a b : ℝ} (hx : val x = a) (hl : Lo b l) (hr : Up b r) :
    Lo |b-a| (separation x l r) := by
  unfold Lo separation
  rw [val,Nat.cast_max,← max_div_div_right dpos.le]
  exact max_le ((diff_le hx.le hr).trans_eq (abs_sub_comm _ _))
    (diff_le hl (hx ▸ exact_up x))

theorem phi_up {v w : ℝ} {n k : ℕ} (hv : Up v n) (hw : Lo w k) :
    Up (v * yukawaPhi w) (div n (max D k)) := by
  have hz : 0 < val (max D k) :=
    div_pos (lt_of_lt_of_le dpos (Nat.cast_le.mpr (le_max_left _ _))) dpos
  have hlo : Lo (max 1 w) (max D k) := by
    rw [Lo,val,Nat.cast_max,← max_div_div_right dpos.le,div_self dpos.ne']
    exact max_le_max le_rfl hw
  refine (hv.div hlo hz).restrict (mul_nonneg hv.1 (yukawaPhi_pos _).le) ?_
  rw [← mul_one_div]
  apply mul_le_mul_of_nonneg_left _ hv.1
  rcases le_total w 1 with h | h
  · rw [max_eq_left h, div_one]
    exact yukawaPhi_le_one hw.nonneg
  · have hp := zero_lt_one.trans_le h
    rw [max_eq_right h,yukawaPhi_of_ne_zero hp.ne']
    exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) hp.le

theorem four_mul_pos {x : ℕ} (h : 0 < val x) : 0 < val (lowMul (4*piLo) x) := by
  have hl : D ≤ 4*piLo := by decide +kernel
  have hp : 0 < x := Nat.cast_pos.mp ((div_pos_iff_of_pos_right dpos).mp h)
  have hd : 0 < D := Nat.cast_pos.mp dpos
  have hx : D ≤ 4*piLo*x := hl.trans (Nat.le_mul_of_pos_right _ hp)
  exact div_pos (Nat.cast_pos.mpr (Nat.div_pos hx hd)) dpos

theorem yukawa_up {a b c : ℕ} {t u : ℝ} (ha : 0 < val a) (ht : val a < t)
    (ht' : t ≤ val b) (hc : 0 < val c) (hu : val c ≤ u) :
    Up (∑ d, ∑ i, ∑ j, cBlockAbsWeight (certificate.Y d) i j * absY t u i j)
      (yukCost a b c) := by
  have hh := pi4_lo.mul (exact_lo c)
  have hp := four_mul_pos hc
  have h0 := yukawaEntry6_abs_le_pos (cs := certificate) ha ht ht' hc hu
  refine yuk_up _ (by change |(0:ℝ)| = 0; rw [abs_zero]) ?_ ?_ ?_
  · intro i
    refine Up.restrict ?_ (abs_nonneg _) (h0 (some i) none)
    erw [s6YukPos_some_none, neg_mul]
    exact ((y_up i).two.div hh hp).mul ((y_lo i).mul (exact_lo c)).taper
  · intro j
    refine Up.restrict ?_ (abs_nonneg _) (h0 none (some j))
    erw [s6YukPos_none_some, neg_mul]
    exact (((y_up j).mul (exact_up b)).two.div hh hp).mul
      (((y_lo j).mul (exact_lo a)).mul (exact_lo c)).taper
  · intro i j
    have hx : 0 < rateY i := certificate.y_pos i
    have hl := (y_lo j).mul (show Lo t a from ht.le)
    have hr := (y_up j).mul (show Up t b from ⟨(ha.trans ht).le,ht'⟩)
    have hs : 0 < val (y i + lowMul (y j) a) := by
      rw [val,Nat.cast_add,add_div]
      exact add_pos_of_pos_of_nonneg ((y_eq i).symm ▸ hx : 0 < val (y i)) (nn _)
    have hw := ((y_up i).two.mul hr.two).div (pi4_lo.mul ((y_lo i).add hl)) (four_mul_pos hs)
    have he := (((y_lo i).min hl).mul (show Lo u c from hu)).taper
    have hφ := phi_up (hw.mul he) ((sep_lo (y_eq i) hl hr).mul (show Lo u c from hu))
    change Up |yukawaPair (rateY i * 1) (rateY j*t) u| _
    rw [mul_one,yukawaPair,neg_mul,abs_of_nonneg hφ.1]
    exact hφ

end Stage7C.Dyad
