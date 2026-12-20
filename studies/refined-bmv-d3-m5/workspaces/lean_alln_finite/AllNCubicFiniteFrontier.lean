import BandedSound
import FiniteBand19High
import FiniteBand20High
import FiniteDegree1
import FiniteDegree2
import FiniteDegree3
import FiniteDegree4
import FiniteDegree5
import FiniteDegree6
import FiniteDegree7
import FiniteDegree8
import FiniteDegree9
import FiniteDegree10
import FiniteDegree11
import FiniteDegree12
import FiniteDegree13
import FiniteDegree14
import FiniteDegree15
import FiniteDegree16
import FiniteDegree17
import FiniteDegree18
import FiniteDegree19
import FiniteDegree20
import FiniteDegree21
import FiniteDegree24
import FiniteDegree27
import FiniteDegree30
import FiniteDegree33
import FiniteDegree36
import FiniteDegree39
import FiniteDegree42

set_option autoImplicit false

namespace RefinedBMV.AllNCubicFinite

private theorem all_three (n d : ℕ) (hn : 1 ≤ n) (hd : MixedDerivNonpos n) :
    ConjectureE d n 3 ∧ ConjectureL d n 3 ∧ ConjectureL d 3 n := by
  have hr := rect_nonneg_of_deriv_nonpos n hd
  exact ⟨conjectureE_allDim_m3_of_rect_nonneg n hn hr d,
    conjectureL_allDim_m3_of_rect_nonneg n hn hr d,
    conjectureL_allDim_3_n_of_rect_nonneg n hn hr d⟩

private theorem mixed_le_21 (n : ℕ) (hn : 1 ≤ n) (h21 : n ≤ 21) : MixedDerivNonpos n := by
  interval_cases n
  · exact mixed_of_checks 1 (by decide +kernel) factors_1 square_1
  · exact mixed_of_checks 2 (by decide +kernel) factors_2 square_2
  · exact mixed_of_checks 3 (by decide +kernel) factors_3 square_3
  · exact mixed_of_checks 4 (by decide +kernel) factors_4 square_4
  · exact mixed_of_checks 5 (by decide +kernel) factors_5 square_5
  · exact mixed_of_checks 6 (by decide +kernel) factors_6 square_6
  · exact mixed_of_checks 7 (by decide +kernel) factors_7 square_7
  · exact mixed_of_checks 8 (by decide +kernel) factors_8 square_8
  · exact mixed_of_checks 9 (by decide +kernel) factors_9 square_9
  · exact mixed_of_checks 10 (by decide +kernel) factors_10 square_10
  · exact mixed_of_checks 11 (by decide +kernel) factors_11 square_11
  · exact mixed_of_checks 12 (by decide +kernel) factors_12 square_12
  · exact mixed_of_checks 13 (by decide +kernel) factors_13 square_13
  · exact mixed_of_checks 14 (by decide +kernel) factors_14 square_14
  · exact mixed_of_checks 15 (by decide +kernel) factors_15 square_15
  · exact mixed_of_checks 16 (by decide +kernel) factors_16 square_16
  · exact mixed_of_checks 17 (by decide +kernel) factors_17 square_17
  · exact mixed_of_checks 18 (by decide +kernel) factors_18 square_18
  · exact mixed_of_checks 19 (by decide +kernel) factors_19
      (square_sign_of_bands 19 square_valid_19 lower_band_19 upper_band_19)
  · exact mixed_of_checks 20 (by decide +kernel) factors_20
      (square_sign_of_bands 20 square_valid_20 lower_band_20 upper_band_20)
  · exact mixed_of_checks 21 (by decide +kernel) factors_21 square_21

theorem conjectureE_allDim_m3_le_21 (n d : ℕ) (hn : 1 ≤ n) (h21 : n ≤ 21) :
    ConjectureE d n 3 :=
  (all_three n d hn (mixed_le_21 n hn h21)).1

theorem conjectureL_allDim_m3_le_21 (n d : ℕ) (hn : 1 ≤ n) (h21 : n ≤ 21) :
    ConjectureL d n 3 :=
  (all_three n d hn (mixed_le_21 n hn h21)).2.1

theorem conjectureL_allDim_3_n_le_21 (n d : ℕ) (hn : 1 ≤ n) (h21 : n ≤ 21) :
    ConjectureL d 3 n :=
  (all_three n d hn (mixed_le_21 n hn h21)).2.2

theorem conjectureE_allDim_14_3 (d : ℕ) : ConjectureE d 14 3 :=
  conjectureE_allDim_m3_le_21 14 d (by decide +kernel) (by decide +kernel)

theorem conjectureL_allDim_14_3 (d : ℕ) : ConjectureL d 14 3 :=
  conjectureL_allDim_m3_le_21 14 d (by decide +kernel) (by decide +kernel)

theorem conjectureL_allDim_3_14 (d : ℕ) : ConjectureL d 3 14 :=
  conjectureL_allDim_3_n_le_21 14 d (by decide +kernel) (by decide +kernel)

theorem conjectureE_allDim_16_3 (d : ℕ) : ConjectureE d 16 3 :=
  conjectureE_allDim_m3_le_21 16 d (by decide +kernel) (by decide +kernel)

theorem conjectureL_allDim_16_3 (d : ℕ) : ConjectureL d 16 3 :=
  conjectureL_allDim_m3_le_21 16 d (by decide +kernel) (by decide +kernel)

theorem conjectureL_allDim_3_16 (d : ℕ) : ConjectureL d 3 16 :=
  conjectureL_allDim_3_n_le_21 16 d (by decide +kernel) (by decide +kernel)

theorem conjectureE_allDim_17_3 (d : ℕ) : ConjectureE d 17 3 :=
  conjectureE_allDim_m3_le_21 17 d (by decide +kernel) (by decide +kernel)

theorem conjectureL_allDim_17_3 (d : ℕ) : ConjectureL d 17 3 :=
  conjectureL_allDim_m3_le_21 17 d (by decide +kernel) (by decide +kernel)

theorem conjectureL_allDim_3_17 (d : ℕ) : ConjectureL d 3 17 :=
  conjectureL_allDim_3_n_le_21 17 d (by decide +kernel) (by decide +kernel)

theorem conjectureE_allDim_19_3 (d : ℕ) : ConjectureE d 19 3 :=
  conjectureE_allDim_m3_le_21 19 d (by decide +kernel) (by decide +kernel)

theorem conjectureL_allDim_19_3 (d : ℕ) : ConjectureL d 19 3 :=
  conjectureL_allDim_m3_le_21 19 d (by decide +kernel) (by decide +kernel)

theorem conjectureL_allDim_3_19 (d : ℕ) : ConjectureL d 3 19 :=
  conjectureL_allDim_3_n_le_21 19 d (by decide +kernel) (by decide +kernel)

theorem conjectureE_allDim_20_3 (d : ℕ) : ConjectureE d 20 3 :=
  conjectureE_allDim_m3_le_21 20 d (by decide +kernel) (by decide +kernel)

theorem conjectureL_allDim_20_3 (d : ℕ) : ConjectureL d 20 3 :=
  conjectureL_allDim_m3_le_21 20 d (by decide +kernel) (by decide +kernel)

theorem conjectureL_allDim_3_20 (d : ℕ) : ConjectureL d 3 20 :=
  conjectureL_allDim_3_n_le_21 20 d (by decide +kernel) (by decide +kernel)

theorem conjectureE_allDim_21_3 (d : ℕ) : ConjectureE d 21 3 :=
  conjectureE_allDim_m3_le_21 21 d (by decide +kernel) (by decide +kernel)

theorem conjectureL_allDim_21_3 (d : ℕ) : ConjectureL d 21 3 :=
  conjectureL_allDim_m3_le_21 21 d (by decide +kernel) (by decide +kernel)

theorem conjectureL_allDim_3_21 (d : ℕ) : ConjectureL d 3 21 :=
  conjectureL_allDim_3_n_le_21 21 d (by decide +kernel) (by decide +kernel)

private theorem all_three_24 (d : ℕ) :
    ConjectureE d 24 3 ∧ ConjectureL d 24 3 ∧ ConjectureL d 3 24 :=
  all_three 24 d (by decide +kernel) (mixed_of_checks 24 (by decide +kernel) factors_24 square_24)

theorem conjectureE_allDim_24_3 (d : ℕ) : ConjectureE d 24 3 :=
  (all_three_24 d).1

theorem conjectureL_allDim_24_3 (d : ℕ) : ConjectureL d 24 3 :=
  (all_three_24 d).2.1

theorem conjectureL_allDim_3_24 (d : ℕ) : ConjectureL d 3 24 :=
  (all_three_24 d).2.2

private theorem all_three_27 (d : ℕ) :
    ConjectureE d 27 3 ∧ ConjectureL d 27 3 ∧ ConjectureL d 3 27 :=
  all_three 27 d (by decide +kernel) (mixed_of_checks 27 (by decide +kernel) factors_27 square_27)

theorem conjectureE_allDim_27_3 (d : ℕ) : ConjectureE d 27 3 :=
  (all_three_27 d).1

theorem conjectureL_allDim_27_3 (d : ℕ) : ConjectureL d 27 3 :=
  (all_three_27 d).2.1

theorem conjectureL_allDim_3_27 (d : ℕ) : ConjectureL d 3 27 :=
  (all_three_27 d).2.2

private theorem all_three_30 (d : ℕ) :
    ConjectureE d 30 3 ∧ ConjectureL d 30 3 ∧ ConjectureL d 3 30 :=
  all_three 30 d (by decide +kernel) (mixed_of_checks 30 (by decide +kernel) factors_30 square_30)

theorem conjectureE_allDim_30_3 (d : ℕ) : ConjectureE d 30 3 :=
  (all_three_30 d).1

theorem conjectureL_allDim_30_3 (d : ℕ) : ConjectureL d 30 3 :=
  (all_three_30 d).2.1

theorem conjectureL_allDim_3_30 (d : ℕ) : ConjectureL d 3 30 :=
  (all_three_30 d).2.2

private theorem all_three_33 (d : ℕ) :
    ConjectureE d 33 3 ∧ ConjectureL d 33 3 ∧ ConjectureL d 3 33 :=
  all_three 33 d (by decide +kernel) (mixed_of_checks 33 (by decide +kernel) factors_33 square_33)

theorem conjectureE_allDim_33_3 (d : ℕ) : ConjectureE d 33 3 :=
  (all_three_33 d).1

theorem conjectureL_allDim_33_3 (d : ℕ) : ConjectureL d 33 3 :=
  (all_three_33 d).2.1

theorem conjectureL_allDim_3_33 (d : ℕ) : ConjectureL d 3 33 :=
  (all_three_33 d).2.2

private theorem all_three_36 (d : ℕ) :
    ConjectureE d 36 3 ∧ ConjectureL d 36 3 ∧ ConjectureL d 3 36 :=
  all_three 36 d (by decide +kernel) (mixed_of_checks 36 (by decide +kernel) factors_36 square_36)

theorem conjectureE_allDim_36_3 (d : ℕ) : ConjectureE d 36 3 :=
  (all_three_36 d).1

theorem conjectureL_allDim_36_3 (d : ℕ) : ConjectureL d 36 3 :=
  (all_three_36 d).2.1

theorem conjectureL_allDim_3_36 (d : ℕ) : ConjectureL d 3 36 :=
  (all_three_36 d).2.2

private theorem all_three_39 (d : ℕ) :
    ConjectureE d 39 3 ∧ ConjectureL d 39 3 ∧ ConjectureL d 3 39 :=
  all_three 39 d (by decide +kernel) (mixed_of_checks 39 (by decide +kernel) factors_39 square_39)

theorem conjectureE_allDim_39_3 (d : ℕ) : ConjectureE d 39 3 :=
  (all_three_39 d).1

theorem conjectureL_allDim_39_3 (d : ℕ) : ConjectureL d 39 3 :=
  (all_three_39 d).2.1

theorem conjectureL_allDim_3_39 (d : ℕ) : ConjectureL d 3 39 :=
  (all_three_39 d).2.2

private theorem all_three_42 (d : ℕ) :
    ConjectureE d 42 3 ∧ ConjectureL d 42 3 ∧ ConjectureL d 3 42 :=
  all_three 42 d (by decide +kernel) (mixed_of_checks 42 (by decide +kernel) factors_42 square_42)

theorem conjectureE_allDim_42_3 (d : ℕ) : ConjectureE d 42 3 :=
  (all_three_42 d).1

theorem conjectureL_allDim_42_3 (d : ℕ) : ConjectureL d 42 3 :=
  (all_three_42 d).2.1

theorem conjectureL_allDim_3_42 (d : ℕ) : ConjectureL d 3 42 :=
  (all_three_42 d).2.2

theorem conjectures_allDim_of_three_dvd_le_42 (n d : ℕ) (hn : 1 ≤ n)
    (h42 : n ≤ 42) (hdiv : 3 ∣ n) :
    ConjectureE d n 3 ∧ ConjectureL d n 3 ∧ ConjectureL d 3 n := by
  by_cases small : n ≤ 21
  · exact all_three n d hn (mixed_le_21 n hn small)
  · obtain ⟨k,rfl⟩ := hdiv
    have lower : 8 ≤ k := by omega
    have upper : k ≤ 14 := by omega
    interval_cases k
    · exact all_three_24 d
    · exact all_three_27 d
    · exact all_three_30 d
    · exact all_three_33 d
    · exact all_three_36 d
    · exact all_three_39 d
    · exact all_three_42 d

end RefinedBMV.AllNCubicFinite
