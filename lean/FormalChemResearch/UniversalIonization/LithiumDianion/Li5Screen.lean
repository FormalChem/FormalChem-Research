module

public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5Parameters

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.LithiumDianion

set_option maxHeartbeats 2000000

theorem li5Screen_formula (r : ℝ) : li5Screen r =
  (if r < 0 then 0 else
  if r < (3/25) then (0) + (-5/3) * (r - (0)) else
  if r < (27/100) then (-1/5) + (-431/150) * (r - (3/25)) else
  if r < (43/100) then (-631/1000) + (-87/20) * (r - (27/100)) else
  if r < (31/50) then (-1327/1000) + (-1249/190) * (r - (43/100)) else
  if r < (17/20) then (-322/125) + (-734/115) * (r - (31/50)) else
  if r < (28/25) then (-1011/250) + (-251/54) * (r - (17/20)) else
  if r < (29/20) then (-5299/1000) + (-538/165) * (r - (28/25)) else
  if r < (37/20) then (-51/8) + (-431/200) * (r - (29/20)) else
  if r < (47/20) then (-7237/1000) + (-153/125) * (r - (37/20)) else
  if r < (3) then (-7849/1000) + (-236/325) * (r - (47/20)) else
  if r < (4) then (-8321/1000) + (-183/500) * (r - (3)) else
  if r < (11/2) then (-8687/1000) + (-271/1500) * (r - (4)) else
  if r < (8) then (-4479/500) + (3/625) * (r - (11/2)) else
  if r < (12) then (-4473/500) + (333/4000) * (r - (8)) else
  if r < (20) then (-8613/1000) + (813/8000) * (r - (12)) else
  (-39/5)) := by
  unfold li5Screen li5ScreenValue
  push_cast
  rfl

theorem li5Screen_cast (r : ℚ) : (li5ScreenRat r : ℝ) = li5Screen r := by
  unfold li5ScreenRat li5Screen li5ScreenValue
  simp only [id_eq, apply_ite (fun q : ℚ => (q : ℝ)), Rat.cast_lt, Rat.cast_add,
    Rat.cast_mul, Rat.cast_sub]

theorem li5Screen_nonpos (r : ℝ) : li5Screen r ≤ 0 := by
  rw [li5Screen_formula]
  by_cases h0 : r < 0
  · rw [ite_eq_left h0]
  rw [ite_eq_right h0]
  by_cases h1 : r < 3/25
  · rw [ite_eq_left h1]
    linarith
  rw [ite_eq_right h1]
  by_cases h2 : r < 27/100
  · rw [ite_eq_left h2]
    linarith
  rw [ite_eq_right h2]
  by_cases h3 : r < 43/100
  · rw [ite_eq_left h3]
    linarith
  rw [ite_eq_right h3]
  by_cases h4 : r < 31/50
  · rw [ite_eq_left h4]
    linarith
  rw [ite_eq_right h4]
  by_cases h5 : r < 17/20
  · rw [ite_eq_left h5]
    linarith
  rw [ite_eq_right h5]
  by_cases h6 : r < 28/25
  · rw [ite_eq_left h6]
    linarith
  rw [ite_eq_right h6]
  by_cases h7 : r < 29/20
  · rw [ite_eq_left h7]
    linarith
  rw [ite_eq_right h7]
  by_cases h8 : r < 37/20
  · rw [ite_eq_left h8]
    linarith
  rw [ite_eq_right h8]
  by_cases h9 : r < 47/20
  · rw [ite_eq_left h9]
    linarith
  rw [ite_eq_right h9]
  by_cases h10 : r < 3
  · rw [ite_eq_left h10]
    linarith
  rw [ite_eq_right h10]
  by_cases h11 : r < 4
  · rw [ite_eq_left h11]
    linarith
  rw [ite_eq_right h11]
  by_cases h12 : r < 11/2
  · rw [ite_eq_left h12]
    linarith
  rw [ite_eq_right h12]
  by_cases h13 : r < 8
  · rw [ite_eq_left h13]
    linarith
  rw [ite_eq_right h13]
  by_cases h14 : r < 12
  · rw [ite_eq_left h14]
    linarith
  rw [ite_eq_right h14]
  by_cases h15 : r < 20
  · rw [ite_eq_left h15]
    linarith
  rw [ite_eq_right h15]
  norm_num

theorem li5Screen_tail (r : ℝ) (h : 20 ≤ r) : li5Screen r = -39/5 := by
  rw [li5Screen_formula]
  repeat' rw [ite_eq_right (by linarith)]

private theorem tail_linear (r : ℝ) (hr : 11/2 ≤ r) :
    li5Screen r = (if r < 8 then -4479/500 + 3/625*(r-11/2) else
      if r < 12 then -4473/500 + 333/4000*(r-8) else
      if r < 20 then -8613/1000 + 813/8000*(r-12) else -39/5) := by
  rw [li5Screen_formula]
  repeat' rw [ite_eq_right (by linarith)]

theorem li5Screen_tail_mono {a r : ℝ} (ha : 11/2 ≤ a) (hr : a ≤ r) :
    li5Screen a ≤ li5Screen r := by
  rw [tail_linear a ha, tail_linear r (ha.trans hr)]
  split_ifs <;> linarith

theorem li5_effective_angular : (61803/100000 : ℚ) * (61803/100000 + 1) ≤ 1 := by
  decide +kernel

end AtomicIonization.LithiumDianion
