import Direct
import Spectrum

namespace RefinedBMV.Phase7H
set_option maxHeartbeats 3000000


private theorem h_nil {m : ℕ} (u : Fin m → ℝ) : homog 0 u = 1 := by
  have e : compositions 0 m = {0} := by
    ext c
    rw [mem_compositions, Finset.mem_singleton]
    constructor
    · intro h
      funext j
      have := Finset.single_le_sum (f := c) (fun k _ => Nat.zero_le (c k)) (Finset.mem_univ j)
      exact Nat.eq_zero_of_le_zero (h ▸ this)
    · rintro rfl; simp
  simp [homog, e]

theorem complete_val (f : Format) (i : Coord) {m : ℕ} (v : Fin m → Form) (n : ℕ) :
    (complete (List.ofFn v) n).val f i = homog n (fun j => (v j).val f i) := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simp [complete, Form.val, h_nil]
    | succ n =>
      have e : compositions (n+1) 0 = ∅ := by ext; simp
      simp [complete, Form.val, homog, e]
  | succ m ih =>
    rw [List.ofFn_succ, complete]
    induction n with
    | zero => simp [convolve, Form.val, h_nil]
    | succ n jh =>
      rw [convolve, Form.val, Form.val, jh, ih, homog_split n _ 0]
      simp [Function.comp_def]

theorem chooseCoeff_eq (n k : ℕ) : chooseCoeff n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => rw [chooseCoeff, ih, ih, Nat.choose]

theorem kernel_val (f : Format) (i : Coord) (n : ℕ) (a b c d e : Form)
    (ha : 0 ≤ a.val f i) (hb : 0 ≤ b.val f i) (hc : 0 ≤ c.val f i)
    (hd : 0 ≤ d.val f i) (he : 0 ≤ e.val f i) :
    (kernelForm n a b c d e).val f i = ((compositions n 5).card : ℝ) *
      deltaKernel n 5 ![(a.val f i)^5, (b.val f i)^5, (c.val f i)^5, (d.val f i)^5, (e.val f i)^5] := by
  have hh := complete_val f i ![a^5,b^5,c^5,d^5,e^5] n
  have h' : (complete [a^5,b^5,c^5,d^5,e^5] n).val f i =
      homog n ![(a.val f i)^5,(b.val f i)^5,(c.val f i)^5,(d.val f i)^5,(e.val f i)^5] := by
    simp only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at hh
    rw [hh]
    congr 1
    funext j
    fin_cases j <;> rfl
  have hs := scaled_kernel n _ _ _ _ _ ha hb hc hd he
  rw [← choose4] at hs
  have hc' : (n+4).choose 4 = (compositions n 5).card :=
    (card_compositions n 5 (by decide)).symm
  rw [kernelForm, chooseCoeff_eq, Form.val, h', Form.val, Form.val, hc']
  change _ + -(_ * (a.val f i * b.val f i * c.val f i * d.val f i * e.val f i)^n) = _
  linarith only [hs]

theorem finiteWeights_val (f : Format) (i : Coord) (hi : i.Valid) (n : ℕ) :
    (finiteWeights n).val f i =
      (slots n (spectrum ((i.x+1)^5) ((i.y+1)^5))).mul ((compositions n 5).card : ℝ) := by
  have hr : 0 ≤ rootsX.val f i := by simpa [rootsX, Form.val] using add_nonneg hi.1 zero_le_one
  have hs : 0 ≤ rootsY.val f i := by simpa [rootsY, Form.val] using add_nonneg hi.2 zero_le_one
  have ht : 0 ≤ (rootsX * rootsY).val f i := mul_nonneg hr hs
  have ho : 0 ≤ (Form.lit 1).val f i := by simp [Form.val]
  have he : (rootsX * rootsY).val f i = (i.x+1)*(i.y+1) := by
    change rootsX.val f i * rootsY.val f i = _
    simp [rootsX, rootsY, Form.val]
  simp only [finiteWeights, directWeights, Payload.val, kernel_val f i n _ _ _ _ _ hr ht ht ht ht,
    kernel_val f i n _ _ _ _ _ hr hr ht ht ht,
    kernel_val f i n _ _ _ _ _ hr hr hr ht ht,
    kernel_val f i n _ _ _ _ _ hr hr hr hr ht,
    kernel_val f i n _ _ _ _ _ ho ht ht ht ht,
    kernel_val f i n _ _ _ _ _ ho hr ht ht ht,
    kernel_val f i n _ _ _ _ _ ho hr hr ht ht,
    kernel_val f i n _ _ _ _ _ ho hr hr hr ht,
    kernel_val f i n _ _ _ _ _ ho hr hr hr hr,
    kernel_val f i n _ _ _ _ _ ho ho ht ht ht,
    kernel_val f i n _ _ _ _ _ ho ho hr ht ht,
    kernel_val f i n _ _ _ _ _ ho ho hr hr ht,
    kernel_val f i n _ _ _ _ _ ho ho hr hr hr,
    kernel_val f i n _ _ _ _ _ ho ho ho ht ht,
    kernel_val f i n _ _ _ _ _ ho ho ho hr ht,
    kernel_val f i n _ _ _ _ _ ho ho ho hr hr,
    kernel_val f i n _ _ _ _ _ ho ho ho ho ht,
    kernel_val f i n _ _ _ _ _ ho ho ho ho hr]
  simp only [he,
    mul_pow]
  simp only [rootsX, Form.val, Nat.cast_one, one_pow]
  rfl

end RefinedBMV.Phase7H
