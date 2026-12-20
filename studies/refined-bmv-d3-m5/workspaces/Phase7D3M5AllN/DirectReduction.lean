import DirectBridge

namespace RefinedBMV.Phase7H
noncomputable section

def CheckedRows (n : ℕ) : Prop :=
  ∀ q : Chart, Checked n q row113 ∧ Checked n q row122 ∧ Checked n q row131 ∧
    Checked n q row212 ∧ Checked n q row221 ∧ Checked n q row311

private theorem mul_val (i : Coord) (f : Format) (a b : Form) :
    (a*b).val f i = a.val f i * b.val f i := rfl

private theorem pow_val (i : Coord) (f : Format) (a : Form) (n : ℕ) :
    (a^n).val f i = a.val f i ^ n := rfl

private theorem sub_val (i : Coord) (f : Format) (a b : Form) :
    (a-b).val f i = a.val f i - b.val f i := rfl

private theorem covered (n : ℕ) (q : Chart) (i : Coord) (hx : 0 < i.x) (hy : 0 < i.y)
    (f : Format) (w : Weights)
    (h : On (fun u v z => Boundary (orderedScale f i (gapScales n q) q w u v z))) :
    q.Valid n ((i.x+1)^5) ((i.y+1)^5) ((i.y+1)^n)
      (fun a b c => Boundary (w.scale a b c)) := by
  intro u v z hu hv hz
  have hx' : 0 < i.x+i.y := by positivity
  cases q
  case c102 =>
    have e := h (u/i.x) (v/(i.x+i.y)) (z/(i.x+i.y)) (by positivity) (by positivity) (by positivity)
    simp only [orderedScale, gapScales, scales, atOrder, Chart.atGaps,
      pow_val, mul_val, sub_val, rootsX, rootsY, Form.val, Nat.cast_one] at e ⊢
    simp only [mul_assoc, mul_div_cancel₀ _ hx.ne', mul_div_cancel₀ _ hx'.ne'] at e ⊢
    exact e
  all_goals
    simpa only [orderedScale, gapScales, scales, atOrder, Chart.atGaps,
      pow_val, mul_val, sub_val, rootsX, rootsY, Form.val, Nat.cast_one, one_mul]
      using h u v z hu hv hz

theorem strictRows_of_checked {n : ℕ} (hn : 1 ≤ n) (hc : CheckedRows n) : StrictRows n := by
  apply strictRows_of_exp
  intro t u ht hu
  let i : Coord := ⟨Real.exp t-1,Real.exp u-1⟩
  have hx : 0 < i.x := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have hy : 0 < i.y := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  have hi : i.Valid := ⟨hx.le,hy.le⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have hb : 1 < (i.x+1)^5 := one_lt_pow₀ (by linarith) (by decide)
  have hd : 1 < (i.y+1)^5 := one_lt_pow₀ (by linarith) (by decide)
  let f : Format := ⟨1,1,1⟩
  have h : ChartRows n ((i.x+1)^5) ((i.y+1)^5) ((i.y+1)^n) ((finiteWeights n).val f i) := by
    intro q
    apply covered n q i hx hy
    intro a b c ha hb' hc'
    obtain ⟨e1,e2,e3,e4,e5,e6⟩ := hc q
    exact ⟨e1 i hi f a b c ha hb' hc', e2 i hi f a b c ha hb' hc',
           e3 i hi f a b c ha hb' hc', e4 i hi f a b c ha hb' hc',
           e5 i hi f a b c ha hb' hc', e6 i hi f a b c ha hb' hc'⟩
  have hr := rows_of_charts hn' hb hd (by positivity) h
  have e (x : ℝ) : Real.exp (5*x) = Real.exp x ^ 5 := by simpa using Real.exp_nat_mul x 5
  rw [finiteWeights_val _ _ hi, show i.x+1 = Real.exp t from sub_add_cancel _ _,
    show i.y+1 = Real.exp u from sub_add_cancel _ _, ← e, ← e] at hr
  apply rows_of_mul _ hr
  rw [card_compositions n 5 (by decide)]
  exact_mod_cast Nat.choose_pos (by omega)

theorem conjectureE_of_checked {n : ℕ} (hn : 1 ≤ n) (h : CheckedRows n) :
    RefinedBMV.ConjectureE 3 n 5 := conjectureE_of_strictRows (strictRows_of_checked hn h)

end
end RefinedBMV.Phase7H
