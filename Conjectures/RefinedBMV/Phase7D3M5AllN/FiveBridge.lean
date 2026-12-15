import DirectBridge
import FiveCore

namespace RefinedBMV.Phase7H
noncomputable section
set_option maxHeartbeats 1200000

theorem fiveForm_val (f : Format) (i : Coord) (m : ℕ) (a b c d e : Form) :
    (fiveForm m a b c d e).val f i = ((compositions (5*m) 5).card : ℝ) *
      deltaKernel (5*m) 5 ![a.val f i,b.val f i,c.val f i,d.val f i,e.val f i] := by
  have h' : (complete [a,b,c,d,e] (5*m)).val f i =
      homog (5*m) ![a.val f i,b.val f i,c.val f i,d.val f i,e.val f i] := by
    have hh := complete_val f i ![a,b,c,d,e] (5*m)
    simp only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at hh
    rw [hh]
    congr 1
    funext j
    fin_cases j <;> rfl
  have hc' : (5*m+4).choose 4 = (compositions (5*m) 5).card :=
    (card_compositions (5*m) 5 (by decide)).symm
  have hc : ((compositions (5*m) 5).card : ℝ) ≠ 0 := by
    rw [← hc']; exact_mod_cast Nat.choose_ne_zero (by omega)
  rw [fiveForm, chooseCoeff_eq, Form.val, h', Form.val, Form.val, hc', deltaKernel,
    show (((5*m:ℕ):ℝ) / (5:ℕ)) = m by push_cast; ring, Real.rpow_natCast,
    Fin.prod_univ_five]
  change _ + -(_ * (a.val f i * b.val f i * c.val f i * d.val f i * e.val f i)^m) = _
  rw [mul_sub, kappaKernel, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  rfl

theorem fiveWeights_val (f : Format) (i : Coord) (m : ℕ) :
    (fiveWeights m rootsX rootsY).val f i =
      (slots (5*m) (spectrum (i.x+1) (i.y+1))).mul ((compositions (5*m) 5).card : ℝ) := by
  have he : (rootsX * rootsY).val f i = (i.x+1)*(i.y+1) := by
    change rootsX.val f i * rootsY.val f i = _
    simp [rootsX, rootsY, Form.val]
  simp only [fiveWeights, Payload.val, fiveForm_val]
  simp only [he]
  simp only [rootsX, Form.val, Nat.cast_one]
  rfl

def FiveChecked (m : ℕ) (q : Chart) (r : Weights → ℝ) : Prop :=
  ∀ i : Coord, i.Valid → ∀ f : Format, On (fun s v w =>
    0 ≤ r (orderedScale f i (fiveScales m rootsX rootsY q) q
      ((fiveWeights m rootsX rootsY).val f i) s v w))

theorem five_sound {m : ℕ} {q : Chart} {r : Weights → ℝ} {g : Payload → Form × Form × Form → Grid}
    (ev : ∀ f i W d s v u, quintic f i (g W d) s v u =
      r (orderedScale f i d q (W.val f i) s v u))
    (h : AcceptFive m q g) : FiveChecked m q r := by
  obtain ⟨f,p,h⟩ := h
  intro i hi a s v u hs hv hu
  have he := slot_sound f i hi _ _ h s v u hs hv hu
  rw [ev] at he
  have eq : ∀ z : Form, z.val f i = z.val a i := by
    intro z
    induction z <;> simp [Form.val, *]
  simpa only [orderedScale, Payload.val, eq] using he

private theorem mul_val (i : Coord) (f : Format) (a b : Form) :
    (a*b).val f i = a.val f i * b.val f i := rfl

private theorem pow_val (i : Coord) (f : Format) (a : Form) (n : ℕ) :
    (a^n).val f i = a.val f i ^ n := rfl

private theorem sub_val (i : Coord) (f : Format) (a b : Form) :
    (a-b).val f i = a.val f i - b.val f i := rfl

private theorem covered (n : ℕ) (q : Chart) (i : Coord) (hx : 0 < i.x) (hy : 0 < i.y)
    (f : Format) (w : Weights)
    (h : On (fun u v z => Boundary (orderedScale f i (fiveScales n rootsX rootsY q) q w u v z))) :
    q.Valid (5*n : ℕ) (i.x+1) (i.y+1) ((i.y+1)^n)
      (fun a b c => Boundary (w.scale a b c)) := by
  intro u v z hu hv hz
  have hx' : 0 < i.x+i.y := by positivity
  cases q
  case c102 =>
    have e := h (u/i.x) (v/(i.x+i.y)) (z/(i.x+i.y)) (by positivity) (by positivity) (by positivity)
    simp only [orderedScale, fiveScales, atOrder, Chart.atGaps,
      pow_val, mul_val, sub_val, rootsX, rootsY, Form.val, Nat.cast_one] at e ⊢
    simp only [mul_assoc, mul_div_cancel₀ _ hx.ne', mul_div_cancel₀ _ hx'.ne'] at e ⊢
    exact e
  all_goals
    simpa only [orderedScale, fiveScales, atOrder, Chart.atGaps,
      pow_val, mul_val, sub_val, rootsX, rootsY, Form.val, Nat.cast_one, one_mul, Nat.cast_mul, Nat.cast_ofNat]
      using h u v z hu hv hz

def FiveRows (m : ℕ) :=
  ∀ q : Chart, FiveChecked m q row113 ∧ FiveChecked m q row122 ∧ FiveChecked m q row131 ∧
    FiveChecked m q row212 ∧ FiveChecked m q row221 ∧ FiveChecked m q row311

theorem strictRows_five {m : ℕ} (hm : 1 ≤ m) (hc : FiveRows m) : StrictRows (5*m) := by
  apply strictRows_of_exp
  intro t u ht hu
  let i : Coord := ⟨Real.exp (5*t)-1,Real.exp (5*u)-1⟩
  have hx : 0 < i.x := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hy : 0 < i.y := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hi : i.Valid := ⟨hx.le,hy.le⟩
  have hn' : (0:ℝ) < (↑(5*m:ℕ)) := by exact_mod_cast (show 0 < 5*m by omega)
  have hb : 1 < i.x+1 := by linarith
  have hd : 1 < i.y+1 := by linarith
  let f : Format := ⟨1,1,1⟩
  have h : ChartRows (5*m:ℕ) (i.x+1) (i.y+1) ((i.y+1)^m)
      ((fiveWeights m rootsX rootsY).val f i) := by
    intro q
    apply covered m q i hx hy
    intro a b c ha hb' hc'
    obtain ⟨e1,e2,e3,e4,e5,e6⟩ := hc q
    exact ⟨e1 i hi f a b c ha hb' hc', e2 i hi f a b c ha hb' hc',
           e3 i hi f a b c ha hb' hc', e4 i hi f a b c ha hb' hc',
           e5 i hi f a b c ha hb' hc', e6 i hi f a b c ha hb' hc'⟩
  have hr := rows_of_charts hn' hb hd (by positivity) h
  rw [fiveWeights_val, show i.x+1 = Real.exp (5*t) from sub_add_cancel _ _,
    show i.y+1 = Real.exp (5*u) from sub_add_cancel _ _] at hr
  apply rows_of_mul _ hr
  rw [card_compositions _ _ (by decide)]
  exact_mod_cast Nat.choose_pos (by omega)

end
end RefinedBMV.Phase7H
