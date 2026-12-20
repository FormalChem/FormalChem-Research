import EnvelopeRows

namespace RefinedBMV.Phase7H.Envelope
noncomputable section
set_option maxHeartbeats 1800000

def Checked (n h : ℕ) (q : Chart) (r : Weights → ℝ) : Prop :=
  ∀ i : Coord, 0 < i.x → 0 < i.y → ∀ f : Format, ∀ s v w : ℝ, 0 ≤ s → 0 ≤ v → 0 ≤ w →
    let j := delta i
    let t := corrected n f i
    let z := Phase7H.atOrder q
      ((scales n h 1 q).1.val f j) ((scales n h 1 q).2.1.val f j) ((scales n h 1 q).2.2.val f j) s v w
    0 ≤ r (t.scale z.1 z.2.1 z.2.2)

theorem sound {n h k : ℕ} (hn : 25 ≤ n) {q : Chart} {r : Weights → ℝ}
    {g : Payload → Form × Form × Form → Grid}
    (ev : ∀ f i W d s v u, quintic f i (g W d) s v u =
      r (orderedScale f i d q (W.val f i) s v u))
    (mono : ∀ {p t : Weights}, Related k p t → r p ≤ r t)
    (cert : Accept n h k q g) : Checked n h q r := by
  obtain ⟨l,f,p,hl,hp⟩ := cert
  intro i hx hy a s v w hs hv hw
  let j := delta i
  have hjx : 0 < j.x := sub_pos.mpr (one_lt_pow₀ (by linarith : 1 < i.x+1) (by decide))
  have hjy : 0 < j.y := sub_pos.mpr (one_lt_pow₀ (by linarith : 1 < i.y+1) (by decide))
  have hj : j.Valid := ⟨hjx.le,hjy.le⟩
  have he (b : Form) : b.val f j = b.val a j := by
    induction b <;> simp [Form.val, *]
  have hL : 0 < (l : ℝ) := by exact_mod_cast hl
  have hb : 0 ≤ r (orderedScale a j (scales n h 1 q) q ((weights n k).val a j) s v w) := by
    cases q
    case c102 =>
      have hh := slot_sound f j hj _ _ hp s (v/l) w hs (by positivity) hw
      rw [ev] at hh
      simpa only [orderedScale, Payload.val, atOrder, scales, he, val_mul, Form.val, Nat.cast_one,
        mul_assoc, mul_div_cancel₀ _ hL.ne', one_mul] using hh
    all_goals
      have hh := slot_sound f j hj _ _ hp s v w hs hv hw
      rw [ev] at hh
      simpa only [orderedScale, Payload.val, scales, he] using hh
  let d := scales n h 1 q
  have hpos : 0 ≤ d.1.val a j ∧ 0 ≤ d.2.1.val a j ∧ 0 ≤ d.2.2.val a j := by
    have hbc : 0 ≤ (j.x+1)*(j.y+1)-1 := by nlinarith
    unfold d
    cases q <;> simp only [scales, rootsX, rootsY, val_pow, val_sub, Form.val, Nat.cast_one]
    all_goals
      repeat' apply And.intro
    all_goals positivity
  let z := Phase7H.atOrder q (d.1.val a j) (d.2.1.val a j) (d.2.2.val a j) s v w
  have hz : 0 ≤ z.1 ∧ 0 ≤ z.2.1 ∧ 0 ≤ z.2.2 := by
    obtain ⟨h1,h2,h3⟩ := hpos
    unfold z
    generalize d.1.val a j = u at *
    generalize d.2.1.val a j = t at *
    generalize d.2.2.val a j = b at *
    cases q <;> simp only [atOrder]
    all_goals
      repeat' apply And.intro
    all_goals positivity
  exact hb.trans (mono ((related hn a i ⟨hx.le,hy.le⟩ k).scale hz.1 hz.2.1 hz.2.2))

def CheckedRows (n h : ℕ) :=
  ∀ q : Chart, Checked n h q row113 ∧ Checked n h q row122 ∧ Checked n h q row131 ∧
    Checked n h q row212 ∧ Checked n h q row221 ∧ Checked n h q row311

theorem strictRows {n h : ℕ} (hn : 25 ≤ n) (hc : CheckedRows n h) : StrictRows n := by
  apply strictRows_of_exp
  intro t u ht hu
  let i : Coord := ⟨Real.exp t-1, Real.exp u-1⟩
  let j := delta i
  have hx : 0 < i.x := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have hy : 0 < i.y := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  have hjx : 0 < j.x := sub_pos.mpr (one_lt_pow₀ (by linarith : 1 < i.x+1) (by decide))
  have hjy : 0 < j.y := sub_pos.mpr (one_lt_pow₀ (by linarith : 1 < i.y+1) (by decide))
  let f : Format := ⟨1,1,1⟩
  have hh : ChartRows n (j.x+1) (j.y+1) ((j.y+1)^h) (corrected n f i) := by
    intro q s v w hs hv hw
    have ha (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ c) :
        Boundary (orderedScale f j (scales n h 1 q) q (corrected n f i) a b c) := by
      obtain ⟨e1,e2,e3,e4,e5,e6⟩ := hc q
      exact ⟨e1 i hx hy f _ _ _ ha hb he, e2 i hx hy f _ _ _ ha hb he,
        e3 i hx hy f _ _ _ ha hb he, e4 i hx hy f _ _ _ ha hb he,
        e5 i hx hy f _ _ _ ha hb he, e6 i hx hy f _ _ _ ha hb he⟩
    cases q
    case c102 =>
      have hp : 0 < j.x+j.y := by positivity
      have hp' : 0 < (j.y+1)^(n/5) := by positivity
      have hh := ha (((j.y+1)^h*s/(j.y+1)^(n/5))/j.x)
        (((j.y+1)^h*v/(j.y+1)^(n/5))/(j.x+j.y)) (w/(j.x+j.y))
        (by positivity) (by positivity) (by positivity)
      simpa only [orderedScale, scales, atOrder, Chart.atGaps, rootsX, rootsY, val_mul, val_pow,
        val_sub, Form.val, Nat.cast_one, add_sub_cancel_right, mul_assoc, one_mul,
        mul_div_cancel₀ _ hjx.ne', mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp'.ne'] using hh
    all_goals
      simpa only [orderedScale, scales, atOrder, Chart.atGaps, rootsX, rootsY, val_pow, Form.val,
        Nat.cast_one, add_sub_cancel_right, one_mul] using ha s v w hs hv hw
  have hr := rows_of_charts (by exact_mod_cast (show 0 < n by omega) : 0 < (n:ℝ))
    (by linarith : 1 < j.x+1) (by linarith : 1 < j.y+1) (by positivity) hh
  have hr' := original_rows hn f i ⟨hx.le,hy.le⟩ hr
  have e (x : ℝ) : Real.exp (5*x) = Real.exp x ^ 5 := by simpa using Real.exp_nat_mul x 5
  rw [e, e, ← show i.x+1 = Real.exp t from sub_add_cancel _ _,
    ← show i.y+1 = Real.exp u from sub_add_cancel _ _]
  exact hr'

end
end RefinedBMV.Phase7H.Envelope
