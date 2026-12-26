module

public import FormalChemResearch.PerdewSunFx.Sub120.Ratio
public import FormalChemResearch.PerdewSunFx.Sub120.Axis
public import FormalChemResearch.PerdewSunFx.Sub120.Breakpoints

public section
namespace FormalChemResearch.PerdewSunFx.Sub120

open Set Samples
set_option maxHeartbeats 2000000

@[expose] def straight (s : Wedge) (i j h x y : ℕ) :=
  ratioOK s i j h (10^9 + max (z₀ x) (z₁ x) + max (z₀ y) (z₁ y))
    (min (p₀ x) (p₁ x)) (min (p₀ y) (p₁ y))

@[expose] def vertices (s : Wedge) (i j h x y : ℕ) :=
  ratioOK s i j h (10^9 + z₀ x + z₀ y) (p₀ x) (p₀ y) &&
  ratioOK s i j h (10^9 + z₀ x + z₁ y) (p₀ x) (p₁ y) &&
  ratioOK s i j h (10^9 + z₁ x + z₀ y) (p₁ x) (p₀ y) &&
  ratioOK s i j h (10^9 + z₁ x + z₁ y) (p₁ x) (p₁ y)

@[expose] def floorRow (w i h : ℕ) := floorOK i h (p₀ w) (p₁ w)
@[expose] def secantRow (ms : Modes) (w i h : ℕ) := chordOK blocks.flatten i h ms (z₀ w) (z₁ w)

noncomputable section

private theorem interpolate {t a b c d : ℝ} (ht : t ∈ Icc 0 1) (ha : a ≤ c) (hb : b ≤ d) :
    blend t a b ≤ blend t c d :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2)) (mul_le_mul_of_nonneg_left hb ht.1)

theorem rectangle_bound {s : Wedge} {i j h x y : ℕ}
    (ok : straight s i j h x y = true ∨ vertices s i j h x y = true)
    {r t u : ℝ} (hr : RatioRange s i j h r) (ht : t ∈ Icc 0 1) (hu : u ∈ Icc 0 1) :
    10^9 + blend t (z₀ x) (z₁ x) + blend u (z₀ y) (z₁ y) ≤
      blend t (p₀ x) (p₁ x)/r^3 + blend u (p₀ y) (p₁ y)*r^3 := by
  have hp := hr.pos
  have bound (a b : ℤ) (p q : ℕ) (h' : ratioOK s i j h (10^9+a+b) p q = true) :
      (10:ℝ)^9 + a + b ≤ p/r^3 + q*r^3 := by
    simpa only [Int.cast_add,Int.cast_pow,Int.cast_ofNat] using ratio_sound hr h'
  rcases ok with one|four
  · have upper (w : ℕ) (v : ℝ) (hv : v ∈ Icc 0 1) :
        blend v (z₀ w) (z₁ w) ≤ (max (z₀ w) (z₁ w) : ℤ) := by
      rw [Int.cast_max]
      exact (interpolate hv (le_max_left _ _) (le_max_right _ _)).trans_eq (by unfold blend; ring)
    have lower (w : ℕ) (v : ℝ) (hv : v ∈ Icc 0 1) :
        ((min (p₀ w) (p₁ w):ℕ):ℝ) ≤ blend v (p₀ w) (p₁ w) := by
      rw [Nat.cast_min]
      refine le_trans ?_ (interpolate hv (min_le_left _ (p₁ w:ℝ)) (min_le_right (p₀ w:ℝ) _))
      exact le_of_eq (by unfold blend; ring)
    unfold straight at one
    refine (add_le_add (add_le_add le_rfl (upper _ _ ht)) (upper _ _ hu)).trans
      ((bound _ _ _ _ one).trans ?_)
    exact add_le_add (div_le_div_of_nonneg_right (lower _ _ ht) (by positivity))
      (mul_le_mul_of_nonneg_right (lower _ _ hu) (by positivity))
  · simp only [vertices,Bool.and_eq_true] at four
    have e := interpolate ht
      (interpolate hu (bound _ _ _ _ four.1.1.1) (bound _ _ _ _ four.1.1.2))
      (interpolate hu (bound _ _ _ _ four.1.2) (bound _ _ _ _ four.2))
    simp only [blend,div_eq_mul_inv] at e ⊢
    linarith only [e]

theorem ratio_range {s : Wedge} {i j h : ℕ} {a b : ℝ}
    (hp : 0 < b) (hba : b ≤ a) (hs : s.contains a b)
    (ha : a ∈ Ico (grid i) (grid (i+h))) (hb : b ∈ Ico (grid j) (grid (j+h))) :
    RatioRange s i j h (b/a) := by
  have h₀ := hp.trans_le hba
  have hr := div_pos hp h₀
  have e := div_mul_cancel₀ b h₀.ne'
  refine ⟨hr,?_,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ h₀,mul_comm b]
    exact hs.1
  · rw [div_mul_eq_mul_div, div_le_iff₀ h₀,mul_comm b]
    exact hs.2
  · unfold grid at ha hb
    linarith only [mul_le_mul_of_nonneg_left ha.2.le hr.le,hb.1,e]
  · unfold grid at ha hb
    linarith only [mul_le_mul_of_nonneg_left ha.1 hr.le,hb.2,e]

@[expose] def target (a b : ℝ) :=
  b^3*a^3*(1-b-a+G a b) ≤
    b^6*curve (0,657925) knots b + a^6*curve (0,657925) knots a

theorem cell_bound {s : Wedge} {i j h x y : ℕ} {a b : ℝ}
    (hp : 0 < b) (hba : b ≤ a) (hu : a < 2) (hs : s.contains a b)
    (he : 2^33*G a b = signal s.left a + signal s.right b)
    (ha : a ∈ Ico (grid i) (grid (i+h))) (hb : b ∈ Ico (grid j) (grid (j+h)))
    (fl : floorRow x i h = true) (fr : floorRow y j h = true)
    (cl : secantRow s.left x i h = true) (cr : secantRow s.right y j h = true)
    (ok : straight s i j h x y = true ∨ vertices s i j h x y = true) :
    target a b := by
  have h₀ := hp.trans_le hba
  obtain ⟨ht,et⟩ := coordinates ha
  obtain ⟨hv,ev⟩ := coordinates hb
  have hl := secant_sound all_bounded cl ht
  have hr := secant_sound all_bounded cr hv
  dsimp only at hl hr
  rw [et] at hl
  rw [ev] at hr
  have main := rectangle_bound ok (ratio_range hp hba hs ha hb) ht hv
  have h₁ := floor_sound fl ha h₀ hu
  have h₂ := floor_sound fr hb hp (hba.trans_lt hu)
  unfold target
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity))
    (mul_le_mul_of_nonneg_left h₁ (by positivity)))
  have hh : 10^9 * (1-b-a+G a b) ≤
      blend (fraction i h a) (p₀ x) (p₁ x)/(b/a)^3 +
      blend (fraction j h b) (p₀ y) (p₁ y)*(b/a)^3 := by
    linarith only [hl,hr,he,main]
  field_simp at hh
  linarith only [hh]

end
end FormalChemResearch.PerdewSunFx.Sub120
