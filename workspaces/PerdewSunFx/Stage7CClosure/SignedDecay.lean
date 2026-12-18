import Stage7CClosure.SignedBounds

noncomputable section
namespace Stage7C.Signed

def number (x : ℕ) : ℝ := x / (unit : ℝ)
theorem number_eq (n : ℕ) : number n = val n := by simp [number,val]
theorem number_nn (x : ℕ) : 0 ≤ number x := div_nonneg (Nat.cast_nonneg _) upos.le

theorem square_lower (a : ℕ) : number (a*a/unit) ≤ number a * number a := by
  have h := Dyad.down_spec (a*a) unit
  rw [Nat.cast_mul] at h
  rw [number,number,div_mul_div_comm,← div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ upos).mpr h) upos.le

theorem square_upper (a : ℕ) : number a * number a ≤ number (a*a/unit+1) := by
  have h := Dyad.up_spec (a*a) unit upos
  rw [Nat.cast_mul] at h
  rw [number,number,div_mul_div_comm,← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ upos).mpr h) upos.le

theorem repeated {x : ℝ} {a b : ℕ} (h : number a ≤ x) (g : x ≤ number b) (n : ℕ) :
    number (lowerSq a n) ≤ x^(2^n) ∧ x^(2^n) ≤ number (upperSq b n) := by
  induction n with
  | zero => simpa only [pow_zero,pow_one,lowerSq,upperSq] using And.intro h g
  | succ n ih =>
    rw [pow_succ 2,pow_mul,sq]
    exact ⟨(square_lower _).trans (mul_self_le_mul_self (number_nn _) ih.1),
      (mul_self_le_mul_self ((number_nn _).trans ih.1) ih.2).trans (square_upper _)⟩

theorem tangent_lower {x : ℝ} {b : ℕ} (h : x ≤ number b) :
    number (unit - (b/2^36 + 1)) ≤ Real.exp (-(x/2^36)) := by
  rcases le_or_gt (b/2^36+1) unit with hb | hb
  · apply le_trans _ (Real.add_one_le_exp _)
    have hu := Dyad.up_spec b (2^36) (by positivity)
    unfold Dyad.up at hu
    have hd := upos
    unfold number at *
    rw [Nat.cast_sub hb]
    norm_num at hu ⊢
    field_simp at h ⊢
    linarith only [hu,h]
  · rw [Nat.sub_eq_zero_of_le hb.le,number,Nat.cast_zero,zero_div]
    exact (Real.exp_pos _).le

theorem tangent_upper {x : ℝ} {a : ℕ} (h : number a ≤ x) :
    Real.exp (-(x/2^36)) ≤ number (unit*unit*2^36/(unit*2^36+a)+1) := by
  have hn := (number_nn _).trans h
  rw [Real.exp_neg]
  refine (inv_anti₀ (by positivity : 0 < x/2^36 + 1) (Real.add_one_le_exp _)).trans ?_
  have hd := upos
  have ht := Dyad.up_spec (unit*unit*2^36) (unit*2^36+a) (by push_cast; positivity)
  unfold Dyad.up at ht
  generalize unit*unit*2^36 / (unit*2^36+a) + 1 = w at ht ⊢
  push_cast at ht
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (div_le_div_of_nonneg_right h (by positivity : (0:ℝ) ≤ 2^36)) le_rfl)
    (number_nn w))
  unfold number
  field_simp
  linarith only [ht]

theorem Has.decay {a : Range} {x : ℝ} (h : Has a x) (hx : 0 ≤ x) :
    Has (Signed.decay a) (Real.exp (-x)) := by
  have l : number a.lo.toNat ≤ x := by
    rcases le_total 0 a.lo with hs | hs
    · rw [number_eq,Int.toNat_of_nonneg hs]; exact h.1
    · rw [Int.toNat_of_nonpos hs,number,Nat.cast_zero,zero_div]; exact hx
  have u : x ≤ number a.hi.toNat := h.2.trans
    (div_le_div_of_nonneg_right (by exact_mod_cast Int.self_le_toNat a.hi) upos.le)
  have ht := repeated (tangent_lower u) (tangent_upper l) 36
  rw [← Real.exp_nat_mul] at ht
  push_cast at ht
  rw [show (68719476736:ℝ) * -(x/2^36) = -x by ring] at ht
  simpa only [Has,Signed.decay,← number_eq] using ht

end Stage7C.Signed
