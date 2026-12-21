import Stage8Universal.D512.Core.BaseWord
import Stage8Universal.D512.Analytic.PackedTree

noncomputable section
namespace Stage8Universal.D512
open Stage8Universal.Core Stage8Universal.Bernstein Stage8Universal.Profile
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

theorem floorOn_le {a m d : ℕ} {ps : List Piece} {t : ℝ} {l h u v : ℕ}
    (ok : ordered T m d a ps = true) (M : ℝ)
    (ha : node a ≤ t) (ht : t ≤ node T) (hn : a < T)
    (hl : (l:ℝ) ≤ t*v) (hh : t*u ≤ h) :
    (floorOn l h u v a ps:ℝ)/V ≤ H M a ps t := by
  induction ps generalizing a with
  | nil =>
    simp only [ordered,beq_iff_eq] at ok
    exact (hn.ne ok).elim
  | cons p ps ih =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at ok
    have hloc (hp : t ≤ node p.right) :
        (floorOn l h u v a (p::ps):ℝ)/V ≤ segment a p t := by
      have hu : (0:ℝ) < U := by norm_num [U]
      have hl' := hl.trans (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _))
      have hh' := (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)).trans hh
      rw [node,div_mul_eq_mul_div,le_div_iff₀ hu] at hl'
      rw [node,div_mul_eq_mul_div,div_le_iff₀ hu] at hh'
      have he : l*U ≤ p.right*v ∧ a*u ≤ h*U := ⟨by exact_mod_cast hl',by exact_mod_cast hh'⟩
      rw [floorOn,ite_eq_left he]
      refine le_trans ?_ (segment_floor ok.1.1 ha hp)
      exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_left _ _) (Nat.cast_nonneg _)
    rcases lt_trichotomy t (node p.right) with h₁|h₁|h₁
    · rw [H,ite_eq_left h₁]
      exact hloc h₁.le
    · subst t
      rw [knot]
      exact le_max_of_le_left (hloc le_rfl)
    · rw [H,ite_eq_right (not_lt.mpr h₁.le),ite_eq_right h₁.ne']
      have hn' : p.right < T := by
        by_contra! hf
        have hle : node T ≤ node p.right :=
          div_le_div_of_nonneg_right (by exact_mod_cast hf) (Nat.cast_nonneg _)
        exact h₁.not_ge (ht.trans hle)
      refine le_trans ?_ (ih ok.2 h₁.le hn')
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [floorOn]
      split
      · exact_mod_cast min_le_right _ _
      · exact le_rfl

private theorem limits {l r : ℕ} (h : l ≤ r) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (l:ℝ) ≤ pos l r x * Q ∧ pos l r x * Q ≤ r := by
  have hq : (0:ℝ) < Q := by norm_num [Q]
  have hr : (l:ℝ) ≤ r := by exact_mod_cast h
  rw [pos,div_mul_cancel₀ _ hq.ne']
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hr hx.1,
    mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hx.2)]

private theorem ratio {w b : ℝ} {u v l h : ℕ} (hw : 0 < w) (hb : 0 ≤ b)
    (hu : (u:ℝ) ≤ w*Q) (hv : w*Q ≤ v) (hl : (l:ℝ) ≤ b*Q) (hh : b*Q ≤ h) :
    (l:ℝ) ≤ b/w*v ∧ b/w*u ≤ h := by
  have he : b/w*(w*Q) = b*Q := by field_simp
  have hbw := div_nonneg hb hw.le
  exact ⟨hl.trans (he.ge.trans (mul_le_mul_of_nonneg_left hv hbw)),
    (mul_le_mul_of_nonneg_left hu hbw).trans (he.le.trans hh)⟩

theorem coarse_bound {z : Box} {m d : ℕ} (ok : ordered T m d 0 pieces = true)
    (M : ℝ) (hz : available z = true)
    {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (ha : OnChart T z.inv (pos z.r z.t x) (pos z.u z.v y)) :
    (coarse z:ℝ) ≤ correction M pieces z.inv (pos z.r z.t x) (pos z.u z.v y) := by
  simp only [available,decide_eq_true_eq] at hz
  obtain ⟨hinv,hrt,ht,huv,hv⟩ := hz
  let r := pos z.r z.t x
  let w := pos z.u z.v y
  have hr : 0 ≤ r := ha.1.1
  have hr1 : r < 1 := ha.1.2
  have hw : 0 < w := ha.2.1.1
  have hq : (0:ℝ) < Q := by norm_num [Q]
  have hu : (0:ℝ) < U := by norm_num [U]
  have hV : (0:ℝ) < V := by norm_num [V]
  have hT : 0 < T := by decide +kernel
  have ht' : (z.t:ℝ) ≤ Q := by exact_mod_cast ht
  have ht1 : (1+r)/w ≤ node T := by
    simpa only [hinv,Bool.false_eq_true,↓reduceIte] using ha.2.2
  have ht2 : (1-r)/w ≤ node T :=
    (div_le_div_of_nonneg_right (by linarith) hw.le).trans ht1
  obtain ⟨hl,hh⟩ := limits hrt hx
  obtain ⟨hlo,hhi⟩ := limits huv hy
  change (z.r:ℝ) ≤ r*Q at hl
  change r*Q ≤ z.t at hh
  change w*Q ≤ z.v at hhi
  have hp := ratio (b := 1+r) (l := Q+z.r) (h := Q+z.t) hw (by positivity) hlo hhi
    (by push_cast; linarith) (by push_cast; linarith)
  have hn := ratio (b := 1-r) (l := Q-z.t) (h := Q-z.r) hw (by linarith) hlo hhi
    (by rw [Nat.cast_sub ht]; linarith) (by rw [Nat.cast_sub (hrt.trans ht)]; linarith)
  have hout : ¬T*z.v < (Q+z.r)*U := by
    have ht3 := hp.1.trans (mul_le_mul_of_nonneg_right ht1 (Nat.cast_nonneg _))
    rw [node,div_mul_eq_mul_div,le_div_iff₀ hu] at ht3
    exact not_lt.mpr (by exact_mod_cast ht3)
  let p := floorOn (Q+z.r) (Q+z.t) z.u z.v 0 pieces
  let n := floorOn (Q-z.t) (Q-z.r) z.u z.v 0 pieces
  have hplus : (p:ℝ)/V ≤ H M 0 pieces ((1+r)/w) :=
    floorOn_le ok M (by rw [node_zero]; positivity) ht1 hT hp.1 hp.2
  have hminus : (n:ℝ)/V ≤ H M 0 pieces ((1-r)/w) :=
    floorOn_le ok M (by rw [node_zero]; exact div_nonneg (by linarith) hw.le) ht2 hT hn.1 hn.2
  have hden : 0 < coarseDen z := by unfold coarseDen Q V; positivity
  have hnat : coarse z * coarseDen z ≤ coarseNum z := by
    rw [coarse,ite_eq_right hout]
    exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
  have hreal : (coarse z:ℝ)*coarseDen z ≤ coarseNum z := by exact_mod_cast hnat
  let a := 1 - (z.t:ℝ)/Q
  let b := 1 + (z.r:ℝ)/Q
  have hta : (z.t:ℝ)/Q ≤ 1 := (div_le_one hq).mpr ht'
  have hlr : (z.r:ℝ)/Q ≤ r := (div_le_iff₀ hq).mpr hl
  have htr : r ≤ (z.t:ℝ)/Q := (le_div_iff₀ hq).mpr hh
  have ha0 : 0 ≤ a := sub_nonneg.mpr hta
  have hb0 : 0 ≤ b := by unfold b; positivity
  have hc0 : 0 ≤ 1-((z.t:ℝ)/Q)^2 := sub_nonneg.mpr (pow_le_one₀ (by positivity) hta)
  have hm0 : 0 ≤ (p:ℝ)/V := by positivity
  have hn0 : 0 ≤ (n:ℝ)/V := by positivity
  have hv' : w ≤ (z.v:ℝ)/Q := (le_div_iff₀ hq).mpr hhi
  rw [correction,hinv]
  simp only [Bool.false_eq_true,↓reduceIte,mul_one,contribution]
  apply le_trans (b := (B:ℝ)*((1-((z.t:ℝ)/Q)^2)*(a^3*((p:ℝ)/V)+b^3*((n:ℝ)/V)) /
    (2*((z.v:ℝ)/Q)^3)))
  · change (coarse z:ℝ)*↑(2*Q^2*z.v^3*V:ℕ) ≤
      ↑(B*(Q^2-z.t^2)*((Q-z.t)^3*p+(Q+z.r)^3*n):ℕ) at hreal
    push_cast [Nat.cast_sub ht,Nat.cast_sub (Nat.pow_le_pow_left ht 2)] at hreal
    unfold a b
    field_simp
    linarith only [hreal]
  · change _ ≤ (B:ℝ)*((1-r^2)*((1-r)^3*H M 0 pieces ((1+r)/w) +
      (1+r)^3*H M 0 pieces ((1-r)/w))/(2*w^3))
    have ha1 : a ≤ 1-r := sub_le_sub_left htr 1
    have hb1 : b ≤ 1+r := by unfold b; gcongr
    have hc1 : 1-((z.t:ℝ)/Q)^2 ≤ 1-r^2 := by gcongr
    have hc2 := hc0.trans hc1
    have ha2 := ha0.trans ha1
    have ht3 := hm0.trans hplus
    have ht4 := hn0.trans hminus
    gcongr


/-- Only the methods involving a bivariate profile need further witnesses. -/
def ProfileLeaves (M : ℝ) : Tree → Box → Table → Prop
  | .leaf .profile, b, a => Evidence M pieces T 60 b a .profile
  | .leaf _, _, _ => True
  | .fork v l r, b, a =>
    ProfileLeaves M l (b.child v false) (Rows.split 60 a v false) ∧
    ProfileLeaves M r (b.child v true) (Rows.split 60 a v true)

theorem input_eq (g : List ℕ) : input g = Basis.readGrid g := by
  funext i j
  rw [input,read_eq,Bisect.digit,Bisect.R,← Nat.pow_mul]
  rfl

end Stage8Universal.D512
