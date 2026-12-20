import Stage8Universal.Analytic.ProfileReduction

noncomputable section
namespace Stage8Universal.Profile
open Stage8Universal.Core
set_option maxHeartbeats 1500000

variable {T m d a : ℕ} {ps : List Piece}

private theorem last_ge (ho : ordered T m d a ps = true) : a ≤ T := by
  induction ps generalizing a with
  | nil => simp only [ordered, beq_iff_eq] at ho; exact ho.le
  | cons p ps ih =>
    simp only [ordered, Bool.and_eq_true, decide_eq_true_eq] at ho
    exact ho.1.1.le.trans (ih ho.2)

theorem H_tail (M : ℝ) (ho : ordered T m d a ps = true) {t : ℝ} (ht : node T < t) :
    H M a ps t = M / t^3 := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    simp only [ordered, Bool.and_eq_true] at ho
    have h : node p.right < t := lt_of_le_of_lt (by
      unfold node
      exact div_le_div_of_nonneg_right (by exact_mod_cast last_ge ho.2) (by positivity)) ht
    rw [H, ite_eq_right (not_lt.mpr h.le), ite_eq_right h.ne', ih ho.2]

theorem H_floor (hT : 0 < T) (hd : 0 < d) (ho : ordered T m d a ps = true)
    {t : ℝ} (ha : node a ≤ t) (ht : t ≤ node T) (hn : a < T) :
    2*((m:ℝ)/d) / node T^3 ≤ H ((m:ℝ)/d) a ps t := by
  induction ps generalizing a with
  | nil =>
    simp only [ordered, beq_iff_eq] at ho
    exact (hn.ne ho).elim
  | cons p ps ih =>
    simp only [ordered, Bool.and_eq_true, decide_eq_true_eq] at ho
    have hlo (h : t ≤ node p.right) :
        2*((m:ℝ)/d) / node T^3 ≤ segment a p t := by
      apply le_trans _ (segment_floor ho.1.1 ha h)
      have hh : (2:ℝ)*m*V*U^3 ≤ (p.floor:ℝ)*T^3*d := by exact_mod_cast ho.1.2
      unfold node
      have hu : (0:ℝ) < U := by norm_num [U]
      have hv : (0:ℝ) < V := by norm_num [V]
      field_simp
      linarith only [hh]
    rcases lt_trichotomy t (node p.right) with h|h|h
    · rw [H, ite_eq_left h]
      exact hlo h.le
    · subst t
      rw [knot]
      exact le_max_of_le_left (hlo le_rfl)
    · rw [H, ite_eq_right (not_lt.mpr h.le), ite_eq_right h.ne']
      exact ih ho.2 h.le (lt_of_not_ge fun k => (not_le.mpr (h.trans_le ht)) <|
        div_le_div_of_nonneg_right (by exact_mod_cast k) (by positivity))

theorem g_tail (M : ℝ) (hT : 0 < T) (ho : ordered T m d 0 ps = true)
    {x : ℝ} (hx : 0 < x) (h : x < 1/(3*node T)) : g M ps x = M := by
  have hp : 0 < node T := by simpa using node_lt hT
  have ht : node T < 1/(3*x) := by
    rw [lt_div_iff₀ (by positivity)] at h ⊢
    linarith
  unfold g
  dsimp only
  rw [H_tail M ho ht, mul_div_cancel₀ _ (by positivity)]

theorem g_floor (hT : 0 < T) (hd : 0 < d) (ho : ordered T m d 0 ps = true)
    {x : ℝ} (h : 1/(3*node T) ≤ x) :
    2*((m:ℝ)/d)*(1/(3*node T))^3 ≤ x^3*g ((m:ℝ)/d) ps x := by
  have hp : 0 < node T := by simpa using node_lt hT
  have hx : 0 < x := lt_of_lt_of_le (by positivity) h
  have ht : 1/(3*x) ≤ node T := by
    rw [div_le_iff₀ (by positivity)] at h ⊢
    linarith
  have he := H_floor hT hd ho (by rw [node_zero]; positivity) ht hT
  unfold g
  dsimp only
  field_simp at he ⊢
  linarith only [he]

theorem nonneg (hT : 0 < T) (hd : 0 < d) (ho : ordered T m d 0 ps = true)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ g ((m:ℝ)/d) ps x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h, g]
  rcases lt_or_ge x (1/(3*node T)) with k|k
  · rw [g_tail _ hT ho h k]; positivity
  have hp : 0 < node T := by simpa using node_lt hT
  exact nonneg_of_mul_nonneg_right ((show (0:ℝ) ≤ 2*(m/d : ℝ)*(1/(3*node T))^3 by
    positivity).trans (g_floor hT hd ho k)) (by positivity : 0 < x^3)

def residual (G : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (x y : ℝ) :=
  x^6*g x + y^6*g y - 2*x^3*y^3*(1 + G y x - x - y)

theorem tail_residual (hT : 0 < T) (hd : 0 < d) (ho : ordered T m d 0 ps = true)
    {G : ℝ → ℝ → ℝ} {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hG : 1 + G y x ≤ (m:ℝ)/d) (h : x < 1/(3*node T)) :
    0 ≤ residual G (g ((m:ℝ)/d) ps) x y := by
  have h1 := mul_le_mul_of_nonneg_left
    (show 1 + G y x - x - y ≤ (m:ℝ)/d by linarith) (show 0 ≤ 2*x^3*y^3 by positivity)
  unfold residual
  rw [g_tail _ hT ho hx h]
  rcases lt_or_ge y (1/(3*node T)) with k|k
  · rw [g_tail _ hT ho hy k]
    linarith only [h1, mul_nonneg (sq_nonneg (x^3-y^3)) (show 0 ≤ (m:ℝ)/d by positivity)]
  · have h2 := mul_le_mul_of_nonneg_left (g_floor hT hd ho k) (show 0 ≤ y^3 by positivity)
    have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le h.le 3)
      (show 0 ≤ 2*((m:ℝ)/d)*y^3 by positivity)
    linarith only [h1,h2,h3,show 0 ≤ x^6*((m:ℝ)/d) by positivity]

def chart (G : ℝ → ℝ → ℝ) (M : ℝ) (ps : List Piece) (r w : ℝ) :=
  2*w/3 - (1-r^2)*(1 + G (w/(3*(1-r))) (w/(3*(1+r)))) +
    (1-r^2)*((1-r)^3*H M 0 ps ((1+r)/w) + (1+r)^3*H M 0 ps ((1-r)/w))/(2*w^3)

def ChartsHold (G : ℝ → ℝ → ℝ) (M : ℝ) (ps : List Piece) (T : ℕ) : Prop :=
  ∀ r ∈ Set.Ico (0:ℝ) 1, ∀ u ∈ Set.Ioc (0:ℝ) 1,
    ((1+r)/u ≤ node T → 0 ≤ chart G M ps r u) ∧
    ((1+r)*u ≤ node T → 0 ≤ u * chart G M ps r u⁻¹)

theorem chart_identity (G : ℝ → ℝ → ℝ) (M : ℝ) (ps : List Piece)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    chart G M ps ((y-x)/(x+y)) (6*x*y/(x+y)) =
      2 * residual G (g M ps) x y / ((x+y)^2*x^2*y^2) := by
  have hp : 1 + (y-x)/(x+y) = 2*y/(x+y) := by field_simp; ring
  have hm : 1 - (y-x)/(x+y) = 2*x/(x+y) := by field_simp; ring
  unfold chart residual
  rw [hp, hm, show 6*x*y/(x+y)/(3*(2*x/(x+y))) = y by field_simp; norm_num,
      show 6*x*y/(x+y)/(3*(2*y/(x+y))) = x by field_simp; norm_num,
      show 2*y/(x+y)/(6*x*y/(x+y)) = 1/(3*x) by field_simp; norm_num,
      show 2*x/(x+y)/(6*x*y/(x+y)) = 1/(3*y) by field_simp; norm_num]
  simp only [g]
  field_simp
  ring

theorem all_pairs (hT : 0 < T) (hd : 0 < d) (ho : ordered T m d 0 ps = true)
    {G : ℝ → ℝ → ℝ} (hG : ∀ y x, 0 < x → x ≤ y → 1 + G y x ≤ (m:ℝ)/d)
    (hc : ChartsHold G ((m:ℝ)/d) ps T) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    0 ≤ residual G (g ((m:ℝ)/d) ps) x y := by
  have hy := hx.trans_le hxy
  rcases lt_or_ge x (1/(3*node T)) with ht|ht
  · exact tail_residual hT hd ho hx hy (hG y x hx hxy) ht
  let r := (y-x)/(x+y)
  let w := 6*x*y/(x+y)
  have hr : r ∈ Set.Ico (0:ℝ) 1 := ⟨div_nonneg (by linarith) (by positivity),
    (div_lt_one (by positivity)).mpr (by linarith)⟩
  have hw : 0 < w := by unfold w; positivity
  have hp : 0 < node T := by simpa using node_lt hT
  have htw : (1+r)/w ≤ node T := by
    rw [show (1+r)/w = 1/(3*x) by unfold r w; field_simp; ring]
    rw [div_le_iff₀ (by positivity)] at ht ⊢
    linarith
  have h : 0 ≤ chart G ((m:ℝ)/d) ps r w := by
    rcases le_total w 1 with k|k
    · exact (hc r hr w ⟨hw,k⟩).1 htw
    · have hi := (hc r hr w⁻¹ ⟨inv_pos.mpr hw, inv_le_one_of_one_le₀ k⟩).2
        (by rwa [← div_eq_mul_inv])
      rw [inv_inv] at hi
      exact nonneg_of_mul_nonneg_right hi (by positivity)
  unfold r w at h
  rw [chart_identity G _ ps hx hy, le_div_iff₀ (by positivity)] at h
  linarith only [h]

end Stage8Universal.Profile
