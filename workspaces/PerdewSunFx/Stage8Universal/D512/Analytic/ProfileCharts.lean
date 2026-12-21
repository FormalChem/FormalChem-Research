import Stage8Universal.D512.Analytic.ProfileLower

noncomputable section
namespace Stage8Universal.D512.Candidate
open Stage8Universal.Core Stage8Universal.Bernstein Profile
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

theorem within {l r : ℕ} (h : l ≤ r) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (l:ℝ) ≤ pos l r x * Q ∧ pos l r x * Q ≤ r := by
  have hq : (0:ℝ) < Q := by norm_num [Q]
  have hr : (l:ℝ) ≤ r := by exact_mod_cast h
  rw [pos,div_mul_cancel₀ _ hq.ne']
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hr hx.1,
    mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hx.2)]

theorem cover_bound {p : PieceData} {b : Box} {l h : ℕ} {r w : ℝ} (hr : 0 ≤ r)
    (hw : 0 < w) (hz : legal b = true) (hp : covers b l h p = true)
    (hl : (l:ℝ) ≤ r*Q) (hh : r*Q ≤ h)
    (hu : (b.u:ℝ) ≤ w*Q) (hv : w*Q ≤ b.v)
    (ht : r / (if b.inv then w⁻¹ else w) ≤ node T) :
    (p.l:ℝ) ≤ r / (if b.inv then w⁻¹ else w) * U ∧
    r / (if b.inv then w⁻¹ else w) * U ≤ p.r := by
  have hq : (0:ℝ) < Q := by norm_num [Q]
  have hU : (0:ℝ) < U := by norm_num [U]
  rw [legal,decide_eq_true_eq] at hz
  rw [covers,Bool.and_eq_true,Bool.and_eq_true] at hp
  have hh' := hp.1.2
  rw [node,le_div_iff₀ hU] at ht
  split at hh' <;> rename_i hx
  · rw [ite_eq_left hx,div_inv_eq_mul] at ht ⊢
    rw [decide_eq_true_eq] at hh'
    have h₁ : (p.l:ℝ)*Q^2 ≤ (l:ℝ)*b.u*U := by exact_mod_cast hh'.1
    have h₂ : min ((T:ℝ)*Q^2) ((h:ℝ)*b.v*U) ≤ (p.r:ℝ)*Q^2 := by exact_mod_cast hh'.2
    constructor
    · apply le_of_mul_le_mul_right _ (sq_pos_of_pos hq)
      refine h₁.trans ?_
      rw [show r*w*U*(Q:ℝ)^2 = (r*Q)*(w*Q)*U by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hl hu (by positivity) (by positivity)) hU.le
    · apply le_of_mul_le_mul_right _ (sq_pos_of_pos hq)
      refine le_trans (le_min (mul_le_mul_of_nonneg_right ht (sq_nonneg _)) ?_) h₂
      rw [show r*w*U*(Q:ℝ)^2 = (r*Q)*(w*Q)*U by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hh hv (by positivity) (by positivity)) hU.le
  · rw [ite_eq_right hx] at ht ⊢
    rw [decide_eq_true_eq] at hh'
    have h₀ : (0:ℝ) < b.u := by exact_mod_cast hz.2.2.2.2.2 (Bool.eq_false_iff.mpr hx)
    have h₁ : (p.l:ℝ)*b.v ≤ (l:ℝ)*U := by exact_mod_cast hh'.1
    have h₂ : min ((T:ℝ)*b.u) ((h:ℝ)*U) ≤ (p.r:ℝ)*b.u := by exact_mod_cast hh'.2
    have he : r/w*U*(w*Q:ℝ) = r*Q*U := by field_simp
    constructor
    · apply le_of_mul_le_mul_right _ (mul_pos hw hq)
      rw [he]
      exact (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)).trans
        (h₁.trans (mul_le_mul_of_nonneg_right hl hU.le))
    · apply le_of_mul_le_mul_right _ h₀
      refine le_trans (le_min (mul_le_mul_of_nonneg_right ht h₀.le) ?_) h₂
      refine le_trans (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ r/w*U)) ?_
      rw [he]
      gcongr

def RealCredit (p m : PieceData) (b : Box) (x y : ℝ) :=
  let r := pos b.r b.t x
  let w := pos b.u b.v y
  let u := if b.inv then w⁻¹ else w
  (B:ℝ)*(if b.inv then w else 1)*((1-r^2)*((1-r)^3*evalPiece p ((1+r)/u) +
    (1+r)^3*evalPiece m ((1-r)/u))/(2*u^3))

theorem credit_le {p m : PieceData} {b : Box} {x y : ℝ} {a d : ℕ} (M : ℝ)
    (ho : ordered T a d 0 pieces = true) (hz : legal b = true)
    (hp : covers b (Q+b.r) (Q+b.t) p = true)
    (hm : covers b (Q-b.t) (Q-b.r) m = true)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hc : OnChart T b.inv (pos b.r b.t x) (pos b.u b.v y)) :
    RealCredit p m b x y ≤ correction M pieces b.inv (pos b.r b.t x) (pos b.u b.v y) := by
  let r := pos b.r b.t x
  let w := pos b.u b.v y
  let u := if b.inv then w⁻¹ else w
  have hr : 0 ≤ r := hc.1.1
  have hr' : r < 1 := hc.1.2
  have hw : 0 < w := hc.2.1.1
  have hu : 0 < u := by unfold u; split <;> positivity
  have hs := hz
  rw [legal,decide_eq_true_eq] at hs
  obtain ⟨h1,h2⟩ := within hs.1 hx
  obtain ⟨h3,h4⟩ := within hs.2.2.1 hy
  change (b.r:ℝ) ≤ r*Q at h1
  change r*Q ≤ b.t at h2
  have ht : (1+r)/u ≤ node T := by
    have h := hc.2.2
    unfold u
    by_cases hbi : b.inv = true <;> simpa only [hbi,Bool.false_eq_true,↓reduceIte,div_inv_eq_mul,r,w] using h
  have ht' : (1-r)/u ≤ node T :=
    (div_le_div_of_nonneg_right (by linarith) hu.le).trans ht
  have hrr := sub_nonneg.mpr hr'.le
  have havePiece {f : PieceData} {v : ℝ} {l t : ℕ} (hl : covers b l t f = true)
      (hv : 0 ≤ v) (ht : v/u ≤ node T) (ha : (l:ℝ) ≤ v*Q) (hb : v*Q ≤ t) :
      evalPiece f (v/u) ≤ H M 0 pieces (v/u) := by
    have h := cover_bound hv hw hz hl ha hb h3 h4 ht
    rw [covers,Bool.and_eq_true,Bool.and_eq_true] at hl
    exact under_le hl.1.1 hl.2 bounded_pieces ho
      (by rw [node_zero]; positivity) h.1 h.2 (Nat.zero_le _ |>.trans_lt (controls hl.1.1).1)
  have hplus := havePiece hp (by positivity : 0 ≤ 1+r) ht
    (by push_cast;linarith) (by push_cast;linarith)
  have hminus := havePiece hm hrr ht'
    (by rw [Nat.cast_sub hs.2.1];linarith) (by rw [Nat.cast_sub (hs.1.trans hs.2.1)];linarith)
  have hsq := sub_nonneg.mpr (pow_le_one₀ hr hr'.le (n := 2))
  have hscale : 0 ≤ (if b.inv then w else 1) := by split <;> positivity
  change (B:ℝ)*(if b.inv then w else 1)*((1-r^2)*((1-r)^3*evalPiece p ((1+r)/u) +
    (1+r)^3*evalPiece m ((1-r)/u))/(2*u^3)) ≤
    (B:ℝ)*(if b.inv then w else 1)*((1-r^2)*((1-r)^3*H M 0 pieces ((1+r)/u) +
    (1+r)^3*H M 0 pieces ((1-r)/u))/(2*u^3))
  gcongr

end Stage8Universal.D512.Candidate
