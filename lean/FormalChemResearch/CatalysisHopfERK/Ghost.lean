module

public import FormalChemResearch.CatalysisHopfERK.Injective

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

/-- Signed continuous extension of the eliminant on the two sectors with opposite
signs. On the same-sign sectors the mixed term vanishes. -/
def sector (d n e a b : ℝ) : ℝ :=
  e*d*|d| + a*n*|n| + b*(|d| * n - d*|n|)/2

theorem sector_right {d n e a b : ℝ} (hd : 0 < d) (he : 0 < e) (ha : 0 ≤ a)
    (hp : 0 < e*d^2 + b*d*n - a*n^2) : 0 < sector d n e a b := by
  unfold sector
  rw [abs_of_pos hd]
  rcases le_total n 0 with h | h
  · rw [abs_of_nonpos h]
    linarith
  · rw [abs_of_nonneg h]
    nlinarith [mul_pos he (sq_pos_of_pos hd), mul_nonneg ha (sq_nonneg n)]

theorem sector_left {d n e a b : ℝ} (hd : d < 0) (he : 0 < e) (ha : 0 ≤ a)
    (hp : 0 < e*d^2 + b*d*n - a*n^2) : sector d n e a b < 0 := by
  have h := sector_right (d := -d) (n := -n) (b := b) (neg_pos.mpr hd) he ha (by linarith)
  unfold sector at *
  rw [abs_neg, abs_neg] at h
  linarith

theorem sector_zero {d n e a b : ℝ} (he : 0 < e) (ha : 0 < a)
    (hz : sector d n e a b = 0) :
    e*d^2 + b*d*n - a*n^2 = 0 ∧ (d*n < 0 ∨ (d = 0 ∧ n = 0)) := by
  unfold sector at hz
  have hd : 0 ≤ e*d^2 := by positivity
  have hn : 0 ≤ a*n^2 := by positivity
  rcases lt_trichotomy d 0 with h | h | h
  · rw [abs_of_neg h] at hz
    rcases le_or_gt n 0 with g | g
    · rw [abs_of_nonpos g] at hz
      nlinarith [mul_pos he (sq_pos_of_ne_zero h.ne)]
    · rw [abs_of_pos g] at hz
      exact ⟨by linarith, .inl (mul_neg_of_neg_of_pos h g)⟩
  · subst d
    simp [ha.ne'] at hz
    simp [hz]
  · rw [abs_of_pos h] at hz
    rcases lt_or_ge n 0 with g | g
    · rw [abs_of_neg g] at hz
      exact ⟨by linarith, .inl (mul_neg_of_pos_of_neg h g)⟩
    · rw [abs_of_nonneg g] at hz
      nlinarith [mul_pos he (sq_pos_of_pos h)]

/-- A nonphysical root exists by a sign change, without choosing a quadratic branch.
Here e = η, a = c₃ u (α+β), b = a - e - c₁ u β and p = β P. -/
theorem ghost_root (d n e a b p : ℝ → ℝ)
    (hd : Continuous d) (hn : Continuous n) (he : Continuous e)
    (ha : Continuous a) (hb : Continuous b)
    (ident : ∀ x, p x = e x*d x^2 + b x*d x*n x - a x*n x^2)
    (ep : ∀ x, 0 ≤ x → 0 < e x) (ap : ∀ x, 0 < x → 0 < a x)
    (a0 : a 0 = 0) (d0 : d 0 < 0) (p0 : 0 < p 0)
    {t : ℝ} (ht : 0 < t) (dt : 0 < d t) (pt : 0 < p t) :
    ∃ x > 0, p x = 0 ∧ (d x*n x < 0 ∨ (d x = 0 ∧ n x = 0)) := by
  let f := fun x => sector (d x) (n x) (e x) (a x) (b x)
  have hc : Continuous f := by unfold f sector; fun_prop
  have hl : f 0 < 0 :=
    sector_left d0 (ep 0 le_rfl) a0.ge ((ident 0) ▸ p0)
  have hr : 0 < f t :=
    sector_right dt (ep t ht.le) (ap t ht).le ((ident t) ▸ pt)
  obtain ⟨x,hx,hz⟩ := intermediate_value_Ioo ht.le hc.continuousOn ⟨hl,hr⟩
  exact ⟨x,hx.1,by rw [ident]; exact sector_zero (ep x hx.1.le) (ap x hx.1) hz⟩

end CatalysisHopfERK.ERK
