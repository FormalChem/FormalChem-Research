import Charts

namespace RefinedBMV.Phase7H.Envelope
noncomputable section
set_option maxHeartbeats 3500000

/-- Replacing either exponential power by its upper bound contributes a
nonnegative marginal row. The two other gap variables can be ordered
independently of the choice of the spectral chart. -/
def marginalX (u : ℕ → ℝ) : Weights :=
  ⟨u 5, u 5, u 5, u 5, u 4, u 4, u 4, u 4, u 4, u 3, u 3, u 3, u 3, u 2, u 2, u 2, u 1, u 1⟩

theorem marginalX_nonneg (u : ℕ → ℝ) (hu : ∀ a, 0 ≤ u a) :
    Rows (marginalX u) := by
  intro x y z hx hy hz
  have h1 := hu 1
  have h2 := hu 2
  have h3 := hu 3
  have h4 := hu 4
  have h5 := hu 5
  rcases le_total y z with e|e
  · obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le e
    simp only [Boundary, Weights.scale, marginalX, row113, row122, row131, row212, row221, row311]
    repeat' apply And.intro
    all_goals ring_nf; positivity
  · obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le e
    simp only [Boundary, Weights.scale, marginalX, row113, row122, row131, row212, row221, row311]
    repeat' apply And.intro
    all_goals ring_nf; positivity

def marginalY (u : ℕ → ℝ) : Weights :=
  ⟨u 4, u 3, u 2, u 1, u 4, u 3, u 2, u 1, u 0, u 3, u 2, u 1, u 0, u 2, u 1, u 0, u 1, u 0⟩

theorem marginalY_nonneg (u : ℕ → ℝ) (hu : ∀ a, 0 ≤ u a) :
    Rows (marginalY u) := by
  intro x y z hx hy hz
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  have h3 := hu 3
  have h4 := hu 4
  rcases le_total x y with e|e
  · obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le e
    simp only [Boundary, Weights.scale, marginalY, row113, row122, row131, row212, row221, row311]
    repeat' apply And.intro
    all_goals ring_nf; positivity
  · obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le e
    simp only [Boundary, Weights.scale, marginalY, row113, row122, row131, row212, row221, row311]
    repeat' apply And.intro
    all_goals ring_nf; positivity

def adjusted (u v : ℕ → ℝ) (a b c : ℝ) (w : Weights) : Weights :=
  ⟨w.w014 - c * (u 5 * b^4 + a^5 * v 4),
   w.w023 - c * (u 5 * b^3 + a^5 * v 3),
   w.w032 - c * (u 5 * b^2 + a^5 * v 2),
   w.w041 - c * (u 5 * b^1 + a^5 * v 1),
   w.w104 - c * (u 4 * b^4 + a^4 * v 4),
   w.w113 - c * (u 4 * b^3 + a^4 * v 3),
   w.w122 - c * (u 4 * b^2 + a^4 * v 2),
   w.w131 - c * (u 4 * b^1 + a^4 * v 1),
   w.w140 - c * (u 4 * b^0 + a^4 * v 0),
   w.w203 - c * (u 3 * b^3 + a^3 * v 3),
   w.w212 - c * (u 3 * b^2 + a^3 * v 2),
   w.w221 - c * (u 3 * b^1 + a^3 * v 1),
   w.w230 - c * (u 3 * b^0 + a^3 * v 0),
   w.w302 - c * (u 2 * b^2 + a^2 * v 2),
   w.w311 - c * (u 2 * b^1 + a^2 * v 1),
   w.w320 - c * (u 2 * b^0 + a^2 * v 0),
   w.w401 - c * (u 1 * b^1 + a^1 * v 1),
   w.w410 - c * (u 1 * b^0 + a^1 * v 0)⟩

theorem rows_of_adjusted (u v : ℕ → ℝ) {a b c : ℝ} (w : Weights)
    (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : Rows (adjusted u v a b c w)) : Rows w := by
  intro x y z hx hy hz
  have h1 := marginalX_nonneg u hu x y (b*z) hx hy (mul_nonneg hb hz)
  have h2 := marginalY_nonneg v hv x (a*y) (a*z) hx (mul_nonneg ha hy) (mul_nonneg ha hz)
  have h3 := h x y z hx hy hz
  simp only [Boundary, row113, row122, row131, row212, row221, row311,
    Weights.scale, marginalX, marginalY, adjusted] at h1 h2 h3 ⊢
  obtain ⟨p,q,r,s,t,l⟩ := h1
  obtain ⟨p',q',r',s',t',l'⟩ := h2
  obtain ⟨p'',q'',r'',s'',t'',l''⟩ := h3
  repeat' apply And.intro
  · convert add_nonneg p'' (mul_nonneg hc (add_nonneg p p')) using 1
    ring
  · convert add_nonneg q'' (mul_nonneg hc (add_nonneg q q')) using 1
    ring
  · convert add_nonneg r'' (mul_nonneg hc (add_nonneg r r')) using 1
    ring
  · convert add_nonneg s'' (mul_nonneg hc (add_nonneg s s')) using 1
    ring
  · convert add_nonneg t'' (mul_nonneg hc (add_nonneg t t')) using 1
    ring
  · convert add_nonneg l'' (mul_nonneg hc (add_nonneg l l')) using 1
    ring

end

end RefinedBMV.Phase7H.Envelope
