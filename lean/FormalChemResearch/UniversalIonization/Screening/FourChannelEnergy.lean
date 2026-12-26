module

public import FormalChemResearch.UniversalIonization.Screening.CoulombLower

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Universal

open MeasureTheory
open scoped InnerProductSpace ENNReal

set_option maxHeartbeats 1000000

/-- The fourth (`ℓ = 3`) equiradial Coulomb channel kernel. The three-channel
    kernel keeps `ℓ = 0,1,2`; adding `exp(-7u)·cosh(su)·P₃(t)` retains the
    `ℓ = 3` multipole with the same physical radial envelope, so that only
    `ℓ ≥ 4` is discarded via positivity. -/
noncomputable def fourChannelKernel (s u t : ℝ) : ℝ :=
  threeChannelKernel s u t + Real.exp (-7*u) * Real.cosh (s*u) * legendre 3 t

theorem fourChannelKernel_decomposition (s u t : ℝ) :
    fourChannelKernel s u t =
      threeChannelKernel s u t + Real.exp (-7*u) * Real.cosh (s*u) * legendre 3 t := rfl

/-- Along the diagonal `t = 1` the four-channel kernel is the geometric sum
    `cosh(su)·(e^{-u}+e^{-3u}+e^{-5u}+e^{-7u})`, since every Legendre
    polynomial evaluates to one at `t = 1`. -/
theorem fourChannelKernel_diagonal (s u : ℝ) :
    fourChannelKernel s u 1 =
      Real.cosh (s*u) * (Real.exp (-u) + Real.exp (-3*u) + Real.exp (-5*u) + Real.exp (-7*u)) := by
  unfold fourChannelKernel threeChannelKernel
  rw [legendre_eval_one]
  ring

/-- Every multipole `ℓ ≥ 4` is PSD for `3 ≤ s ≤ 5`, so it can be discarded when
    bounding the Coulomb quotient from below. This is the `ℓ ≥ 4` restriction of
    the Coulomb-lower positivity lemma, with the retained `ℓ = 3` channel
    excluded from the discarded family. -/
theorem higher_multipole_l4_psd {ι : Type*} [Fintype ι] (u : ι → ℝ) (x : ι → Direction)
    (hx : ∀ i, directionDot (x i) (x i) = 1) {s : ℝ} {l : ℕ}
    (hs3 : 3 ≤ s) (hs5 : s ≤ 5) (hl : 4 ≤ l) :
    FinitePSD (fun i j => Real.exp (-(2 * (l:ℝ) + 1) * |u i - u j|) *
      Real.cosh (s * |u i - u j|) * legendre l (directionDot (x i) (x j))) :=
  higher_multipole_3d_psd u x hx hs3 hs5 (le_trans (by norm_num) hl)

/-- The retained `ℓ = 3` channel carries the physical radial weight
    `exp(-7|u|)·cosh(s|u|)` and is itself PSD for `3 ≤ s ≤ 5`; it is the `ℓ = 3`
    instance of the same positivity lemma. Keeping it explicitly (rather than
    discarding it) is what distinguishes the four-channel certificate from the
    three-channel one. -/
theorem fourth_channel_psd {ι : Type*} [Fintype ι] (u : ι → ℝ) (x : ι → Direction)
    (hx : ∀ i, directionDot (x i) (x i) = 1) {s : ℝ} (hs3 : 3 ≤ s) (hs5 : s ≤ 5) :
    FinitePSD (fun i j => Real.exp (-(2 * (3:ℝ) + 1) * |u i - u j|) *
      Real.cosh (s * |u i - u j|) * legendre 3 (directionDot (x i) (x j))) :=
  higher_multipole_3d_psd u x hx hs3 hs5 (by norm_num)

/-- The `ℓ = 3` angular factor is bounded by one on `[-1,1]`. -/
theorem legendre_three_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : |legendre 3 t| ≤ 1 :=
  abs_legendre_le_one 3 ht

/-- The fourth channel adds `exp(-7u)·cosh(su)·P₃(t)` to the three-channel
    kernel; for `|t| ≤ 1` its contribution is bounded in absolute value by the
    envelope `exp(-7u)·cosh(su)`. -/
theorem fourChannelKernel_sub_three {s u t : ℝ} (ht : |t| ≤ 1) :
    |fourChannelKernel s u t - threeChannelKernel s u t| ≤
      Real.exp (-7*u) * Real.cosh (s*u) := by
  rw [fourChannelKernel_decomposition, add_sub_cancel_left, abs_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ Real.exp (-7*u) * Real.cosh (s*u))]
  exact mul_le_of_le_one_right (by positivity) (legendre_three_abs_le_one ht)

end AtomicIonization.Universal
