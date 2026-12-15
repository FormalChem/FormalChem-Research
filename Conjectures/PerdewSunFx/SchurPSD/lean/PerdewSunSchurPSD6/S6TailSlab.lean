import PerdewSunSchurPSD6.S6Laguerre
import PerdewSunSchurPSD6.S6ComplexGram
import PerdewSunSchurPSD6.S6SlowRay

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open scoped BigOperators

namespace PerdewSunSchurPSD6

/-! ## Explicit tail-slab certificate

The tail of the reduced slice is certified slab by slab.  Each slab is a temporal interval
`(a₀, t_hi]` (`a₀ = 0` for the slab that touches the origin) with **its own** radial cutoff
`U_slab`, so that the cover may double the cutoff band by band exactly as
`verify_m1_laguerre.cpp:929-939` does (`U, 2U, 4U, …`).  The cover `TailCoverOK` therefore checks
each slab's `U_slab` individually instead of forcing one global cutoff on all of them.

The certificate is **one-sided**: the frozen block kernels are not bounded below by `-κ/u` (the
isolated slowest-ray block has a negative contact column that diverges as `u → 0⁺`; see
`S6SlowRay.slowRay_kernel_decomp`), so only an upper bound `K(t,u) ≤ κ/u` (or `≤ κ`) is available
and is all that is used here.

Three ingredients are wired together:

* **the canonical direct-column decomposition of `ComplexCertSpec`** (`complexDirectCol`,
  `complexNonDirectKernel` and the exact identity
  `complexOffDiagKernel_eq_direct_add_nondirect`).  The split is *structural*: every Hermitian block
  form is cut along the index set `Option ι × Option ι` into the direct unscaled contact column
  `(some i, none)` and the remaining entries `(none, some j)`, `(some i, some j)` (the diagonal
  `(none, none)` vanishes).  Unlike an existential split it cannot be chosen vacuously, so no
  loophole of the form `K_direct = 0`, `K_rem = K` survives.
* **`TailSlabKernelOK s cs`**, the kernel obligation of a slab, bound *directly* to `cs`: on the
  zero-endpoint branch it asks for the nonpositivity of `complexDirectCol cs` and the bound
  `complexNonDirectKernel cs ≤ remDen`; on the positive-endpoint branch for the one-sided bound
  `complexOffDiagKernel cs 1 ≤ den`.
* **the two exact branches**, matching `stage5_track_5a_push/verify_m1_laguerre.cpp:471-626`:
  * `a₀ > 0` (`tailSlab_pos_sound`): a one-sided kernel bound `K ≤ κ` on `(a₀, t_hi] × [U_slab, ∞)`
    with the slab budget `1/U_slab + 2κ ≤ α (1 + a₀)` yields `tailResidual ≤ 0`; the factor
    `1 + a₀` is exactly the slack that pays for the unscaled `t`-dependence at the left endpoint.
  * `a₀ = 0` (`tailSlab_zero_sound`): a decomposition `K = K_direct + K_rem` with the direct column
    absorbed (`K_direct ≤ 0`, the slowest Yukawa mode dominating the contact column) and
    `K_rem ≤ remDen`, with the budget `1/U_slab + 2 remDen ≤ α` (no division by `a₀` anywhere).

A profile-free variant (`tailSlab_sound`, one-sided `K ≤ κ/u`) is kept so that `zeroComplexSpec`
(`K ≡ 0`, `κ = 0`, `α = 1`, `U_slab = 1`) discharges its slab obligations by `decide +kernel`. -/

/-- Profile-free one-sided tail data: radial cutoff `U_slab`, damping `alpha` and tail weight
`kappa` of the bound `K(t,u) ≤ kappa / u`. -/
structure TailData where
  /-- Radial cutoff `U_slab` of the slab. -/
  Uslab : ℚ
  /-- Damping `α` of the residual. -/
  alpha : ℚ
  /-- One-sided profile weight `κ` of the bound `K ≤ κ / u`. -/
  kappa : ℚ
  deriving DecidableEq, Repr

/-- The explicit, decidable tail condition: positivity and the one-sided cutoff budget
`1 + 2κ ≤ α U_slab` (equivalently `(1/2 + κ)/U_slab ≤ α/2`). -/
@[reducible] def TailOK (d : TailData) : Prop :=
  0 < d.Uslab ∧ 0 < d.alpha ∧ 0 ≤ d.kappa ∧ 1 + 2 * d.kappa ≤ d.alpha * d.Uslab

instance (d : TailData) : Decidable (TailOK d) := by
  unfold TailOK
  infer_instance

theorem tailOK_Uslab_pos {d : TailData} (h : TailOK d) : (0 : ℚ) < d.Uslab := h.1

theorem tailOK_alpha_pos {d : TailData} (h : TailOK d) : (0 : ℚ) < d.alpha := h.2.1

theorem tailOK_kappa_nonneg {d : TailData} (h : TailOK d) : 0 ≤ d.kappa := h.2.2.1

/-- The one-sided cutoff budget `1 + 2 κ ≤ α U_slab` in real arithmetic. -/
theorem tailOK_budget {d : TailData} (h : TailOK d) :
    1 + 2 * (d.kappa : ℝ) ≤ (d.alpha : ℝ) * (d.Uslab : ℝ) := by
  have hb := h.2.2.2
  have hcast : ((1 + 2 * d.kappa : ℚ) : ℝ) ≤ ((d.alpha * d.Uslab : ℚ) : ℝ) := by
    exact_mod_cast hb
  push_cast at hcast ⊢
  exact hcast

/-- The cutoff already dominates `1 / α`, because `κ ≥ 0`. -/
theorem tailOK_inv_alpha_le {d : TailData} (h : TailOK d) :
    1 / (d.alpha : ℝ) ≤ (d.Uslab : ℝ) := by
  have ha : (0 : ℝ) < (d.alpha : ℝ) := by exact_mod_cast tailOK_alpha_pos h
  have hb := tailOK_budget h
  have hk : (0 : ℝ) ≤ (d.kappa : ℝ) := by exact_mod_cast tailOK_kappa_nonneg h
  rw [div_le_iff₀ ha]
  nlinarith

/-- Kernel-level residual `2t³ (1/(2u) + K(t,u) - (α/2)(1+t))`. -/
def tailResidual (α : ℝ) (K : ℝ → ℝ → ℝ) (t u : ℝ) : ℝ :=
  2 * t ^ 3 * (1 / (2 * u) + K t u - α / 2 * (1 + t))

/-- **Tail-slab soundness (profile-free one-sided, no circular hypothesis).**  If the tail kernel
satisfies the one-sided bound `K ≤ κ/u` on `u ≥ U_slab`, then the residual is nonpositive for
every `0 < t ≤ 1`, `u ≥ U_slab`, where `U_slab` is an explicit rational function of `(α, κ)`. -/
theorem tailSlab_sound (d : TailData) (hOK : TailOK d) (K : ℝ → ℝ → ℝ)
    (hK : ∀ t u : ℝ, 0 < t → t ≤ 1 → (d.Uslab : ℝ) ≤ u → K t u ≤ (d.kappa : ℝ) / u) :
    ∀ t u : ℝ, 0 < t → t ≤ 1 → (d.Uslab : ℝ) ≤ u → tailResidual (d.alpha : ℝ) K t u ≤ 0 := by
  have ha : (0 : ℝ) < (d.alpha : ℝ) := by exact_mod_cast tailOK_alpha_pos hOK
  have hk : (0 : ℝ) ≤ (d.kappa : ℝ) := by exact_mod_cast tailOK_kappa_nonneg hOK
  have hU : (0 : ℝ) < (d.Uslab : ℝ) := by exact_mod_cast tailOK_Uslab_pos hOK
  intro t u _ht _ht1 hu
  have hu' : 0 < u := lt_of_lt_of_le hU hu
  have hKu := hK t u ‹0 < t› ‹t ≤ 1› hu
  have hbound : 1 / (2 * u) + K t u ≤ (1 / 2 + (d.kappa : ℝ)) / u := by
    have h1 : 1 / (2 * u) = (1 / 2) / u := by field_simp
    rw [h1]
    calc (1 / 2) / u + K t u ≤ (1 / 2) / u + (d.kappa : ℝ) / u := by linarith
      _ = (1 / 2 + (d.kappa : ℝ)) / u := by ring
  have hα : (1 / 2 + (d.kappa : ℝ)) / u ≤ (d.alpha : ℝ) / 2 := by
    have hbud := tailOK_budget hOK
    have h2 : (1 / 2 + (d.kappa : ℝ)) / u ≤ (1 / 2 + (d.kappa : ℝ)) / (d.Uslab : ℝ) :=
      div_le_div_of_nonneg_left (by linarith) hU hu
    have h3 : (1 / 2 + (d.kappa : ℝ)) / (d.Uslab : ℝ) ≤ (d.alpha : ℝ) / 2 := by
      rw [div_le_iff₀ hU]
      nlinarith
    exact h2.trans h3
  have hmain : 1 / (2 * u) + K t u - (d.alpha : ℝ) / 2 * (1 + t) ≤ 0 := by
    have h1 : 1 / (2 * u) + K t u ≤ (d.alpha : ℝ) / 2 := hbound.trans hα
    have h2 : (d.alpha : ℝ) / 2 ≤ (d.alpha : ℝ) / 2 * (1 + t) := by nlinarith
    linarith
  unfold tailResidual
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hmain

/-- Scaled slab quantity of the `a₀ > 0` branch: `t (1 - α (1+t) u) + 2 (u A + B)`. -/
def tailSlabScaled (α : ℝ) (A B : ℝ → ℝ → ℝ) (t u : ℝ) : ℝ :=
  t * (1 - α * (1 + t) * u) + 2 * (u * A t u + B t u)

/-- The residual with kernel `A / t + B / (t u)` is exactly `t²/u` times the scaled slab
quantity.  This is the algebraic content of `verify_m1_laguerre.cpp:471-475` ("divide
`t*(1-alpha*(1+t)*u) + 2*(u*A+B) <= 0` by `t*u > 0`"). -/
theorem tailResidual_scaled_eq (α : ℝ) (A B : ℝ → ℝ → ℝ) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    tailResidual α (fun t u => A t u / t + B t u / (t * u)) t u * u
      = t ^ 2 * tailSlabScaled α A B t u := by
  unfold tailResidual tailSlabScaled
  field_simp
  ring

/-- The direct-branch residual identity: with kernel `A + B / u` the residual equals
`t³/u · (1 + 2 (uA + B) - α (1+t) u)`, so absorption of the contact column makes it
nonpositive. -/
theorem tailResidual_direct_eq (α : ℝ) (A B : ℝ → ℝ → ℝ) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    tailResidual α (fun t u => A t u + B t u / u) t u
      = t ^ 3 / u * (1 + 2 * (u * A t u + B t u) - α * (1 + t) * u) := by
  unfold tailResidual
  field_simp

/-- The `a₀ = 0` slab of a vanishing kernel absorbs trivially. -/
theorem directTail_zero : ∀ _t u : ℝ, u * (0 : ℝ) + 0 ≤ 0 := by
  intro _ _
  simp

/-! ## The canonical direct-column decomposition of `ComplexCertSpec`

The index set `Option ι × Option ι` of every Hermitian block form is split *structurally*: the
direct unscaled contact column consists of the entries `(some i, none)` (radial column on the left,
contact amplitude on the right), and everything else — `(none, some j)` and `(some i, some j)` —
is the remainder.  The diagonal entry `(none, none)` of the entry kernels vanishes
(`hermiteEntry6`, `yukawaEntry6` both return `0` there), so the split is exact.  Both pieces are
functions of the certificate alone: no witness can be chosen. -/

/-- Direct unscaled contact column of one Hermitian block form: the entries `(some i, none)`. -/
def cBlockDirectCol {ι : Type} [Fintype ι] (B : CBlock ι) (l : Fin B.rank)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) (a b r : ℝ) : ℂ :=
  ∑ i : ι, star (B.coeff l (some i)) * B.coeff l none * (K a b r (some i) none : ℂ)

/-- Remaining entries of one Hermitian block form: `(none, some j)` and `(some i, some j)`. -/
def cBlockNonDirect {ι : Type} [Fintype ι] (B : CBlock ι) (l : Fin B.rank)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) (a b r : ℝ) : ℂ :=
  (∑ j : ι, star (B.coeff l none) * B.coeff l (some j) * (K a b r none (some j) : ℂ)) +
    ∑ i : ι, ∑ j : ι,
      star (B.coeff l (some i)) * B.coeff l (some j) * (K a b r (some i) (some j) : ℂ)

/-- Block kernel carrying only the direct contact column. -/
def cBlockKernelDirect {ι : Type} [Fintype ι] (B : CBlock ι)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) (a b r : ℝ) : ℂ :=
  ∑ l, B.mode.factor (b / a) * (((a * b : ℝ) : ℂ))⁻¹ * cBlockDirectCol B l K a b r

/-- Block kernel carrying the remaining entries. -/
def cBlockKernelNonDirect {ι : Type} [Fintype ι] (B : CBlock ι)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) (a b r : ℝ) : ℂ :=
  ∑ l, B.mode.factor (b / a) * (((a * b : ℝ) : ℂ))⁻¹ * cBlockNonDirect B l K a b r

/-- Real part of the direct contact column of a block. -/
def cBlockRealDirect {ι : Type} [Fintype ι] (B : CBlock ι)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) (a b r : ℝ) : ℝ :=
  (cBlockKernelDirect B K a b r).re

/-- Real part of the remaining entries of a block. -/
def cBlockRealNonDirect {ι : Type} [Fintype ι] (B : CBlock ι)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) (a b r : ℝ) : ℝ :=
  (cBlockKernelNonDirect B K a b r).re

/-- **Exact splitting of a block form** into its direct contact column and the remaining entries.
The hypothesis `K a b r none none = 0` is what both entry kernels of the certificate satisfy. -/
theorem cBlockForm_eq_direct_add_nondirect {ι : Type} [Fintype ι] (B : CBlock ι) (l : Fin B.rank)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) (a b r : ℝ) (h0 : K a b r none none = 0) :
    cBlockForm B l K a b r
      = cBlockDirectCol B l K a b r + cBlockNonDirect B l K a b r := by
  unfold cBlockForm cBlockDirectCol cBlockNonDirect
  rw [Fintype.sum_option]
  simp only [Fintype.sum_option, h0, Complex.ofReal_zero, mul_zero, zero_add,
    Finset.sum_add_distrib]
  ring

/-- Exact splitting of a block kernel into the direct contact column and the remaining entries. -/
theorem cBlockKernel_eq_direct_add_nondirect {ι : Type} [Fintype ι] (B : CBlock ι)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) (a b r : ℝ) (h0 : K a b r none none = 0) :
    cBlockKernel B K a b r
      = cBlockKernelDirect B K a b r + cBlockKernelNonDirect B K a b r := by
  unfold cBlockKernel cBlockKernelDirect cBlockKernelNonDirect
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by
    rw [cBlockForm_eq_direct_add_nondirect B l K a b r h0]
    ring

/-- Real-part form of the block splitting. -/
theorem cBlockReal_eq_direct_add_nondirect {ι : Type} [Fintype ι] (B : CBlock ι)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) (a b r : ℝ) (h0 : K a b r none none = 0) :
    cBlockReal B K a b r = cBlockRealDirect B K a b r + cBlockRealNonDirect B K a b r := by
  unfold cBlockReal cBlockRealDirect cBlockRealNonDirect
  rw [cBlockKernel_eq_direct_add_nondirect B K a b r h0, Complex.add_re]

/-- **The direct unscaled contact column of the certificate** at `a = 1`, `b = t`, `r = u`: the
`(some i, none)` entries of every Hermite–Laguerre and Yukawa block, i.e. the row `v` against the
contact amplitude `v₀`.  This is the column that the zero-endpoint tail slab must absorb. -/
def complexDirectCol (cs : ComplexCertSpec) (t u : ℝ) : ℝ :=
  (∑ i, cBlockRealDirect (cs.E i) (hermiteEntry6 cs.p) 1 t u) +
    ∑ i, cBlockRealDirect (cs.Y i) (yukawaEntry6 cs.y) 1 t u

/-- **All remaining entries of the certificate** at `a = 1`, `b = t`, `r = u`: the `(none, some j)`
and `(some i, some j)` blocks. -/
def complexNonDirectKernel (cs : ComplexCertSpec) (t u : ℝ) : ℝ :=
  (∑ i, cBlockRealNonDirect (cs.E i) (hermiteEntry6 cs.p) 1 t u) +
    ∑ i, cBlockRealNonDirect (cs.Y i) (yukawaEntry6 cs.y) 1 t u

/-- **The exact algebraic identity of the decomposition**: the frozen off-diagonal kernel is the
direct column plus the remaining entries.  Both summands are fixed functions of `cs`. -/
theorem complexOffDiagKernel_eq_direct_add_nondirect (cs : ComplexCertSpec) (t u : ℝ) :
    complexOffDiagKernel cs 1 t u = complexDirectCol cs t u + complexNonDirectKernel cs t u := by
  have hE : ∀ i, cBlockReal (cs.E i) (hermiteEntry6 cs.p) 1 t u
      = cBlockRealDirect (cs.E i) (hermiteEntry6 cs.p) 1 t u
        + cBlockRealNonDirect (cs.E i) (hermiteEntry6 cs.p) 1 t u :=
    fun i => cBlockReal_eq_direct_add_nondirect _ _ _ _ _ (by simp [hermiteEntry6])
  have hY : ∀ i, cBlockReal (cs.Y i) (yukawaEntry6 cs.y) 1 t u
      = cBlockRealDirect (cs.Y i) (yukawaEntry6 cs.y) 1 t u
        + cBlockRealNonDirect (cs.Y i) (yukawaEntry6 cs.y) 1 t u :=
    fun i => cBlockReal_eq_direct_add_nondirect _ _ _ _ _ (by simp [yukawaEntry6])
  unfold complexOffDiagKernel complexDirectCol complexNonDirectKernel
  rw [Finset.sum_congr rfl fun i _ => hE i, Finset.sum_congr rfl fun i _ => hY i,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

/-- The empty certificate has a vanishing direct contact column. -/
theorem zeroComplexSpec_directCol (t u : ℝ) : complexDirectCol zeroComplexSpec t u = 0 := by
  have h1 : (∑ i : Fin zeroComplexSpec.nBE,
      cBlockRealDirect (zeroComplexSpec.E i) (hermiteEntry6 zeroComplexSpec.p) 1 t u) = 0 :=
    Finset.sum_eq_zero fun i _ => Fin.elim0 i
  have h2 : (∑ i : Fin zeroComplexSpec.nBY,
      cBlockRealDirect (zeroComplexSpec.Y i) (yukawaEntry6 zeroComplexSpec.y) 1 t u) = 0 :=
    Finset.sum_eq_zero fun i _ => Fin.elim0 i
  unfold complexDirectCol
  rw [h1, h2, add_zero]

/-- The empty certificate has vanishing remaining entries. -/
theorem zeroComplexSpec_nonDirect (t u : ℝ) : complexNonDirectKernel zeroComplexSpec t u = 0 := by
  have h1 : (∑ i : Fin zeroComplexSpec.nBE,
      cBlockRealNonDirect (zeroComplexSpec.E i) (hermiteEntry6 zeroComplexSpec.p) 1 t u) = 0 :=
    Finset.sum_eq_zero fun i _ => Fin.elim0 i
  have h2 : (∑ i : Fin zeroComplexSpec.nBY,
      cBlockRealNonDirect (zeroComplexSpec.Y i) (yukawaEntry6 zeroComplexSpec.y) 1 t u) = 0 :=
    Finset.sum_eq_zero fun i _ => Fin.elim0 i
  unfold complexNonDirectKernel
  rw [h1, h2, add_zero]

/-- **Exact direct contact column of `slowRaySpec`**: `-(1/2¹⁸) yukawaSingle (1/256) u / t`.  At
`a = 1`, `b = t`, `r = u` the isolated Yukawa block contributes the fixed width `a = 1/256` on the
contact side, hence the coefficient `-(1/2¹⁸)`, and the dilution factor `1/(a b) = 1/t`. -/
theorem slowRaySpec_directCol_eq {t u : ℝ} (ht : 0 < t) :
    complexDirectCol slowRaySpec t u
      = -(1 / 262144 : ℝ) * PerdewSunSchurPSD.yukawaSingle (1 / 256) u / t := by
  have hE : (∑ i : Fin slowRaySpec.nBE,
      cBlockRealDirect (slowRaySpec.E i) (hermiteEntry6 slowRaySpec.p) 1 t u) = 0 :=
    Finset.sum_eq_zero fun i _ => Fin.elim0 i
  have hb : cBlockRealDirect slowRay (yukawaEntry6 slowRaySpec.y) 1 t u
      = -(1 / 262144 : ℝ) * PerdewSunSchurPSD.yukawaSingle (1 / 256) u / t := by
    simp only [cBlockRealDirect, cBlockKernelDirect, Fin.sum_univ_one, cBlockDirectCol,
      CBlock.coeff, slowRay, yukawaEntry6, CMode.factor, phase_zero, one_mul, mul_one]
    norm_num
    field_simp
  unfold complexDirectCol
  rw [hE, zero_add, Fin.sum_univ_one]
  simpa only [slowRaySpec] using hb

/-- **Exact remaining entries of `slowRaySpec`**: `(-(1/2¹⁸) yukawaSingle (t/256) u
+ (1/64) yukawaPair (1/256) (t/256) u) / t`. -/
theorem slowRaySpec_nonDirect_eq {t u : ℝ} (ht : 0 < t) :
    complexNonDirectKernel slowRaySpec t u
      = (-(1 / 262144 : ℝ) * PerdewSunSchurPSD.yukawaSingle (t / 256) u
          + (1 / 64) * PerdewSunSchurPSD.yukawaPair (1 / 256) (t / 256) u) / t := by
  have hE : (∑ i : Fin slowRaySpec.nBE,
      cBlockRealNonDirect (slowRaySpec.E i) (hermiteEntry6 slowRaySpec.p) 1 t u) = 0 :=
    Finset.sum_eq_zero fun i _ => Fin.elim0 i
  have hb : cBlockRealNonDirect slowRay (yukawaEntry6 slowRaySpec.y) 1 t u
      = (-(1 / 262144 : ℝ) * PerdewSunSchurPSD.yukawaSingle (t / 256) u
          + (1 / 64) * PerdewSunSchurPSD.yukawaPair (1 / 256) (t / 256) u) / t := by
    simp only [cBlockRealNonDirect, cBlockKernelNonDirect, Fin.sum_univ_one, cBlockNonDirect,
      CBlock.coeff, slowRay, yukawaEntry6, CMode.factor, phase_zero, one_mul, mul_one]
    norm_num
    rw [show (1 / 256 : ℝ) * t = t / 256 by ring]
    field_simp
  unfold complexNonDirectKernel
  rw [hE, zero_add, Fin.sum_univ_one]
  simpa only [slowRaySpec] using hb

/-- **The direct contact column of `slowRaySpec` is nonpositive** on `t > 0`, `u > 0`. -/
theorem slowRaySpec_directCol_nonpos {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    complexDirectCol slowRaySpec t u ≤ 0 := by
  rw [slowRaySpec_directCol_eq ht]
  have hy : 0 < PerdewSunSchurPSD.yukawaSingle (1 / 256) u := yukawaSingle_pos (by norm_num) hu
  have hfac : -(1 / 262144 : ℝ) * PerdewSunSchurPSD.yukawaSingle (1 / 256) u / t
      = -((1 / 262144 : ℝ) * PerdewSunSchurPSD.yukawaSingle (1 / 256) u / t) := by ring
  rw [hfac]
  exact neg_nonpos.mpr (div_nonneg (mul_nonneg (by norm_num) hy.le) ht.le)

/-- **The remaining entries of `slowRaySpec` obey the one-sided tail bound** `≤ 10⁻⁶/u`. -/
theorem slowRaySpec_nonDirect_le {t u : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hu : 0 < u) :
    complexNonDirectKernel slowRaySpec t u ≤ (1 / 1000000 : ℝ) / u := by
  rw [slowRaySpec_nonDirect_eq ht]
  have hs : 0 < PerdewSunSchurPSD.yukawaSingle (t / 256) u :=
    yukawaSingle_pos (by positivity) hu
  have hp := yukawaPair_le_scaled (a := 1 / 256) (t := t) (u := u) (by norm_num) ht ht1 hu
  have hp' : PerdewSunSchurPSD.yukawaPair (1 / 256) (t / 256) u
      ≤ (1 / 256 : ℝ) ^ 2 * t / (4 * Real.pi * u) := by
    have he : PerdewSunSchurPSD.yukawaPair (1 / 256) (1 / 256 * t) u
        = PerdewSunSchurPSD.yukawaPair (1 / 256) (t / 256) u := by
      unfold PerdewSunSchurPSD.yukawaPair
      norm_num
      ring_nf
    rw [← he]
    exact hp
  have hnum : -(1 / 262144 : ℝ) * PerdewSunSchurPSD.yukawaSingle (t / 256) u
        + (1 / 64) * PerdewSunSchurPSD.yukawaPair (1 / 256) (t / 256) u
      ≤ (1 / 64) * ((1 / 256 : ℝ) ^ 2 * t / (4 * Real.pi * u)) := by
    have h1 : -(1 / 262144 : ℝ) * PerdewSunSchurPSD.yukawaSingle (t / 256) u ≤ 0 := by nlinarith
    have h2 : (1 / 64) * PerdewSunSchurPSD.yukawaPair (1 / 256) (t / 256) u
        ≤ (1 / 64) * ((1 / 256 : ℝ) ^ 2 * t / (4 * Real.pi * u)) :=
      mul_le_mul_of_nonneg_left hp' (by norm_num)
    linarith
  have hdiv : (-(1 / 262144 : ℝ) * PerdewSunSchurPSD.yukawaSingle (t / 256) u
        + (1 / 64) * PerdewSunSchurPSD.yukawaPair (1 / 256) (t / 256) u) / t
      ≤ (1 / 64) * ((1 / 256 : ℝ) ^ 2 * t / (4 * Real.pi * u)) / t :=
    div_le_div_of_nonneg_right hnum ht.le
  refine hdiv.trans ?_
  have hcancel : (1 / 64) * ((1 / 256 : ℝ) ^ 2 * t / (4 * Real.pi * u)) / t
      = (1 / 256 : ℝ) ^ 2 / (256 * Real.pi * u) := by
    field_simp
    ring
  rw [hcancel]
  have h3 : (1 / 256 : ℝ) ^ 2 / (256 * Real.pi) ≤ (1 / 1000000 : ℝ) := by
    have h1' : (1 / 256 : ℝ) ^ 2 / (256 * Real.pi) ≤ (1 / 256 : ℝ) ^ 2 / (256 * 3) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Real.pi_gt_three])
    exact h1'.trans (by norm_num)
  have h4 : (1 / 256 : ℝ) ^ 2 / (256 * Real.pi * u)
      = ((1 / 256 : ℝ) ^ 2 / (256 * Real.pi)) / u := by
    field_simp
  rw [h4]
  exact div_le_div_of_nonneg_right h3 hu.le

/-- Beyond the cutoff `u ≥ 1` the remaining entries of `slowRaySpec` are bounded by `10⁻⁶`. -/
theorem slowRaySpec_nonDirect_le_const {t u : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hu : 1 ≤ u) :
    complexNonDirectKernel slowRaySpec t u ≤ (1 / 1000000 : ℝ) := by
  refine (slowRaySpec_nonDirect_le ht ht1 (by linarith)).trans ?_
  exact div_le_self (by norm_num) hu

/-! ## Tagged two-branch slabs -/

/-- The two tail branches: the slab touching the origin (direct absorption) and the regular slab
with a positive left endpoint. -/
inductive TailBranch where
  | zeroEndpoint (thi remDen : ℚ) : TailBranch
  | posEndpoint (a0 thi den : ℚ) : TailBranch
  deriving DecidableEq, Repr

/-- A single tagged tail slab: radial cutoff, damping and branch data. -/
structure TailSlabData where
  /-- Radial cutoff `U_slab` of the slab. -/
  Uslab : ℚ
  /-- Damping `α` of the residual. -/
  alpha : ℚ
  /-- Branch tag carrying the temporal endpoints and the kernel weight. -/
  branch : TailBranch
  deriving DecidableEq, Repr

/-- Left temporal endpoint of a slab: `0` on the zero-endpoint branch, `a₀` otherwise. -/
def TailSlabData.tlo (s : TailSlabData) : ℚ :=
  match s.branch with
  | .zeroEndpoint _ _ => 0
  | .posEndpoint a0 _ _ => a0

/-- Right temporal endpoint of a slab. -/
def TailSlabData.thi (s : TailSlabData) : ℚ :=
  match s.branch with
  | .zeroEndpoint thi _ => thi
  | .posEndpoint _ thi _ => thi

/-- The exact, decidable slab condition: positivity plus the branch budget
`1/U_slab + 2κ ≤ α` (zero endpoint) or `1/U_slab + 2κ ≤ α (1 + a₀)` (positive endpoint).

The positive-endpoint branch requires `a₀ < thi` **strictly**: an empty (zero-width) slab carries
no temporal content, so a cover may not pad itself with a slab whose left endpoint reaches its
right endpoint.  Every nonempty slab of a contiguous cover has `a₀ < thi` anyway, so the strict
form loses nothing. -/
@[reducible] def TailSlabOK (d : TailSlabData) : Prop :=
  match d.branch with
  | .zeroEndpoint thi remDen =>
      0 < d.Uslab ∧ 0 < d.alpha ∧ 0 < thi ∧ thi ≤ 1 ∧ 0 ≤ remDen ∧
        1 / d.Uslab + 2 * remDen ≤ d.alpha
  | .posEndpoint a0 thi den =>
      0 < d.Uslab ∧ 0 < d.alpha ∧ 0 < a0 ∧ a0 < thi ∧ thi ≤ 1 ∧ 0 ≤ den ∧
        1 / d.Uslab + 2 * den ≤ d.alpha * (1 + a0)

instance (d : TailSlabData) : Decidable (TailSlabOK d) := by
  obtain ⟨U, a, b⟩ := d
  cases b with
  | zeroEndpoint thi remDen => exact inferInstance
  | posEndpoint a0 thi den => exact inferInstance

/-- Unpacked form of `TailSlabOK` on the zero-endpoint branch. -/
theorem tailSlabOK_zero {U alpha thi remDen : ℚ}
    (h : TailSlabOK ⟨U, alpha, .zeroEndpoint thi remDen⟩) :
    0 < U ∧ 0 < alpha ∧ 0 < thi ∧ thi ≤ 1 ∧ 0 ≤ remDen ∧ 1 / U + 2 * remDen ≤ alpha := by
  simpa only [TailSlabOK] using h

/-- Unpacked form of `TailSlabOK` on the positive-endpoint branch. -/
theorem tailSlabOK_pos {U alpha a0 thi den : ℚ}
    (h : TailSlabOK ⟨U, alpha, .posEndpoint a0 thi den⟩) :
    0 < U ∧ 0 < alpha ∧ 0 < a0 ∧ a0 < thi ∧ thi ≤ 1 ∧ 0 ≤ den ∧
      1 / U + 2 * den ≤ alpha * (1 + a0) := by
  simpa only [TailSlabOK] using h

/-- **No empty positive-endpoint slab is admissible**: `a₀ < thi` fails at `a₀ = thi`. -/
theorem tailSlabOK_pos_ne {U alpha a0 den : ℚ} :
    ¬ TailSlabOK ⟨U, alpha, .posEndpoint a0 a0 den⟩ := by
  intro h
  exact absurd (tailSlabOK_pos h).2.2.2.1 (lt_irrefl a0)

/-- The empty positive-endpoint slab `⟨1, 1, .posEndpoint 1 1 0⟩` is rejected (`decide +kernel`). -/
theorem posEndpoint_empty_rejected : ¬ TailSlabOK ⟨1, 1, .posEndpoint 1 1 0⟩ := by
  decide +kernel

/-- **The temporal interval of an admissible slab** is `(tlo, thi] ⊂ [0, 1]`.  This is the handle
`S6CompactInterior` uses to align each interior band `b` with its tail slab one-to-one
(`b.tlo = sl.tlo`, `b.thi = sl.thi`, `sl.Uslab ≤ b.Uslab`) and the zero-endpoint slab with
`(0, s.t0]`. -/
theorem tailSlab_endpoint_interval {s : TailSlabData} (hOK : TailSlabOK s) :
    0 ≤ s.tlo ∧ s.tlo ≤ s.thi ∧ s.thi ≤ 1 := by
  obtain ⟨U, a, b⟩ := s
  cases b with
  | zeroEndpoint thi remDen =>
      obtain ⟨-, -, hthi, hthi1, -, -⟩ := tailSlabOK_zero hOK
      exact ⟨le_refl 0, by exact_mod_cast hthi.le, by exact_mod_cast hthi1⟩
  | posEndpoint a0 thi den =>
      obtain ⟨-, -, ha0, ha0thi, hthi1, -, -⟩ := tailSlabOK_pos hOK
      exact ⟨by exact_mod_cast ha0.le, by exact_mod_cast ha0thi.le, by exact_mod_cast hthi1⟩

/-- **Positive-endpoint tail slab (`a₀ > 0`), exact branch, one-sided kernel bound.**  On
`a₀ < t ≤ t_hi` with `u ≥ U_slab > 0`, the one-sided bound `K ≤ den` and the slab budget
`1/U_slab + 2 den ≤ α (1 + a₀)` make the residual nonpositive. -/
theorem tailSlab_pos_sound {U alpha a0 thi den : ℚ}
    (hOK : TailSlabOK ⟨U, alpha, .posEndpoint a0 thi den⟩) (K : ℝ → ℝ → ℝ)
    (hK : ∀ t u : ℝ, (a0 : ℝ) < t → t ≤ (thi : ℝ) → (U : ℝ) ≤ u → K t u ≤ (den : ℝ)) :
    ∀ t u : ℝ, (a0 : ℝ) < t → t ≤ (thi : ℝ) → (U : ℝ) ≤ u →
      tailResidual (alpha : ℝ) K t u ≤ 0 := by
  obtain ⟨hU, ha, ha0, _ha0thi, _hthi1, hden, hbud⟩ := tailSlabOK_pos hOK
  have hU' : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  have ha' : (0 : ℝ) < (alpha : ℝ) := by exact_mod_cast ha
  have ha0' : (0 : ℝ) < (a0 : ℝ) := by exact_mod_cast ha0
  have hden' : (0 : ℝ) ≤ (den : ℝ) := by exact_mod_cast hden
  have hbud' : (1 : ℝ) / (U : ℝ) + 2 * (den : ℝ) ≤ (alpha : ℝ) * (1 + (a0 : ℝ)) := by
    have hc : ((1 / U + 2 * den : ℚ) : ℝ) ≤ ((alpha * (1 + a0) : ℚ) : ℝ) := by
      exact_mod_cast hbud
    push_cast at hc
    exact hc
  intro t u hat htu hu
  have hu' : 0 < u := lt_of_lt_of_le hU' hu
  have ht : 0 < t := lt_trans ha0' hat
  have hKu := hK t u hat htu hu
  have hbound : 1 / (2 * u) + K t u ≤ (1 / (2 * (U : ℝ)) + (den : ℝ)) := by
    have h1 : 1 / (2 * u) ≤ 1 / (2 * (U : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hα : 1 / (2 * (U : ℝ)) + (den : ℝ) ≤ (alpha : ℝ) / 2 * (1 + t) := by
    have h2 : 1 / (2 * (U : ℝ)) + (den : ℝ) ≤ (alpha : ℝ) / 2 * (1 + (a0 : ℝ)) := by
      have hhalf : 1 / (2 * (U : ℝ)) = (1 / (U : ℝ)) / 2 := by field_simp
      rw [hhalf]
      linarith
    have h3 : (alpha : ℝ) / 2 * (1 + (a0 : ℝ)) ≤ (alpha : ℝ) / 2 * (1 + t) := by
      nlinarith
    linarith
  have hmain : 1 / (2 * u) + K t u - (alpha : ℝ) / 2 * (1 + t) ≤ 0 := by
    linarith
  unfold tailResidual
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hmain

/-- **Zero-endpoint tail slab (`a₀ = 0`), exact branch.**  With `u ≥ U_slab`, the direct column
is absorbed (`K_direct ≤ 0`, no division by `a₀` anywhere) and the remainder obeys
`K_rem ≤ remDen`, so the budget `1/U_slab + 2 remDen ≤ α` makes the residual nonpositive. -/
theorem tailSlab_zero_sound {U alpha thi remDen : ℚ}
    (hOK : TailSlabOK ⟨U, alpha, .zeroEndpoint thi remDen⟩)
    (K Kd Kr : ℝ → ℝ → ℝ)
    (hdec : ∀ t u : ℝ, K t u = Kd t u + Kr t u)
    (hKd : ∀ t u : ℝ, 0 < t → t ≤ (thi : ℝ) → (U : ℝ) ≤ u → Kd t u ≤ 0)
    (hKr : ∀ t u : ℝ, 0 < t → t ≤ (thi : ℝ) → (U : ℝ) ≤ u → Kr t u ≤ (remDen : ℝ)) :
    ∀ t u : ℝ, 0 < t → t ≤ (thi : ℝ) → (U : ℝ) ≤ u → tailResidual (alpha : ℝ) K t u ≤ 0 := by
  obtain ⟨hU, ha, _hthi, _hthi1, hrem, hbud⟩ := tailSlabOK_zero hOK
  have hU' : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  have ha' : (0 : ℝ) < (alpha : ℝ) := by exact_mod_cast ha
  have hrem' : (0 : ℝ) ≤ (remDen : ℝ) := by exact_mod_cast hrem
  have hbud' : (1 : ℝ) / (U : ℝ) + 2 * (remDen : ℝ) ≤ (alpha : ℝ) := by
    have hc : ((1 / U + 2 * remDen : ℚ) : ℝ) ≤ ((alpha : ℚ) : ℝ) := by
      exact_mod_cast hbud
    push_cast at hc
    exact hc
  intro t u ht htu hu
  have hu' : 0 < u := lt_of_lt_of_le hU' hu
  have hKd' := hKd t u ht htu hu
  have hKr' := hKr t u ht htu hu
  have hbracket : 1 / (2 * u) + K t u - (alpha : ℝ) / 2 * (1 + t) ≤ 0 := by
    rw [hdec t u]
    have h1 : 1 / (2 * u) ≤ 1 / (2 * (U : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : 1 / (2 * (U : ℝ)) + (remDen : ℝ) ≤ (alpha : ℝ) / 2 := by
      have hhalf : 1 / (2 * (U : ℝ)) = (1 / (U : ℝ)) / 2 := by field_simp
      rw [hhalf]
      linarith
    have h3 : (alpha : ℝ) / 2 ≤ (alpha : ℝ) / 2 * (1 + t) := by nlinarith
    linarith
  unfold tailResidual
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hbracket

/-! ## The tagged cover with per-slab radial cutoffs -/

/-- The active form of the direct-column obligation of the zero-endpoint slab: the *canonical*
direct contact column of `cs` is nonpositive on the temporal interval of the slab beyond its own
radial cutoff.  (This replaces an earlier, unused residual-level predicate that was never wired
into the certificate.) -/
def DirectTailNonpos (cs : ComplexCertSpec) (U thi : ℝ) : Prop :=
  ∀ t u : ℝ, 0 < t → t ≤ thi → U ≤ u → complexDirectCol cs t u ≤ 0

/-- **The kernel obligation attached to a single tagged slab**, bound directly to the certificate
`cs`: on the positive-endpoint branch the one-sided bound `complexOffDiagKernel ≤ den`; on the
zero-endpoint branch the nonpositivity of the canonical direct contact column together with the
bound `complexNonDirectKernel ≤ remDen`.

Binding both conjuncts to `cs` closes the vacuous split that an existential `∃ Kd Kr` allows
(`Kd = 0`, `Kr = K`): there is no witness to choose. -/
def TailSlabKernelOK (s : TailSlabData) (cs : ComplexCertSpec) : Prop :=
  match s.branch with
  | .zeroEndpoint thi remDen =>
      DirectTailNonpos cs (s.Uslab : ℝ) (thi : ℝ) ∧
      (∀ t u : ℝ, 0 < t → t ≤ (thi : ℝ) → (s.Uslab : ℝ) ≤ u →
        complexNonDirectKernel cs t u ≤ (remDen : ℝ))
  | .posEndpoint a0 thi den =>
      ∀ t u : ℝ, (a0 : ℝ) < t → t ≤ (thi : ℝ) → (s.Uslab : ℝ) ≤ u →
        complexOffDiagKernel cs 1 t u ≤ (den : ℝ)

/-- **Zero-endpoint slab soundness from the canonical decomposition**: the slab obligation
`TailSlabKernelOK` of a zero-endpoint slab and its admissibility imply the residual bound, with the
direct column `complexDirectCol cs` absorbed. -/
theorem tailSlab_zero_cs_sound {U alpha thi remDen : ℚ}
    (hOK : TailSlabOK ⟨U, alpha, .zeroEndpoint thi remDen⟩) (cs : ComplexCertSpec)
    (hK : TailSlabKernelOK ⟨U, alpha, .zeroEndpoint thi remDen⟩ cs) :
    ∀ t u : ℝ, 0 < t → t ≤ (thi : ℝ) → (U : ℝ) ≤ u →
      tailResidual (alpha : ℝ) (fun t u => complexOffDiagKernel cs 1 t u) t u ≤ 0 := by
  have hK' : DirectTailNonpos cs (U : ℝ) (thi : ℝ) ∧
      ∀ t u : ℝ, 0 < t → t ≤ (thi : ℝ) → (U : ℝ) ≤ u →
        complexNonDirectKernel cs t u ≤ (remDen : ℝ) := by
    simpa only [TailSlabKernelOK] using hK
  exact tailSlab_zero_sound hOK _ (complexDirectCol cs) (complexNonDirectKernel cs)
    (fun t u => complexOffDiagKernel_eq_direct_add_nondirect cs t u)
    (fun t u ht htu hu => hK'.1 t u ht htu hu) hK'.2

/-- **Positive-endpoint slab soundness from the certificate bound**: the one-sided obligation
`complexOffDiagKernel cs 1 ≤ den` of the slab and its admissibility imply the residual bound. -/
theorem tailSlab_pos_cs_sound {U alpha a0 thi den : ℚ}
    (hOK : TailSlabOK ⟨U, alpha, .posEndpoint a0 thi den⟩) (cs : ComplexCertSpec)
    (hK : TailSlabKernelOK ⟨U, alpha, .posEndpoint a0 thi den⟩ cs) :
    ∀ t u : ℝ, (a0 : ℝ) < t → t ≤ (thi : ℝ) → (U : ℝ) ≤ u →
      tailResidual (alpha : ℝ) (fun t u => complexOffDiagKernel cs 1 t u) t u ≤ 0 := by
  have hK' : ∀ t u : ℝ, (a0 : ℝ) < t → t ≤ (thi : ℝ) → (U : ℝ) ≤ u →
      complexOffDiagKernel cs 1 t u ≤ (den : ℝ) := by
    simpa only [TailSlabKernelOK] using hK
  exact tailSlab_pos_sound hOK _ hK'

/-- Contiguity checker for a cover: `lo` is the left endpoint of the current slab and `first`
records whether the current slab is the first one (which must be the zero-endpoint slab).  Each
slab keeps **its own** radial cutoff, checked positive by `TailSlabOK`; nothing forces a common
cutoff, so per-band doubling `U, 2U, 4U, …` is representable. -/
@[reducible] def TailCoverFrom (alpha lo : ℚ) (first : Bool) : List TailSlabData → Prop
  | [] => lo = 1
  | s :: rest =>
      s.alpha = alpha ∧ TailSlabOK s ∧
        (match s.branch with
         | .zeroEndpoint thi _ => lo = 0 ∧ first = true ∧ TailCoverFrom alpha thi false rest
         | .posEndpoint a0 thi _ => first = false ∧ a0 = lo ∧
             TailCoverFrom alpha thi false rest)

/-- The tagged cover of `(0, 1]`: a contiguous chain of slabs with a common damping, each slab
individually admissible (with its own radial cutoff), starting with the zero-endpoint slab and
ending at `t = 1`. -/
@[reducible] def TailCoverOK (alpha : ℚ) (slabs : List TailSlabData) : Prop :=
  TailCoverFrom alpha 0 true slabs

instance (alpha lo : ℚ) (first : Bool) (slabs : List TailSlabData) :
    Decidable (TailCoverFrom alpha lo first slabs) := by
  induction slabs generalizing lo first with
  | nil =>
      unfold TailCoverFrom
      infer_instance
  | cons s rest ih =>
      obtain ⟨U, a, b⟩ := s
      cases b with
      | zeroEndpoint thi remDen =>
          unfold TailCoverFrom
          haveI := ih thi false
          infer_instance
      | posEndpoint a0 thi den =>
          unfold TailCoverFrom
          haveI := ih thi false
          infer_instance

instance (alpha : ℚ) (slabs : List TailSlabData) : Decidable (TailCoverOK alpha slabs) := by
  unfold TailCoverOK
  infer_instance

/-- Every member of a cover is admissible and carries the common damping. -/
theorem tailCoverFrom_mem (alpha lo : ℚ) (first : Bool) :
    ∀ slabs : List TailSlabData, TailCoverFrom alpha lo first slabs →
      ∀ s ∈ slabs, s.alpha = alpha ∧ TailSlabOK s := by
  intro slabs
  induction slabs generalizing lo first with
  | nil =>
      intro hcov s hs
      simp only [TailCoverFrom] at hcov
      simp at hs
  | cons s0 rest ih =>
      intro hcov s hs
      simp only [TailCoverFrom] at hcov
      obtain ⟨halp, hOK, hrest⟩ := hcov
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact ⟨halp, hOK⟩
      · obtain ⟨U, a, b⟩ := s0
        cases b with
        | zeroEndpoint thi remDen =>
            obtain ⟨-, -, hrest'⟩ := hrest
            exact ih thi false hrest' s hs'
        | posEndpoint a0 thi den =>
            obtain ⟨-, -, hrest'⟩ := hrest
            exact ih thi false hrest' s hs'

/-- The cover reaches every `t ∈ (lo, 1]`: some slab contains it on its temporal interval. -/
theorem tailCoverFrom_reaches (alpha lo : ℚ) (first : Bool) :
    ∀ slabs : List TailSlabData, TailCoverFrom alpha lo first slabs → ∀ t : ℝ, (lo : ℝ) < t →
      t ≤ 1 → ∃ sl ∈ slabs,
        (match sl.branch with
         | .zeroEndpoint thi _ => t ≤ (thi : ℝ)
         | .posEndpoint a0 thi _ => (a0 : ℝ) < t ∧ t ≤ (thi : ℝ)) := by
  intro slabs
  induction slabs generalizing lo first with
  | nil =>
      intro hcov t hlt hle
      simp only [TailCoverFrom] at hcov
      subst hcov
      norm_num at hlt
      linarith
  | cons s0 rest ih =>
      intro hcov t hlt hle
      simp only [TailCoverFrom] at hcov
      obtain ⟨-, -, hrest⟩ := hcov
      obtain ⟨U, a, b⟩ := s0
      cases b with
      | zeroEndpoint thi remDen =>
          obtain ⟨-, -, hrest'⟩ := hrest
          by_cases h : t ≤ (thi : ℝ)
          · exact ⟨⟨U, a, .zeroEndpoint thi remDen⟩, by simp, h⟩
          · rw [not_le] at h
            obtain ⟨sl, hsl, hI⟩ := ih thi false hrest' t h hle
            exact ⟨sl, by simp [hsl], hI⟩
      | posEndpoint a0 thi den =>
          obtain ⟨-, ha0lo, hrest'⟩ := hrest
          by_cases h : t ≤ (thi : ℝ)
          · refine ⟨⟨U, a, .posEndpoint a0 thi den⟩, by simp, ?_, h⟩
            rw [ha0lo]
            exact hlt
          · rw [not_le] at h
            obtain ⟨sl, hsl, hI⟩ := ih thi false hrest' t h hle
            exact ⟨sl, by simp [hsl], hI⟩

/-- **Per-slab soundness of the tagged cover.**  Given a per-slab kernel obligation for the same
certificate `cs`, every slab of the cover satisfies the tail residual bound on its own temporal
interval and beyond *its own* radial cutoff.  This is the statement the per-band doubling needs:
no global cutoff is shared. -/
theorem tailCover_perSlab_sound {alpha : ℚ} {slabs : List TailSlabData} {cs : ComplexCertSpec}
    (hcov : TailCoverOK alpha slabs)
    (hOK : ∀ sl ∈ slabs, TailSlabKernelOK sl cs) :
    ∀ sl ∈ slabs, ∀ t u : ℝ,
      (match sl.branch with
       | .zeroEndpoint thi _ => 0 < t ∧ t ≤ (thi : ℝ)
       | .posEndpoint a0 thi _ => (a0 : ℝ) < t ∧ t ≤ (thi : ℝ)) →
      (sl.Uslab : ℝ) ≤ u →
      tailResidual (alpha : ℝ) (fun t u => complexOffDiagKernel cs 1 t u) t u ≤ 0 := by
  intro sl hsl t u hI hu
  have hmem := tailCoverFrom_mem alpha 0 true slabs hcov sl hsl
  obtain ⟨halp, hOKs⟩ := hmem
  obtain ⟨U, a, b⟩ := sl
  have hKs : TailSlabKernelOK ⟨U, a, b⟩ cs := hOK _ hsl
  cases b with
  | zeroEndpoint thi remDen =>
      exact halp ▸ tailSlab_zero_cs_sound hOKs cs hKs t u hI.1 hI.2 hu
  | posEndpoint a0 thi den =>
      exact halp ▸ tailSlab_pos_cs_sound hOKs cs hKs t u hI.1 hI.2 hu

/-- **Global tail-cover soundness.**  If the cover is admissible, every slab carries its kernel
obligation against `cs`, and a single cutoff `U` dominates all the per-slab cutoffs, then the tail
residual is nonpositive on the whole tail `u ≥ U`. -/
theorem tailCover_sound {alpha U : ℚ} {slabs : List TailSlabData} {cs : ComplexCertSpec}
    (hcov : TailCoverOK alpha slabs)
    (hOK : ∀ sl ∈ slabs, TailSlabKernelOK sl cs)
    (hU : ∀ sl ∈ slabs, (sl.Uslab : ℝ) ≤ (U : ℝ)) :
    ∀ t u : ℝ, 0 < t → t ≤ 1 → (U : ℝ) ≤ u →
      tailResidual (alpha : ℝ) (fun t u => complexOffDiagKernel cs 1 t u) t u ≤ 0 := by
  intro t u ht ht1 hUu
  obtain ⟨sl, hsl, hI⟩ := tailCoverFrom_reaches alpha 0 true slabs hcov t (by simpa using ht) ht1
  obtain ⟨Us, al, br⟩ := sl
  have hle : (Us : ℝ) ≤ u := (hU _ hsl).trans hUu
  cases br with
  | zeroEndpoint thi remDen =>
      exact tailCover_perSlab_sound hcov hOK ⟨Us, al, .zeroEndpoint thi remDen⟩ hsl t u
        ⟨ht, hI⟩ hle
  | posEndpoint a0 thi den =>
      exact tailCover_perSlab_sound hcov hOK ⟨Us, al, .posEndpoint a0 thi den⟩ hsl t u
        hI hle

/-! ### Concrete kernel-checked covers -/

/-- A two-slab micro cover of `(0,1]`: `(0, 1/2]` by the zero-endpoint branch and `(1/2, 1]` by
the positive-endpoint branch, with `U_slab = 1` and `alpha = 1`. -/
def microTailSlabs : List TailSlabData :=
  [⟨1, 1, .zeroEndpoint (1 / 2) 0⟩, ⟨1, 1, .posEndpoint (1 / 2) 1 0⟩]

theorem microTailSlabs_ok : TailCoverOK 1 microTailSlabs := by decide +kernel

/-- **A cover cannot be padded with an empty slab**: appending the zero-width positive-endpoint
slab `⟨1, 1, .posEndpoint 1 1 0⟩` (whose left endpoint equals its right endpoint) to the micro
cover is rejected by the kernel checker. -/
theorem microTailSlabs_append_empty_rejected :
    ¬ TailCoverOK 1 (microTailSlabs ++ [⟨1, 1, .posEndpoint 1 1 0⟩]) := by
  decide +kernel

/-- The slowest-ray cover of `(0,1]`: the zero-endpoint slab `(0, 1/16]` with a direct absorption
(remainder weight `10⁻⁶`) followed by the positive-endpoint slab `(1/16, 1]` with the one-sided
bound `10⁻⁶`, at `U_slab = 1` and `alpha = 2` (so `alpha > 1` pays for the unscaled
`t`-dependence). -/
def slowRayTailSlabs : List TailSlabData :=
  [⟨1, 2, .zeroEndpoint (1 / 16) (1 / 1000000)⟩,
   ⟨1, 2, .posEndpoint (1 / 16) 1 (1 / 1000000)⟩]

theorem slowRayTailSlabs_ok : TailCoverOK 2 slowRayTailSlabs := by decide +kernel

/-- A three-slab cover of `(0,1]` with **doubling radial cutoffs** `1, 2, 4`, mirroring the
per-band doubling of `verify_m1_laguerre.cpp:929-939`: the zero-endpoint slab `(0, 1/8]` at
`U_slab = 1`, then `(1/8, 1/2]` at `U_slab = 2`, then `(1/2, 1]` at `U_slab = 4`, all with damping
`alpha = 1` and vanishing weights.  The cover is kernel-checked, which is only possible because
`TailCoverOK` no longer forces a single global cutoff. -/
def doublingTailSlabs : List TailSlabData :=
  [⟨1, 1, .zeroEndpoint (1 / 8) 0⟩,
   ⟨2, 1, .posEndpoint (1 / 8) (1 / 2) 0⟩,
   ⟨4, 1, .posEndpoint (1 / 2) 1 0⟩]

theorem doublingTailSlabs_ok : TailCoverOK 1 doublingTailSlabs := by decide +kernel

/-- The doubling witness really carries the cutoffs `1, 2, 4`. -/
theorem doublingTailSlabs_cutoffs : doublingTailSlabs.map TailSlabData.Uslab = [1, 2, 4] := rfl

/-- The temporal interval of the doubling cover is the contiguous partition
`(0, 1/8] ∪ (1/8, 1/2] ∪ (1/2, 1]`. -/
theorem doublingTailSlabs_endpoints :
    doublingTailSlabs.map TailSlabData.tlo = [0, 1 / 8, 1 / 2] ∧
      doublingTailSlabs.map TailSlabData.thi = [1 / 8, 1 / 2, 1] := ⟨rfl, rfl⟩

/-- The micro cover discharges the obligation of the empty certificate: both slabs are absorbable
because `complexDirectCol zeroComplexSpec ≡ 0` and `complexNonDirectKernel zeroComplexSpec ≡ 0`. -/
theorem zeroComplexSpec_microTailSlabs_kernelOK :
    ∀ sl ∈ microTailSlabs, TailSlabKernelOK sl zeroComplexSpec := by
  intro sl hsl
  simp only [microTailSlabs, List.mem_cons, List.not_mem_nil, or_false] at hsl
  rcases hsl with rfl | rfl
  · refine ⟨?_, ?_⟩
    · intro t u _ _ _
      rw [zeroComplexSpec_directCol]
    · intro t u _ _ _
      rw [zeroComplexSpec_nonDirect]
      norm_num
  · intro t u _ _ _
    rw [complexOffDiagKernel_zero]
    norm_num

/-- The slowest-ray cover discharges the obligation of `slowRaySpec`: the zero-endpoint slab
absorbs the canonical direct contact column (`slowRaySpec_directCol_nonpos`) and bounds the
remainder by `10⁻⁶`, the positive-endpoint slab uses the one-sided kernel bound
`K ≤ 10⁻⁶/u ≤ 10⁻⁶`. -/
theorem slowRaySpec_tailSlabs_kernelOK :
    ∀ sl ∈ slowRayTailSlabs, TailSlabKernelOK sl slowRaySpec := by
  intro sl hsl
  simp only [slowRayTailSlabs, List.mem_cons, List.not_mem_nil, or_false] at hsl
  rcases hsl with rfl | rfl
  · refine ⟨?_, ?_⟩
    · intro t u ht _ _
      exact slowRaySpec_directCol_nonpos ht (by linarith)
    · intro t u ht htu hu
      have hu1 : (1 : ℝ) ≤ u := by simpa using hu
      have ht1 : t ≤ 1 := le_trans htu (by norm_num)
      rw [show ((1 / 1000000 : ℚ) : ℝ) = (1 / 1000000 : ℝ) by norm_num]
      exact slowRaySpec_nonDirect_le_const ht ht1 hu1
  · intro t u ht htu hu
    have ht0 : 0 < t := by linarith
    have ht1 : t ≤ 1 := by simpa using htu
    have hu1 : (1 : ℝ) ≤ u := by simpa using hu
    have hK := slowRay_tail_upper ht0 ht1 (by linarith : (0 : ℝ) < u)
    have hstep : (1 / 1000000 : ℝ) / u ≤ ((1 / 1000000 : ℚ) : ℝ) := by
      rw [show ((1 / 1000000 : ℚ) : ℝ) = (1 / 1000000 : ℝ) by norm_num]
      exact div_le_self (by norm_num) hu1
    exact hK.trans hstep

end PerdewSunSchurPSD6
