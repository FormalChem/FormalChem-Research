import PerdewSunSchurPSD6.S6CompactInterior
import PerdewSunSchurPSD6.S6YukawaUniform
import PerdewSunSchurPSD6.S6ComplexSchur
import PerdewSunSchurPSD6.S6SlowRay
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace PerdewSunSchurPSD6

open MeasureTheory Complex
open scoped BigOperators ComplexConjugate ENNReal

/-! ### Truncation kernel and pairing (used from §1 on) -/

/-- Truncated exchange-hole kernel `1_{Sₙ × Sₙ} P(x,y)`. -/
def s6CutHole {N : ℕ} (γ : PerdewSunSchurPSD.FiniteRankRDM N) (n : ℝ) :
    PerdewSunSchurPSD.PairSpace → ℝ :=
  (PerdewSunSchurPSD.mellinTruncation γ n ×ˢ PerdewSunSchurPSD.mellinTruncation γ n).indicator
    (fun z => PerdewSunSchurPSD.exchangeHole γ z.1 z.2)

/-- The truncated off-diagonal pairing `1_{Sₙ × Sₙ} F(ρ^{1/3}x, ρ^{1/3}y, ‖x-y‖) P(x,y)`. -/
def s6PairF {N : ℕ} (γ : PerdewSunSchurPSD.FiniteRankRDM N) (F : ℝ → ℝ → ℝ → ℝ) (n : ℝ) :
    PerdewSunSchurPSD.PairSpace → ℝ :=
  fun z => F (PerdewSunSchurPSD.densityScale γ z.1) (PerdewSunSchurPSD.densityScale γ z.2)
    ‖z.1 - z.2‖ * s6CutHole γ n z


/-! ## 1. The undamped truncated contact inequality for complex Hermitian blocks

The complex certificate replaces real Mellin coefficients by complex amplitudes.  The Hermitian
Gram `H = V^* V` (`S6ComplexGram`) is positive semidefinite, the Fourier–Bessel decomposition of a
Hermitian block is a finite nonnegative combination of rank-one kernels, and the contact columns of
the certificate contribute the charge `c0C`.  The two lemmas below record exactly this structure on
a truncation set, and the assembly consumes the *proved* truncated contact inequality of
`S6YukawaUniform` (`complex_contact_pair_integrable`,
`complex_contact_psd_on_truncation_proved`) rather than assuming one. -/

/-- **Rank-one truncated contact pairing is nonnegative** (the complex Schur–PSD pairing). -/
theorem truncContact_self_nonneg {N : ℕ} (γ : PerdewSunSchurPSD.FiniteRankRDM N)
    (g : PerdewSunSchurPSD.Space → ℂ) (hg : PerdewSunSchurPSD.AdmissibleTest γ g) :
    0 ≤ (∫ x, ∫ y, (PerdewSunSchurPSD.exchangeHole γ x y : ℂ) * g x * conj (g y)).re :=
  PerdewSunSchurPSD.schur_psd_rank1_nonneg γ g hg

/-- Real scalar multiple of a complex number: `Re (c * z) = c * Re z` for real `c`. -/
theorem re_ofReal_mul (c : ℝ) (z : ℂ) : ((c : ℂ) * z).re = c * z.re := by
  simp [Complex.mul_re]

/-- **Nonnegative combination of rank-one truncated contact pairings.**  This is the pairing of the
Hermitian block `∑ᵢ cᵢ conj(vᵢ x) vᵢ y` against the exchange hole on `S × S`. -/
theorem truncated_contact_psd {N : ℕ} {ι : Type} [Fintype ι]
    (γ : PerdewSunSchurPSD.FiniteRankRDM N) (S : Set PerdewSunSchurPSD.Space)
    (v : ι → PerdewSunSchurPSD.Space → ℂ) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hg : ∀ i, PerdewSunSchurPSD.AdmissibleTest γ (S.indicator (v i))) :
    0 ≤ (∑ i, (c i : ℂ) * ∫ x, ∫ y, (PerdewSunSchurPSD.exchangeHole γ x y : ℂ) *
      S.indicator (v i) x * conj (S.indicator (v i) y)).re := by
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have h : (0 : ℝ) ≤ (∫ x, ∫ y, (PerdewSunSchurPSD.exchangeHole γ x y : ℂ) *
      S.indicator (v i) x * conj (S.indicator (v i) y)).re :=
    truncContact_self_nonneg γ _ (hg i)
  rw [re_ofReal_mul]
  exact mul_nonneg (hc i) h

/-- **Integrability of the complex contact pairing on a density truncation**, exported from
`S6YukawaUniform.complex_contact_pair_integrable` in the shape consumed by the assembly. -/
theorem complex_pair_integrable {N : ℕ} (γ : PerdewSunSchurPSD.FiniteRankRDM N)
    (cs : ComplexCertSpec) {n : ℝ} (hn : 0 < n) :
    Integrable (s6PairF γ (fun a b r => complexOffDiagKernel cs a b r) n) :=
  complex_contact_pair_integrable γ cs hn

/-- **Undamped complex-certificate contact inequality on the density truncation `Sₙ`.**  There is no
damping factor `exp(-ε‖k‖²)` left: the `ε → 0⁺` dominated convergence that removes it is carried by
the Hilbert-space limits of `S6YukawaUniform` (Newton domination by the single integrable profile
`yMajor6 A`) together with the exact confluent double pole `a³/(8π)`.  This is
`S6YukawaUniform.complex_contact_psd_on_truncation_proved` written with the assembly's truncated
pairing `s6PairF`; nothing is assumed. -/
theorem complex_contact_psd_on_mellinTruncation {N : ℕ}
    (γ : PerdewSunSchurPSD.FiniteRankRDM N) (cs : ComplexCertSpec) {n : ℝ} (hn : 0 < n) :
    0 ≤ c0C cs * (∫ x in PerdewSunSchurPSD.mellinTruncation γ n,
        PerdewSunSchurPSD.density γ x ^ (4 / 3 : ℝ)) +
      ∫ z, s6PairF γ (fun a b r => complexOffDiagKernel cs a b r) n z := by
  have hs := PerdewSunSchurPSD.mellinTruncation_nullMeasurable γ n
  have hfun : s6PairF γ (fun a b r => complexOffDiagKernel cs a b r) n
      = (PerdewSunSchurPSD.mellinTruncation γ n ×ˢ
          PerdewSunSchurPSD.mellinTruncation γ n).indicator
          (fun z : PerdewSunSchurPSD.PairSpace =>
            complexOffDiagKernel cs (PerdewSunSchurPSD.densityScale γ z.1)
              (PerdewSunSchurPSD.densityScale γ z.2) ‖z.1 - z.2‖ *
              PerdewSunSchurPSD.exchangeHole γ z.1 z.2) := by
    funext z
    unfold s6PairF s6CutHole
    by_cases hz : z ∈ PerdewSunSchurPSD.mellinTruncation γ n ×ˢ
        PerdewSunSchurPSD.mellinTruncation γ n
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero]
  have hS : NullMeasurableSet (PerdewSunSchurPSD.mellinTruncation γ n ×ˢ
      PerdewSunSchurPSD.mellinTruncation γ n) (volume : Measure PerdewSunSchurPSD.PairSpace) :=
    hs.prod hs
  rw [hfun, integral_indicator₀ hS]
  exact complex_contact_psd_on_truncation_proved γ cs hn

/-! ## 2. The reduced slice inequality from the three region certificates

The three regions are the compact interior `(t₀, 1] × (0, U_slab]`, the tail `u ≥ U_slab` and the
small-scale strip `t ≤ t₀`, `u ≤ U_slab`.  The cleaned certificate carries **per-band** radial
cutoffs: every temporal band `b` tiles its own `(0, b.Uslab]`, and the tagged tail cover matches
every band one-to-one by a slab with the same temporal interval and a dominated cutoff
(`TailCoverMatchesSpec`).  The reduced slice is therefore assembled band by band — for `t` in a
band, `u ≤ b.Uslab` is the interior and `u ≥ sl.Uslab` is the tail slab matched to *that* band, so
the two regions meet at the band's own cutoff and no global `U_slab` survives.  The zero-endpoint
slab of the cover, whose cutoff is dominated by the small-scale cutoff, covers the strip
`t ≤ t₀` beyond that cutoff.

The interior input is taken in two equivalent shapes:

* `reduced_slice_of_interior`, from the per-band interior conclusion `residual ≤ 0`, which is the
  form produced by the DCT–Cauchy–envelope interior theorem
  (`S6CompactInterior.compactInterior_sound_of_phys_dct`);
* `reduced_slice_general`, from the per-leaf signed enclosure `residual ≤ s6Eval + rem`, which
  `S6CompactInterior.compactInterior_band_sound` replays leaf by leaf.

The thresholds are extracted from the certificate; in particular there is no external `htsmall`,
and the tail is driven by the tagged cover rather than by a coarse `TailOK`. -/

/-- Residual of an arbitrary off-diagonal kernel `F`, normalised at the larger scale `a = 1`:
`2t³ (1/(2u) + F 1 t u - (α/2)(1+t))`. -/
def kernelResidual (α : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (t u : ℝ) : ℝ :=
  2 * t ^ 3 * (1 / (2 * u) + F 1 t u - α / 2 * (1 + t))

/-- The general residual restricted to a two-variable kernel is the tail residual. -/
theorem kernelResidual_eq_tail (α : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (t u : ℝ) :
    kernelResidual α F t u = tailResidual α (fun t u => F 1 t u) t u := rfl

/-- The frozen `residual` is the general residual of the Mellin off-diagonal kernel. -/
theorem kernelResidual_mellin (spec : PerdewSunSchurPSD.MellinCertSpec) (α t u : ℝ) :
    kernelResidual α (fun a b r => PerdewSunSchurPSD.mellinOffDiagKernel spec a b r) t u =
      residual spec α t u := rfl

theorem sq_mul_div (h : ℝ → ℝ) {u : ℝ} (hu : u ≠ 0) : u ^ 2 * (h u / u) = u * h u := by
  rcases eq_or_ne (h u) 0 with hh0 | hh0
  · simp [hh0]
  · field_simp

/-- The frozen residual is the tail residual of the off-diagonal kernel. -/
theorem residual_eq_tail (spec : PerdewSunSchurPSD.MellinCertSpec) (α t u : ℝ) :
    residual spec α t u =
      tailResidual α (fun t u => PerdewSunSchurPSD.mellinOffDiagKernel spec 1 t u) t u := rfl

/-- Tail-region residual bound transported to the frozen residual. -/
theorem residual_le_of_tail (spec : PerdewSunSchurPSD.MellinCertSpec) {α t u : ℝ}
    (h : tailResidual α (fun t u => PerdewSunSchurPSD.mellinOffDiagKernel spec 1 t u) t u ≤ 0) :
    residual spec α t u ≤ 0 := by
  rw [residual_eq_tail]
  exact h

/-- **Per-slab kernel obligation for an arbitrary kernel `K`.**  This is the branch-generic form of
`TailSlabKernelOK`, which is bound to a certificate: on the zero-endpoint branch the kernel splits
identically into a direct part that is absorbed (`Kd ≤ 0`) and a remainder bounded by `remDen`; on
the positive-endpoint branch a single one-sided bound `K ≤ den`. -/
def TailSlabKernelOKK (s : TailSlabData) (K : ℝ → ℝ → ℝ) : Prop :=
  match s.branch with
  | .zeroEndpoint thi remDen =>
      ∃ Kd Kr : ℝ → ℝ → ℝ,
        (∀ t u : ℝ, K t u = Kd t u + Kr t u) ∧
        (∀ t u : ℝ, 0 < t → t ≤ (thi : ℝ) → (s.Uslab : ℝ) ≤ u → Kd t u ≤ 0) ∧
        (∀ t u : ℝ, 0 < t → t ≤ (thi : ℝ) → (s.Uslab : ℝ) ≤ u → Kr t u ≤ (remDen : ℝ))
  | .posEndpoint a0 thi den =>
      ∀ t u : ℝ, (a0 : ℝ) < t → t ≤ (thi : ℝ) → (s.Uslab : ℝ) ≤ u → K t u ≤ (den : ℝ)

/-- The temporal side condition of a slab: `t` lies in the (left-open) temporal interval of the
slab. -/
def slabSide (sl : TailSlabData) (t : ℝ) : Prop :=
  match sl.branch with
  | .zeroEndpoint thi _ => (0 : ℝ) < t ∧ t ≤ (thi : ℝ)
  | .posEndpoint a0 thi _ => (a0 : ℝ) < t ∧ t ≤ (thi : ℝ)

/-- A certificate-bound slab obligation implies the generic one for its own canonical kernel. -/
theorem tailSlabKernelOKK_of_cs {sl : TailSlabData} {cs : ComplexCertSpec}
    (h : TailSlabKernelOK sl cs) :
    TailSlabKernelOKK sl (fun t u => complexOffDiagKernel cs 1 t u) := by
  obtain ⟨U, a, b⟩ := sl
  cases b with
  | zeroEndpoint thi remDen =>
      simp only [TailSlabKernelOK] at h
      obtain ⟨h1, h2⟩ := h
      exact ⟨fun t u => complexDirectCol cs t u, fun t u => complexNonDirectKernel cs t u,
        fun t u => complexOffDiagKernel_eq_direct_add_nondirect cs t u, h1, h2⟩
  | posEndpoint a0 thi den =>
      simpa only [TailSlabKernelOK, TailSlabKernelOKK] using h

/-- **Per-slab soundness of the tagged cover for an arbitrary kernel.**  Given a per-slab kernel
obligation for `K`, every slab satisfies the tail residual bound on its own temporal interval and
beyond *its own* radial cutoff. -/
theorem tailCoverK_perSlab_sound {alpha : ℚ} {slabs : List TailSlabData} (K : ℝ → ℝ → ℝ)
    (hcov : TailCoverOK alpha slabs)
    (hOK : ∀ sl ∈ slabs, TailSlabKernelOKK sl K) :
    ∀ sl ∈ slabs, ∀ t u : ℝ, slabSide sl t → (sl.Uslab : ℝ) ≤ u →
      tailResidual (alpha : ℝ) K t u ≤ 0 := by
  intro sl hsl t u hI hu
  obtain ⟨halp, hOKs⟩ := tailCoverFrom_mem alpha 0 true slabs hcov sl hsl
  obtain ⟨U, a, b⟩ := sl
  have hKs : TailSlabKernelOKK ⟨U, a, b⟩ K := hOK _ hsl
  cases b with
  | zeroEndpoint thi remDen =>
      obtain ⟨Kd, Kr, hdec, hKd, hKr⟩ := hKs
      exact halp ▸ tailSlab_zero_sound hOKs K Kd Kr hdec hKd hKr t u hI.1 hI.2 hu
  | posEndpoint a0 thi den =>
      exact halp ▸ tailSlab_pos_sound hOKs K hKs t u hI.1 hI.2 hu

/-- **Per-slab soundness of the tagged cover for a certificate-bound obligation.**  The
certificate form `TailSlabKernelOK` is consumed directly by the two branch theorems
`tailSlab_zero_cs_sound` / `tailSlab_pos_cs_sound`. -/
theorem tailCoverCs_perSlab_sound {alpha : ℚ} {slabs : List TailSlabData} {cs : ComplexCertSpec}
    (hcov : TailCoverOK alpha slabs) (hOK : ∀ sl ∈ slabs, TailSlabKernelOK sl cs) :
    ∀ sl ∈ slabs, ∀ t u : ℝ, slabSide sl t → (sl.Uslab : ℝ) ≤ u →
      tailResidual (alpha : ℝ) (fun t u => complexOffDiagKernel cs 1 t u) t u ≤ 0 := by
  intro sl hsl t u hI hu
  obtain ⟨halp, hOKs⟩ := tailCoverFrom_mem alpha 0 true slabs hcov sl hsl
  obtain ⟨U, a, b⟩ := sl
  have hKs : TailSlabKernelOK ⟨U, a, b⟩ cs := hOK _ hsl
  cases b with
  | zeroEndpoint thi remDen =>
      exact halp ▸ tailSlab_zero_cs_sound hOKs cs hKs t u hI.1 hI.2 hu
  | posEndpoint a0 thi den =>
      exact halp ▸ tailSlab_pos_cs_sound hOKs cs hKs t u hI.1 hI.2 hu

/-- **Global tail-cover soundness for an arbitrary kernel**, driven by a single cutoff `U`
dominating every per-slab cutoff. -/
theorem tailCoverK_sound {alpha U : ℚ} {slabs : List TailSlabData} (K : ℝ → ℝ → ℝ)
    (hcov : TailCoverOK alpha slabs) (hOK : ∀ sl ∈ slabs, TailSlabKernelOKK sl K)
    (hU : ∀ sl ∈ slabs, (sl.Uslab : ℝ) ≤ (U : ℝ)) :
    ∀ t u : ℝ, 0 < t → t ≤ 1 → (U : ℝ) ≤ u → tailResidual (alpha : ℝ) K t u ≤ 0 := by
  intro t u ht ht1 hUu
  obtain ⟨sl, hsl, hI⟩ := tailCoverFrom_reaches alpha 0 true slabs hcov t (by simpa using ht) ht1
  obtain ⟨Us, al, br⟩ := sl
  have hle : (Us : ℝ) ≤ u := (hU _ hsl).trans hUu
  cases br with
  | zeroEndpoint thi remDen =>
      exact tailCoverK_perSlab_sound K hcov hOK ⟨Us, al, .zeroEndpoint thi remDen⟩ hsl t u
        ⟨ht, hI⟩ hle
  | posEndpoint a0 thi den =>
      exact tailCoverK_perSlab_sound K hcov hOK ⟨Us, al, .posEndpoint a0 thi den⟩ hsl t u hI hle

/-- **Reduced slice from the per-band interior conclusion.**  For `t` in a temporal band `b` the
interior supplies `u ≤ b.Uslab` and the tail slab matched to `b` supplies `u ≥ sl.Uslab`; the
small-scale strip is covered by the small-scale certificate up to `small.Uslab` and by the
zero-endpoint slab beyond it. -/
theorem reduced_slice_of_interior (F : ℝ → ℝ → ℝ → ℝ) (s : S6RatSpec)
    (hOK : CompactInteriorOK s) (hSmall : SmallScaleOK s.small)
    (h : ℝ → ℝ) (hh : ∀ u, 0 ≤ h u)
    (hprof : ∀ u : ℝ, 0 < u → u ≤ (s.small.Uslab : ℝ) → (s.small.hmin : ℝ) ≤ h u)
    (hint : ∀ b ∈ s.bands, ∀ t u : ℝ, (b.tlo : ℝ) < t → t ≤ (b.thi : ℝ) → 0 < u →
      u ≤ (b.Uslab : ℝ) →
        kernelResidual (s.alpha : ℝ) F t u - h u / u - t ^ 6 * h (t * u) / u ≤ 0)
    (htail : ∀ sl ∈ s.tailSlabs, ∀ t u : ℝ, slabSide sl t → (sl.Uslab : ℝ) ≤ u →
      tailResidual (s.alpha : ℝ) (fun t u => F 1 t u) t u ≤ 0)
    (hS : ∀ t u : ℝ, 0 < t → t ≤ (s.small.t0 : ℝ) → 0 < u → u ≤ (s.small.Uslab : ℝ) →
      t * u * F 1 t u ≤ (s.small.boundM : ℝ)) :
    ∀ θ ∈ Set.Ioc (0 : ℝ) 1, ∀ u > 0,
      kernelResidual (s.alpha : ℝ) F θ u
        ≤ h u / u + θ ^ 7 * (h (θ * u) / (θ * u)) := by
  have hmatch := compactInteriorOK_matches hOK
  have hαsmall := compactInteriorOK_small_alpha hOK
  have htsmall := compactInteriorOK_small_t0 hOK
  have htree := compactInteriorOK_tree hOK
  obtain ⟨sl0, rest, hsl⟩ := tailCoverMatchesSpec_cons hmatch
  obtain ⟨hsl0tlo, hsl0thi, hsl0U⟩ := zeroSlabMatches_elim (tailCoverMatchesSpec_zero hmatch hsl)
  have hsl0mem : sl0 ∈ s.tailSlabs := by rw [hsl]; exact List.mem_cons_self
  have hbandsMatch := tailCoverMatchesSpec_bands hmatch hsl
  intro θ hθ u hu
  have huθ : 0 < θ * u := mul_pos hθ.1 hu
  have hrhs : (0 : ℝ) ≤ h u / u + θ ^ 7 * (h (θ * u) / (θ * u)) := by
    have h1 : (0 : ℝ) ≤ h u / u := div_nonneg (hh u) hu.le
    have h2 : (0 : ℝ) ≤ h (θ * u) / (θ * u) := div_nonneg (hh _) huθ.le
    have h3 : (0 : ℝ) ≤ θ ^ 7 := pow_nonneg hθ.1.le 7
    nlinarith [mul_nonneg h3 h2]
  have hkey : θ ^ 6 * h (θ * u) / u = θ ^ 7 * (h (θ * u) / (θ * u)) := by
    field_simp
  by_cases hts : θ ≤ (s.small.t0 : ℝ)
  · -- left of the interior threshold: the strip or the zero-endpoint slab
    by_cases huU : u ≤ (s.small.Uslab : ℝ)
    · -- small-scale strip
      have hres := smallScale_profile_sound s.small hSmall (fun t u => F 1 t u) h hS hh hprof
        θ u hθ.1 hts hu huU
      have hα' : (s.small.alpha : ℝ) = (s.alpha : ℝ) := by rw [hαsmall]
      rw [hα'] at hres
      rw [smallScaleResidual_eq_tailResidual] at hres
      rw [kernelResidual_eq_tail (s.alpha : ℝ) F]
      rw [hkey] at hres
      exact hres
    · -- tail: the zero-endpoint slab of the cover is `(0, t₀]` with cutoff `≤ small.Uslab`
      have hts' : θ ≤ (s.t0 : ℝ) := by rw [← htsmall]; exact hts
      have hI : slabSide sl0 θ := by
        rcases hb0 : sl0.branch with thi | ⟨a0, thi, den⟩
        · have hthi : (thi : ℚ) = s.t0 := by simpa [TailSlabData.thi, hb0] using hsl0thi
          unfold slabSide
          rw [hb0]
          exact ⟨hθ.1, by rw [hthi]; exact hts'⟩
        · have htlo : (a0 : ℚ) = 0 := by simpa [TailSlabData.tlo, hb0] using hsl0tlo
          have hthi : (thi : ℚ) = s.t0 := by simpa [TailSlabData.thi, hb0] using hsl0thi
          unfold slabSide
          rw [hb0]
          exact ⟨by rw [htlo]; push_cast; exact hθ.1, by rw [hthi]; exact hts'⟩
      have hUle' : (sl0.Uslab : ℝ) ≤ u := by
        have h1 : (sl0.Uslab : ℝ) ≤ (s.small.Uslab : ℝ) := by exact_mod_cast hsl0U
        linarith
      exact (htail sl0 hsl0mem θ u hI hUle').trans hrhs
  · -- compact interior: band by band, with the matched slab beyond the band cutoff
    have ht0 : (s.t0 : ℝ) < θ := by rw [← htsmall]; exact not_le.mp hts
    obtain ⟨p, hp, hp1, hp2⟩ := chainCheck_sound (s.bands.map fun b => (b.tlo, b.thi)) s.t0 1
      (by simpa [replayTree] using htree) θ ht0 (by simpa using hθ.2)
    obtain ⟨b, hb, hbeq⟩ := List.mem_map.mp hp
    obtain ⟨hbteq1, hbteq2⟩ := Prod.mk.inj hbeq
    have hband1 : (b.tlo : ℝ) < θ := by rw [hbteq1]; exact hp1
    have hband2 : θ ≤ (b.thi : ℝ) := by rw [hbteq2]; exact hp2
    obtain ⟨sl, hsl', hsl1, hsl2, hslU⟩ := bandsMatchedByTail_elim hbandsMatch b hb
    have hslmem : sl ∈ s.tailSlabs := by rw [hsl]; exact List.mem_cons_of_mem _ hsl'
    by_cases huU : u ≤ (b.Uslab : ℝ)
    · have hres := hint b hb θ u hband1 hband2 hu huU
      rw [← hkey]
      linarith
    · have hcond : slabSide sl θ := by
        rcases hb0 : sl.branch with thi | ⟨a0, thi, den⟩
        · have hthi : (thi : ℚ) = b.thi := by simpa [TailSlabData.thi, hb0] using hsl2
          unfold slabSide
          rw [hb0]
          exact ⟨hθ.1, by rw [hthi]; exact hband2⟩
        · have htlo : (a0 : ℚ) = b.tlo := by simpa [TailSlabData.tlo, hb0] using hsl1
          have hthi : (thi : ℚ) = b.thi := by simpa [TailSlabData.thi, hb0] using hsl2
          unfold slabSide
          rw [hb0]
          exact ⟨by rw [htlo]; exact hband1, by rw [hthi]; exact hband2⟩
      have hUle' : (sl.Uslab : ℝ) ≤ u := by
        have h1 : (sl.Uslab : ℝ) ≤ (b.Uslab : ℝ) := by exact_mod_cast hslU
        linarith
      exact (htail sl hslmem θ u hcond hUle').trans hrhs

/-- **Per-band residual bound from a per-leaf signed enclosure.**  Every point of the band's radial
interval falls into one leaf of its replay, whose signed enclosure and replay close the bound. -/
theorem bandResidual_of_leaf (s : S6RatSpec) (hOK : CompactInteriorOK s) (R : ℝ → ℝ → ℝ)
    (henc : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
      (z.ta : ℝ) < t → t ≤ (z.tb : ℝ) → (z.uc : ℝ) < u → u ≤ (z.ud : ℝ) →
        R t u ≤ s6Eval z.poly t u + (z.rem : ℝ)) :
    ∀ b ∈ s.bands, ∀ t u : ℝ, (b.tlo : ℝ) < t → t ≤ (b.thi : ℝ) → 0 < u →
      u ≤ (b.Uslab : ℝ) → R t u ≤ 0 := by
  have hbandsall := compactInteriorOK_bands hOK
  rw [List.all_eq_true] at hbandsall
  intro b hb t u h1 h2 h3 h4
  have hcheck : S6Band.check b = true := hbandsall b hb
  obtain ⟨z, hzmem, hz1, hz2⟩ := chainCheck_sound (b.boxes.map fun z => (z.uc, z.ud)) 0 b.Uslab
    (bandCheck_chain hcheck) u (by simpa using h3) h4
  obtain ⟨z', hz'mem, hz'eq⟩ := List.mem_map.mp hzmem
  obtain ⟨hcueq, hudueq⟩ := Prod.mk.inj hz'eq
  have hz1' : (z'.uc : ℝ) < u := by rw [hcueq]; exact hz1
  have hz2' : u ≤ (z'.ud : ℝ) := by rw [hudueq]; exact hz2
  obtain ⟨hvalid, hta', htb', hreplay⟩ := bandCheck_boxes hcheck z' hz'mem
  obtain ⟨hta0q, _, huc0q, _, _, _⟩ := (s6Box_valid_iff z').mp hvalid
  have hta0 : (0 : ℝ) ≤ (z'.ta : ℝ) := by exact_mod_cast hta0q
  have huc0 : (0 : ℝ) ≤ (z'.uc : ℝ) := by exact_mod_cast huc0q
  have hta_t : (z'.ta : ℝ) < t := by rw [hta']; exact h1
  have htb_t : t ≤ (z'.tb : ℝ) := by rw [htb']; exact h2
  have hleaf := henc b hb z' hz'mem t u hta_t htb_t hz1' hz2'
  have hpoly := s6Eval_le_boxUpper z' hta0 (le_of_lt hta_t) htb_t huc0 (le_of_lt hz1') hz2'
  have hreplay' : s6BoxUpper z' + z'.rem ≤ 0 := by
    unfold replayBox at hreplay
    exact of_decide_eq_true hreplay
  have hsign' : (s6BoxUpper z' : ℝ) + (z'.rem : ℝ) ≤ 0 := by
    have hcast : ((s6BoxUpper z' + z'.rem : ℚ) : ℝ) ≤ ((0 : ℚ) : ℝ) := by
      exact_mod_cast hreplay'
    push_cast at hcast
    exact hcast
  linarith

/-- **Reduced slice from the per-leaf signed enclosure** (`compactInterior_band_sound`). -/
theorem reduced_slice_general (F : ℝ → ℝ → ℝ → ℝ) (s : S6RatSpec)
    (hOK : CompactInteriorOK s) (hSmall : SmallScaleOK s.small)
    (h : ℝ → ℝ) (hh : ∀ u, 0 ≤ h u)
    (hprof : ∀ u : ℝ, 0 < u → u ≤ (s.small.Uslab : ℝ) → (s.small.hmin : ℝ) ≤ h u)
    (henc : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
      (z.ta : ℝ) < t → t ≤ (z.tb : ℝ) → (z.uc : ℝ) < u → u ≤ (z.ud : ℝ) →
        kernelResidual (s.alpha : ℝ) F t u - h u / u
          - t ^ 6 * h (t * u) / u ≤ s6Eval z.poly t u + (z.rem : ℝ))
    (htail : ∀ sl ∈ s.tailSlabs, ∀ t u : ℝ, slabSide sl t → (sl.Uslab : ℝ) ≤ u →
      tailResidual (s.alpha : ℝ) (fun t u => F 1 t u) t u ≤ 0)
    (hS : ∀ t u : ℝ, 0 < t → t ≤ (s.small.t0 : ℝ) → 0 < u → u ≤ (s.small.Uslab : ℝ) →
      t * u * F 1 t u ≤ (s.small.boundM : ℝ)) :
    ∀ θ ∈ Set.Ioc (0 : ℝ) 1, ∀ u > 0,
      kernelResidual (s.alpha : ℝ) F θ u
        ≤ h u / u + θ ^ 7 * (h (θ * u) / (θ * u)) :=
  reduced_slice_of_interior F s hOK hSmall h hh hprof
    (bandResidual_of_leaf s hOK
      (fun t u => kernelResidual (s.alpha : ℝ) F t u - h u / u
        - t ^ 6 * h (t * u) / u) henc)
    htail hS

/-- **Reduced slice inequality for a complex certificate** (per-leaf enclosure form), with the tail
and strip obligations bound to `cs` itself. -/
theorem reduced_slice_cs (cs : ComplexCertSpec) (s : S6RatSpec)
    (hOK : CompactInteriorOK s) (hSmall : SmallScaleOK s.small)
    (h : ℝ → ℝ) (hh : ∀ u, 0 ≤ h u)
    (hprof : ∀ u : ℝ, 0 < u → u ≤ (s.small.Uslab : ℝ) → (s.small.hmin : ℝ) ≤ h u)
    (henc : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
      (z.ta : ℝ) < t → t ≤ (z.tb : ℝ) → (z.uc : ℝ) < u → u ≤ (z.ud : ℝ) →
        kernelResidual (s.alpha : ℝ) (fun a b r => complexOffDiagKernel cs a b r) t u
          - h u / u - t ^ 6 * h (t * u) / u ≤ s6Eval z.poly t u + (z.rem : ℝ))
    (hTailK : ∀ sl ∈ s.tailSlabs, TailSlabKernelOK sl cs)
    (hS : SmallScaleKernelOK s.small cs) :
    ∀ θ ∈ Set.Ioc (0 : ℝ) 1, ∀ u > 0,
      kernelResidual (s.alpha : ℝ) (fun a b r => complexOffDiagKernel cs a b r) θ u
        ≤ h u / u + θ ^ 7 * (h (θ * u) / (θ * u)) := by
  exact reduced_slice_general (fun a b r => complexOffDiagKernel cs a b r) s hOK hSmall h hh hprof
    henc (tailCoverCs_perSlab_sound (compactInteriorOK_cover hOK) hTailK) hS

/-- **Reduced slice inequality for a complex certificate** from the per-band interior conclusion,
which is the shape produced by `compactInterior_sound_of_phys_dct`. -/
theorem reduced_slice_cs_of_interior (cs : ComplexCertSpec) (s : S6RatSpec)
    (hOK : CompactInteriorOK s) (hSmall : SmallScaleOK s.small)
    (h : ℝ → ℝ) (hh : ∀ u, 0 ≤ h u)
    (hprof : ∀ u : ℝ, 0 < u → u ≤ (s.small.Uslab : ℝ) → (s.small.hmin : ℝ) ≤ h u)
    (hint : ∀ b ∈ s.bands, ∀ t u : ℝ, (b.tlo : ℝ) < t → t ≤ (b.thi : ℝ) → 0 < u →
      u ≤ (b.Uslab : ℝ) →
        kernelResidual (s.alpha : ℝ) (fun a b r => complexOffDiagKernel cs a b r) t u
          - h u / u - t ^ 6 * h (t * u) / u ≤ 0)
    (hTailK : ∀ sl ∈ s.tailSlabs, TailSlabKernelOK sl cs)
    (hS : SmallScaleKernelOK s.small cs) :
    ∀ θ ∈ Set.Ioc (0 : ℝ) 1, ∀ u > 0,
      kernelResidual (s.alpha : ℝ) (fun a b r => complexOffDiagKernel cs a b r) θ u
        ≤ h u / u + θ ^ 7 * (h (θ * u) / (θ * u)) := by
  exact reduced_slice_of_interior (fun a b r => complexOffDiagKernel cs a b r) s hOK hSmall h hh
    hprof hint (tailCoverCs_perSlab_sound (compactInteriorOK_cover hOK) hTailK) hS

/-! ## 3. Finite-rank spatial truncation exhaustion `Sₙ ↑ {ρ > 0}` -/

/-- Truncated Coulomb exchange energy `1_{Sₙ × Sₙ} P(x,y) / (2‖x - y‖)`. -/
def s6CutEnergy {N : ℕ} (γ : PerdewSunSchurPSD.FiniteRankRDM N) (n : ℝ) :
    PerdewSunSchurPSD.PairSpace → ℝ :=
  fun z => PerdewSunSchurPSD.coulombHalf z.1 z.2 * s6CutHole γ n z

theorem s6CutHole_nonneg {N : ℕ} (γ : PerdewSunSchurPSD.FiniteRankRDM N) (n : ℝ)
    (z : PerdewSunSchurPSD.PairSpace) : 0 ≤ s6CutHole γ n z :=
  Set.indicator_nonneg (fun _ _ => PerdewSunSchurPSD.exchangeHole_nonneg γ _ _) _

theorem s6CutHole_int {N : ℕ} (γ : PerdewSunSchurPSD.FiniteRankRDM N) (n : ℝ) :
    Integrable (s6CutHole γ n) :=
  (PerdewSunSchurPSD.exchangeHole_integrable γ).indicator₀
    ((PerdewSunSchurPSD.mellinTruncation_nullMeasurable γ n).prod
      (PerdewSunSchurPSD.mellinTruncation_nullMeasurable γ n))

theorem s6CutEnergy_nonneg {N : ℕ} (γ : PerdewSunSchurPSD.FiniteRankRDM N) (n : ℝ)
    (z : PerdewSunSchurPSD.PairSpace) : 0 ≤ s6CutEnergy γ n z :=
  mul_nonneg (by unfold PerdewSunSchurPSD.coulombHalf; positivity) (s6CutHole_nonneg γ n z)

/-- **The truncation sets exhaust `{P > 0}`**: every pair with strictly positive exchange hole lies
in some `Sₙ × Sₙ`.  This is the exhaustion step `Sₙ ↑ {ρ > 0}` for the spatial scale. -/
theorem cut_exhaustion {N : ℕ} (γ : PerdewSunSchurPSD.FiniteRankRDM N)
    (z : PerdewSunSchurPSD.PairSpace) (hh : 0 < PerdewSunSchurPSD.exchangeHole γ z.1 z.2) :
    ∃ m : ℕ, z ∈ PerdewSunSchurPSD.mellinTruncation γ ((m : ℝ) + 1) ×ˢ
      PerdewSunSchurPSD.mellinTruncation γ ((m : ℝ) + 1) := by
  have h := hh.trans_le (PerdewSunSchurPSD.exchangeHole_le_density_mul γ _ _)
  have hx : 0 < PerdewSunSchurPSD.densityScale γ z.1 :=
    Real.rpow_pos_of_pos
      (pos_of_mul_pos_left h (PerdewSunSchurPSD.density_nonneg γ _)) _
  have hy : 0 < PerdewSunSchurPSD.densityScale γ z.2 :=
    Real.rpow_pos_of_pos
      (pos_of_mul_pos_right h (PerdewSunSchurPSD.density_nonneg γ _)) _
  let A (x : PerdewSunSchurPSD.Space) :=
    max ‖x‖ (max (PerdewSunSchurPSD.densityScale γ x) (PerdewSunSchurPSD.densityScale γ x)⁻¹)
  obtain ⟨m, hm⟩ := exists_nat_ge (max (A z.1) (A z.2))
  have hmem (x : PerdewSunSchurPSD.Space) (hax : 0 < PerdewSunSchurPSD.densityScale γ x)
      (ha : A x ≤ m) : x ∈ PerdewSunSchurPSD.mellinTruncation γ ((m : ℝ) + 1) := by
    obtain ⟨h1, h2, h3⟩ := (show ‖x‖ ≤ (m : ℝ) ∧ PerdewSunSchurPSD.densityScale γ x ≤ (m : ℝ) ∧
        (PerdewSunSchurPSD.densityScale γ x)⁻¹ ≤ (m : ℝ) from by simpa [A] using ha)
    refine ⟨by linarith, ?_, by linarith⟩
    rw [one_div, inv_le_comm₀ (by positivity) hax]
    linarith
  exact ⟨m, hmem _ hx (le_trans (le_max_left _ _) hm),
    hmem _ hy (le_trans (le_max_right _ _) hm)⟩

/-- **Truncation lintegral estimate.**  The extended Coulomb exchange magnitude is dominated by the
supremum over the density truncations of the truncated energies. -/
theorem cut_lintegral {N : ℕ} (γ : PerdewSunSchurPSD.FiniteRankRDM N) :
    PerdewSunSchurPSD.extendedExchangeMagnitude γ ≤
      ⨆ m : ℕ, ∫⁻ z, ENNReal.ofReal (s6CutEnergy γ ((m : ℝ) + 1) z) := by
  let f (m : ℕ) (z : PerdewSunSchurPSD.PairSpace) :=
    ENNReal.ofReal (s6CutEnergy γ ((m : ℝ) + 1) z)
  have hf (m : ℕ) : AEMeasurable (f m) :=
    ((show Measurable
        (fun z : PerdewSunSchurPSD.PairSpace => PerdewSunSchurPSD.coulombHalf z.1 z.2) by
        unfold PerdewSunSchurPSD.coulombHalf; fun_prop).aemeasurable.mul
      (s6CutHole_int γ _).aemeasurable).ennreal_ofReal
  have hm (z : PerdewSunSchurPSD.PairSpace) : Monotone fun m => f m z := by
    intro i j hij
    apply ENNReal.ofReal_le_ofReal
    by_cases hi : z ∈ PerdewSunSchurPSD.mellinTruncation γ ((i : ℝ) + 1) ×ˢ
        PerdewSunSchurPSD.mellinTruncation γ ((i : ℝ) + 1)
    · have hs := cut_inclusion γ (show (0 : ℝ) < (i : ℝ) + 1 by positivity)
        (show (i : ℝ) + 1 ≤ (j : ℝ) + 1 by exact_mod_cast Nat.add_le_add_right hij 1)
      have hj : z ∈ PerdewSunSchurPSD.mellinTruncation γ ((j : ℝ) + 1) ×ˢ
          PerdewSunSchurPSD.mellinTruncation γ ((j : ℝ) + 1) := ⟨hs hi.1, hs hi.2⟩
      simp only [s6CutEnergy, s6CutHole, Set.indicator_of_mem hi, Set.indicator_of_mem hj,
        le_refl]
    · exact (show s6CutEnergy γ ((i : ℝ) + 1) z = 0 by
        simp [s6CutEnergy, s6CutHole, hi]).le.trans (s6CutEnergy_nonneg γ _ _)
  rw [← lintegral_iSup' hf (.of_forall hm)]
  apply lintegral_mono
  intro z
  rcases (PerdewSunSchurPSD.exchangeHole_nonneg γ z.1 z.2).eq_or_lt with hz | hz
  · simp [← hz]
  obtain ⟨m, h⟩ := cut_exhaustion γ z hz
  exact le_iSup_of_le m (by
    simp only [f, s6CutEnergy, s6CutHole, Set.indicator_of_mem h, le_refl])

/-! ## 3b. Endpoint majorant integration and the complex-certificate cut estimate

The Stage-4 estimate integrates the dual majorant `(1/2)(W + Wᵀ) + (1/2)(D + Dᵀ) - B`, where `W` is
the damping cost, `D` the endpoint term obtained from the majorant lift and `B` the signed
off-diagonal pairing.  The scale reduction is the pointwise majorant lift below, which needs only
the positivity-guarded symmetry and dilation covariance that `complexOffDiagKernel` satisfies. -/

/-- Cube identity for the local length scale `ρ^{1/3}`. -/
theorem s6ScaleCube {N : ℕ} (γ : PerdewSunSchurPSD.FiniteRankRDM N)
    (x : PerdewSunSchurPSD.Space) :
    PerdewSunSchurPSD.densityScale γ x ^ 3 = PerdewSunSchurPSD.density γ x := by
  simpa [PerdewSunSchurPSD.densityScale, one_div] using
    Real.rpow_inv_natCast_pow (PerdewSunSchurPSD.density_nonneg γ x) (by decide : 3 ≠ 0)

/-- Fourth-power identity for the local length scale, `ρ = densityScale³`. -/
theorem s6ScaleFour {N : ℕ} (γ : PerdewSunSchurPSD.FiniteRankRDM N)
    (x : PerdewSunSchurPSD.Space) :
    PerdewSunSchurPSD.densityScale γ x ^ 4 =
      PerdewSunSchurPSD.density γ x ^ (4 / 3 : ℝ) := by
  rw [PerdewSunSchurPSD.densityScale,
    ← Real.rpow_mul_natCast (PerdewSunSchurPSD.density_nonneg γ x)]
  norm_num

/-- Density moment cut to the truncation `Sₙ`, i.e. `1_{Sₙ} ρ^{4/3}`. -/
def s6CutMoment {N : ℕ} (γ : PerdewSunSchurPSD.FiniteRankRDM N) (n : ℝ) :
    PerdewSunSchurPSD.Space → ℝ :=
  (PerdewSunSchurPSD.mellinTruncation γ n).indicator
    (fun x => PerdewSunSchurPSD.density γ x ^ (4 / 3 : ℝ))

theorem s6CutMoment_le {N : ℕ} (γ : PerdewSunSchurPSD.FiniteRankRDM N) (n : ℝ)
    (x : PerdewSunSchurPSD.Space) :
    s6CutMoment γ n x ≤ PerdewSunSchurPSD.density γ x ^ (4 / 3 : ℝ) := by
  unfold s6CutMoment
  by_cases hx : x ∈ PerdewSunSchurPSD.mellinTruncation γ n
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]
    exact Real.rpow_nonneg (PerdewSunSchurPSD.density_nonneg γ x) _

theorem s6CutMoment_integral {N : ℕ} (γ : PerdewSunSchurPSD.FiniteRankRDM N) (n : ℝ) :
    (∫ x, s6CutMoment γ n x) =
      ∫ x in PerdewSunSchurPSD.mellinTruncation γ n,
        PerdewSunSchurPSD.density γ x ^ (4 / 3 : ℝ) :=
  MeasureTheory.integral_indicator₀
    (PerdewSunSchurPSD.mellinTruncation_nullMeasurable γ n)

private theorem s6AeDistinct : ∀ᵐ z : PerdewSunSchurPSD.PairSpace, z.1 ≠ z.2 := by
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
  exact .of_forall fun x => (volume.ae_ne x).mono fun y h => Ne.symm h

private theorem s6EndpointQmp {s : PerdewSunSchurPSD.Space → ℝ} (hs : Measurable s)
    (hne : ∀ x, s x ≠ 0) :
    QuasiMeasurePreserving
      (fun z : PerdewSunSchurPSD.PairSpace => s z.1 • (z.1 - z.2)) volume volume := by
  have hm : Measurable (fun z : PerdewSunSchurPSD.PairSpace => s z.1 • (z.1 - z.2)) :=
    (hs.comp measurable_fst).smul (measurable_fst.sub measurable_snd)
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun U hU hzero => ?_⟩
  rw [Measure.map_apply hm hU, Measure.volume_eq_prod, Measure.prod_apply (hm hU)]
  apply lintegral_eq_zero_of_ae_eq_zero
  apply Filter.Eventually.of_forall
  intro x
  exact ((Measure.quasiMeasurePreserving_smul volume (hne x)).comp
    (volume.measurePreserving_sub_left x).quasiMeasurePreserving).preimage_null hzero

private def s6EndpointCost (s : PerdewSunSchurPSD.Space → ℝ) (g : ℝ → ℝ)
    (z : PerdewSunSchurPSD.PairSpace) := (s z.1) ^ 7 * g (s z.1 * ‖z.1 - z.2‖)

/-- Integration of one endpoint's majorant `s(x)^7 g(s(x)‖x-y‖)`, with the Jacobian of the
variable local scale: it integrates to `4π ∫ u²g(u) du · ∫ s⁴`. -/
theorem s6EndpointCost_integral {s : PerdewSunSchurPSD.Space → ℝ} (hs : AEStronglyMeasurable s)
    (hn : ∀ x, 0 ≤ s x) (h₄ : Integrable fun x => s x ^ 4)
    {g : ℝ → ℝ} (hg : ∀ u ≥ 0, 0 ≤ g u)
    (hgint : IntegrableOn (fun u : ℝ => u ^ 2 * g u) (Set.Ioi 0)) :
    Integrable (s6EndpointCost s g) ∧
      ∫ z, s6EndpointCost s g z =
        (4 * Real.pi * ∫ u in Set.Ioi (0 : ℝ), u ^ 2 * g u) * ∫ x, s x ^ 4 := by
  let G (z : PerdewSunSchurPSD.Space) := g ‖z‖
  have hG : Integrable G :=
    (integrable_fun_norm_addHaar volume).2 (by simpa [PerdewSunSchurPSD.Space] using hgint)
  let t (x : PerdewSunSchurPSD.Space) := if hs.mk s x = 0 then 1 else hs.mk s x
  have ht : Measurable t := Measurable.ite (measurableSet_eq_fun hs.measurable_mk measurable_const)
    measurable_const hs.measurable_mk
  have htn (x) : t x ≠ 0 := by dsimp [t]; split <;> simp_all
  have hm := hG.aestronglyMeasurable.comp_quasiMeasurePreserving (s6EndpointQmp ht htn)
  have hm' : AEStronglyMeasurable (s6EndpointCost s g) := by
    refine ((hs.comp_fst.pow 7).mul hm).congr ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst
      (μ := (volume : Measure PerdewSunSchurPSD.Space))
      (ν := (volume : Measure PerdewSunSchurPSD.Space))).ae hs.ae_eq_mk] with z hz
    change (s z.1) ^ 7 * G (t z.1 • (z.1 - z.2)) = _
    simp only [s6EndpointCost, G, t, ← hz, norm_smul, Real.norm_eq_abs]
    by_cases h : s z.1 = 0
    · simp [h]
    · simp [h, abs_of_nonneg (hn _)]
  have row (x : PerdewSunSchurPSD.Space) :
      Integrable (fun y => s6EndpointCost s g (x,y)) ∧
      ∫ y, s6EndpointCost s g (x,y) = s x ^ 4 * ∫ z, G z := by
    by_cases h : s x = 0
    · simp [s6EndpointCost, h]
    let K (z : PerdewSunSchurPSD.Space) := G (s x • z)
    have he (y : PerdewSunSchurPSD.Space) : s6EndpointCost s g (x,y) = s x ^ 7 * K (x-y) := by
      simp [s6EndpointCost, K, G, norm_smul, abs_of_nonneg (hn _)]
    simp_rw [he]
    refine ⟨((hG.comp_smul h).comp_sub_left x).const_mul _, ?_⟩
    rw [integral_const_mul, integral_sub_left_eq_self K volume x]
    have hk := Measure.integral_comp_smul_of_nonneg volume G (s x) (hR := hn x)
    simp [PerdewSunSchurPSD.Space] at hk
    change (∫ z, K z) = _ at hk
    rw [hk]
    field_simp
  have hi : Integrable (s6EndpointCost s g) := by
    apply (integrable_prod_iff hm').2
    refine ⟨.of_forall fun x => (row x).1, ?_⟩
    have hn' (x y : PerdewSunSchurPSD.Space) :
        ‖s6EndpointCost s g (x,y)‖ = s6EndpointCost s g (x,y) :=
      Real.norm_of_nonneg
        (mul_nonneg (pow_nonneg (hn x) 7) (hg _ (mul_nonneg (hn x) (norm_nonneg _))))
    simp_rw [hn', fun x => (row x).2]
    exact h₄.mul_const _
  refine ⟨hi, ?_⟩
  rw [show (∫ z, s6EndpointCost s g z) = _ from integral_prod _ hi]
  simp_rw [fun x => (row x).2]
  rw [integral_mul_const, mul_comm, ← PerdewSunSchurPSD.radial_integral_three]

/-- **Pointwise majorant lift for the complex off-diagonal kernel.**  This is the scale reduction of
`M1AllDensityMaster.mellin_majorant_lift` at `F = complexOffDiagKernel cs`, whose symmetry and
dilation covariance hold only on the open positive orthant (`complexOffDiagKernel_symm`,
`complexOffDiagKernel_scale`).  The two structural facts are therefore used exactly where they are
available: at `(a, b, r)` and at the normalised slice `(1, b/a, a·r)`, with all arguments positive. -/
theorem majorant_lift_complex (cs : ComplexCertSpec) {g : ℝ → ℝ} {α : ℝ}
    (hg : ∀ u ≥ 0, 0 ≤ g u)
    (hred : ∀ θ ∈ Set.Ioc (0:ℝ) 1, ∀ u > 0,
      2*θ^3*(1/(2*u) + complexOffDiagKernel cs 1 θ u - α/2*(1+θ)) ≤ g u + θ^7*g (θ*u))
    {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    a^3*b^3*max 0 (1/(2*r) + complexOffDiagKernel cs a b r - α/2*(a+b)) ≤
      (a^7*g (a*r) + b^7*g (b*r))/2 := by
  have ordered {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) :
      a^3*b^3*max 0 (1/(2*r) + complexOffDiagKernel cs a b r - α/2*(a+b)) ≤
        (a^7*g (a*r) + b^7*g (b*r))/2 := by
    have ht : b/a ∈ Set.Ioc (0:ℝ) 1 := ⟨div_pos hb ha, (div_le_one ha).2 hba⟩
    have h := hred (b/a) ht (a*r) (mul_pos ha hr)
    have hF := complexOffDiagKernel_scale cs ha one_pos (div_pos hb ha) (mul_pos ha hr)
    have he : b/a*(a*r) = b*r := by field_simp
    rw [he] at h
    rw [mul_one, mul_div_cancel₀ _ ha.ne', mul_div_cancel_left₀ _ ha.ne'] at hF
    rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
    apply max_le
    · exact div_nonneg (add_nonneg (mul_nonneg (by positivity) (hg _ (by positivity)))
          (mul_nonneg (by positivity) (hg _ (by positivity)))) (by norm_num)
    · have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ a^7 by positivity)
      rw [hF]
      field_simp [ha.ne', hr.ne'] at h' ⊢
      nlinarith only [h']
  rcases le_total b a with h | h
  · exact ordered ha hb h
  · simpa only [complexOffDiagKernel_symm cs hb ha hr, mul_comm (b^3) (a^3), add_comm b a,
      add_comm (b^7*g (b*r))] using ordered hb ha h

/-- **Complex-certificate cut estimate.**  On the truncation `Sₙ`, the Coulomb exchange energy is
bounded by `(α + c0C cs + 4π ∫ u²g) · ∫ ρ^{4/3}`.  The damping `α` is carried by the local scale
`L = α ρ^{1/3}`, the endpoint majorant `D` is integrated by `s6EndpointCost_integral`, and the signed
off-diagonal pairing is controlled in sign only by the truncated contact inequality.  The
integrability and the sign of the pairing are *proved* inputs (`complex_pair_integrable`,
`complex_contact_psd_on_mellinTruncation`), not hypotheses of the certificate. -/
theorem complex_cut_estimate {N : ℕ} (γ : PerdewSunSchurPSD.FiniteRankRDM N) (cs : ComplexCertSpec)
    {n α : ℝ} (_hn : 0 < n) (hα : 0 < α)
    {g : ℝ → ℝ} (hg : ∀ u ≥ 0, 0 ≤ g u)
    (hgint : IntegrableOn (fun u : ℝ => u ^ 2 * g u) (Set.Ioi 0))
    (hred : ∀ θ ∈ Set.Ioc (0 : ℝ) 1, ∀ u > 0,
      2 * θ ^ 3 * (1 / (2 * u) + complexOffDiagKernel cs 1 θ u - α / 2 * (1 + θ)) ≤
        g u + θ ^ 7 * g (θ * u))
    (hρ : Integrable fun x => PerdewSunSchurPSD.density γ x ^ (4 / 3 : ℝ))
    (hBint : Integrable (s6PairF γ (fun a b r => complexOffDiagKernel cs a b r) n))
    (hBsign : 0 ≤ c0C cs * (∫ x in PerdewSunSchurPSD.mellinTruncation γ n,
        PerdewSunSchurPSD.density γ x ^ (4 / 3 : ℝ)) + ∫ z,
          s6PairF γ (fun a b r => complexOffDiagKernel cs a b r) n z) :
    Integrable (s6CutEnergy γ n) ∧
      (∫ z, s6CutEnergy γ n z) ≤
        (α + c0C cs + 4 * Real.pi * ∫ u in Set.Ioi (0 : ℝ), u ^ 2 * g u) *
          ∫ x, PerdewSunSchurPSD.density γ x ^ (4 / 3 : ℝ) := by
  let s := PerdewSunSchurPSD.densityScale γ
  have hs (x) : 0 ≤ s x := Real.rpow_nonneg (PerdewSunSchurPSD.density_nonneg γ _) _
  have hm : AEStronglyMeasurable s :=
    (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/3)).comp_aestronglyMeasurable
      (PerdewSunSchurPSD.density_integrable γ).aestronglyMeasurable
  let L (x : PerdewSunSchurPSD.Space) := α * s x
  let K (x y : PerdewSunSchurPSD.Space) := complexOffDiagKernel cs (s x) (s y) ‖x-y‖
  have hc (x) : L x * PerdewSunSchurPSD.density γ x = α * s x ^ 4 := by
    rw [← s6ScaleCube γ x]; dsimp [L, s]; ring
  have h₄ : Integrable fun x => s x ^ 4 := by simpa only [s, s6ScaleFour γ] using hρ
  obtain ⟨hD, he⟩ := s6EndpointCost_integral hm hs h₄ hg hgint
  let D := s6EndpointCost s g
  let E (z : PerdewSunSchurPSD.PairSpace) :=
    PerdewSunSchurPSD.density γ z.1 * PerdewSunSchurPSD.density γ z.2 *
      PerdewSunSchurPSD.dualSlack L K z.1 z.2
  have hDpos (x y : PerdewSunSchurPSD.Space) : 0 ≤ D (x,y) :=
    mul_nonneg (pow_nonneg (hs _) 7) (hg _ (mul_nonneg (hs _) (norm_nonneg _)))
  have hbound : ∀ᵐ z : PerdewSunSchurPSD.PairSpace, E z ≤ (1/2:ℝ) * (D z + D z.swap) := by
    filter_upwards [s6AeDistinct] with ⟨x,y⟩ hxy
    change PerdewSunSchurPSD.density γ x * PerdewSunSchurPSD.density γ y * _ ≤
      (1/2:ℝ)*(D (x,y) + D (y,x))
    rw [← s6ScaleCube γ x, ← s6ScaleCube γ y]
    by_cases hx : s x = 0
    · change s x ^ 3 * s y ^ 3 * _ ≤ _
      rw [hx]; simp only [zero_pow (by decide : 3 ≠ 0), zero_mul]
      positivity [hDpos x y, hDpos y x]
    by_cases hy : s y = 0
    · change s x ^ 3 * s y ^ 3 * _ ≤ _
      rw [hy]; simp only [zero_pow (by decide : 3 ≠ 0), mul_zero, zero_mul]
      positivity [hDpos x y, hDpos y x]
    have hl := majorant_lift_complex cs hg hred
      (lt_of_le_of_ne (hs _) (Ne.symm hx)) (lt_of_le_of_ne (hs _) (Ne.symm hy))
      (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
    dsimp [PerdewSunSchurPSD.dualSlack, L, K, PerdewSunSchurPSD.coulombHalf, D, s6EndpointCost]
    rw [norm_sub_rev y x]
    rw [show (α*s x+α*s y)/2 = α/2*(s x+s y) by ring, one_div_mul_eq_div]
    exact hl
  change Integrable D at hD
  have hDs : Integrable (fun z : PerdewSunSchurPSD.PairSpace => D z.swap) := hD.swap
  have hDS : Integrable (fun z : PerdewSunSchurPSD.PairSpace => D z + D z.swap) := hD.add hD.swap
  let W (z : PerdewSunSchurPSD.PairSpace) := L z.1 * PerdewSunSchurPSD.exchangeHole γ z.1 z.2
  let B := s6PairF γ (fun a b r => complexOffDiagKernel cs a b r) n
  have hBint' : Integrable B := hBint
  let A := s6CutEnergy γ n
  have hW : Integrable W := by
    simpa only [W, L, mul_assoc] using
      (PerdewSunSchurPSD.densityScale_weightedHole_integrable γ hρ).const_mul α
  have hWs : Integrable (fun z : PerdewSunSchurPSD.PairSpace => W z.swap) := hW.swap
  let U (z : PerdewSunSchurPSD.PairSpace) :=
    (1/2:ℝ)*(W z+W z.swap) + (1/2:ℝ)*(D z+D z.swap) - B z
  have hU : Integrable U := (((hW.add hWs).const_mul _).add (hDS.const_mul _)).sub hBint'
  have hu : ∀ᵐ z : PerdewSunSchurPSD.PairSpace, A z ≤ U z := by
    filter_upwards [hbound] with ⟨x,y⟩ hh
    by_cases hz : (x,y) ∈ PerdewSunSchurPSD.mellinTruncation γ n ×ˢ
        PerdewSunSchurPSD.mellinTruncation γ n
    · simp only [A, U, B, s6CutEnergy, s6PairF, s6CutHole, Set.indicator_of_mem hz]
      change PerdewSunSchurPSD.density γ x * PerdewSunSchurPSD.density γ y *
        PerdewSunSchurPSD.dualSlack L K x y ≤ _ at hh
      have hn := PerdewSunSchurPSD.exchangeHole_nonneg γ x y
      have h₁ := mul_le_mul_of_nonneg_right (le_max_right 0
        (PerdewSunSchurPSD.coulombHalf x y + K x y - (L x + L y)/2)) hn
      have h₂ := mul_le_mul_of_nonneg_left (PerdewSunSchurPSD.exchangeHole_le_density_mul γ x y)
        (le_max_left 0 (PerdewSunSchurPSD.coulombHalf x y + K x y - (L x + L y)/2))
      dsimp only [PerdewSunSchurPSD.dualSlack] at hh
      change PerdewSunSchurPSD.coulombHalf x y * PerdewSunSchurPSD.exchangeHole γ x y ≤
        (1/2:ℝ) * (L x * PerdewSunSchurPSD.exchangeHole γ x y +
          L y * PerdewSunSchurPSD.exchangeHole γ y x) +
        (1/2:ℝ)*(D (x,y)+D (y,x)) - K x y * PerdewSunSchurPSD.exchangeHole γ x y
      change _ ≤ (1/2:ℝ)*(D (x,y)+D (y,x)) at hh
      rw [PerdewSunSchurPSD.exchangeHole_symm γ y x]
      linarith only [h₁,h₂,hh]
    · have wn (z : PerdewSunSchurPSD.PairSpace) : 0 ≤ W z :=
        mul_nonneg (mul_nonneg hα.le (hs _))
          (PerdewSunSchurPSD.exchangeHole_nonneg γ _ _)
      simp only [A, U, B, s6CutEnergy, s6PairF, s6CutHole, Set.indicator_of_notMem hz,
        mul_zero, sub_zero]
      exact add_nonneg (mul_nonneg (by norm_num) (add_nonneg (wn _) (wn _)))
        (mul_nonneg (by norm_num) (add_nonneg (hDpos x y) (hDpos y x)))
  have hA : Integrable A := by
    apply hU.mono'
    · exact (measurable_const.div (measurable_const.mul
        (measurable_fst.sub measurable_snd).norm)).aestronglyMeasurable.mul
          (s6CutHole_int γ n).aestronglyMeasurable
    · filter_upwards [hu] with z hz
      exact (Real.norm_of_nonneg (mul_nonneg (by unfold PerdewSunSchurPSD.coulombHalf; positivity)
        (s6CutHole_nonneg γ n z))).le.trans hz
  refine ⟨hA, ?_⟩
  have hb := integral_mono_ae hA hU hu
  have hcost : (∫ x, s6CutMoment γ n x) ≤ ∫ x, s x ^ 4 := by
    refine integral_mono (hρ.indicator₀ (PerdewSunSchurPSD.mellinTruncation_nullMeasurable γ n))
      h₄ fun x => ?_
    exact (s6CutMoment_le γ n x).trans (le_of_eq (s6ScaleFour γ x).symm)
  have hbpos : 0 ≤ c0C cs * (∫ x, s x ^ 4) + ∫ z, B z := by
    have h0 : 0 ≤ c0C cs * (∫ x, s6CutMoment γ n x) + ∫ z, B z := by
      rwa [s6CutMoment_integral]
    have h1 := mul_le_mul_of_nonneg_left hcost (c0C_nonneg cs)
    linarith only [h0, h1]
  have hwcost : (∫ z : PerdewSunSchurPSD.PairSpace, W z) ≤ α * ∫ x, s x ^ 4 := by
    rw [show (∫ z : PerdewSunSchurPSD.PairSpace, W z) = _ from integral_prod _ hW,
      ← integral_const_mul]
    change (∫ x, ∫ y, L x * PerdewSunSchurPSD.exchangeHole γ x y) ≤ _
    simp_rw [integral_const_mul]
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg _ (h₄.const_mul α) _
    · exact .of_forall fun x => mul_nonneg (mul_nonneg hα.le (hs x))
        (integral_nonneg (PerdewSunSchurPSD.exchangeHole_nonneg γ x))
    · exact .of_forall fun x => (mul_le_mul_of_nonneg_left
        (PerdewSunSchurPSD.integral_exchangeHole_le_density γ x)
        (mul_nonneg hα.le (hs x))).trans_eq (hc x)
  have hwSum : Integrable (fun z : PerdewSunSchurPSD.PairSpace => W z + W z.swap) := hW.add hWs
  change (∫ z : PerdewSunSchurPSD.PairSpace, A z) ≤ ∫ z : PerdewSunSchurPSD.PairSpace,
    (1/2:ℝ)*(W z+W z.swap) + (1/2:ℝ)*(D z+D z.swap) - B z at hb
  have hadd : Integrable (fun z : PerdewSunSchurPSD.PairSpace =>
      (1/2:ℝ)*(W z+W z.swap) + (1/2:ℝ)*(D z+D z.swap)) :=
    (hwSum.const_mul _).add (hDS.const_mul _)
  rw [integral_sub hadd hBint',
    integral_add (hwSum.const_mul _) (hDS.const_mul _), integral_const_mul, integral_const_mul,
    integral_add hW hWs, integral_add hD hDs,
    show (∫ z : PerdewSunSchurPSD.PairSpace, W z.swap) = ∫ z, W z from integral_prod_swap W,
    show (∫ z : PerdewSunSchurPSD.PairSpace, D z.swap) = ∫ z, D z from integral_prod_swap D] at hb
  change (∫ z, D z) = _ at he
  rw [he] at hb
  simp_rw [← s6ScaleFour γ]
  change (∫ z, A z) ≤ _ * ∫ x, s x ^ 4
  linarith only [hb, hbpos, hwcost]

/-! ## 4. Master global exchange theorems -/

/-- **Global exchange bound, extended-valued form (no `hred` hypothesis).**

Everything the estimate needs comes from the three region certificates: the compact interior
`CompactInteriorOK`, the tail `TailOK` with its explicit `DirectTailNegative` conjunct and the
small-scale strip `SmallScaleOK`; the reduced slice inequality is derived, not assumed, by
`reduced_slice_of_three_regions`.  The profile relation is `g(u) = h(u)/u`, so the objective is
`α + c0 + 4π ∫₀^∞ u h(u) du`. -/
theorem global_exchange_bound_ennreal {N : ℕ} (γ : PerdewSunSchurPSD.FiniteRankRDM N)
    (spec : PerdewSunSchurPSD.MellinCertSpec) (s : S6RatSpec)
    (hOK : CompactInteriorOK s) (hSmall : SmallScaleOK s.small)
    (h : ℝ → ℝ) (hh : ∀ u, 0 ≤ h u)
    (hprof : ∀ u : ℝ, 0 < u → u ≤ (s.small.Uslab : ℝ) → (s.small.hmin : ℝ) ≤ h u)
    (henc : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
      (z.ta : ℝ) < t → t ≤ (z.tb : ℝ) → (z.uc : ℝ) < u → u ≤ (z.ud : ℝ) →
        residual spec (s.alpha : ℝ) t u - h u / u - t ^ 6 * h (t * u) / u
          ≤ s6Eval z.poly t u + (z.rem : ℝ))
    (hTailK : ∀ sl ∈ s.tailSlabs,
      TailSlabKernelOKK sl (fun t u => PerdewSunSchurPSD.mellinOffDiagKernel spec 1 t u))
    (hS : ∀ t u : ℝ, 0 < t → t ≤ (s.small.t0 : ℝ) → 0 < u → u ≤ (s.small.Uslab : ℝ) →
      t * u * PerdewSunSchurPSD.mellinOffDiagKernel spec 1 t u ≤ (s.small.boundM : ℝ))
    (hhint : IntegrableOn (fun u : ℝ => u * h u) (Set.Ioi 0)) :
    PerdewSunSchurPSD.extendedExchangeMagnitude γ ≤
      ENNReal.ofReal ((s.alpha : ℝ) + PerdewSunSchurPSD.c0 spec +
        4 * Real.pi * ∫ u in Set.Ioi (0 : ℝ), u * h u) *
        PerdewSunSchurPSD.extendedDensityMoment γ := by
  have hα : (0 : ℝ) < (s.alpha : ℝ) := by
    have hpos := compactInteriorOK_alpha_pos hOK
    exact_mod_cast hpos
  have hg : ∀ u ≥ 0, 0 ≤ h u / u := fun u hu => div_nonneg (hh u) hu
  have hgint : IntegrableOn (fun u : ℝ => u ^ 2 * (h u / u)) (Set.Ioi 0) := by
    refine hhint.congr_fun ?_ measurableSet_Ioi
    intro u hu
    exact (sq_mul_div h (ne_of_gt hu)).symm
  have hred : PerdewSunSchurPSD.MellinReducedOK spec (s.alpha : ℝ) (fun u => h u / u) := by
    intro θ hθ u hu
    exact reduced_slice_general (fun a b r => PerdewSunSchurPSD.mellinOffDiagKernel spec a b r) s hOK hSmall
      h hh hprof henc
      (tailCoverK_perSlab_sound (fun t u => PerdewSunSchurPSD.mellinOffDiagKernel spec 1 t u)
        (compactInteriorOK_cover hOK) hTailK) hS
      θ hθ u hu
  have hmain := PerdewSunSchurPSD.m1_mellin_contact_bound_ennreal γ spec hα hg hgint hred
  rwa [setIntegral_congr_fun measurableSet_Ioi
    (fun u hu => sq_mul_div h (ne_of_gt hu))] at hmain

/-- **Global exchange bound, real-valued form** on the finite-moment domain. -/
theorem global_exchange_bound {N : ℕ} (γ : PerdewSunSchurPSD.FiniteRankRDM N)
    (spec : PerdewSunSchurPSD.MellinCertSpec) (s : S6RatSpec)
    (hOK : CompactInteriorOK s) (hSmall : SmallScaleOK s.small)
    (h : ℝ → ℝ) (hh : ∀ u, 0 ≤ h u)
    (hprof : ∀ u : ℝ, 0 < u → u ≤ (s.small.Uslab : ℝ) → (s.small.hmin : ℝ) ≤ h u)
    (henc : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
      (z.ta : ℝ) < t → t ≤ (z.tb : ℝ) → (z.uc : ℝ) < u → u ≤ (z.ud : ℝ) →
        residual spec (s.alpha : ℝ) t u - h u / u - t ^ 6 * h (t * u) / u
          ≤ s6Eval z.poly t u + (z.rem : ℝ))
    (hTailK : ∀ sl ∈ s.tailSlabs,
      TailSlabKernelOKK sl (fun t u => PerdewSunSchurPSD.mellinOffDiagKernel spec 1 t u))
    (hS : ∀ t u : ℝ, 0 < t → t ≤ (s.small.t0 : ℝ) → 0 < u → u ≤ (s.small.Uslab : ℝ) →
      t * u * PerdewSunSchurPSD.mellinOffDiagKernel spec 1 t u ≤ (s.small.boundM : ℝ))
    (hhint : IntegrableOn (fun u : ℝ => u * h u) (Set.Ioi 0))
    (hρ : Integrable fun x => PerdewSunSchurPSD.density γ x ^ (4 / 3 : ℝ)) :
    PerdewSunSchurPSD.exchangeMagnitude γ ≤
      ((s.alpha : ℝ) + PerdewSunSchurPSD.c0 spec +
        4 * Real.pi * ∫ u in Set.Ioi (0 : ℝ), u * h u) *
        ∫ x, PerdewSunSchurPSD.density γ x ^ (4 / 3 : ℝ) := by
  have hα : (0 : ℝ) < (s.alpha : ℝ) := by
    have hpos := compactInteriorOK_alpha_pos hOK
    exact_mod_cast hpos
  have hg : ∀ u ≥ 0, 0 ≤ h u / u := fun u hu => div_nonneg (hh u) hu
  have hgint : IntegrableOn (fun u : ℝ => u ^ 2 * (h u / u)) (Set.Ioi 0) := by
    refine hhint.congr_fun ?_ measurableSet_Ioi
    intro u hu
    exact (sq_mul_div h (ne_of_gt hu)).symm
  have hred : PerdewSunSchurPSD.MellinReducedOK spec (s.alpha : ℝ) (fun u => h u / u) := by
    intro θ hθ u hu
    exact reduced_slice_general (fun a b r => PerdewSunSchurPSD.mellinOffDiagKernel spec a b r) s hOK hSmall
      h hh hprof henc
      (tailCoverK_perSlab_sound (fun t u => PerdewSunSchurPSD.mellinOffDiagKernel spec 1 t u)
        (compactInteriorOK_cover hOK) hTailK) hS
      θ hθ u hu
  have hmain := PerdewSunSchurPSD.m1_mellin_contact_bound_of_integrable γ spec hα hg hgint hred hρ
  rwa [setIntegral_congr_fun measurableSet_Ioi
    (fun u hu => sq_mul_div h (ne_of_gt hu))] at hmain

/-- **Global exchange bound for countably many orbitals** with summable occupations, through the
public spectral-section Fatou theorem `countable_trace_fatou`. -/
theorem global_exchange_bound_countable (γ : PerdewSunSchurPSD.CountableFiniteTraceRDM)
    (spec : PerdewSunSchurPSD.MellinCertSpec) (s : S6RatSpec)
    (hOK : CompactInteriorOK s) (hSmall : SmallScaleOK s.small)
    (h : ℝ → ℝ) (hh : ∀ u, 0 ≤ h u)
    (hprof : ∀ u : ℝ, 0 < u → u ≤ (s.small.Uslab : ℝ) → (s.small.hmin : ℝ) ≤ h u)
    (henc : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
      (z.ta : ℝ) < t → t ≤ (z.tb : ℝ) → (z.uc : ℝ) < u → u ≤ (z.ud : ℝ) →
        residual spec (s.alpha : ℝ) t u - h u / u - t ^ 6 * h (t * u) / u
          ≤ s6Eval z.poly t u + (z.rem : ℝ))
    (hTailK : ∀ sl ∈ s.tailSlabs,
      TailSlabKernelOKK sl (fun t u => PerdewSunSchurPSD.mellinOffDiagKernel spec 1 t u))
    (hS : ∀ t u : ℝ, 0 < t → t ≤ (s.small.t0 : ℝ) → 0 < u → u ≤ (s.small.Uslab : ℝ) →
      t * u * PerdewSunSchurPSD.mellinOffDiagKernel spec 1 t u ≤ (s.small.boundM : ℝ))
    (hhint : IntegrableOn (fun u : ℝ => u * h u) (Set.Ioi 0)) :
    PerdewSunSchurPSD.countableExchangeMagnitude γ ≤
      ENNReal.ofReal ((s.alpha : ℝ) + PerdewSunSchurPSD.c0 spec +
        4 * Real.pi * ∫ u in Set.Ioi (0 : ℝ), u * h u) *
        PerdewSunSchurPSD.countableDensityMoment γ := by
  have hα : (0 : ℝ) < (s.alpha : ℝ) := by
    have hpos := compactInteriorOK_alpha_pos hOK
    exact_mod_cast hpos
  have hg : ∀ u ≥ 0, 0 ≤ h u / u := fun u hu => div_nonneg (hh u) hu
  have hgint : IntegrableOn (fun u : ℝ => u ^ 2 * (h u / u)) (Set.Ioi 0) := by
    refine hhint.congr_fun ?_ measurableSet_Ioi
    intro u hu
    exact (sq_mul_div h (ne_of_gt hu)).symm
  have hred : PerdewSunSchurPSD.MellinReducedOK spec (s.alpha : ℝ) (fun u => h u / u) := by
    intro θ hθ u hu
    exact reduced_slice_general (fun a b r => PerdewSunSchurPSD.mellinOffDiagKernel spec a b r) s hOK hSmall
      h hh hprof henc
      (tailCoverK_perSlab_sound (fun t u => PerdewSunSchurPSD.mellinOffDiagKernel spec 1 t u)
        (compactInteriorOK_cover hOK) hTailK) hS
      θ hθ u hu
  have hmain := PerdewSunSchurPSD.m1_mellin_contact_bound_countable_trace γ spec hα hg hgint hred
  rwa [setIntegral_congr_fun measurableSet_Ioi
    (fun u hu => sq_mul_div h (ne_of_gt hu))] at hmain

/-! ### 4b. Complex certificates: master global bounds

The theorems below are the complex-certificate counterparts of `global_exchange_bound_ennreal`,
`global_exchange_bound`, `global_exchange_bound_countable`.  The kernel is fixed to the certificate's
own `complexOffDiagKernel cs`; its symmetry and dilation covariance are *proved*
(`complexOffDiagKernel_symm`, `complexOffDiagKernel_scale`) and are consumed inside the pointwise
majorant lift, so the bounds carry no `hsym`, no `hscale` and no truncated-contact hypothesis.  The
truncated contact inequality is the proved `complex_contact_psd_on_mellinTruncation`. -/

/-- **Core complex master bound from a reduced slice inequality.**  Everything below the reduced
slice is independent of how the interior enclosure was obtained: the scale reduction is the
pointwise majorant lift, the truncation exhaustion `Sₙ ↑ {P > 0}` is `cut_lintegral`, and the
truncated contact inequality is the proved `complex_contact_psd_on_mellinTruncation`. -/
theorem complex_master_of_reduced {N : ℕ} (γ : PerdewSunSchurPSD.FiniteRankRDM N)
    (cs : ComplexCertSpec) (s : S6RatSpec)
    (hα : (0 : ℝ) < (s.alpha : ℝ)) (h : ℝ → ℝ) (hh : ∀ u, 0 ≤ h u)
    (hred : ∀ θ ∈ Set.Ioc (0 : ℝ) 1, ∀ u > 0,
      kernelResidual (s.alpha : ℝ) (fun a b r => complexOffDiagKernel cs a b r) θ u
        ≤ h u / u + θ ^ 7 * (h (θ * u) / (θ * u)))
    (hhint : IntegrableOn (fun u : ℝ => u * h u) (Set.Ioi 0)) :
    PerdewSunSchurPSD.extendedExchangeMagnitude γ ≤
      ENNReal.ofReal ((s.alpha : ℝ) + c0C cs +
        4 * Real.pi * ∫ u in Set.Ioi (0 : ℝ), u * h u) *
        PerdewSunSchurPSD.extendedDensityMoment γ := by
  have hg : ∀ u ≥ 0, 0 ≤ h u / u := fun u hu => div_nonneg (hh u) hu
  have hgint : IntegrableOn (fun u : ℝ => u ^ 2 * (h u / u)) (Set.Ioi 0) := by
    refine hhint.congr_fun ?_ measurableSet_Ioi
    intro u hu
    exact (sq_mul_div h (ne_of_gt hu)).symm
  let D (x : PerdewSunSchurPSD.Space) := PerdewSunSchurPSD.density γ x ^ (4 / 3 : ℝ)
  let c := (s.alpha : ℝ) + c0C cs + 4 * Real.pi * ∫ u in Set.Ioi (0 : ℝ), u ^ 2 * (h u / u)
  have hc : 0 < c := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hα (c0C_nonneg _))
    (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi
      fun x hx => mul_nonneg (sq_nonneg _) (hg x hx.le)))
  have hd (x) : 0 ≤ D x := Real.rpow_nonneg (PerdewSunSchurPSD.density_nonneg γ _) _
  have hmain : PerdewSunSchurPSD.extendedExchangeMagnitude γ ≤
      ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (D x) := by
    by_cases hi : Integrable D
    · apply (cut_lintegral γ).trans
      apply iSup_le
      intro m
      have hBint : Integrable (s6PairF γ (fun a b r => complexOffDiagKernel cs a b r)
          ((m : ℝ) + 1)) := complex_pair_integrable γ cs (by positivity)
      have hBsign : 0 ≤ c0C cs * (∫ x in PerdewSunSchurPSD.mellinTruncation γ ((m : ℝ) + 1),
          PerdewSunSchurPSD.density γ x ^ (4 / 3 : ℝ)) + ∫ z,
            s6PairF γ (fun a b r => complexOffDiagKernel cs a b r) ((m : ℝ) + 1) z :=
        complex_contact_psd_on_mellinTruncation γ cs (by positivity)
      obtain ⟨he, hle⟩ := complex_cut_estimate γ cs (n := (m : ℝ) + 1)
        (α := (s.alpha : ℝ)) (by positivity) hα hg hgint hred hi hBint hBsign
      change (∫⁻ z, ENNReal.ofReal (s6CutEnergy γ ((m : ℝ) + 1) z)) ≤
        ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (D x)
      rw [← ofReal_integral_eq_lintegral_ofReal he (.of_forall (s6CutEnergy_nonneg γ _)),
        ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hd), ← ENNReal.ofReal_mul hc.le]
      exact ENNReal.ofReal_le_ofReal hle
    · have hm : AEStronglyMeasurable D :=
        (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 4/3)).comp_aestronglyMeasurable
          (PerdewSunSchurPSD.density_integrable γ).aestronglyMeasurable
      have ht : (∫⁻ x, ENNReal.ofReal (D x)) = ⊤ := by
        by_contra hfin
        exact hi ((lintegral_ofReal_ne_top_iff_integrable hm (.of_forall hd)).mp hfin)
      simp [ht, (ENNReal.ofReal_pos.mpr hc).ne']
  have hfinal : PerdewSunSchurPSD.extendedExchangeMagnitude γ ≤
      ENNReal.ofReal ((s.alpha : ℝ) + c0C cs +
        4 * Real.pi * ∫ u in Set.Ioi (0 : ℝ), u * h u) *
        PerdewSunSchurPSD.extendedDensityMoment γ := by
    have hrew := hmain
    dsimp only [c] at hrew
    rw [setIntegral_congr_fun measurableSet_Ioi
      (fun u hu => sq_mul_div h (ne_of_gt hu))] at hrew
    exact hrew
  exact hfinal

/-- **Complex-certificate master global exchange bound, extended-valued form.**

Everything except the three-region certificate comes from the certificate itself: the reduced slice
inequality is *derived* (`reduced_slice_of_three_regions_general`), the scale reduction is the
pointwise majorant lift, the truncation exhaustion `Sₙ ↑ {P > 0}` is `cut_lintegral`, and the
truncated contact inequality is `complex_contact_psd_on_mellinTruncation`.  The contact charge
`c0C cs` is added to the damping `α`, and the objective is `α + c0C cs + 4π ∫₀^∞ u h(u) du`. -/
theorem complex_global_exchange_bound_ennreal {N : ℕ}
    (γ : PerdewSunSchurPSD.FiniteRankRDM N) (cs : ComplexCertSpec) (s : S6RatSpec)
    (hOK : CompactInteriorOK s) (hSmall : SmallScaleOK s.small)
    (h : ℝ → ℝ) (hh : ∀ u, 0 ≤ h u)
    (hprof : ∀ u : ℝ, 0 < u → u ≤ (s.small.Uslab : ℝ) → (s.small.hmin : ℝ) ≤ h u)
    (henc : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
      (z.ta : ℝ) < t → t ≤ (z.tb : ℝ) → (z.uc : ℝ) < u → u ≤ (z.ud : ℝ) →
        kernelResidual (s.alpha : ℝ) (fun a b r => complexOffDiagKernel cs a b r) t u
          - h u / u - t ^ 6 * h (t * u) / u ≤ s6Eval z.poly t u + (z.rem : ℝ))
    (hTailK : ∀ sl ∈ s.tailSlabs,
      TailSlabKernelOK sl cs)
    (hS : ∀ t u : ℝ, 0 < t → t ≤ (s.small.t0 : ℝ) → 0 < u →
      u ≤ (s.small.Uslab : ℝ) →
      t * u * complexOffDiagKernel cs 1 t u ≤ (s.small.boundM : ℝ))
    (hhint : IntegrableOn (fun u : ℝ => u * h u) (Set.Ioi 0)) :
    PerdewSunSchurPSD.extendedExchangeMagnitude γ ≤
      ENNReal.ofReal ((s.alpha : ℝ) + c0C cs +
        4 * Real.pi * ∫ u in Set.Ioi (0 : ℝ), u * h u) *
        PerdewSunSchurPSD.extendedDensityMoment γ := by
  have hα : (0 : ℝ) < (s.alpha : ℝ) := by
    have hpos := compactInteriorOK_alpha_pos hOK
    exact_mod_cast hpos
  have hg : ∀ u ≥ 0, 0 ≤ h u / u := fun u hu => div_nonneg (hh u) hu
  have hgint : IntegrableOn (fun u : ℝ => u ^ 2 * (h u / u)) (Set.Ioi 0) := by
    refine hhint.congr_fun ?_ measurableSet_Ioi
    intro u hu
    exact (sq_mul_div h (ne_of_gt hu)).symm
  exact complex_master_of_reduced γ cs s hα h hh
    (reduced_slice_cs cs s hOK hSmall h hh hprof henc hTailK hS) hhint

/-- **Complex-certificate master global exchange bound, real-valued form** on the finite-moment
domain. -/
theorem complex_global_exchange_bound {N : ℕ} (γ : PerdewSunSchurPSD.FiniteRankRDM N)
    (cs : ComplexCertSpec) (s : S6RatSpec)
    (hOK : CompactInteriorOK s) (hSmall : SmallScaleOK s.small)
    (h : ℝ → ℝ) (hh : ∀ u, 0 ≤ h u)
    (hprof : ∀ u : ℝ, 0 < u → u ≤ (s.small.Uslab : ℝ) → (s.small.hmin : ℝ) ≤ h u)
    (henc : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
      (z.ta : ℝ) < t → t ≤ (z.tb : ℝ) → (z.uc : ℝ) < u → u ≤ (z.ud : ℝ) →
        kernelResidual (s.alpha : ℝ) (fun a b r => complexOffDiagKernel cs a b r) t u
          - h u / u - t ^ 6 * h (t * u) / u ≤ s6Eval z.poly t u + (z.rem : ℝ))
    (hTailK : ∀ sl ∈ s.tailSlabs,
      TailSlabKernelOK sl cs)
    (hS : ∀ t u : ℝ, 0 < t → t ≤ (s.small.t0 : ℝ) → 0 < u →
      u ≤ (s.small.Uslab : ℝ) →
      t * u * complexOffDiagKernel cs 1 t u ≤ (s.small.boundM : ℝ))
    (hhint : IntegrableOn (fun u : ℝ => u * h u) (Set.Ioi 0))
    (hρ : Integrable fun x => PerdewSunSchurPSD.density γ x ^ (4 / 3 : ℝ)) :
    PerdewSunSchurPSD.exchangeMagnitude γ ≤
      ((s.alpha : ℝ) + c0C cs +
        4 * Real.pi * ∫ u in Set.Ioi (0 : ℝ), u * h u) *
        ∫ x, PerdewSunSchurPSD.density γ x ^ (4 / 3 : ℝ) := by
  let E (z : PerdewSunSchurPSD.PairSpace) :=
    PerdewSunSchurPSD.coulombHalf z.1 z.2 * PerdewSunSchurPSD.exchangeHole γ z.1 z.2
  have hm : AEStronglyMeasurable E := (measurable_const.div
    (measurable_const.mul (measurable_fst.sub measurable_snd).norm)).aestronglyMeasurable.mul
      (PerdewSunSchurPSD.exchangeHole_integrable γ).aestronglyMeasurable
  have hn : 0 ≤ᵐ[volume] E := .of_forall fun _ =>
    mul_nonneg (by unfold PerdewSunSchurPSD.coulombHalf; positivity)
      (PerdewSunSchurPSD.exchangeHole_nonneg γ _ _)
  have hmaster := complex_global_exchange_bound_ennreal γ cs s hOK hSmall
    h hh hprof henc hTailK hS hhint
  have hc : 0 ≤ (s.alpha : ℝ) + c0C cs + 4 * Real.pi * ∫ u in Set.Ioi (0 : ℝ), u * h u :=
    add_nonneg (add_nonneg (by
      have hpos := compactInteriorOK_alpha_pos hOK
      exact_mod_cast hpos.le) (c0C_nonneg _)) (mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_Ioi fun x hx => by
          exact mul_nonneg hx.le (hh x)))
  have hd (x) : 0 ≤ PerdewSunSchurPSD.density γ x ^ (4 / 3 : ℝ) :=
    Real.rpow_nonneg (PerdewSunSchurPSD.density_nonneg γ _) _
  unfold PerdewSunSchurPSD.extendedDensityMoment
    PerdewSunSchurPSD.extendedExchangeMagnitude at hmaster
  rw [← ofReal_integral_eq_lintegral_ofReal hρ (.of_forall hd),
    ← ENNReal.ofReal_mul hc] at hmaster
  have hi := (lintegral_ofReal_ne_top_iff_integrable hm hn).mp
    (ne_of_lt (lt_of_le_of_lt hmaster ENNReal.ofReal_lt_top))
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    show (∫ z, E z) = _ from integral_prod E hi] at hmaster
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (integral_nonneg hd))).mp hmaster

/-- **Complex-certificate master global exchange bound for countably many orbitals** with summable
occupations, through `countable_trace_fatou`.  The three-region certificate does not depend on the
density matrix, so the same data serves every spectral section `traceSection γ m`. -/
theorem complex_global_exchange_bound_countable (γ : PerdewSunSchurPSD.CountableFiniteTraceRDM)
    (cs : ComplexCertSpec) (s : S6RatSpec)
    (hOK : CompactInteriorOK s) (hSmall : SmallScaleOK s.small)
    (h : ℝ → ℝ) (hh : ∀ u, 0 ≤ h u)
    (hprof : ∀ u : ℝ, 0 < u → u ≤ (s.small.Uslab : ℝ) → (s.small.hmin : ℝ) ≤ h u)
    (henc : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
      (z.ta : ℝ) < t → t ≤ (z.tb : ℝ) → (z.uc : ℝ) < u → u ≤ (z.ud : ℝ) →
        kernelResidual (s.alpha : ℝ) (fun a b r => complexOffDiagKernel cs a b r) t u
          - h u / u - t ^ 6 * h (t * u) / u ≤ s6Eval z.poly t u + (z.rem : ℝ))
    (hTailK : ∀ sl ∈ s.tailSlabs,
      TailSlabKernelOK sl cs)
    (hS : ∀ t u : ℝ, 0 < t → t ≤ (s.small.t0 : ℝ) → 0 < u →
      u ≤ (s.small.Uslab : ℝ) →
      t * u * complexOffDiagKernel cs 1 t u ≤ (s.small.boundM : ℝ))
    (hhint : IntegrableOn (fun u : ℝ => u * h u) (Set.Ioi 0)) :
    PerdewSunSchurPSD.countableExchangeMagnitude γ ≤
      ENNReal.ofReal ((s.alpha : ℝ) + c0C cs +
        4 * Real.pi * ∫ u in Set.Ioi (0 : ℝ), u * h u) *
        PerdewSunSchurPSD.countableDensityMoment γ :=
  PerdewSunSchurPSD.countable_trace_fatou γ fun m =>
    complex_global_exchange_bound_ennreal (PerdewSunSchurPSD.traceSection γ m) cs s hOK
      hSmall h hh hprof henc hTailK hS hhint

/-- **Truncated energy estimate.**  The truncated Coulomb exchange energy on `Sₙ × Sₙ` is bounded
by the global constant times the extended density moment; equivalently, a single truncation costs
no more than the full exchange magnitude. -/
theorem cut_estimate {N : ℕ} (γ : PerdewSunSchurPSD.FiniteRankRDM N)
    (spec : PerdewSunSchurPSD.MellinCertSpec) (s : S6RatSpec)
    (hOK : CompactInteriorOK s) (hSmall : SmallScaleOK s.small)
    (h : ℝ → ℝ) (hh : ∀ u, 0 ≤ h u)
    (hprof : ∀ u : ℝ, 0 < u → u ≤ (s.small.Uslab : ℝ) → (s.small.hmin : ℝ) ≤ h u)
    (henc : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
      (z.ta : ℝ) < t → t ≤ (z.tb : ℝ) → (z.uc : ℝ) < u → u ≤ (z.ud : ℝ) →
        residual spec (s.alpha : ℝ) t u - h u / u - t ^ 6 * h (t * u) / u
          ≤ s6Eval z.poly t u + (z.rem : ℝ))
    (hTailK : ∀ sl ∈ s.tailSlabs,
      TailSlabKernelOKK sl (fun t u => PerdewSunSchurPSD.mellinOffDiagKernel spec 1 t u))
    (hS : ∀ t u : ℝ, 0 < t → t ≤ (s.small.t0 : ℝ) → 0 < u → u ≤ (s.small.Uslab : ℝ) →
      t * u * PerdewSunSchurPSD.mellinOffDiagKernel spec 1 t u ≤ (s.small.boundM : ℝ))
    (hhint : IntegrableOn (fun u : ℝ => u * h u) (Set.Ioi 0)) {n : ℝ} (_hn : 0 < n) :
    ∫⁻ z, ENNReal.ofReal (s6CutEnergy γ n z) ≤
      ENNReal.ofReal ((s.alpha : ℝ) + PerdewSunSchurPSD.c0 spec +
        4 * Real.pi * ∫ u in Set.Ioi (0 : ℝ), u * h u) *
        PerdewSunSchurPSD.extendedDensityMoment γ := by
  have hmaster := global_exchange_bound_ennreal γ spec s hOK hSmall h hh hprof
    henc hTailK hS hhint
  refine le_trans (lintegral_mono
    (f := fun z => ENNReal.ofReal (s6CutEnergy γ n z))
    (g := fun z => ENNReal.ofReal (PerdewSunSchurPSD.coulombHalf z.1 z.2 *
      PerdewSunSchurPSD.exchangeHole γ z.1 z.2)) fun z => ?_) ?_
  · refine ENNReal.ofReal_le_ofReal ?_
    unfold s6CutEnergy s6CutHole
    by_cases hz : z ∈ PerdewSunSchurPSD.mellinTruncation γ n ×ˢ
        PerdewSunSchurPSD.mellinTruncation γ n
    · simp only [Set.indicator_of_mem hz, le_refl]
    · simp only [Set.indicator_of_notMem hz, mul_zero]
      exact mul_nonneg (by unfold PerdewSunSchurPSD.coulombHalf; positivity)
        (PerdewSunSchurPSD.exchangeHole_nonneg γ z.1 z.2)
  · simpa only [PerdewSunSchurPSD.extendedExchangeMagnitude] using hmaster

/-! ## 5. The unconditional end-to-end instantiation on the kernel-checked micro certificate

`microSpec` (`S6CompactInterior`) is decided by the kernel: `micro_compact_ok`, `micro_tail_ok` and
`micro_small_ok` are `decide +kernel`.  On the vanishing certificate `zeroComplexSpec` the kernel is
identically zero (`complexOffDiagKernel_zero`), so the three region hypotheses of the complex master
bound are discharged outright: the interior enclosure is `micro_zero_interior_enc`, the tail decay
and the small-scale smooth budget are `0 ≤ 0`, and the profile is the step `microH` with
`∫₀^∞ u·microH(u) du = 1/4`.  No analytic hypothesis is left. -/

/-- The step profile has finite first moment on the positive half-line. -/
theorem microH_integrableOn : IntegrableOn (fun u : ℝ => u * microH u) (Set.Ioi 0) := by
  have hgOn : IntegrableOn (fun u : ℝ => u / 2) (Set.Ioc (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((continuous_id.div_const 2).intervalIntegrable 0 1)
  have hF : Integrable ((Set.Ioc (0 : ℝ) 1).indicator (fun u : ℝ => u / 2)) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr hgOn
  refine (hF.integrableOn (s := Set.Ioi (0 : ℝ))).congr_fun ?_ measurableSet_Ioi
  intro u hu
  have h0 : (0 : ℝ) < u := hu
  show (Set.Ioc (0 : ℝ) 1).indicator (fun u : ℝ => u / 2) u = u * microH u
  simp only [microH]
  split_ifs with h1
  · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨h0, h1⟩)]
    ring
  · rw [mul_zero, Set.indicator_of_notMem (fun h : u ∈ Set.Ioc 0 1 => h1 h.2)]

/-- The first moment of the step profile is exactly `1/4`. -/
theorem microH_integral : ∫ u in Set.Ioi (0 : ℝ), u * microH u = 1 / 4 := by
  have hset : ∫ u in Set.Ioi (0 : ℝ), u * microH u
      = ∫ u in Set.Ioi (0 : ℝ), (Set.Ioc (0 : ℝ) 1).indicator (fun u : ℝ => u / 2) u := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have h0 : (0 : ℝ) < u := hu
    show u * microH u = (Set.Ioc (0 : ℝ) 1).indicator (fun u : ℝ => u / 2) u
    simp only [microH]
    split_ifs with h1
    · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨h0, h1⟩)]
      ring
    · rw [mul_zero, Set.indicator_of_notMem (fun h : u ∈ Set.Ioc 0 1 => h1 h.2)]
  rw [hset]
  have hfull : ∫ u in Set.Ioi (0 : ℝ), (Set.Ioc (0 : ℝ) 1).indicator (fun u : ℝ => u / 2) u
      = ∫ u, (Set.Ioc (0 : ℝ) 1).indicator (fun u : ℝ => u / 2) u := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
    have hu0 : ¬ (0 : ℝ) < u := by simpa using hu
    exact Set.indicator_of_notMem (fun h : u ∈ Set.Ioc 0 1 => hu0 h.1) _
  rw [hfull, integral_indicator₀ measurableSet_Ioc.nullMeasurableSet]
  rw [← intervalIntegral.integral_of_le (a := (0 : ℝ)) (b := 1) zero_le_one]
  have hfun : (fun u : ℝ => u / 2) = fun u => (1 / 2 : ℝ) * u := by funext u; ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_id]
  norm_num

/-- **The micro damping is exactly `1`.** -/
theorem microSpec_alpha : (microSpec.alpha : ℝ) = 1 := by norm_num [microSpec]

/-- **The interior enclosure of the micro band** for the vanishing certificate.  The kernel
vanishes identically, so the residual is `t³/u - t³(1+t)`; the profile `microH = 1/2` on `(0,1]`
absorbs the pole through `t³ ≤ (1 + t⁶)/2`. -/
theorem micro_zero_interior_enc {t u : ℝ} (h1 : (1 / 2 : ℝ) < t) (h2 : t ≤ 1) (h3 : 0 < u)
    (h4 : u ≤ 1) :
    kernelResidual (microSpec.alpha : ℝ)
        (fun a b r => complexOffDiagKernel zeroComplexSpec a b r) t u
      - microH u / u - t ^ 6 * microH (t * u) / u ≤ 0 := by
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hu1 : microH u = 1 / 2 := by
    unfold microH
    rw [ite_eq_left h4]
  have htu1 : t * u ≤ 1 := by nlinarith
  have htu2 : microH (t * u) = 1 / 2 := by
    unfold microH
    rw [ite_eq_left htu1]
  have hα : (microSpec.alpha : ℝ) = 1 := microSpec_alpha
  have hcube := cube_le_half_one_add_sixth ht0
  have hkey : kernelResidual (microSpec.alpha : ℝ)
        (fun a b r => complexOffDiagKernel zeroComplexSpec a b r) t u
      - microH u / u - t ^ 6 * microH (t * u) / u
      = (t ^ 3 - (1 + t ^ 6) / 2) / u - t ^ 3 * (1 + t) := by
    rw [hα, hu1, htu2]
    unfold kernelResidual
    simp only [complexOffDiagKernel_zero]
    field_simp
    ring
  rw [hkey]
  have hA : (t ^ 3 - (1 + t ^ 6) / 2) / u ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) h3.le
  have hB : (0 : ℝ) ≤ t ^ 3 * (1 + t) := by positivity
  linarith

/-- The interior enclosure of `microSpec` for the vanishing certificate: the profile-subtracted
residual on the micro leaf is dominated by the leaf's zero interpolant. -/
theorem micro_zero_henc :
    ∀ b ∈ microSpec.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
      (z.ta : ℝ) < t → t ≤ (z.tb : ℝ) → (z.uc : ℝ) < u → u ≤ (z.ud : ℝ) →
        kernelResidual (microSpec.alpha : ℝ)
            (fun a b r => complexOffDiagKernel zeroComplexSpec a b r) t u
          - microH u / u - t ^ 6 * microH (t * u) / u ≤ s6Eval z.poly t u + (z.rem : ℝ) := by
  intro b hb z hz t u h1 h2 h3 h4
  have hb' : b = microBand := by simpa [microSpec] using hb
  subst hb'
  have hz' : z = microBox := by simpa [microBand] using hz
  subst hz'
  have h1' : (1 / 2 : ℝ) < t := by simpa [microBox] using h1
  have h2' : t ≤ 1 := by simpa [microBox] using h2
  have h3' : (0 : ℝ) < u := by simpa [microBox] using h3
  have h4' : u ≤ 1 := by simpa [microBox] using h4
  have h := micro_zero_interior_enc h1' h2' h3' h4'
  have hrem : (microBox.rem : ℝ) = 0 := by norm_num [microBox]
  have hpoly : s6Eval microBox.poly t u + (microBox.rem : ℝ) = 0 := by
    have h1 : s6Eval microBox.poly t u = 0 := by
      change s6Eval microPoly t u = 0
      exact micro_poly_eval t u
    rw [h1, hrem]
    norm_num
  rw [hpoly]
  exact h

/-- The tagged tail cover of `microSpec` for the vanishing certificate.  Both slabs of
`microTailSlabs` discharge their obligation against the empty certificate itself
(`S6TailSlab.zeroComplexSpec_microTailSlabs_kernelOK`): the zero-endpoint slab through the direct
column `0 ≤ 0` and its vanishing remainder, and the positive-endpoint slab through the one-sided
bound `0 ≤ 0`. -/
theorem micro_zero_tailSlabsSlabs :
    ∀ sl ∈ microSpec.tailSlabs, TailSlabKernelOK sl zeroComplexSpec := by
  intro sl hsl
  have hsl' : sl ∈ microTailSlabs := by simpa [microSpec] using hsl
  exact zeroComplexSpec_microTailSlabs_kernelOK sl hsl'

/-- The one-sided small-scale budget of `microSpec` for the vanishing certificate:
`t u · 0 ≤ 0`. -/
theorem micro_zero_small :
    ∀ t u : ℝ, 0 < t → t ≤ (microSpec.small.t0 : ℝ) → 0 < u →
      u ≤ (microSpec.small.Uslab : ℝ) →
      t * u * complexOffDiagKernel zeroComplexSpec 1 t u ≤ (microSpec.small.boundM : ℝ) := by
  intro t u _ _ _ _
  rw [complexOffDiagKernel_zero]
  have hM : (microSpec.small.boundM : ℝ) = 0 := by norm_num [microSpec, microSmall]
  rw [hM]
  simp

/-- The profile lower bound of `microSpec`: `h_min = 1/2 ≤ microH u` on the small-scale slab. -/
theorem micro_zero_hprof :
    ∀ u : ℝ, 0 < u → u ≤ (microSpec.small.Uslab : ℝ) → (microSpec.small.hmin : ℝ) ≤ microH u := by
  intro u _ huU
  have hU : (microSpec.small.Uslab : ℝ) = 1 := by norm_num [microSpec, microSmall]
  have hmin : (microSpec.small.hmin : ℝ) = 1 / 2 := by norm_num [microSpec, microSmall]
  rw [hmin]
  refine microH_lower ?_
  rw [hU] at huU
  exact huU

/-- **Unconditional complex-certificate exchange bound on the micro model.**  Every premise of
`complex_global_exchange_bound_ennreal` is discharged: the three region certificates are
`decide +kernel`, the vanishing kernel makes the tail and small-scale budgets `0 ≤ 0`, the interior
enclosure is `micro_zero_henc`, and the profile `microH` has first moment `1/4`.  The constant is
`α + c0C cs + 4π·(1/4) = 1 + π`. -/
theorem micro_zero_cert_exchange_bound_ennreal {N : ℕ}
    (γ : PerdewSunSchurPSD.FiniteRankRDM N) :
    PerdewSunSchurPSD.extendedExchangeMagnitude γ ≤
      ENNReal.ofReal (1 + Real.pi) * PerdewSunSchurPSD.extendedDensityMoment γ := by
  have h := complex_global_exchange_bound_ennreal γ zeroComplexSpec microSpec
    micro_compact_ok micro_small_ok microH microH_nonneg micro_zero_hprof
    micro_zero_henc micro_zero_tailSlabsSlabs micro_zero_small microH_integrableOn
  rw [microSpec_alpha, c0C_zero, microH_integral] at h
  have hconst : (1 : ℝ) + 0 + 4 * Real.pi * (1 / 4) = 1 + Real.pi := by ring
  rw [hconst] at h
  exact h

/-- **Unconditional complex-certificate exchange bound for countably many orbitals on the micro
model.** -/
theorem micro_zero_cert_exchange_bound_countable
    (γ : PerdewSunSchurPSD.CountableFiniteTraceRDM) :
    PerdewSunSchurPSD.countableExchangeMagnitude γ ≤
      ENNReal.ofReal (1 + Real.pi) * PerdewSunSchurPSD.countableDensityMoment γ := by
  have h := complex_global_exchange_bound_countable γ zeroComplexSpec microSpec
    micro_compact_ok micro_small_ok microH microH_nonneg micro_zero_hprof
    micro_zero_henc micro_zero_tailSlabsSlabs micro_zero_small microH_integrableOn
  rw [microSpec_alpha, c0C_zero, microH_integral] at h
  have hconst : (1 : ℝ) + 0 + 4 * Real.pi * (1 / 4) = 1 + Real.pi := by ring
  rw [hconst] at h
  exact h

/-- **End-to-end instantiation of `global_exchange_bound_ennreal` on `microSpec`.**  The rational
certificate is discharged by the kernel (`decide +kernel`); the three analytic inputs remain the
only hypotheses. -/
theorem micro_global_exchange_bound_ennreal {N : ℕ} (γ : PerdewSunSchurPSD.FiniteRankRDM N)
    (spec : PerdewSunSchurPSD.MellinCertSpec)
    (h : ℝ → ℝ) (hh : ∀ u, 0 ≤ h u)
    (hprof : ∀ u : ℝ, 0 < u → u ≤ (microSpec.small.Uslab : ℝ) →
      (microSpec.small.hmin : ℝ) ≤ h u)
    (henc : ∀ b ∈ microSpec.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
      (z.ta : ℝ) < t → t ≤ (z.tb : ℝ) → (z.uc : ℝ) < u → u ≤ (z.ud : ℝ) →
        residual spec (microSpec.alpha : ℝ) t u - h u / u - t ^ 6 * h (t * u) / u
          ≤ s6Eval z.poly t u + (z.rem : ℝ))
    (hTailK : ∀ sl ∈ microSpec.tailSlabs,
      TailSlabKernelOKK sl (fun t u => PerdewSunSchurPSD.mellinOffDiagKernel spec 1 t u))
    (hS : ∀ t u : ℝ, 0 < t → t ≤ (microSpec.small.t0 : ℝ) → 0 < u →
      u ≤ (microSpec.small.Uslab : ℝ) →
      t * u * PerdewSunSchurPSD.mellinOffDiagKernel spec 1 t u ≤
        (microSpec.small.boundM : ℝ))
    (hhint : IntegrableOn (fun u : ℝ => u * h u) (Set.Ioi 0)) :
    PerdewSunSchurPSD.extendedExchangeMagnitude γ ≤
      ENNReal.ofReal ((microSpec.alpha : ℝ) + PerdewSunSchurPSD.c0 spec +
        4 * Real.pi * ∫ u in Set.Ioi (0 : ℝ), u * h u) *
        PerdewSunSchurPSD.extendedDensityMoment γ :=
  global_exchange_bound_ennreal γ spec microSpec micro_compact_ok
    micro_small_ok h hh hprof henc hTailK hS hhint

/-- **End-to-end instantiation of `global_exchange_bound_countable` on `microSpec`.** -/
theorem micro_global_exchange_bound_countable (γ : PerdewSunSchurPSD.CountableFiniteTraceRDM)
    (spec : PerdewSunSchurPSD.MellinCertSpec)
    (h : ℝ → ℝ) (hh : ∀ u, 0 ≤ h u)
    (hprof : ∀ u : ℝ, 0 < u → u ≤ (microSpec.small.Uslab : ℝ) →
      (microSpec.small.hmin : ℝ) ≤ h u)
    (henc : ∀ b ∈ microSpec.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
      (z.ta : ℝ) < t → t ≤ (z.tb : ℝ) → (z.uc : ℝ) < u → u ≤ (z.ud : ℝ) →
        residual spec (microSpec.alpha : ℝ) t u - h u / u - t ^ 6 * h (t * u) / u
          ≤ s6Eval z.poly t u + (z.rem : ℝ))
    (hTailK : ∀ sl ∈ microSpec.tailSlabs,
      TailSlabKernelOKK sl (fun t u => PerdewSunSchurPSD.mellinOffDiagKernel spec 1 t u))
    (hS : ∀ t u : ℝ, 0 < t → t ≤ (microSpec.small.t0 : ℝ) → 0 < u →
      u ≤ (microSpec.small.Uslab : ℝ) →
      t * u * PerdewSunSchurPSD.mellinOffDiagKernel spec 1 t u ≤
        (microSpec.small.boundM : ℝ))
    (hhint : IntegrableOn (fun u : ℝ => u * h u) (Set.Ioi 0)) :
    PerdewSunSchurPSD.countableExchangeMagnitude γ ≤
      ENNReal.ofReal ((microSpec.alpha : ℝ) + PerdewSunSchurPSD.c0 spec +
        4 * Real.pi * ∫ u in Set.Ioi (0 : ℝ), u * h u) *
        PerdewSunSchurPSD.countableDensityMoment γ :=
  global_exchange_bound_countable γ spec microSpec micro_compact_ok
    micro_small_ok h hh hprof henc hTailK hS hhint

/-- **End-to-end instantiation of the reduced slice inequality on the micro certificate.** -/
theorem micro_reduced_slice (spec : PerdewSunSchurPSD.MellinCertSpec)
    (h : ℝ → ℝ) (hh : ∀ u, 0 ≤ h u)
    (hprof : ∀ u : ℝ, 0 < u → u ≤ (microSpec.small.Uslab : ℝ) →
      (microSpec.small.hmin : ℝ) ≤ h u)
    (henc : ∀ b ∈ microSpec.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
      (z.ta : ℝ) < t → t ≤ (z.tb : ℝ) → (z.uc : ℝ) < u → u ≤ (z.ud : ℝ) →
        residual spec (microSpec.alpha : ℝ) t u - h u / u - t ^ 6 * h (t * u) / u
          ≤ s6Eval z.poly t u + (z.rem : ℝ))
    (hTailK : ∀ sl ∈ microSpec.tailSlabs,
      TailSlabKernelOKK sl (fun t u => PerdewSunSchurPSD.mellinOffDiagKernel spec 1 t u))
    (hS : ∀ t u : ℝ, 0 < t → t ≤ (microSpec.small.t0 : ℝ) → 0 < u →
      u ≤ (microSpec.small.Uslab : ℝ) →
      t * u * PerdewSunSchurPSD.mellinOffDiagKernel spec 1 t u ≤
        (microSpec.small.boundM : ℝ)) :
    ∀ t u : ℝ, 0 < t → t ≤ 1 → 0 < u →
      residual spec (microSpec.alpha : ℝ) t u ≤ h u / u + t ^ 7 * (h (t * u) / (t * u)) := by
  intro t u ht ht1 hu
  exact reduced_slice_general (fun a b r => PerdewSunSchurPSD.mellinOffDiagKernel spec a b r)
    microSpec micro_compact_ok micro_small_ok h hh hprof henc
    (tailCoverK_perSlab_sound (fun t u => PerdewSunSchurPSD.mellinOffDiagKernel spec 1 t u)
      (compactInteriorOK_cover micro_compact_ok) hTailK) hS t ⟨ht, ht1⟩ u hu


/-! ## 6. Unconditional end-to-end bounds for the real slowest-ray certificate

`slowRayRatSpec` (`S6CompactInterior`) is decided by the kernel and carries the *genuine* isolated
block `slowRaySpec` of `S6SlowRay`, whose kernel is not bounded in absolute value (the contact column
diverges as `u → 0⁺`).  Everything the master bound needs is nonetheless available one-sidedly:

* the interior enclosure is `S6CompactInterior.slowRay_interior_enc`;
* the tail cover `slowRayTailSlabs` discharges both branches — the zero-endpoint slab through the
  decomposition of `slowRay_kernel_decomp` (nonpositive direct column, `10⁻⁶` remainder) and the
  positive-endpoint slab through `slowRay_tail_upper`;
* the small-scale strip uses `slowRay_scaled_upper_rat`, `t u K(t,u) ≤ 10⁻⁶`;
* the profile `slowRayH` has first moment `63/1000`.

No hypothesis remains besides the density matrix. -/

/-- Pointwise splitting of `u · slowRayH u` into the two constant bands. -/
theorem slowRayH_split {u : ℝ} (hu0 : 0 < u) :
    u * slowRayH u
      = (Set.Ioc (0 : ℝ) (1 / 2)).indicator (fun u : ℝ => (501 / 1000) * u) u
        + (Set.Ioc (1 / 2 : ℝ) 1).indicator (fun u : ℝ => (1 / 1000) * u) u := by
  have h1 : (Set.Ioc (0 : ℝ) (1 / 2)).indicator (fun u : ℝ => (501 / 1000) * u) u
      = if u ≤ 1 / 2 then (501 / 1000) * u else 0 := by
    by_cases hc : u ≤ 1 / 2
    · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hu0, hc⟩), ite_eq_left hc]
    · rw [Set.indicator_of_notMem (fun h : u ∈ Set.Ioc 0 (1 / 2) => hc h.2), ite_eq_right hc]
  have h2 : (Set.Ioc (1 / 2 : ℝ) 1).indicator (fun u : ℝ => (1 / 1000) * u) u
      = if u ≤ 1 / 2 then 0 else if u ≤ 1 then (1 / 1000) * u else 0 := by
    by_cases hc : u ≤ 1 / 2
    · rw [Set.indicator_of_notMem (fun h : u ∈ Set.Ioc (1 / 2) 1 => absurd h.1 (not_lt.mpr hc)), ite_eq_left hc]
    · by_cases hc2 : u ≤ 1
      · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨not_le.mp hc, hc2⟩), ite_eq_right hc,
          ite_eq_left hc2]
      · rw [Set.indicator_of_notMem (fun h : u ∈ Set.Ioc (1 / 2) 1 => hc2 h.2), ite_eq_right hc, ite_eq_right hc2]
  rw [h1, h2]
  unfold slowRayH
  split_ifs <;> ring

/-- The two band pieces are integrable on the positive half-line. -/
theorem slowRayH_piece_integrable {a b c : ℝ} (hab : a ≤ b) :
    IntegrableOn ((Set.Ioc a b).indicator (fun u : ℝ => c * u)) (Set.Ioi 0) := by
  refine Integrable.integrableOn ?_
  exact (integrable_indicator_iff measurableSet_Ioc).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      ((continuous_const.mul continuous_id).intervalIntegrable _ _))

/-- The slowest-ray profile has finite first moment on the positive half-line. -/
theorem slowRayH_integrableOn : IntegrableOn (fun u : ℝ => u * slowRayH u) (Set.Ioi 0) := by
  have hf1 : IntegrableOn ((Set.Ioc (0 : ℝ) (1 / 2)).indicator (fun u : ℝ => (501 / 1000) * u)) (Set.Ioi 0) :=
    slowRayH_piece_integrable (a := 0) (b := 1 / 2) (c := 501 / 1000) (by norm_num)
  have hf2 : IntegrableOn ((Set.Ioc (1 / 2 : ℝ) 1).indicator (fun u : ℝ => (1 / 1000) * u)) (Set.Ioi 0) :=
    slowRayH_piece_integrable (a := 1 / 2) (b := 1) (c := 1 / 1000) (by norm_num)
  refine (hf1.add hf2).congr_fun ?_ measurableSet_Ioi
  intro u hu
  exact (slowRayH_split hu).symm

/-- **The first moment of the slowest-ray profile is `63/1000`.**
`501/1000 · 1/8 + 1/1000 · 3/8 = 504/8000`. -/
theorem slowRayH_integral : ∫ u in Set.Ioi (0 : ℝ), u * slowRayH u = 63 / 1000 := by
  have hf1 : IntegrableOn ((Set.Ioc (0 : ℝ) (1 / 2)).indicator (fun u : ℝ => (501 / 1000) * u)) (Set.Ioi 0) :=
    slowRayH_piece_integrable (a := 0) (b := 1 / 2) (c := 501 / 1000) (by norm_num)
  have hf2 : IntegrableOn ((Set.Ioc (1 / 2 : ℝ) 1).indicator (fun u : ℝ => (1 / 1000) * u)) (Set.Ioi 0) :=
    slowRayH_piece_integrable (a := 1 / 2) (b := 1) (c := 1 / 1000) (by norm_num)
  have hp1 : ∫ u in Set.Ioi (0 : ℝ),
      (Set.Ioc (0 : ℝ) (1 / 2)).indicator (fun u : ℝ => (501 / 1000) * u) u = 501 / 8000 := by
    rw [show ∫ u in Set.Ioi (0 : ℝ),
        (Set.Ioc (0 : ℝ) (1 / 2)).indicator (fun u : ℝ => (501 / 1000) * u) u
        = ∫ u, (Set.Ioc (0 : ℝ) (1 / 2)).indicator (fun u : ℝ => (501 / 1000) * u) u from
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun u hu => Set.indicator_of_notMem (fun hc : u ∈ Set.Ioc 0 (1 / 2) => hu hc.1) _)]
    rw [integral_indicator₀ measurableSet_Ioc.nullMeasurableSet]
    rw [← intervalIntegral.integral_of_le (a := (0 : ℝ)) (b := 1 / 2) (by norm_num)]
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
  have hp2 : ∫ u in Set.Ioi (0 : ℝ),
      (Set.Ioc (1 / 2 : ℝ) 1).indicator (fun u : ℝ => (1 / 1000) * u) u = 3 / 8000 := by
    rw [show ∫ u in Set.Ioi (0 : ℝ),
        (Set.Ioc (1 / 2 : ℝ) 1).indicator (fun u : ℝ => (1 / 1000) * u) u
        = ∫ u, (Set.Ioc (1 / 2 : ℝ) 1).indicator (fun u : ℝ => (1 / 1000) * u) u from
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun u hu => Set.indicator_of_notMem
          (fun hc : u ∈ Set.Ioc (1 / 2) 1 => hu (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hc.1)) _)]
    rw [integral_indicator₀ measurableSet_Ioc.nullMeasurableSet]
    rw [← intervalIntegral.integral_of_le (a := (1 / 2 : ℝ)) (b := 1) (by norm_num)]
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
  rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu => slowRayH_split hu),
    integral_add hf1 hf2, hp1, hp2]
  norm_num

/-! ### The two tagged tail slabs of the slowest-ray cover -/

/-- **Both tagged tail slabs carry their obligation for `slowRaySpec`.**
`S6TailSlab.slowRaySpec_tailSlabs_kernelOK` proves the classical bound directly against the
certificate: the zero-endpoint slab `(0, 1/16]` absorbs the canonical direct contact column
(`slowRaySpec_directCol_nonpos`) and bounds the remainder by `10⁻⁶`
(`slowRaySpec_nonDirect_le_const`), while the positive-endpoint slab `(1/16, 1]` uses the one-sided
kernel bound `K ≤ 10⁻⁶/u ≤ 10⁻⁶` of `slowRay_tail_upper`. -/
theorem slowRay_tailSlabs_kernel :
    ∀ sl ∈ slowRayRatSpec.tailSlabs, TailSlabKernelOK sl slowRaySpec := by
  intro sl hsl
  exact slowRaySpec_tailSlabs_kernelOK sl (by simpa [slowRayRatSpec] using hsl)

/-- The profile lower bound of `slowRayRatSpec`. -/
theorem slowRayH_prof :
    ∀ u : ℝ, 0 < u → u ≤ (slowRayRatSpec.small.Uslab : ℝ) →
      (slowRayRatSpec.small.hmin : ℝ) ≤ slowRayH u := by
  intro u h0 huU
  have hU : (slowRayRatSpec.small.Uslab : ℝ) = 1 := by
    norm_num [slowRayRatSpec, slowRaySmall]
  have hm : (slowRayRatSpec.small.hmin : ℝ) = 1 / 1000 := by
    norm_num [slowRayRatSpec, slowRaySmall]
  rw [hm]
  exact slowRayH_lower h0 (by rw [hU] at huU; exact huU)

/-- **The interior enclosure of the slowest-ray band.**  On `(1/16, 1] × (0, 1]` the profile
`slowRayH` absorbs the residue `t³/u` of the pole (`t³ ≤ (1 + t⁶)/2`), and the damping term
`-2t³(1+t)u` carries the rest.  The only kernel input is the one-sided scaled bound
`t u K(t,u) ≤ 10⁻⁶` of `slowRay_scaled_upper_rat`; no absolute bound on the kernel is used, and the
contact column of `slowRaySpec` diverges at `u = 0`. -/
theorem slowRay_interior_enc {t u : ℝ} (h1 : (1 / 16 : ℝ) < t) (h2 : t ≤ 1) (h3 : 0 < u)
    (_h4 : u ≤ 1) :
    kernelResidual (slowRayRatSpec.alpha : ℝ)
        (fun a b r => complexOffDiagKernel slowRaySpec a b r) t u
      - slowRayH u / u - t ^ 6 * slowRayH (t * u) / u ≤ 0 := by
  have ht0 : (0 : ℝ) < t := by linarith
  have hα : (slowRayRatSpec.alpha : ℝ) = 2 := by norm_num [slowRayRatSpec]
  have hscaled := slowRay_scaled_upper_rat (t := t) (u := u) ht0 h2 h3
  have huK : u * complexOffDiagKernel slowRaySpec 1 t u ≤ 16 / 1000000 := by
    have hle : u * complexOffDiagKernel slowRaySpec 1 t u ≤ (1 / 1000000 : ℝ) / t := by
      rw [le_div_iff₀ ht0]
      nlinarith [hscaled]
    have h2' : (1 / 1000000 : ℝ) / t ≤ 16 / 1000000 := by
      rw [div_le_iff₀ ht0]
      nlinarith
    linarith
  have hkey : (kernelResidual (slowRayRatSpec.alpha : ℝ)
        (fun a b r => complexOffDiagKernel slowRaySpec a b r) t u
      - slowRayH u / u - t ^ 6 * slowRayH (t * u) / u) * u
      = t ^ 3 + 2 * t ^ 3 * (u * complexOffDiagKernel slowRaySpec 1 t u)
        - 2 * t ^ 3 * (1 + t) * u - slowRayH u - t ^ 6 * slowRayH (t * u) := by
    rw [hα]
    unfold kernelResidual
    field_simp
  have ht3 : (0 : ℝ) ≤ t ^ 3 := by positivity
  have hpole : t ^ 3 + 2 * t ^ 3 * (u * complexOffDiagKernel slowRaySpec 1 t u)
      ≤ t ^ 3 * (1 + 32 / 1000000) := by
    have := mul_le_mul_of_nonneg_left huK (by positivity : (0 : ℝ) ≤ 2 * t ^ 3)
    nlinarith [this]
  have hcube := cube_le_half_one_add_sixth ht0.le
  have hmain : (t ^ 3 + 2 * t ^ 3 * (u * complexOffDiagKernel slowRaySpec 1 t u)
      - 2 * t ^ 3 * (1 + t) * u - slowRayH u - t ^ 6 * slowRayH (t * u)) ≤ 0 := by
    by_cases hu2 : u ≤ 1 / 2
    · have hu1 : slowRayH u = 501 / 1000 := by
        unfold slowRayH
        rw [ite_eq_left hu2]
      have htu2 : t * u ≤ 1 / 2 := by nlinarith
      have htu1 : slowRayH (t * u) = 501 / 1000 := by
        unfold slowRayH
        rw [ite_eq_left htu2]
      rw [hu1, htu1]
      have hstep2 : t ^ 3 * (1 + 32 / 1000000) ≤ (1.002 : ℝ) * t ^ 3 := by nlinarith [ht3]
      have hstep3 : (1.002 : ℝ) * t ^ 3 ≤ (501 / 1000) * (1 + t ^ 6) := by nlinarith [hcube]
      have hdamp : (0 : ℝ) ≤ 2 * t ^ 3 * (1 + t) * u := by positivity
      nlinarith [hpole, hstep2, hstep3, hdamp]
    · have hu2' : (1 / 2 : ℝ) < u := lt_of_not_ge hu2
      have hpos' : (0 : ℝ) ≤ t ^ 3 * (1 + t) := by positivity
      have hdamp : t ^ 3 * (1 + t) ≤ 2 * t ^ 3 * (1 + t) * u := by nlinarith [hpos', hu2']
      have hh1 : (0 : ℝ) ≤ slowRayH u := slowRayH_nonneg u
      have hsep : (0 : ℝ) ≤ t ^ 6 * slowRayH (t * u) :=
        mul_nonneg (by positivity) (slowRayH_nonneg _)
      have hneg : t ^ 3 * (1 + 32 / 1000000) - t ^ 3 * (1 + t) ≤ 0 := by
        have hle : t ^ 3 * (1 + 32 / 1000000) ≤ t ^ 3 * (1 + t) := by
          exact mul_le_mul_of_nonneg_left (by linarith) ht3
        linarith
      nlinarith [hpole, hdamp, hh1, hsep, hneg]
  have hmain' : (kernelResidual (slowRayRatSpec.alpha : ℝ)
        (fun a b r => complexOffDiagKernel slowRaySpec a b r) t u
      - slowRayH u / u - t ^ 6 * slowRayH (t * u) / u) * u ≤ 0 := by
    rw [hkey]
    exact hmain
  exact nonpos_of_mul_nonpos_left hmain' h3

theorem slowRay_zero_henc :
    ∀ b ∈ slowRayRatSpec.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
      (z.ta : ℝ) < t → t ≤ (z.tb : ℝ) → (z.uc : ℝ) < u → u ≤ (z.ud : ℝ) →
        kernelResidual (slowRayRatSpec.alpha : ℝ)
            (fun a b r => complexOffDiagKernel slowRaySpec a b r) t u
          - slowRayH u / u - t ^ 6 * slowRayH (t * u) / u ≤ s6Eval z.poly t u + (z.rem : ℝ) := by
  intro b hb z hz t u h1 h2 h3 h4
  have hb' : b = slowRayInteriorBand := by simpa [slowRayRatSpec] using hb
  subst hb'
  have hz' : z = slowRayInteriorBox := by simpa [slowRayInteriorBand] using hz
  subst hz'
  have h1' : (1 / 16 : ℝ) < t := by simpa [slowRayInteriorBox] using h1
  have h2' : t ≤ 1 := by simpa [slowRayInteriorBox] using h2
  have h3' : (0 : ℝ) < u := by simpa [slowRayInteriorBox] using h3
  have h4' : u ≤ 1 := by simpa [slowRayInteriorBox] using h4
  have hkey := slowRay_interior_enc h1' h2' h3' h4'
  have hpoly : s6Eval slowRayInteriorBox.poly t u = 0 := by
    simp [slowRayInteriorBox, s6Eval]
  have hrem : (slowRayInteriorBox.rem : ℝ) = 0 := by norm_num [slowRayInteriorBox]
  have hα : (slowRayRatSpec.alpha : ℝ) = 2 := by norm_num [slowRayRatSpec]
  simp only [kernelResidual, hα, hpoly, hrem, add_zero] at hkey ⊢
  linarith [hkey]

/-- The one-sided scaled small-scale budget of `slowRayRatSpec`. -/
theorem slowRay_small_scaled :
    ∀ t u : ℝ, 0 < t → t ≤ (slowRayRatSpec.small.t0 : ℝ) → 0 < u →
      u ≤ (slowRayRatSpec.small.Uslab : ℝ) →
      t * u * complexOffDiagKernel slowRaySpec 1 t u ≤ (slowRayRatSpec.small.boundM : ℝ) := by
  intro t u ht htu hu _huU
  have h0 : (slowRayRatSpec.small.t0 : ℝ) = 1 / 16 := by
    norm_num [slowRayRatSpec, slowRaySmall]
  have htu1 : t ≤ 1 := by rw [h0] at htu; linarith
  have hM : (slowRayRatSpec.small.boundM : ℝ) = 1 / 1000000 := by
    norm_num [slowRayRatSpec, slowRaySmall]
  rw [hM]
  exact slowRay_scaled_upper_rat ht htu1 hu

/-- **Unconditional exchange bound for the real slowest-ray certificate.**  Every premise of
`complex_global_exchange_bound_ennreal` is discharged by the certificate and the one-sided estimates,
so no hypothesis besides the density matrix remains.  The constant is
`α + c0C slowRaySpec + 4π ∫₀^∞ u slowRayH u = 2 + 2⁻³⁰ + (63/250)π`. -/
theorem slowRay_cert_exchange_bound_ennreal {N : ℕ}
    (γ : PerdewSunSchurPSD.FiniteRankRDM N) :
    PerdewSunSchurPSD.extendedExchangeMagnitude γ ≤
      ENNReal.ofReal (2 + (1 / 2 ^ 30 : ℝ) + (63 / 250 : ℝ) * Real.pi) *
        PerdewSunSchurPSD.extendedDensityMoment γ := by
  have h := complex_global_exchange_bound_ennreal γ slowRaySpec slowRayRatSpec
    slowRay_compact_ok slowRay_small_ok slowRayH slowRayH_nonneg slowRayH_prof
    slowRay_zero_henc slowRay_tailSlabs_kernel slowRay_small_scaled slowRayH_integrableOn
  have hc0 : c0C slowRaySpec = (1 / 2 ^ 30 : ℝ) := by
    rw [slowRay_c0]
    norm_num [zpow_neg]
  have hα2 : (slowRayRatSpec.alpha : ℝ) = 2 := by norm_num [slowRayRatSpec]
  rw [slowRayH_integral, hc0, hα2] at h
  have hconst : (2 : ℝ) + 1 / 2 ^ 30 + 4 * Real.pi * (63 / 1000)
      = 2 + (1 / 2 ^ 30 : ℝ) + (63 / 250 : ℝ) * Real.pi := by ring
  rw [hconst] at h
  exact h

/-- **Unconditional exchange bound for countably many orbitals on the real slowest-ray
certificate.** -/
theorem slowRay_cert_exchange_bound_countable
    (γ : PerdewSunSchurPSD.CountableFiniteTraceRDM) :
    PerdewSunSchurPSD.countableExchangeMagnitude γ ≤
      ENNReal.ofReal (2 + (1 / 2 ^ 30 : ℝ) + (63 / 250 : ℝ) * Real.pi) *
        PerdewSunSchurPSD.countableDensityMoment γ := by
  have h := complex_global_exchange_bound_countable γ slowRaySpec slowRayRatSpec
    slowRay_compact_ok slowRay_small_ok slowRayH slowRayH_nonneg slowRayH_prof
    slowRay_zero_henc slowRay_tailSlabs_kernel slowRay_small_scaled slowRayH_integrableOn
  have hc0 : c0C slowRaySpec = (1 / 2 ^ 30 : ℝ) := by
    rw [slowRay_c0]
    norm_num [zpow_neg]
  have hα2 : (slowRayRatSpec.alpha : ℝ) = 2 := by norm_num [slowRayRatSpec]
  rw [slowRayH_integral, hc0, hα2] at h
  have hconst : (2 : ℝ) + 1 / 2 ^ 30 + 4 * Real.pi * (63 / 1000)
      = 2 + (1 / 2 ^ 30 : ℝ) + (63 / 250 : ℝ) * Real.pi := by ring
  rw [hconst] at h
  exact h

/-! ## 7. Master bound with the DCT–Cauchy–envelope interior enclosure -/

/-- Every pair of a gapless chain starts at or after the left endpoint. -/
theorem chainCheck_fst_ge : ∀ (l : List (ℚ × ℚ)) (lo hi : ℚ), chainCheck lo hi l = true →
    ∀ p ∈ l, lo ≤ p.1 := by
  intro l
  induction l with
  | nil => intro lo hi h p hp; simp at hp
  | cons x rest ih =>
      intro lo hi h p hp
      obtain ⟨a, b⟩ := x
      cases rest with
      | nil =>
          simp only [chainCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
          obtain ⟨⟨h1, -⟩, -⟩ := h
          rcases List.mem_cons.mp hp with rfl | hp'
          · rw [h1]
          · simp at hp'
      | cons y rest' =>
          simp only [chainCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
          obtain ⟨⟨⟨h1, hab⟩, -⟩, hrec⟩ := h
          obtain ⟨a', b'⟩ := y
          rcases List.mem_cons.mp hp with rfl | hp'
          · rw [h1]
          · have hb : (b : ℚ) ≤ p.1 := ih b hi hrec p hp'
            rw [← h1]
            exact le_trans (le_of_lt hab) hb

/-- The right endpoint of a gapless chain dominates its left endpoint. -/
theorem chainCheck_lo_le_hi : ∀ (l : List (ℚ × ℚ)) (lo hi : ℚ), chainCheck lo hi l = true →
    lo ≤ hi := by
  intro l
  induction l with
  | nil => intro lo hi h; simp [chainCheck] at h
  | cons x rest ih =>
      intro lo hi h
      obtain ⟨a, b⟩ := x
      cases rest with
      | nil =>
          simp only [chainCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
          obtain ⟨⟨h1, h2⟩, h3⟩ := h
          rw [← h1, ← h2]; exact le_of_lt h3
      | cons y rest' =>
          simp only [chainCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
          obtain ⟨⟨⟨h1, hab⟩, -⟩, hrec⟩ := h
          have hb : b ≤ hi := ih b hi hrec
          rw [← h1]; exact le_trans (le_of_lt hab) hb

/-- Every pair of a gapless chain ends at or before the right endpoint. -/
theorem chainCheck_snd_le : ∀ (l : List (ℚ × ℚ)) (lo hi : ℚ), chainCheck lo hi l = true →
    ∀ p ∈ l, p.2 ≤ hi := by
  intro l
  induction l with
  | nil => intro lo hi h p hp; simp at hp
  | cons x rest ih =>
      intro lo hi h p hp
      obtain ⟨a, b⟩ := x
      cases rest with
      | nil =>
          simp only [chainCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
          obtain ⟨⟨-, h2⟩, -⟩ := h
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact le_of_eq h2
          · simp at hp'
      | cons y rest' =>
          simp only [chainCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
          obtain ⟨⟨⟨-, -⟩, -⟩, hrec⟩ := h
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact chainCheck_lo_le_hi (y :: rest') b hi hrec
          · exact ih b hi hrec p hp'

/-- **The complex residual is the profile-subtracted general residual.**  This is the bridge
between the per-band interior conclusion of `compactInterior_sound_of_phys_dct` (stated in terms of
`complexResidual`) and the reduced slice inequality (stated in terms of `kernelResidual`). -/
theorem complexResidual_eq_kernelResidual (cs : ComplexCertSpec) (α : ℝ) (h : ℝ → ℝ)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    complexResidual cs α h t u
      = kernelResidual α (fun a b r => complexOffDiagKernel cs a b r) t u
        - h u / u - t ^ 6 * h (t * u) / u := by
  rw [complexResidual_eq_scaled cs α h ht hu]
  unfold complexScaledSmoothResidual kernelResidual
  rw [complexScaledSmoothKernel_eq_mul_offDiag cs ht hu]
  field_simp

/-- **Reduced slice inequality from the interior conclusion in `complexResidual` form.**  The
temporal positivity needed by the bridge is read off the certificate: every band starts at or after
`t₀ > 0`. -/
theorem reduced_slice_cs_of_complexResidual (cs : ComplexCertSpec) (s : S6RatSpec)
    (hOK : CompactInteriorOK s) (hSmall : SmallScaleOK s.small)
    (h : ℝ → ℝ) (hh : ∀ u, 0 ≤ h u)
    (hprof : ∀ u : ℝ, 0 < u → u ≤ (s.small.Uslab : ℝ) → (s.small.hmin : ℝ) ≤ h u)
    (hint : ∀ b ∈ s.bands, ∀ t u : ℝ, (b.tlo : ℝ) < t → t ≤ (b.thi : ℝ) → 0 < u →
      u ≤ (b.Uslab : ℝ) → complexResidual cs (s.alpha : ℝ) h t u ≤ 0)
    (hTailK : ∀ sl ∈ s.tailSlabs, TailSlabKernelOK sl cs)
    (hS : SmallScaleKernelOK s.small cs) :
    ∀ θ ∈ Set.Ioc (0 : ℝ) 1, ∀ u > 0,
      kernelResidual (s.alpha : ℝ) (fun a b r => complexOffDiagKernel cs a b r) θ u
        ≤ h u / u + θ ^ 7 * (h (θ * u) / (θ * u)) := by
  have htree := compactInteriorOK_tree hOK
  have ht0pos : (0 : ℚ) < s.t0 := compactInteriorOK_t0_pos hOK
  refine reduced_slice_cs_of_interior cs s hOK hSmall h hh hprof ?_ hTailK hS
  intro b hb t u h1 h2 h3 h4
  have hbts : (s.t0 : ℝ) ≤ (b.tlo : ℝ) := by
    have hge := chainCheck_fst_ge (s.bands.map fun b => (b.tlo, b.thi)) s.t0 1
      (by simpa [replayTree] using htree) (b.tlo, b.thi) (List.mem_map_of_mem hb)
    exact_mod_cast hge
  have hbtsq : (s.t0 : ℚ) ≤ b.tlo := by exact_mod_cast hbts
  have ht0' : (0 : ℚ) < b.tlo := lt_of_lt_of_le ht0pos hbtsq
  have ht0'' : (0 : ℝ) < (b.tlo : ℝ) := by exact_mod_cast ht0'
  have ht0 : (0 : ℝ) < t := lt_trans ht0'' h1
  have h' := hint b hb t u h1 h2 h3 h4
  rw [complexResidual_eq_kernelResidual cs (s.alpha : ℝ) h ht0 h3] at h'
  exact h'

section S6HolomorphicEnvelope
open Filter
open scoped Real Topology
set_option linter.unusedVariables false

/-! ## Holomorphic-envelope foundations: scalar peak, Laguerre factor and Cauchy disc bounds -/

/-- Scalar peak bound `x^j e^{-x/2} ≤ (2j)^j e^{-j}` on `x ≥ 0`. -/
theorem pow_mul_exp_neg_half_le (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ j * Real.exp (-(x / 2)) ≤ (2 * (j : ℝ)) ^ j * Real.exp (-(j : ℝ)) := by
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h
    simp only [Nat.cast_zero, mul_zero, pow_zero, one_mul, neg_zero, Real.exp_zero]
    exact Real.exp_le_one_iff.mpr (by linarith)
  · have hj : (0 : ℝ) < (j : ℝ) := by exact_mod_cast h
    have hpow : x ^ j * Real.exp (-(x / 2)) = (x * Real.exp (-(x / (2 * (j:ℝ)))))^j := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 1
      field_simp
    rw [hpow]
    have hbase : x * Real.exp (-(x / (2 * (j:ℝ)))) ≤ 2 * (j:ℝ) * Real.exp (-1) := by
      have h1 : x / (2*(j:ℝ)) ≤ Real.exp (x / (2*(j:ℝ)) - 1) := by
        have := Real.add_one_le_exp (x / (2*(j:ℝ)) - 1)
        linarith
      have h2 : x / (2*(j:ℝ)) * Real.exp (-(x/(2*(j:ℝ)))) ≤ Real.exp (-1) := by
        calc x/(2*(j:ℝ)) * Real.exp (-(x/(2*(j:ℝ))))
            ≤ Real.exp (x/(2*(j:ℝ)) - 1) * Real.exp (-(x/(2*(j:ℝ)))) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
      calc x * Real.exp (-(x/(2*(j:ℝ))))
          = 2*(j:ℝ) * (x/(2*(j:ℝ)) * Real.exp (-(x/(2*(j:ℝ))))) := by field_simp
        _ ≤ 2*(j:ℝ) * Real.exp (-1) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
    have hb0 : (0:ℝ) ≤ x * Real.exp (-(x/(2*(j:ℝ)))) := by positivity
    calc (x * Real.exp (-(x/(2*(j:ℝ)))))^j
        ≤ (2*(j:ℝ)*Real.exp (-1))^j := pow_le_pow_left₀ hb0 hbase j
      _ = (2*(j:ℝ))^j * Real.exp (-(j:ℝ)) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          norm_num

/-- Complexified half-integer Laguerre factor coefficient-sum bound. -/
theorem norm_lag_map_eval_mul_exp_le (n : ℕ) {ζ : ℂ} {c : ℝ} (_hc : 0 ≤ c)
    (hre : ‖ζ‖ / 2 - c ≤ ζ.re) :
    ‖((lag n).map (algebraMap ℝ ℂ)).eval ζ * Complex.exp (-ζ)‖ ≤ Real.exp c * s6PolyBound n := by
  have hev : ((lag n).map (algebraMap ℝ ℂ)).eval ζ
      = ∑ k ∈ Finset.range (n + 1), ((lag n).coeff k : ℂ) * ζ ^ k := by
    rw [← Polynomial.eval₂_eq_eval_map]
    exact Polynomial.eval₂_eq_sum_range' (algebraMap ℝ ℂ) (Nat.lt_succ_of_le (lag_natDegree_le n)) ζ
  rw [hev, Finset.sum_mul]
  refine (norm_sum_le _ _).trans ?_
  have hexp : ‖Complex.exp (-ζ)‖ = Real.exp (-ζ.re) := by rw [Complex.norm_exp]; simp
  have hsplit : Real.exp (-ζ.re) = Real.exp (-(‖ζ‖ / 2)) * Real.exp (‖ζ‖ / 2 - ζ.re) := by
    rw [← Real.exp_add]; ring_nf
  have hc' : Real.exp (‖ζ‖ / 2 - ζ.re) ≤ Real.exp c := Real.exp_le_exp.mpr (by linarith)
  have hsum : (∑ k ∈ Finset.range (n + 1),
      ‖((lag n).coeff k : ℂ) * ζ ^ k * Complex.exp (-ζ)‖)
      = ∑ k ∈ Finset.range (n + 1),
        |(lag n).coeff k| * (‖ζ‖ ^ k * Real.exp (-(‖ζ‖ / 2)))
          * Real.exp (‖ζ‖ / 2 - ζ.re) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [norm_mul, norm_mul, norm_pow]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    rw [hexp, hsplit]
    ring
  rw [hsum]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      |(lag n).coeff k| * (‖ζ‖ ^ k * Real.exp (-(‖ζ‖ / 2)))
          * Real.exp (‖ζ‖ / 2 - ζ.re)
        ≤ |(lag n).coeff k| * ((2 * (k : ℝ)) ^ k * Real.exp (-(k : ℝ))) * Real.exp c := by
    intro k _
    have h1 := pow_mul_exp_neg_half_le k (norm_nonneg ζ)
    have h0 : (0:ℝ) ≤ |(lag n).coeff k| := abs_nonneg _
    have h2 : (0:ℝ) ≤ (2 * (k : ℝ)) ^ k * Real.exp (-(k : ℝ)) := by positivity
    have e1 : |(lag n).coeff k| * (‖ζ‖ ^ k * Real.exp (-(‖ζ‖ / 2)))
        ≤ |(lag n).coeff k| * ((2 * (k:ℝ)) ^ k * Real.exp (-(k:ℝ))) :=
      mul_le_mul_of_nonneg_left h1 h0
    have e2 : (0:ℝ) ≤ |(lag n).coeff k| * ((2 * (k:ℝ)) ^ k * Real.exp (-(k:ℝ))) :=
      mul_nonneg h0 h2
    calc |(lag n).coeff k| * (‖ζ‖ ^ k * Real.exp (-(‖ζ‖ / 2))) * Real.exp (‖ζ‖ / 2 - ζ.re)
        ≤ (|(lag n).coeff k| * ((2*(k:ℝ)) ^ k * Real.exp (-(k:ℝ)))) * Real.exp c :=
          mul_le_mul e1 hc' (Real.exp_pos _).le e2
      _ = |(lag n).coeff k| * ((2 * (k : ℝ)) ^ k * Real.exp (-(k : ℝ))) * Real.exp c := rfl
  refine (Finset.sum_le_sum hterm).trans ?_
  unfold s6PolyBound
  conv_rhs => rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => le_of_eq (by ring_nf)

/-- `exp 1 ≤ 3`. -/
theorem exp_one_le_three : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le

/-- `((lag d).map ℝ→ℂ).eval` commutes with the real coercion. -/
theorem lag_map_eval_ofReal (d : ℕ) (x : ℝ) :
    ((lag d).map (algebraMap ℝ ℂ)).eval (x : ℂ) = (((lag d).eval x : ℝ) : ℂ) := by
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply (algebraMap ℝ ℂ) x

/-- Temporal disc geometry on `‖z - ξ‖ ≤ ξ/2`. -/
theorem disc_geom {ξ : ℝ} (hξ : 0 < ξ) {z : ℂ} (hz : ‖z - (ξ : ℂ)‖ ≤ ξ / 2) :
    ξ / 2 ≤ z.re ∧ z ∈ Complex.slitPlane ∧ z ≠ 0 ∧
      ‖z‖ ^ 2 / 2 ≤ (z ^ 2).re ∧ 4 * z.im ^ 2 ≤ ‖z‖ ^ 2 ∧ |Complex.arg z| ≤ Real.pi / 6 := by
  have hsub : ‖z - (ξ : ℂ)‖ ^ 2 ≤ (ξ / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
  have hnormsub : ‖z - (ξ : ℂ)‖ ^ 2 = (z.re - ξ) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    ring
  rw [hnormsub] at hsub
  have hre : ξ / 2 ≤ z.re := by nlinarith [sq_nonneg z.im, sq_nonneg (z.re - ξ)]
  have hrepos : 0 < z.re := lt_of_lt_of_le (by positivity) hre
  have hslit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hrepos)
  have hzne : z ≠ 0 := by intro h; rw [h] at hrepos; simp at hrepos
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hsqre : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by rw [sq, Complex.mul_re]; ring
  have hkey : z.re ^ 2 - 3 * z.im ^ 2 ≥ 0 := by
    nlinarith [sq_nonneg (2 * z.re - (3/2) * ξ), sq_nonneg z.im, sq_nonneg (z.re - ξ)]
  have hsqre2 : ‖z‖ ^ 2 / 2 ≤ (z ^ 2).re := by rw [hnorm, hsqre]; linarith
  have him : 4 * z.im ^ 2 ≤ ‖z‖ ^ 2 := by rw [hnorm]; linarith
  have hnormpos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
  have hsin : Real.sin (Complex.arg z) = z.im / ‖z‖ := Complex.sin_arg z
  have habs : |z.im / ‖z‖| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hnormpos, div_le_iff₀ hnormpos]
    nlinarith [him, sq_nonneg z.im, abs_nonneg z.im, sq_abs z.im]
  have harglt : |Complex.arg z| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hrepos)
  have hargmem : Complex.arg z ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
    rw [abs_lt] at harglt; exact ⟨le_of_lt harglt.1, le_of_lt harglt.2⟩
  have h6 : Real.pi/6 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor <;> [linarith [Real.pi_pos]; linarith [Real.pi_pos]]
  have hn6 : -(Real.pi/6) ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor <;> [linarith [Real.pi_pos]; linarith [Real.pi_pos]]
  have hsin6 : Real.sin (Real.pi/6) = 1/2 := Real.sin_pi_div_six
  have hub : Complex.arg z ≤ Real.pi/6 := by
    rw [← Real.strictMonoOn_sin.le_iff_le hargmem h6, hsin, hsin6]; rw [abs_le] at habs; exact habs.2
  have hlb : -(Real.pi/6) ≤ Complex.arg z := by
    rw [← Real.strictMonoOn_sin.le_iff_le hn6 hargmem, hsin, Real.sin_neg, hsin6]
    rw [abs_le] at habs; linarith [habs.1]
  exact ⟨hre, hslit, hzne, hsqre2, him, abs_le.mpr ⟨hlb, hub⟩⟩

/-- Radial disc geometry on `‖w - η‖ ≤ s6DctRu conservative r0 uc`. -/
theorem udisc_geom (conservative : Bool) {r0 uc ud η : ℝ}
    (hr0 : 0 < r0) (huc : 0 ≤ uc) (hcη : uc ≤ η) (hηd : η ≤ ud)
    {w : ℂ} (hw : ‖w - (η : ℂ)‖ ≤ s6DctRu conservative r0 uc) :
    ‖w‖ ≤ ud + s6DctRu conservative r0 uc ∧ -r0 ≤ w.re ∧
      ‖w‖ ^ 2 / 2 - 2 * r0 ^ 2 ≤ (w ^ 2).re := by
  set ru := s6DctRu conservative r0 uc with hru_def
  have hru0 : 0 < ru := s6DctRu_pos hr0 conservative
  have hru_r0 : r0 ≤ ru := s6DctRu_ge conservative r0 uc
  have hη0 : 0 ≤ η := le_trans huc hcη
  have hnormη : ‖(η : ℂ)‖ = η := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη0]
  have hwnorm : ‖w‖ ≤ ud + ru := by
    have h := norm_add_le (w - (η : ℂ)) ((η : ℂ))
    rw [sub_add_cancel, hnormη] at h; linarith
  have hsq : (w.re - η) ^ 2 + w.im ^ 2 ≤ ru ^ 2 := by
    have h1 : ‖w - (η : ℂ)‖ ^ 2 ≤ ru ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
    have h2 : ‖w - (η : ℂ)‖ ^ 2 = (w.re - η) ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      ring
    linarith [h2 ▸ h1]
  have hre_lb : η - ru ≤ w.re := by nlinarith [sq_nonneg w.im, sq_nonneg (w.re - η)]
  have hηru : -r0 ≤ η - ru := by
    have : ru ≤ η + r0 := by
      rw [hru_def]
      refine max_le (by linarith) ?_
      have hk : uc / (if conservative then (4:ℝ) else 2) ≤ uc := by
        rcases conservative with _ | _ <;> simp <;> linarith
      linarith
    linarith
  have hre : -r0 ≤ w.re := le_trans hηru hre_lb
  have hnorm2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hsqre : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by rw [sq, Complex.mul_re]; ring
  have hmax : 3 * w.im ^ 2 - w.re ^ 2 ≤ 3 * ru ^ 2 - 3 * η ^ 2 / 4 := by
    nlinarith [sq_nonneg (2 * w.re - 3 / 2 * η), hsq]
  have hbound : 3 * ru ^ 2 - 3 * η ^ 2 / 4 ≤ 4 * r0 ^ 2 := by
    have hru_eq : ru = max r0 (uc / (if conservative then (4:ℝ) else 2)) := rfl
    rw [hru_eq]
    rcases max_choice r0 (uc / (if conservative then (4:ℝ) else 2)) with hmx | hmx
    · rw [hmx]; nlinarith [sq_nonneg η]
    · rw [hmx]
      rcases conservative with _ | _
      · simp only [Bool.false_eq_true, ite_false]
        nlinarith [hcη, huc, mul_nonneg huc huc, mul_nonneg hr0.le hr0.le]
      · simp only [ite_true]
        nlinarith [hcη, huc, mul_nonneg huc huc, mul_nonneg hr0.le hr0.le]
  have hfinal : ‖w‖ ^ 2 / 2 - 2 * r0 ^ 2 ≤ (w ^ 2).re := by
    rw [hnorm2, hsqre]; nlinarith [hmax, hbound]
  exact ⟨hwnorm, hre, hfinal⟩

/-- Entire parametric exponential integral (for the Yukawa pair divided difference). -/
theorem differentiable_intervalIntegral_exp_affine (α₀ β₀ : ℝ → ℂ)
    (hα : ContinuousOn α₀ (Set.Icc 0 1)) (hβ : ContinuousOn β₀ (Set.Icc 0 1)) :
    Differentiable ℂ (fun ζ => ∫ v in (0 : ℝ)..1, Complex.exp (α₀ v + β₀ v * ζ)) := by
  intro ζ₀
  have hIcc : Set.uIcc (0:ℝ) 1 = Set.Icc 0 1 := by rw [Set.uIcc_of_le]; norm_num
  have hsub : Set.uIoc (0:ℝ) 1 ⊆ Set.Icc 0 1 := by
    rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)]; exact Set.Ioc_subset_Icc_self
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hα
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hβ
  set s : Set ℂ := Metric.ball ζ₀ 1 with hs_def
  have hs_nhds : s ∈ 𝓝 ζ₀ := Metric.ball_mem_nhds ζ₀ one_pos
  set F : ℂ → ℝ → ℂ := fun ζ v => Complex.exp (α₀ v + β₀ v * ζ) with hF_def
  set F' : ℂ → ℝ → ℂ := fun ζ v => β₀ v * Complex.exp (α₀ v + β₀ v * ζ) with hF'_def
  have hFcont : ∀ ζ : ℂ, ContinuousOn (F ζ) (Set.Icc (0:ℝ) 1) := fun ζ =>
    (Complex.continuous_exp.comp_continuousOn (hα.add (hβ.mul continuousOn_const)))
  have hF'cont : ∀ ζ : ℂ, ContinuousOn (F' ζ) (Set.Icc (0:ℝ) 1) := fun ζ =>
    hβ.mul (Complex.continuous_exp.comp_continuousOn (hα.add (hβ.mul continuousOn_const)))
  have hF_meas : ∀ᶠ x in 𝓝 ζ₀, AEStronglyMeasurable (F x) (volume.restrict (Set.uIoc (0:ℝ) 1)) := by
    filter_upwards with ζ
    exact ((hFcont ζ).mono hsub).aestronglyMeasurable measurableSet_uIoc
  have hF_int : IntervalIntegrable (F ζ₀) volume 0 1 :=
    (hFcont ζ₀).mono (by rw [hIcc]) |>.intervalIntegrable
  have hF'_meas : AEStronglyMeasurable (F' ζ₀) (volume.restrict (Set.uIoc (0:ℝ) 1)) :=
    ((hF'cont ζ₀).mono hsub).aestronglyMeasurable measurableSet_uIoc
  set C : ℝ := B * Real.exp (A + B * (‖ζ₀‖ + 1)) with hC_def
  have h_bound : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0:ℝ) 1 → ∀ ζ ∈ s, ‖F' ζ t‖ ≤ C := by
    filter_upwards with t
    intro ht ζ hζ
    have htI : t ∈ Set.Icc (0:ℝ) 1 := hsub ht
    rw [hF'_def]; simp only; rw [norm_mul, Complex.norm_exp]
    have hβt : ‖β₀ t‖ ≤ B := hB t htI
    have hαt : ‖α₀ t‖ ≤ A := hA t htI
    have hζnorm : ‖ζ‖ ≤ ‖ζ₀‖ + 1 := by
      rw [hs_def, Metric.mem_ball, dist_eq_norm] at hζ
      have htri : ‖ζ‖ ≤ ‖ζ₀‖ + ‖ζ - ζ₀‖ := by
        have := norm_add_le ζ₀ (ζ - ζ₀); simpa using this
      linarith
    have hre : (α₀ t + β₀ t * ζ).re ≤ A + B * (‖ζ₀‖ + 1) := by
      have h1 : (α₀ t + β₀ t * ζ).re ≤ ‖α₀ t + β₀ t * ζ‖ := Complex.re_le_norm _
      have h2 : ‖α₀ t + β₀ t * ζ‖ ≤ ‖α₀ t‖ + ‖β₀ t‖ * ‖ζ‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul]
      have h3 : ‖β₀ t‖ * ‖ζ‖ ≤ B * (‖ζ₀‖ + 1) :=
        mul_le_mul hβt hζnorm (norm_nonneg _) (le_trans (norm_nonneg _) hβt)
      linarith
    calc ‖β₀ t‖ * Real.exp ((α₀ t + β₀ t * ζ).re)
        ≤ B * Real.exp (A + B * (‖ζ₀‖ + 1)) := by
          apply mul_le_mul hβt (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le
          exact le_trans (norm_nonneg _) hβt
      _ = C := rfl
  have h_bound_int : IntervalIntegrable (fun _ : ℝ => C) volume 0 1 := intervalIntegrable_const
  have h_diff : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0:ℝ) 1 →
      ∀ ζ ∈ s, HasDerivAt (fun ζ => F ζ t) (F' ζ t) ζ := by
    filter_upwards with t
    intro ht ζ hζ
    rw [hF_def, hF'_def]; simp only
    have haff : HasDerivAt (fun ζ : ℂ => α₀ t + β₀ t * ζ) (β₀ t) ζ := by
      have := (hasDerivAt_id ζ).const_mul (β₀ t); simpa using (this.const_add (α₀ t))
    simpa [mul_comm] using haff.cexp
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := (0:ℝ)) (b := (1:ℝ)) (bound := fun _ => C) (μ := volume)
    hs_nhds hF_meas hF_int hF'_meas h_bound h_bound_int h_diff
  exact hmain.2.differentiableAt

namespace CMode

/-- Complex Mellin factor extended holomorphically off the positive real axis. -/
def cfactor : CMode → ℂ → ℂ
  | .phasor ω, z => Complex.exp ((ω : ℂ) * Complex.log z * Complex.I)
  | .gauss β _, z => Complex.exp (-(β : ℂ) * (Complex.log z) ^ 2)

theorem cfactor_ofReal (m : CMode) {t : ℝ} (ht : 0 < t) : m.cfactor (t : ℂ) = m.factor t := by
  cases m with
  | phasor ω =>
      simp only [cfactor, factor, phase]
      rw [← Complex.ofReal_log ht.le]; push_cast; ring_nf
  | gauss β hβ =>
      simp only [cfactor, factor]
      rw [← Complex.ofReal_log ht.le, Complex.ofReal_exp]; congr 1; push_cast; ring

theorem cfactor_differentiableAt (m : CMode) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    DifferentiableAt ℂ m.cfactor z := by
  cases m with
  | phasor ω =>
      show DifferentiableAt ℂ (fun z => Complex.exp ((ω : ℂ) * Complex.log z * Complex.I)) z
      exact (((Complex.differentiableAt_log hz).const_mul _).mul_const _).cexp
  | gauss β hβ =>
      show DifferentiableAt ℂ (fun z => Complex.exp (-(β : ℂ) * (Complex.log z) ^ 2)) z
      exact (((Complex.differentiableAt_log hz).pow 2).const_mul (-(β : ℂ))).cexp

theorem norm_cfactor_le (m : CMode) {z : ℂ} (hz : z ≠ 0)
    (harg : |Complex.arg z| ≤ Real.pi / 6) : ‖m.cfactor z‖ ≤ s6ModeInflation m := by
  cases m with
  | phasor ω =>
      show ‖Complex.exp ((ω : ℂ) * Complex.log z * Complex.I)‖ ≤ Real.exp (|ω| * (Real.pi / 6))
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre : ((ω : ℂ) * Complex.log z * Complex.I).re = -(ω * (Complex.arg z)) := by
        simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.log_im]
        ring
      rw [hre]
      calc -(ω * Complex.arg z) ≤ |ω * Complex.arg z| := neg_le_abs _
        _ = |ω| * |Complex.arg z| := abs_mul _ _
        _ ≤ |ω| * (Real.pi / 6) := mul_le_mul_of_nonneg_left harg (abs_nonneg _)
  | gauss β hβ =>
      show ‖Complex.exp (-(β : ℂ) * (Complex.log z) ^ 2)‖ ≤ Real.exp (β * (Real.pi / 6) ^ 2)
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre : (-(β : ℂ) * (Complex.log z) ^ 2).re
          = -β * ((Real.log ‖z‖) ^ 2 - (Complex.arg z) ^ 2) := by
        rw [pow_two]
        simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.log_re, Complex.log_im]
        ring
      rw [hre]
      have hargsq : (Complex.arg z) ^ 2 ≤ (Real.pi / 6) ^ 2 := by
        rw [← sq_abs (Complex.arg z)]; exact pow_le_pow_left₀ (abs_nonneg _) harg 2
      nlinarith [hβ, sq_nonneg (Real.log ‖z‖), hargsq]

end CMode

/-- Complexified scaled Hermite–Laguerre entry (two complex variables `z`,`w`). -/
def cHermiteScaledComplex {n : ℕ} (p : Fin n → ℝ) (z w : ℂ) :
    Option (Fin n × Fin 7) → Option (Fin n × Fin 7) → ℂ
  | none, none => 0
  | some i, none =>
      (s6Pi32 (p i.1) : ℂ) * ((lag i.2.val).map (algebraMap ℝ ℂ)).eval ((p i.1 : ℂ) * w ^ 2)
        * Complex.exp (-(p i.1 : ℂ) * w ^ 2) * w
  | none, some j =>
      (s6Pi32 (p j.1) : ℂ) * z ^ 3
        * ((lag j.2.val).map (algebraMap ℝ ℂ)).eval ((p j.1 : ℂ) * z ^ 2 * w ^ 2)
        * Complex.exp (-(p j.1 : ℂ) * z ^ 2 * w ^ 2) * w
  | some i, some j =>
      (((p i.1 * p j.1 / Real.pi) ^ (3 / 2 : ℝ) : ℝ) : ℂ) * z ^ 3
        * ((p i.1 : ℂ) + (p j.1 : ℂ) * z ^ 2) ^ (-(3 / 2 : ℂ))
        * (((p i.1 : ℂ) * (p j.1 : ℂ) * z ^ 2 / ((p i.1 : ℂ) + (p j.1 : ℂ) * z ^ 2)) / (p i.1 : ℂ)) ^ i.2.val
        * (((p i.1 : ℂ) * (p j.1 : ℂ) * z ^ 2 / ((p i.1 : ℂ) + (p j.1 : ℂ) * z ^ 2)) / ((p j.1 : ℂ) * z ^ 2)) ^ j.2.val
        * ((lag (i.2.val + j.2.val)).map (algebraMap ℝ ℂ)).eval
            (((p i.1 : ℂ) * (p j.1 : ℂ) * z ^ 2 / ((p i.1 : ℂ) + (p j.1 : ℂ) * z ^ 2)) * w ^ 2)
        * Complex.exp (-(((p i.1 : ℂ) * (p j.1 : ℂ) * z ^ 2 / ((p i.1 : ℂ) + (p j.1 : ℂ) * z ^ 2)) * w ^ 2)) * w

/-- Complexified scaled Yukawa entry. -/
def cYukawaScaledComplex {n : ℕ} (y : Fin n → ℝ) (z w : ℂ) :
    Option (Fin n) → Option (Fin n) → ℂ
  | none, none => 0
  | some i, none => ((y i) ^ 2 / (4 * Real.pi) : ℝ) * Complex.exp (-(y i : ℂ) * w)
  | none, some j => ((y j) ^ 2 / (4 * Real.pi) : ℝ) * z ^ 2 * Complex.exp (-(y j : ℂ) * z * w)
  | some i, some j =>
      ((y i) ^ 2 * (y j) ^ 2 / (4 * Real.pi) : ℝ) * z ^ 2 / ((y i : ℂ) + (y j : ℂ) * z) * w
        * ∫ v in (0 : ℝ)..1, Complex.exp (-w * (((1 - v : ℝ) : ℂ) * (y i : ℂ) + (v : ℂ) * (y j : ℂ) * z))

/-- Real evaluation of the complex Hermite entry. -/
theorem cHermiteScaledComplex_ofReal {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    {t u : ℝ} (ht : 0 < t) (a b : Option (Fin n × Fin 7)) :
    cHermiteScaledComplex p (t : ℂ) (u : ℂ) a b = ((hermiteScaledEntry6 p 1 t u a b : ℝ) : ℂ) := by
  rcases a with _ | ⟨ia, ka⟩ <;> rcases b with _ | ⟨jb, lb⟩
  · simp [cHermiteScaledComplex, hermiteScaledEntry6]
  · -- none, some j
    simp only [cHermiteScaledComplex, hermiteScaledEntry6, hermiteSingle6]
    rw [show ((p jb : ℂ) * (t:ℂ) ^ 2 * (u:ℂ) ^ 2) = ((p jb * t ^ 2 * u ^ 2 : ℝ) : ℂ) by push_cast; ring,
        show (-(p jb : ℂ) * (t:ℂ) ^ 2 * (u:ℂ) ^ 2) = ((-(p jb * t ^ 2 * u ^ 2) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, lag_map_eval_ofReal]
    have hpj := hp jb
    have hsp : s6Pi32 (p jb) * t ^ 3 = (p jb * t ^ 2 / Real.pi) ^ (3 / 2 : ℝ) := by
      unfold s6Pi32
      rw [show p jb * t ^ 2 / Real.pi = (p jb / Real.pi) * (t ^ 2) by ring,
          Real.mul_rpow (div_nonneg hpj.le Real.pi_pos.le) (by positivity),
          show (t ^ 2 : ℝ) ^ (3 / 2 : ℝ) = t ^ 3 by
            rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le, ← Real.rpow_natCast t 3]; norm_num]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    rw [Complex.ofReal_inj, hsp]
    ring
  · -- some i, none
    simp only [cHermiteScaledComplex, hermiteScaledEntry6, hermiteSingle6]
    rw [show ((p ia : ℂ) * (u:ℂ) ^ 2) = ((p ia * u ^ 2 : ℝ) : ℂ) by push_cast; ring,
        show (-(p ia : ℂ) * (u:ℂ) ^ 2) = ((-(p ia * u ^ 2) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, lag_map_eval_ofReal]
    simp only [← Complex.ofReal_mul]
    rw [Complex.ofReal_inj]
    simp only [one_pow, mul_one]
    unfold s6Pi32
    ring
  · -- some i, some j (the hard case, proven)
    simp only [cHermiteScaledComplex, hermiteScaledEntry6]
    have hpi := hp ia
    have hpj := hp jb
    have ht2 : (0:ℝ) < t ^ 2 := by positivity
    have hdenomR : (0:ℝ) < p ia + p jb * t ^ 2 := by positivity
    set P := p ia with hP
    set Q := p jb with hQ
    set s : ℝ := P * Q * t ^ 2 / (P + Q * t ^ 2) with hs_def
    have hdenomE : (P : ℂ) + (Q : ℂ) * (t:ℂ) ^ 2 = ((P + Q * t ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hszE : ((P : ℂ) * (Q : ℂ) * (t:ℂ) ^ 2 / ((P + Q * t ^ 2 : ℝ) : ℂ)) = (s : ℂ) := by
      rw [hs_def]; push_cast; ring
    rw [hdenomE, hszE,
        show (-(3 / 2 : ℂ)) = (((-3/2 : ℝ)) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hdenomR.le,
        show ((s : ℂ) / (P : ℂ)) = ((s / P : ℝ) : ℂ) by push_cast; ring,
        show ((s : ℂ) / ((Q : ℂ) * (t:ℂ) ^ 2)) = ((s / (Q * t ^ 2) : ℝ) : ℂ) by push_cast; ring,
        show ((s : ℂ) * (u:ℂ) ^ 2) = ((s * u ^ 2 : ℝ) : ℂ) by push_cast; ring,
        show (-(((s * u ^ 2 : ℝ)) : ℂ)) = (((-(s * u ^ 2) : ℝ)) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, lag_map_eval_ofReal,
        show ((t:ℂ)) ^ 3 = ((t ^ 3 : ℝ) : ℂ) by push_cast; ring]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    rw [Complex.ofReal_inj]
    unfold hermitePair6 hermiteSingle6
    have hkey : (P * Q / Real.pi) ^ (3 / 2 : ℝ) * t ^ 3 * (P + Q * t ^ 2) ^ (-3/2 : ℝ)
        = (s / Real.pi) ^ (3 / 2 : ℝ) := by
      rw [hs_def,
        show P * Q * t ^ 2 / (P + Q * t ^ 2) / Real.pi
          = (P * Q / Real.pi) * (t^2) * (P + Q * t ^ 2)⁻¹ by field_simp,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (div_nonneg (by positivity) Real.pi_pos.le) (by positivity),
        show (t^2 : ℝ) ^ (3/2 : ℝ) = t ^ 3 by
          rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le, ← Real.rpow_natCast t 3]; norm_num,
        Real.inv_rpow hdenomR.le, ← Real.rpow_neg hdenomR.le]
      ring_nf
    have hb1 : s / P = Q * t ^ 2 / (P + Q * t ^ 2) := by rw [hs_def]; field_simp
    have hb2 : s / (Q * t ^ 2) = P / (P + Q * t ^ 2) := by
      rw [hs_def, div_div, div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [hb1, hb2]
    simp only [one_pow, mul_one]
    rw [hkey]
    have hsarg : P * (Q * t ^ 2) / (P + Q * t ^ 2) = s := by rw [hs_def]; ring
    rw [hsarg]
    ring

/-- Real evaluation of the complex Yukawa entry. -/
theorem cYukawaScaledComplex_ofReal {n : ℕ} (y : Fin n → ℝ) (hy : ∀ i, 0 < y i)
    {t u : ℝ} (ht : 0 < t) (a b : Option (Fin n)) :
    cYukawaScaledComplex y (t : ℂ) (u : ℂ) a b = ((yukawaScaledEntry6 y 1 t u a b : ℝ) : ℂ) := by
  rcases a with _ | ia <;> rcases b with _ | jb
  · simp [cYukawaScaledComplex, yukawaScaledEntry6]
  · -- none, some j
    simp only [cYukawaScaledComplex, yukawaScaledEntry6]
    rw [show (-(y jb : ℂ) * (t:ℂ) * (u:ℂ)) = ((-(y jb * t) * u : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]
    push_cast
    ring
  · -- some i, none
    simp only [cYukawaScaledComplex, yukawaScaledEntry6]
    rw [show (-(y ia : ℂ) * (u:ℂ)) = ((-(y ia * 1) * u : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]
    push_cast
    ring
  · -- some i, some j
    simp only [cYukawaScaledComplex, yukawaScaledEntry6]
    have hyi := hy ia
    have hyj := hy jb
    have hden : (y ia : ℂ) + (y jb : ℂ) * (t:ℂ) = ((y ia * 1 + y jb * t : ℝ) : ℂ) := by
      push_cast; ring
    have hintegrand : (fun v : ℝ => Complex.exp (-(u:ℂ) * (((1 - v : ℝ) : ℂ) * (y ia : ℂ)
          + (v : ℂ) * (y jb : ℂ) * (t:ℂ))))
        = (fun v : ℝ => (((Real.exp (-u * ((1 - v) * (y ia * 1) + v * (y jb * t)))) : ℝ) : ℂ)) := by
      funext v
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [hintegrand, intervalIntegral.integral_ofReal, hden,
        show (t:ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) by push_cast; ring]
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_div]
    rw [Complex.ofReal_inj]
    have hd0 : (0:ℝ) < y ia + y jb * t := by positivity
    field_simp

/-! ### Block and kernel assembly -/

/-- Complexified scaled Hermite block (Mellin factor and `2z²` pulled out of the Gram sum). -/
def cHermiteBlockC (cs : ComplexCertSpec) (b : Fin cs.nBE) (z w : ℂ) : ℂ :=
  ∑ l : Fin (cs.E b).rank, (cs.E b).mode.cfactor z * (2 * z ^ 2) *
    (∑ i, ∑ j, star ((cs.E b).coeff l i) * (cs.E b).coeff l j
      * cHermiteScaledComplex cs.p z w i j)

/-- Complexified scaled Yukawa block. -/
def cYukawaBlockC (cs : ComplexCertSpec) (b : Fin cs.nBY) (z w : ℂ) : ℂ :=
  ∑ l : Fin (cs.Y b).rank, (cs.Y b).mode.cfactor z * (2 * z ^ 2) *
    (∑ i, ∑ j, star ((cs.Y b).coeff l i) * (cs.Y b).coeff l j
      * cYukawaScaledComplex cs.y z w i j)

/-- The complex scaled smooth kernel: `2z²` times the Mellin-weighted Gram sum of every block. -/
def cScaledKernelComplex (cs : ComplexCertSpec) (z w : ℂ) : ℂ :=
  (∑ b, cHermiteBlockC cs b z w) + ∑ b, cYukawaBlockC cs b z w

theorem cHermiteBlockC_ofReal (cs : ComplexCertSpec) (b : Fin cs.nBE)
    {t u : ℝ} (ht : 0 < t) :
    cHermiteBlockC cs b (t : ℂ) (u : ℂ)
      = ((2 * t ^ 3 : ℝ) : ℂ) * cBlockKernel (cs.E b) (hermiteScaledEntry6 cs.p) 1 t u := by
  unfold cHermiteBlockC cBlockKernel
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hform : (∑ i, ∑ j, star ((cs.E b).coeff l i) * (cs.E b).coeff l j
        * cHermiteScaledComplex cs.p (t : ℂ) (u : ℂ) i j)
      = cBlockForm (cs.E b) l (hermiteScaledEntry6 cs.p) 1 t u := by
    unfold cBlockForm
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [cHermiteScaledComplex_ofReal cs.p cs.p_pos ht]
  rw [hform, (cs.E b).mode.cfactor_ofReal ht]
  have htne : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hfac : (cs.E b).mode.factor ((t : ℝ) / 1) = (cs.E b).mode.factor t := by norm_num
  rw [show (((t : ℝ)) : ℂ) = (t : ℂ) from rfl]
  push_cast
  rw [hfac]
  field_simp

theorem cYukawaBlockC_ofReal (cs : ComplexCertSpec) (b : Fin cs.nBY)
    {t u : ℝ} (ht : 0 < t) :
    cYukawaBlockC cs b (t : ℂ) (u : ℂ)
      = ((2 * t ^ 3 : ℝ) : ℂ) * cBlockKernel (cs.Y b) (yukawaScaledEntry6 cs.y) 1 t u := by
  unfold cYukawaBlockC cBlockKernel
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hform : (∑ i, ∑ j, star ((cs.Y b).coeff l i) * (cs.Y b).coeff l j
        * cYukawaScaledComplex cs.y (t : ℂ) (u : ℂ) i j)
      = cBlockForm (cs.Y b) l (yukawaScaledEntry6 cs.y) 1 t u := by
    unfold cBlockForm
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [cYukawaScaledComplex_ofReal cs.y cs.y_pos ht]
  rw [hform, (cs.Y b).mode.cfactor_ofReal ht]
  have htne : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hfac : (cs.Y b).mode.factor ((t : ℝ) / 1) = (cs.Y b).mode.factor t := by norm_num
  push_cast
  rw [hfac]
  field_simp

/-- **Real-part identity of the complex kernel.** -/
theorem cScaledKernelComplex_ofReal_re (cs : ComplexCertSpec) {t u : ℝ} (ht : 0 < t) :
    (cScaledKernelComplex cs (t : ℂ) (u : ℂ)).re = 2 * t ^ 3 * complexScaledSmoothKernel cs t u := by
  unfold cScaledKernelComplex complexScaledSmoothKernel
  rw [Complex.add_re, Complex.re_sum, Complex.re_sum]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [cHermiteBlockC_ofReal cs b ht, re_ofReal_mul]
    rfl
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [cYukawaBlockC_ofReal cs b ht, re_ofReal_mul]
    rfl

/-! ### Differentiability of the `z`-slice on the slit domain -/

/-- The open slit domain carrying the temporal disc: `0 < z.re` and `0 < (z²).re`. -/
def s6SlitZ : Set ℂ := {z : ℂ | 0 < z.re ∧ 0 < (z ^ 2).re}

theorem isOpen_s6SlitZ : IsOpen s6SlitZ := by
  have h1 : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {z : ℂ | 0 < (z ^ 2).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_pow 2))
  exact h1.inter h2

theorem s6SlitZ_slit {z : ℂ} (hz : z ∈ s6SlitZ) : z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl hz.1)

theorem s6SlitZ_ne {z : ℂ} (hz : z ∈ s6SlitZ) : z ≠ 0 := by
  intro h; rw [h] at hz
  simp only [s6SlitZ, Set.mem_ofPred_eq, Complex.zero_re] at hz
  exact absurd hz.1 (lt_irrefl 0)

theorem s6SlitZ_denom {z : ℂ} (hz : z ∈ s6SlitZ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    (P : ℂ) + (Q : ℂ) * z ^ 2 ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  have : ((P : ℂ) + (Q : ℂ) * z ^ 2).re = P + Q * (z ^ 2).re := by
    simp [Complex.add_re, Complex.mul_re]
  rw [this]
  have := hz.2
  nlinarith [hz.2, hQ]

theorem cHermiteScaledComplex_differentiableAt_z {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (w : ℂ) {z : ℂ} (hz : z ∈ s6SlitZ) (a b : Option (Fin n × Fin 7)) :
    DifferentiableAt ℂ (fun z => cHermiteScaledComplex p z w a b) z := by
  have hzne : z ≠ 0 := s6SlitZ_ne hz
  rcases a with _ | ⟨ia, ka⟩ <;> rcases b with _ | ⟨jb, lb⟩
  · simp only [cHermiteScaledComplex]; exact differentiableAt_const _
  · -- none, some j: entire in z
    simp only [cHermiteScaledComplex]
    have h1 : DifferentiableAt ℂ (fun z : ℂ => z ^ 3) z := by fun_prop
    have harg : DifferentiableAt ℂ (fun z : ℂ => (p jb : ℂ) * z ^ 2 * w ^ 2) z := by fun_prop
    have h2 : DifferentiableAt ℂ
        (fun z : ℂ => ((lag lb).map (algebraMap ℝ ℂ)).eval ((p jb : ℂ) * z ^ 2 * w ^ 2)) z :=
      (((lag lb).map (algebraMap ℝ ℂ)).differentiableAt).comp z harg
    have h3 : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (-(p jb : ℂ) * z ^ 2 * w ^ 2)) z := by
      apply DifferentiableAt.cexp; fun_prop
    exact (((differentiableAt_const _).mul h1).mul h2).mul h3 |>.mul (differentiableAt_const _)
  · -- some i, none: constant in z
    simp only [cHermiteScaledComplex]
    exact differentiableAt_const _
  · -- some i, some j: slit-plane cpow
    simp only [cHermiteScaledComplex]
    have hpi := hp ia
    have hpj := hp jb
    have hdenom_diff : DifferentiableAt ℂ (fun z : ℂ => (p ia : ℂ) + (p jb : ℂ) * z ^ 2) z := by
      fun_prop
    have hdenom_slit : ((p ia : ℂ) + (p jb : ℂ) * z ^ 2) ∈ Complex.slitPlane :=
      s6SlitZ_denom hz hpi hpj
    have hdenom_ne : ((p ia : ℂ) + (p jb : ℂ) * z ^ 2) ≠ 0 :=
      Complex.slitPlane_ne_zero hdenom_slit
    have hsz_diff : DifferentiableAt ℂ
        (fun z : ℂ => (p ia : ℂ) * (p jb : ℂ) * z ^ 2 / ((p ia : ℂ) + (p jb : ℂ) * z ^ 2)) z := by
      apply DifferentiableAt.div (by fun_prop) hdenom_diff hdenom_ne
    have hcpow : DifferentiableAt ℂ
        (fun z : ℂ => ((p ia : ℂ) + (p jb : ℂ) * z ^ 2) ^ (-(3 / 2 : ℂ))) z :=
      hdenom_diff.cpow_const hdenom_slit
    have hz3 : DifferentiableAt ℂ (fun z : ℂ => z ^ 3) z := by fun_prop
    have hqz2_ne : (p jb : ℂ) * z ^ 2 ≠ 0 := by
      have : (z:ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hzne
      exact mul_ne_zero (by exact_mod_cast hpj.ne') this
    have hpow1 : DifferentiableAt ℂ (fun z : ℂ =>
        ((p ia : ℂ) * (p jb : ℂ) * z ^ 2 / ((p ia : ℂ) + (p jb : ℂ) * z ^ 2) / (p ia : ℂ)) ^ ka.val) z := by
      apply DifferentiableAt.pow
      exact hsz_diff.div_const _
    have hpow2 : DifferentiableAt ℂ (fun z : ℂ =>
        ((p ia : ℂ) * (p jb : ℂ) * z ^ 2 / ((p ia : ℂ) + (p jb : ℂ) * z ^ 2) / ((p jb : ℂ) * z ^ 2)) ^ lb.val) z := by
      apply DifferentiableAt.pow
      apply DifferentiableAt.div hsz_diff (by fun_prop) hqz2_ne
    have hlag : DifferentiableAt ℂ (fun z : ℂ =>
        ((lag (ka.val + lb.val)).map (algebraMap ℝ ℂ)).eval
          ((p ia : ℂ) * (p jb : ℂ) * z ^ 2 / ((p ia : ℂ) + (p jb : ℂ) * z ^ 2) * w ^ 2)) z :=
      (((lag (ka.val + lb.val)).map (algebraMap ℝ ℂ)).differentiableAt).comp z (hsz_diff.mul_const _)
    have hexp : DifferentiableAt ℂ (fun z : ℂ =>
        Complex.exp (-((p ia : ℂ) * (p jb : ℂ) * z ^ 2 / ((p ia : ℂ) + (p jb : ℂ) * z ^ 2) * w ^ 2))) z := by
      apply DifferentiableAt.cexp
      exact (hsz_diff.mul_const _).neg
    exact ((((((differentiableAt_const _).mul hz3).mul hcpow).mul hpow1).mul hpow2).mul hlag).mul hexp
      |>.mul (differentiableAt_const _)

theorem cYukawaScaledComplex_differentiableAt_z {n : ℕ} (y : Fin n → ℝ) (hy : ∀ i, 0 < y i)
    (w : ℂ) {z : ℂ} (hz : z ∈ s6SlitZ) (a b : Option (Fin n)) :
    DifferentiableAt ℂ (fun z => cYukawaScaledComplex y z w a b) z := by
  rcases a with _ | ia <;> rcases b with _ | jb
  · simp only [cYukawaScaledComplex]; exact differentiableAt_const _
  · simp only [cYukawaScaledComplex]
    apply DifferentiableAt.mul
    · apply DifferentiableAt.mul (differentiableAt_const _); fun_prop
    · apply DifferentiableAt.cexp; fun_prop
  · simp only [cYukawaScaledComplex]; exact differentiableAt_const _
  · -- some i, some j
    simp only [cYukawaScaledComplex]
    have hyi := hy ia
    have hyj := hy jb
    have hden_ne : (y ia : ℂ) + (y jb : ℂ) * z ≠ 0 := by
      apply Complex.slitPlane_ne_zero
      refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
      have : ((y ia : ℂ) + (y jb : ℂ) * z).re = y ia + y jb * z.re := by simp [Complex.add_re, Complex.mul_re]
      rw [this]; nlinarith [hz.1, hyi, hyj]
    have hintdiff : DifferentiableAt ℂ (fun z : ℂ =>
        ∫ v in (0:ℝ)..1, Complex.exp (-w * (((1 - v : ℝ) : ℂ) * (y ia : ℂ) + (v : ℂ) * (y jb : ℂ) * z))) z := by
      have heq : (fun z : ℂ =>
          ∫ v in (0:ℝ)..1, Complex.exp (-w * (((1 - v : ℝ) : ℂ) * (y ia : ℂ) + (v : ℂ) * (y jb : ℂ) * z)))
          = (fun z : ℂ => ∫ v in (0:ℝ)..1,
              Complex.exp ((-w * ((1 - v : ℝ) : ℂ) * (y ia : ℂ)) + (-w * (v : ℂ) * (y jb : ℂ)) * z)) := by
        funext z; congr 1; funext v; congr 1; ring
      rw [heq]
      exact differentiable_intervalIntegral_exp_affine
        (fun v => -w * ((1 - v : ℝ) : ℂ) * (y ia : ℂ))
        (fun v => -w * (v : ℂ) * (y jb : ℂ)) (by fun_prop) (by fun_prop) z
    have hA : DifferentiableAt ℂ (fun z : ℂ =>
        (((y ia) ^ 2 * (y jb) ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * z ^ 2 / ((y ia : ℂ) + (y jb : ℂ) * z)) z :=
      DifferentiableAt.div
        (c := fun t : ℂ => (((y ia) ^ 2 * (y jb) ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * t ^ 2)
        (d := fun t : ℂ => (y ia : ℂ) + (y jb : ℂ) * t)
        (by fun_prop) (by fun_prop) hden_ne
    exact (hA.mul_const w).mul hintdiff

/-! ### `w`-slice is entire -/

theorem cHermiteScaledComplex_differentiable_w {n : ℕ} (p : Fin n → ℝ) (z : ℂ)
    (a b : Option (Fin n × Fin 7)) :
    Differentiable ℂ (fun w => cHermiteScaledComplex p z w a b) := by
  rcases a with _ | ⟨ia, ka⟩ <;> rcases b with _ | ⟨jb, lb⟩ <;>
    simp only [cHermiteScaledComplex]
  · exact differentiable_const _
  · intro w
    have h2 : DifferentiableAt ℂ
        (fun w : ℂ => ((lag lb).map (algebraMap ℝ ℂ)).eval ((p jb : ℂ) * z ^ 2 * w ^ 2)) w :=
      (((lag lb).map (algebraMap ℝ ℂ)).differentiableAt).comp w (by fun_prop)
    have h3 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (-(p jb : ℂ) * z ^ 2 * w ^ 2)) w := by
      apply DifferentiableAt.cexp; fun_prop
    exact ((((differentiableAt_const _).mul (differentiableAt_const _)).mul h2).mul h3).mul
      (by fun_prop)
  · intro w
    have h2 : DifferentiableAt ℂ
        (fun w : ℂ => ((lag ka).map (algebraMap ℝ ℂ)).eval ((p ia : ℂ) * w ^ 2)) w :=
      (((lag ka).map (algebraMap ℝ ℂ)).differentiableAt).comp w (by fun_prop)
    have h3 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (-(p ia : ℂ) * w ^ 2)) w := by
      apply DifferentiableAt.cexp; fun_prop
    exact (((differentiableAt_const _).mul h2).mul h3).mul (by fun_prop)
  · intro w
    have h2 : DifferentiableAt ℂ (fun w : ℂ =>
        ((lag (ka.val + lb.val)).map (algebraMap ℝ ℂ)).eval
          ((p ia : ℂ) * (p jb : ℂ) * z ^ 2 / ((p ia : ℂ) + (p jb : ℂ) * z ^ 2) * w ^ 2)) w :=
      (((lag (ka.val + lb.val)).map (algebraMap ℝ ℂ)).differentiableAt).comp w (by fun_prop)
    have h3 : DifferentiableAt ℂ (fun w : ℂ =>
        Complex.exp (-((p ia : ℂ) * (p jb : ℂ) * z ^ 2 / ((p ia : ℂ) + (p jb : ℂ) * z ^ 2) * w ^ 2))) w := by
      apply DifferentiableAt.cexp; fun_prop
    exact (((((((differentiableAt_const _).mul (differentiableAt_const _)).mul
      (differentiableAt_const _)).mul (differentiableAt_const _)).mul
      (differentiableAt_const _)).mul h2).mul h3).mul (by fun_prop)

theorem cYukawaScaledComplex_differentiable_w {n : ℕ} (y : Fin n → ℝ) (z : ℂ)
    (a b : Option (Fin n)) :
    Differentiable ℂ (fun w => cYukawaScaledComplex y z w a b) := by
  rcases a with _ | ia <;> rcases b with _ | jb <;> simp only [cYukawaScaledComplex]
  · exact differentiable_const _
  · fun_prop
  · fun_prop
  · have hintdiff : Differentiable ℂ (fun w : ℂ =>
        ∫ v in (0:ℝ)..1, Complex.exp (-w * (((1 - v : ℝ) : ℂ) * (y ia : ℂ) + (v : ℂ) * (y jb : ℂ) * z))) := by
      have heq : (fun w : ℂ =>
          ∫ v in (0:ℝ)..1, Complex.exp (-w * (((1 - v : ℝ) : ℂ) * (y ia : ℂ) + (v : ℂ) * (y jb : ℂ) * z)))
          = (fun w : ℂ => ∫ v in (0:ℝ)..1,
              Complex.exp ((0 : ℂ) + (-(((1 - v : ℝ) : ℂ) * (y ia : ℂ) + (v : ℂ) * (y jb : ℂ) * z)) * w)) := by
        funext w; congr 1; funext v; congr 1; ring
      rw [heq]
      exact differentiable_intervalIntegral_exp_affine (fun _ => (0 : ℂ))
        (fun v => -(((1 - v : ℝ) : ℂ) * (y ia : ℂ) + (v : ℂ) * (y jb : ℂ) * z))
        (by fun_prop) (by fun_prop)
    intro w
    have hconst : DifferentiableAt ℂ (fun w : ℂ =>
        (((y ia) ^ 2 * (y jb) ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * z ^ 2 / ((y ia : ℂ) + (y jb : ℂ) * z) * w) w :=
      (differentiableAt_const _).mul differentiableAt_id
    exact hconst.mul (hintdiff w)

/-! ### Kernel-level differentiability -/

theorem cScaledKernelComplex_differentiableAt_z (cs : ComplexCertSpec) (w : ℂ)
    {z : ℂ} (hz : z ∈ s6SlitZ) :
    DifferentiableAt ℂ (fun z => cScaledKernelComplex cs z w) z := by
  have hslit := s6SlitZ_slit hz
  unfold cScaledKernelComplex
  apply DifferentiableAt.add
  · apply DifferentiableAt.fun_sum
    intro b _
    unfold cHermiteBlockC
    apply DifferentiableAt.fun_sum
    intro l _
    apply DifferentiableAt.mul
    · exact ((cs.E b).mode.cfactor_differentiableAt hslit).mul (by fun_prop)
    · apply DifferentiableAt.fun_sum
      intro i _
      apply DifferentiableAt.fun_sum
      intro j _
      exact (differentiableAt_const _).mul
        (cHermiteScaledComplex_differentiableAt_z cs.p cs.p_pos w hz i j)
  · apply DifferentiableAt.fun_sum
    intro b _
    unfold cYukawaBlockC
    apply DifferentiableAt.fun_sum
    intro l _
    apply DifferentiableAt.mul
    · exact ((cs.Y b).mode.cfactor_differentiableAt hslit).mul (by fun_prop)
    · apply DifferentiableAt.fun_sum
      intro i _
      apply DifferentiableAt.fun_sum
      intro j _
      exact (differentiableAt_const _).mul
        (cYukawaScaledComplex_differentiableAt_z cs.y cs.y_pos w hz i j)

theorem cScaledKernelComplex_differentiable_w (cs : ComplexCertSpec) (z : ℂ) :
    Differentiable ℂ (fun w => cScaledKernelComplex cs z w) := by
  unfold cScaledKernelComplex
  apply Differentiable.add
  · apply Differentiable.fun_sum
    intro b _
    unfold cHermiteBlockC
    apply Differentiable.fun_sum
    intro l _
    apply Differentiable.mul (differentiable_const _)
    apply Differentiable.fun_sum
    intro i _
    apply Differentiable.fun_sum
    intro j _
    exact (differentiable_const _).mul (cHermiteScaledComplex_differentiable_w cs.p z i j)
  · apply Differentiable.fun_sum
    intro b _
    unfold cYukawaBlockC
    apply Differentiable.fun_sum
    intro l _
    apply Differentiable.mul (differentiable_const _)
    apply Differentiable.fun_sum
    intro i _
    apply Differentiable.fun_sum
    intro j _
    exact (differentiable_const _).mul (cYukawaScaledComplex_differentiable_w cs.y z i j)

/-! ### Per-entry norm bounds -/

theorem norm_cHermiteSingle_someNone_le {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (i : Fin n × Fin 7) (z w : ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hcauchy : ‖(p i.1 : ℂ) * w ^ 2‖ / 2 - c ≤ ((p i.1 : ℂ) * w ^ 2).re) :
    ‖cHermiteScaledComplex p z w (some i) none‖
      ≤ s6Pi32 (p i.1) * (Real.exp c * s6PolyBound i.2.val) * ‖w‖ := by
  have hlag := norm_lag_map_eval_mul_exp_le i.2.val hc hcauchy
  have hpi0 := s6Pi32_nonneg (hp i.1).le
  have hregroup : cHermiteScaledComplex p z w (some i) none
      = (s6Pi32 (p i.1) : ℂ)
        * (((lag i.2.val).map (algebraMap ℝ ℂ)).eval ((p i.1 : ℂ) * w ^ 2)
            * Complex.exp (-((p i.1 : ℂ) * w ^ 2))) * w := by
    simp only [cHermiteScaledComplex]
    rw [show (-(p i.1 : ℂ) * w ^ 2) = -((p i.1 : ℂ) * w ^ 2) by ring]
    ring
  rw [hregroup, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpi0]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlag hpi0) (norm_nonneg w)

theorem norm_cHermiteSingle_noneSome_le {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (j : Fin n × Fin 7) (z w : ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hcauchy : ‖(p j.1 : ℂ) * z ^ 2 * w ^ 2‖ / 2 - c ≤ ((p j.1 : ℂ) * z ^ 2 * w ^ 2).re) :
    ‖cHermiteScaledComplex p z w none (some j)‖
      ≤ s6Pi32 (p j.1) * ‖z‖ ^ 3 * (Real.exp c * s6PolyBound j.2.val) * ‖w‖ := by
  have hlag := norm_lag_map_eval_mul_exp_le j.2.val hc hcauchy
  have hpj0 := s6Pi32_nonneg (hp j.1).le
  have hregroup : cHermiteScaledComplex p z w none (some j)
      = (s6Pi32 (p j.1) : ℂ) * z ^ 3
        * (((lag j.2.val).map (algebraMap ℝ ℂ)).eval ((p j.1 : ℂ) * z ^ 2 * w ^ 2)
            * Complex.exp (-((p j.1 : ℂ) * z ^ 2 * w ^ 2))) * w := by
    simp only [cHermiteScaledComplex]
    rw [show (-(p j.1 : ℂ) * z ^ 2 * w ^ 2) = -((p j.1 : ℂ) * z ^ 2 * w ^ 2) by ring]
    ring
  rw [hregroup, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hpj0]
  have hbase : (0:ℝ) ≤ s6Pi32 (p j.1) * ‖z‖ ^ 3 := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlag hbase) (norm_nonneg w)

/-- Yukawa contact entry `(some i, none)` norm bound: `exp c · y_i²/(4π)`, with the Cauchy
exponent `c ≥ -(y_i) w.re`. -/
theorem norm_cYukawaSingle_someNone_le {n : ℕ} (y : Fin n → ℝ) (hy : ∀ i, 0 < y i)
    (i : Fin n) (z w : ℂ) {c : ℝ} (hcauchy : -(y i) * w.re ≤ c) :
    ‖cYukawaScaledComplex y z w (some i) none‖ ≤ Real.exp c * ((y i) ^ 2 / (4 * Real.pi)) := by
  have hyi := hy i
  simp only [cYukawaScaledComplex]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (y i) ^ 2 / (4 * Real.pi))]
  have hre : (-(y i : ℂ) * w).re = -(y i) * w.re := by
    rw [show (-(y i : ℂ) * w) = (((-(y i)) : ℝ) : ℂ) * w by push_cast; ring, re_ofReal_mul]
  rw [hre, mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hcauchy) (by positivity)

/-- Yukawa contact entry `(none, some j)` norm bound: `exp c · y_j²/(4π) · ‖z‖²`. -/
theorem norm_cYukawaSingle_noneSome_le {n : ℕ} (y : Fin n → ℝ) (hy : ∀ i, 0 < y i)
    (j : Fin n) (z w : ℂ) {c : ℝ} (hcauchy : -(y j) * (z * w).re ≤ c) :
    ‖cYukawaScaledComplex y z w none (some j)‖
      ≤ Real.exp c * ((y j) ^ 2 / (4 * Real.pi)) * ‖z‖ ^ 2 := by
  have hyj := hy j
  simp only [cYukawaScaledComplex]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, norm_pow,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (y j) ^ 2 / (4 * Real.pi))]
  have hre : (-(y j : ℂ) * z * w).re = -(y j) * (z * w).re := by
    rw [show (-(y j : ℂ) * z * w) = (((-(y j)) : ℝ) : ℂ) * (z * w) by push_cast; ring, re_ofReal_mul]
  rw [hre]
  have hle : Real.exp (-(y j) * (z * w).re) ≤ Real.exp c := Real.exp_le_exp.mpr hcauchy
  calc (y j) ^ 2 / (4 * Real.pi) * ‖z‖ ^ 2 * Real.exp (-(y j) * (z * w).re)
      ≤ (y j) ^ 2 / (4 * Real.pi) * ‖z‖ ^ 2 * Real.exp c :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = Real.exp c * ((y j) ^ 2 / (4 * Real.pi)) * ‖z‖ ^ 2 := by ring

/-- Yukawa pair entry `(some i, some j)` norm bound: `exp c · y_i y_j²/(4π) · ‖z‖² · ‖w‖`,
using `‖y_i + y_j z‖ ≥ y_i` (from `z.re ≥ 0`) and the divided-difference integral. -/
theorem norm_cYukawaPair_someSome_le {n : ℕ} (y : Fin n → ℝ) (hy : ∀ i, 0 < y i)
    (i j : Fin n) (z w : ℂ) (hzre : 0 ≤ z.re) {c : ℝ}
    (hint : ∀ v ∈ Set.Icc (0:ℝ) 1,
      (-w * (((1 - v : ℝ) : ℂ) * (y i : ℂ) + (v : ℂ) * (y j : ℂ) * z)).re ≤ c) :
    ‖cYukawaScaledComplex y z w (some i) (some j)‖
      ≤ Real.exp c * ((y i) * (y j) ^ 2 / (4 * Real.pi)) * ‖z‖ ^ 2 * ‖w‖ := by
  have hyi := hy i; have hyj := hy j
  simp only [cYukawaScaledComplex]
  have hden_re : ((y i : ℂ) + (y j : ℂ) * z).re = y i + y j * z.re := by
    simp [Complex.add_re, Complex.mul_re]
  have hden_lb : y i ≤ ‖(y i : ℂ) + (y j : ℂ) * z‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [hden_re]; nlinarith [mul_nonneg hyj.le hzre]
  have hden_pos : (0:ℝ) < ‖(y i : ℂ) + (y j : ℂ) * z‖ := lt_of_lt_of_le hyi hden_lb
  set I := ∫ v in (0:ℝ)..1, Complex.exp
      (-w * (((1 - v : ℝ) : ℂ) * (y i : ℂ) + (v : ℂ) * (y j : ℂ) * z)) with hI_def
  have hI_norm : ‖I‖ ≤ Real.exp c := by
    have hconst : ∀ v ∈ Set.uIoc (0:ℝ) 1,
        ‖Complex.exp (-w * (((1 - v : ℝ) : ℂ) * (y i : ℂ) + (v : ℂ) * (y j : ℂ) * z))‖
          ≤ Real.exp c := by
      intro v hv
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr (hint v ?_)
      rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hv
      exact Set.Ioc_subset_Icc_self hv
    have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const hconst
    simpa only [sub_zero, abs_one, mul_one] using hbnd
  rw [norm_mul, norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity :
      (0:ℝ) ≤ (y i) ^ 2 * (y j) ^ 2 / (4 * Real.pi))]
  -- goal: (y i)²(y j)²/(4π) * ‖z‖² / ‖den‖ * ‖w‖ * ‖I‖ ≤ exp c · (y i)(y j)²/(4π) · ‖z‖² · ‖w‖
  have hD0 : (0:ℝ) ≤ (y i) * (y j) ^ 2 / (4 * Real.pi) :=
    div_nonneg (mul_nonneg hyi.le (sq_nonneg (y j))) (by positivity)
  have hfrac : (y i) ^ 2 * (y j) ^ 2 / (4 * Real.pi) / ‖(y i : ℂ) + (y j : ℂ) * z‖
      ≤ (y i) * (y j) ^ 2 / (4 * Real.pi) := by
    rw [div_le_iff₀ hden_pos]
    calc (y i) ^ 2 * (y j) ^ 2 / (4 * Real.pi)
        = (y i) * (y j) ^ 2 / (4 * Real.pi) * (y i) := by ring
      _ ≤ (y i) * (y j) ^ 2 / (4 * Real.pi) * ‖(y i : ℂ) + (y j : ℂ) * z‖ :=
          mul_le_mul_of_nonneg_left hden_lb hD0
  have hrw : (y i) ^ 2 * (y j) ^ 2 / (4 * Real.pi) * ‖z‖ ^ 2
        / ‖(y i : ℂ) + (y j : ℂ) * z‖ * ‖w‖ * ‖I‖
      = ((y i) ^ 2 * (y j) ^ 2 / (4 * Real.pi) / ‖(y i : ℂ) + (y j : ℂ) * z‖)
          * ‖z‖ ^ 2 * ‖w‖ * ‖I‖ := by ring
  rw [hrw]
  calc ((y i) ^ 2 * (y j) ^ 2 / (4 * Real.pi) / ‖(y i : ℂ) + (y j : ℂ) * z‖)
          * ‖z‖ ^ 2 * ‖w‖ * ‖I‖
      ≤ ((y i) * (y j) ^ 2 / (4 * Real.pi)) * ‖z‖ ^ 2 * ‖w‖ * Real.exp c := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hfrac (sq_nonneg ‖z‖)) (norm_nonneg w))
          hI_norm (norm_nonneg _)
          (mul_nonneg (mul_nonneg hD0 (sq_nonneg ‖z‖)) (norm_nonneg w))
    _ = Real.exp c * ((y i) * (y j) ^ 2 / (4 * Real.pi)) * ‖z‖ ^ 2 * ‖w‖ := by ring

/-- Hermite–Laguerre pair entry `(some i, some j)` norm bound: the composite width
`sz = p_i p_j z²/(p_i + p_j z²)` satisfies `‖sz‖ ≤ min (p_i) (p_j ‖z‖²) ≤ min (p_i) (p_j H²)`,
giving the bound `s6Pi32 (min p_i (p_j H²)) · (exp c · s6PolyBound (k+l)) · ‖w‖`. -/
theorem norm_cHermitePair_someSome_le {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (i j : Fin n × Fin 7) (z w : ℂ) (hz : z ∈ s6SlitZ) {H : ℝ} (hzH : ‖z‖ ≤ H)
    {c : ℝ} (hc : 0 ≤ c)
    (hcauchy : ‖((p i.1 : ℂ) * (p j.1 : ℂ) * z ^ 2
          / ((p i.1 : ℂ) + (p j.1 : ℂ) * z ^ 2)) * w ^ 2‖ / 2 - c
        ≤ (((p i.1 : ℂ) * (p j.1 : ℂ) * z ^ 2
          / ((p i.1 : ℂ) + (p j.1 : ℂ) * z ^ 2)) * w ^ 2).re) :
    ‖cHermiteScaledComplex p z w (some i) (some j)‖
      ≤ s6Pi32 (min (p i.1) (p j.1 * H ^ 2))
        * (Real.exp c * s6PolyBound (i.2.val + j.2.val)) * ‖w‖ := by
  have hP := hp i.1
  have hQ := hp j.1
  have hzne : z ≠ 0 := s6SlitZ_ne hz
  have hz2re : 0 < (z ^ 2).re := hz.2
  have hden_ne : (p i.1 : ℂ) + (p j.1 : ℂ) * z ^ 2 ≠ 0 :=
    Complex.slitPlane_ne_zero (s6SlitZ_denom hz hP hQ)
  set P := p i.1 with hPdef
  set Q := p j.1 with hQdef
  set den : ℂ := (P : ℂ) + (Q : ℂ) * z ^ 2 with hden_def
  set sz : ℂ := (P : ℂ) * (Q : ℂ) * z ^ 2 / den with hsz_def
  have hDnorm_pos : 0 < ‖den‖ := norm_pos_iff.mpr hden_ne
  have hden_re : den.re = P + Q * (z ^ 2).re := by
    rw [hden_def, Complex.add_re, Complex.ofReal_re, re_ofReal_mul]
  have hP_le_D : P ≤ ‖den‖ := by
    refine le_trans ?_ (Complex.re_le_norm den)
    rw [hden_re]; nlinarith [mul_nonneg hQ.le hz2re.le]
  have hz2sq : ((z ^ 2).re) ^ 2 + ((z ^ 2).im) ^ 2 = ‖z‖ ^ 4 := by
    have h1 : ‖z ^ 2‖ ^ 2 = (z ^ 2).re ^ 2 + (z ^ 2).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [norm_pow] at h1
    have h2 : ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 := by ring
    rw [h2, h1]
  have hden_im : den.im = Q * (z ^ 2).im := by
    rw [hden_def]
    simp [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  have hQz_le_D : Q * ‖z‖ ^ 2 ≤ ‖den‖ := by
    have hnn1 : 0 ≤ Q * ‖z‖ ^ 2 := mul_nonneg hQ.le (sq_nonneg _)
    have hdennsq : ‖den‖ ^ 2 = den.re ^ 2 + den.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hsq : (Q * ‖z‖ ^ 2) ^ 2 ≤ ‖den‖ ^ 2 := by
      rw [hdennsq, hden_re, hden_im]
      have hexp : (Q * ‖z‖ ^ 2) ^ 2 = Q ^ 2 * ((z ^ 2).re ^ 2 + (z ^ 2).im ^ 2) := by
        rw [hz2sq]; ring
      rw [hexp]
      nlinarith [mul_nonneg (mul_nonneg hP.le hQ.le) hz2re.le, sq_nonneg P]
    calc Q * ‖z‖ ^ 2 = Real.sqrt ((Q * ‖z‖ ^ 2) ^ 2) := (Real.sqrt_sq hnn1).symm
      _ ≤ Real.sqrt (‖den‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ‖den‖ := Real.sqrt_sq (norm_nonneg den)
  have hnum_norm : ‖(P : ℂ) * (Q : ℂ) * z ^ 2‖ = P * Q * ‖z‖ ^ 2 := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hP.le, abs_of_nonneg hQ.le]
  have hsz_norm : ‖sz‖ = P * Q * ‖z‖ ^ 2 / ‖den‖ := by rw [hsz_def, norm_div, hnum_norm]
  have hQz_pos : 0 < Q * ‖z‖ ^ 2 := mul_pos hQ (pow_pos (norm_pos_iff.mpr hzne) 2)
  have hsz_le_P : ‖sz‖ ≤ P := by
    rw [hsz_norm, div_le_iff₀ hDnorm_pos]
    calc P * Q * ‖z‖ ^ 2 = P * (Q * ‖z‖ ^ 2) := by ring
      _ ≤ P * ‖den‖ := mul_le_mul_of_nonneg_left hQz_le_D hP.le
  have hsz_le_Qz : ‖sz‖ ≤ Q * ‖z‖ ^ 2 := by
    rw [hsz_norm, div_le_iff₀ hDnorm_pos]
    calc P * Q * ‖z‖ ^ 2 = (Q * ‖z‖ ^ 2) * P := by ring
      _ ≤ (Q * ‖z‖ ^ 2) * ‖den‖ := mul_le_mul_of_nonneg_left hP_le_D hQz_pos.le
  have hzH2 : ‖z‖ ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hzH 2
  have hsz_le_min : ‖sz‖ ≤ min P (Q * H ^ 2) :=
    le_min hsz_le_P (le_trans hsz_le_Qz (mul_le_mul_of_nonneg_left hzH2 hQ.le))
  have hAnorm : ‖(((P * Q / Real.pi) ^ (3 / 2 : ℝ) : ℝ) : ℂ)‖ = (P * Q / Real.pi) ^ (3 / 2 : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (div_nonneg (mul_nonneg hP.le hQ.le) Real.pi_pos.le) _)]
  have hBnorm : ‖den ^ (-(3 / 2 : ℂ))‖ = ‖den‖ ^ (-(3 / 2) : ℝ) := by
    rw [Complex.norm_cpow_of_ne_zero hden_ne,
      show (-(3 / 2 : ℂ)) = (((-(3 / 2) : ℝ)) : ℂ) by push_cast; ring,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
  have hgroup : s6Pi32 ‖sz‖
      = (P * Q / Real.pi) ^ (3 / 2 : ℝ) * ‖z‖ ^ 3 * ‖den‖ ^ (-(3 / 2) : ℝ) := by
    unfold s6Pi32
    rw [hsz_norm,
      show P * Q * ‖z‖ ^ 2 / ‖den‖ / Real.pi = (P * Q / Real.pi) * ‖z‖ ^ 2 * ‖den‖⁻¹ by ring,
      Real.mul_rpow (mul_nonneg (div_nonneg (mul_nonneg hP.le hQ.le) Real.pi_pos.le)
        (sq_nonneg ‖z‖)) (inv_nonneg.mpr (norm_nonneg den)),
      Real.mul_rpow (div_nonneg (mul_nonneg hP.le hQ.le) Real.pi_pos.le) (sq_nonneg ‖z‖),
      show (‖z‖ ^ 2) ^ (3 / 2 : ℝ) = ‖z‖ ^ 3 by
        rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z),
          ← Real.rpow_natCast ‖z‖ 3]; norm_num,
      Real.inv_rpow (norm_nonneg den), ← Real.rpow_neg (norm_nonneg den)]
  have hABnorm : ‖(((P * Q / Real.pi) ^ (3 / 2 : ℝ) : ℝ) : ℂ) * z ^ 3 * den ^ (-(3 / 2 : ℂ))‖
      = s6Pi32 ‖sz‖ := by
    rw [norm_mul, norm_mul, hAnorm, norm_pow, hBnorm, hgroup]
  have hmin_nonneg : (0:ℝ) ≤ min P (Q * H ^ 2) := le_min hP.le (mul_nonneg hQ.le (sq_nonneg H))
  have ha2 : (0:ℝ) ≤ s6Pi32 (min P (Q * H ^ 2)) := s6Pi32_nonneg hmin_nonneg
  have hs6mono : s6Pi32 ‖sz‖ ≤ s6Pi32 (min P (Q * H ^ 2)) := by
    unfold s6Pi32
    exact Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right hsz_le_min Real.pi_pos.le) (by norm_num)
  have hCnorm : ‖(sz / (P : ℂ)) ^ i.2.val‖ ≤ 1 := by
    rw [norm_pow]
    refine pow_le_one₀ (norm_nonneg _) ?_
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hP.le, div_le_one hP]
    exact hsz_le_P
  have hDnorm2 : ‖(Q : ℂ) * z ^ 2‖ = Q * ‖z‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hQ.le, norm_pow]
  have hDpow : ‖(sz / ((Q : ℂ) * z ^ 2)) ^ j.2.val‖ ≤ 1 := by
    rw [norm_pow]
    refine pow_le_one₀ (norm_nonneg _) ?_
    rw [norm_div, hDnorm2, div_le_one hQz_pos]
    exact hsz_le_Qz
  have hLag := norm_lag_map_eval_mul_exp_le (i.2.val + j.2.val) hc hcauchy
  have hregroup : cHermiteScaledComplex p z w (some i) (some j)
      = ((((P * Q / Real.pi) ^ (3 / 2 : ℝ) : ℝ) : ℂ) * z ^ 3 * den ^ (-(3 / 2 : ℂ)))
        * (sz / (P : ℂ)) ^ i.2.val
        * (sz / ((Q : ℂ) * z ^ 2)) ^ j.2.val
        * (((lag (i.2.val + j.2.val)).map (algebraMap ℝ ℂ)).eval (sz * w ^ 2)
            * Complex.exp (-(sz * w ^ 2)))
        * w := by
    simp only [cHermiteScaledComplex]
    rw [← hPdef, ← hQdef, ← hden_def, ← hsz_def]
    ring
  rw [hregroup, norm_mul, norm_mul, norm_mul, norm_mul, hABnorm]
  have hb1 : s6Pi32 ‖sz‖ * ‖(sz / (P : ℂ)) ^ i.2.val‖
      ≤ s6Pi32 (min P (Q * H ^ 2)) * 1 := mul_le_mul hs6mono hCnorm (norm_nonneg _) ha2
  have hb2 : s6Pi32 ‖sz‖ * ‖(sz / (P : ℂ)) ^ i.2.val‖ * ‖(sz / ((Q : ℂ) * z ^ 2)) ^ j.2.val‖
      ≤ s6Pi32 (min P (Q * H ^ 2)) * 1 * 1 :=
    mul_le_mul hb1 hDpow (norm_nonneg _) (mul_nonneg ha2 zero_le_one)
  have hb3 : s6Pi32 ‖sz‖ * ‖(sz / (P : ℂ)) ^ i.2.val‖ * ‖(sz / ((Q : ℂ) * z ^ 2)) ^ j.2.val‖
        * ‖((lag (i.2.val + j.2.val)).map (algebraMap ℝ ℂ)).eval (sz * w ^ 2)
            * Complex.exp (-(sz * w ^ 2))‖
      ≤ s6Pi32 (min P (Q * H ^ 2)) * 1 * 1 * (Real.exp c * s6PolyBound (i.2.val + j.2.val)) :=
    mul_le_mul hb2 hLag (norm_nonneg _) (mul_nonneg (mul_nonneg ha2 zero_le_one) zero_le_one)
  calc s6Pi32 ‖sz‖ * ‖(sz / (P : ℂ)) ^ i.2.val‖ * ‖(sz / ((Q : ℂ) * z ^ 2)) ^ j.2.val‖
          * ‖((lag (i.2.val + j.2.val)).map (algebraMap ℝ ℂ)).eval (sz * w ^ 2)
              * Complex.exp (-(sz * w ^ 2))‖ * ‖w‖
      ≤ s6Pi32 (min P (Q * H ^ 2)) * 1 * 1
          * (Real.exp c * s6PolyBound (i.2.val + j.2.val)) * ‖w‖ :=
        mul_le_mul_of_nonneg_right hb3 (norm_nonneg w)
    _ = s6Pi32 (min P (Q * H ^ 2)) * (Real.exp c * s6PolyBound (i.2.val + j.2.val)) * ‖w‖ := by
        ring

/-! ### Step 2: block-norm telescoping of the complex kernel -/

/-- Symmetry of the aggregate absolute weight. -/
theorem cBlockAbsWeight_symm {ι : Type} [Fintype ι] (B : CBlock ι) (i j : Option ι) :
    cBlockAbsWeight B i j = cBlockAbsWeight B j i := by
  unfold cBlockAbsWeight
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- Symmetry of the Mellin-inflated absolute weight. -/
theorem cBlockEnvWeight_symm {ι : Type} [Fintype ι] (B : CBlock ι) (i j : Option ι) :
    cBlockEnvWeight B i j = cBlockEnvWeight B j i := by
  unfold cBlockEnvWeight
  rw [cBlockAbsWeight_symm]

/-- **Generic block-norm telescoping.**  The norm of a Mellin-weighted complex Gram block is
dominated by `2‖z‖²` times the envelope-weighted sum of the per-entry norms. -/
theorem norm_cBlockGram_le {ι : Type} [Fintype ι] (B : CBlock ι)
    (entry : Option ι → Option ι → ℂ) {z : ℂ}
    (hmode : ‖B.mode.cfactor z‖ ≤ s6ModeInflation B.mode) :
    ‖∑ l : Fin B.rank, B.mode.cfactor z * (2 * z ^ 2) *
        (∑ i, ∑ j, star (B.coeff l i) * B.coeff l j * entry i j)‖
      ≤ 2 * ‖z‖ ^ 2 * ∑ i, ∑ j, cBlockEnvWeight B i j * ‖entry i j‖ := by
  have hmode0 : 0 ≤ s6ModeInflation B.mode := s6ModeInflation_nonneg _
  have h2z : ‖(2 : ℂ) * z ^ 2‖ = 2 * ‖z‖ ^ 2 := by
    rw [norm_mul, norm_pow]; norm_num
  rw [← Finset.mul_sum, norm_mul, norm_mul, h2z]
  have hgram : ‖∑ l : Fin B.rank,
        (∑ i, ∑ j, star (B.coeff l i) * B.coeff l j * entry i j)‖
      ≤ ∑ i, ∑ j, cBlockAbsWeight B i j * ‖entry i j‖ := by
    calc ‖∑ l : Fin B.rank, (∑ i, ∑ j, star (B.coeff l i) * B.coeff l j * entry i j)‖
        ≤ ∑ l : Fin B.rank, ‖∑ i, ∑ j, star (B.coeff l i) * B.coeff l j * entry i j‖ :=
          norm_sum_le _ _
      _ ≤ ∑ l : Fin B.rank, ∑ i, ∑ j, ‖B.coeff l i‖ * ‖B.coeff l j‖ * ‖entry i j‖ := by
          refine Finset.sum_le_sum fun l _ => (norm_sum_le _ _).trans ?_
          refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, norm_mul, norm_star]
      _ = ∑ i, ∑ j, cBlockAbsWeight B i j * ‖entry i j‖ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [cBlockAbsWeight, Finset.sum_mul]
  calc ‖B.mode.cfactor z‖ * (2 * ‖z‖ ^ 2) *
          ‖∑ l : Fin B.rank, (∑ i, ∑ j, star (B.coeff l i) * B.coeff l j * entry i j)‖
      ≤ s6ModeInflation B.mode * (2 * ‖z‖ ^ 2) *
          ∑ i, ∑ j, cBlockAbsWeight B i j * ‖entry i j‖ := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hmode (by positivity)) hgram
          (norm_nonneg _) (mul_nonneg hmode0 (by positivity))
    _ = 2 * ‖z‖ ^ 2 * ∑ i, ∑ j, cBlockEnvWeight B i j * ‖entry i j‖ := by
        have hrw : ∀ i j, cBlockEnvWeight B i j * ‖entry i j‖
            = s6ModeInflation B.mode * (cBlockAbsWeight B i j * ‖entry i j‖) := by
          intro i j; rw [cBlockEnvWeight]; ring
        simp_rw [hrw, ← Finset.mul_sum]
        ring

/-- Per-entry Hermite norm majorant with the common Cauchy factor `3` and `‖w‖`-factor baked in. -/
def s6HermEntryBound (cs : ComplexCertSpec) (upper W : ℝ) :
    Option (Fin cs.nE × Fin 7) → Option (Fin cs.nE × Fin 7) → ℝ
  | none, none => 0
  | some (i, k), none => 3 * s6Pi32 (cs.p i) * s6PolyBound k.val * W
  | none, some (j, l) => 3 * s6Pi32 (cs.p j) * ((3 / 2 : ℝ) * upper) ^ 3 * s6PolyBound l.val * W
  | some (i, k), some (j, l) =>
      3 * s6Pi32 (min (cs.p i) (cs.p j * ((3 / 2 : ℝ) * upper) ^ 2)) * s6PolyBound (k.val + l.val) * W

/-- Per-entry Yukawa norm majorant with the common Cauchy factor `3` baked in. -/
def s6YukEntryBound (cs : ComplexCertSpec) (upper W : ℝ) :
    Option (Fin cs.nY) → Option (Fin cs.nY) → ℝ
  | none, none => 0
  | some i, none => 3 * (cs.y i) ^ 2 / (4 * Real.pi)
  | none, some j => 3 * (cs.y j) ^ 2 * ((3 / 2 : ℝ) * upper) ^ 2 / (4 * Real.pi)
  | some i, some j => 3 * cs.y i * (cs.y j * ((3 / 2 : ℝ) * upper)) ^ 2 / (4 * Real.pi) * W

/-- Envelope-weighted sum of the Hermite per-entry majorant equals the per-block Hermite contact and
linear envelope contributions (times `3W`), in natural `i,k,j,l` index order. -/
theorem s6HermEntryBound_sum (cs : ComplexCertSpec) (upper W : ℝ) (b : Fin cs.nBE) :
    (∑ i, ∑ j, cBlockEnvWeight (cs.E b) i j * s6HermEntryBound cs upper W i j)
      = 3 * W * (∑ i : Fin cs.nE, ∑ k : Fin 7,
          cBlockEnvWeight (cs.E b) (some (i, k)) none * s6Pi32 (cs.p i)
            * (1 + ((3 / 2 : ℝ) * upper) ^ 3) * s6PolyBound k.val)
        + 3 * W * (∑ i : Fin cs.nE, ∑ k : Fin 7, ∑ j : Fin cs.nE, ∑ l : Fin 7,
          cBlockEnvWeight (cs.E b) (some (i, k)) (some (j, l))
            * s6Pi32 (min (cs.p i) (cs.p j * ((3 / 2 : ℝ) * upper) ^ 2))
            * s6PolyBound (k.val + l.val)) := by
  have h00 : s6HermEntryBound cs upper W none none = 0 := rfl
  have hns : ∀ j' : Fin cs.nE × Fin 7, s6HermEntryBound cs upper W none (some j')
      = 3 * s6Pi32 (cs.p j'.1) * ((3 / 2 : ℝ) * upper) ^ 3 * s6PolyBound j'.2.val * W := by
    rintro ⟨j, l⟩; rfl
  have hsn : ∀ i' : Fin cs.nE × Fin 7, s6HermEntryBound cs upper W (some i') none
      = 3 * s6Pi32 (cs.p i'.1) * s6PolyBound i'.2.val * W := by
    rintro ⟨i, k⟩; rfl
  have hss : ∀ i' j' : Fin cs.nE × Fin 7, s6HermEntryBound cs upper W (some i') (some j')
      = 3 * s6Pi32 (min (cs.p i'.1) (cs.p j'.1 * ((3 / 2 : ℝ) * upper) ^ 2))
          * s6PolyBound (i'.2.val + j'.2.val) * W := by
    rintro ⟨i, k⟩ ⟨j, l⟩; rfl
  have hrow : ∀ i' : Fin cs.nE × Fin 7,
      (∑ j : Option (Fin cs.nE × Fin 7),
          cBlockEnvWeight (cs.E b) (some i') j * s6HermEntryBound cs upper W (some i') j)
      = cBlockEnvWeight (cs.E b) (some i') none * s6HermEntryBound cs upper W (some i') none
        + ∑ j' : Fin cs.nE × Fin 7,
            cBlockEnvWeight (cs.E b) (some i') (some j')
              * s6HermEntryBound cs upper W (some i') (some j') :=
    fun i' => Fintype.sum_option _
  rw [Fintype.sum_option, Fintype.sum_option]
  simp only [hrow, h00, hns, hsn, hss, mul_zero, zero_add]
  rw [Finset.sum_add_distrib]
  have hsymm : (∑ j' : Fin cs.nE × Fin 7, cBlockEnvWeight (cs.E b) none (some j')
          * (3 * s6Pi32 (cs.p j'.1) * ((3 / 2 : ℝ) * upper) ^ 3 * s6PolyBound j'.2.val * W))
      = ∑ j' : Fin cs.nE × Fin 7, cBlockEnvWeight (cs.E b) (some j') none
          * (3 * s6Pi32 (cs.p j'.1) * ((3 / 2 : ℝ) * upper) ^ 3 * s6PolyBound j'.2.val * W) :=
    Finset.sum_congr rfl fun j' _ => by rw [cBlockEnvWeight_symm]
  rw [hsymm, ← add_assoc, ← Finset.sum_add_distrib]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring

/-- Envelope-weighted sum of the Yukawa per-entry majorant equals the per-block Yukawa contact and
linear envelope contributions. -/
theorem s6YukEntryBound_sum (cs : ComplexCertSpec) (upper W : ℝ) (b : Fin cs.nBY) :
    (∑ i, ∑ j, cBlockEnvWeight (cs.Y b) i j * s6YukEntryBound cs upper W i j)
      = 3 * (∑ i : Fin cs.nY, cBlockEnvWeight (cs.Y b) (some i) none * (cs.y i) ^ 2
            * (1 + ((3 / 2 : ℝ) * upper) ^ 2) / (4 * Real.pi))
        + 3 * W * (∑ i : Fin cs.nY, ∑ j : Fin cs.nY, cBlockEnvWeight (cs.Y b) (some i) (some j)
            * cs.y i * (cs.y j * ((3 / 2 : ℝ) * upper)) ^ 2 / (4 * Real.pi)) := by
  have h00 : s6YukEntryBound cs upper W none none = 0 := rfl
  have hns : ∀ j : Fin cs.nY, s6YukEntryBound cs upper W none (some j)
      = 3 * (cs.y j) ^ 2 * ((3 / 2 : ℝ) * upper) ^ 2 / (4 * Real.pi) := fun j => rfl
  have hsn : ∀ i : Fin cs.nY, s6YukEntryBound cs upper W (some i) none
      = 3 * (cs.y i) ^ 2 / (4 * Real.pi) := fun i => rfl
  have hss : ∀ i j : Fin cs.nY, s6YukEntryBound cs upper W (some i) (some j)
      = 3 * cs.y i * (cs.y j * ((3 / 2 : ℝ) * upper)) ^ 2 / (4 * Real.pi) * W := fun i j => rfl
  have hrow : ∀ i : Fin cs.nY,
      (∑ j : Option (Fin cs.nY),
          cBlockEnvWeight (cs.Y b) (some i) j * s6YukEntryBound cs upper W (some i) j)
      = cBlockEnvWeight (cs.Y b) (some i) none * s6YukEntryBound cs upper W (some i) none
        + ∑ j : Fin cs.nY,
            cBlockEnvWeight (cs.Y b) (some i) (some j) * s6YukEntryBound cs upper W (some i) (some j) :=
    fun i => Fintype.sum_option _
  rw [Fintype.sum_option, Fintype.sum_option]
  simp only [hrow, h00, hns, hsn, hss, mul_zero, zero_add]
  rw [Finset.sum_add_distrib]
  have hsymm : (∑ j : Fin cs.nY, cBlockEnvWeight (cs.Y b) none (some j)
          * (3 * (cs.y j) ^ 2 * ((3 / 2 : ℝ) * upper) ^ 2 / (4 * Real.pi)))
      = ∑ j : Fin cs.nY, cBlockEnvWeight (cs.Y b) (some j) none
          * (3 * (cs.y j) ^ 2 * ((3 / 2 : ℝ) * upper) ^ 2 / (4 * Real.pi)) :=
    Finset.sum_congr rfl fun j _ => by rw [cBlockEnvWeight_symm]
  rw [hsymm, ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- Reorder of the Hermite linear envelope sum to `i,k,j,l` order. -/
theorem s6EnvHermiteLinear_reorder (cs : ComplexCertSpec) (upper : ℝ) :
    s6EnvHermiteLinear cs upper
      = ∑ b : Fin cs.nBE, ∑ i : Fin cs.nE, ∑ k : Fin 7, ∑ j : Fin cs.nE, ∑ l : Fin 7,
          cBlockEnvWeight (cs.E b) (some (i, k)) (some (j, l))
            * s6Pi32 (min (cs.p i) (cs.p j * ((3 / 2 : ℝ) * upper) ^ 2))
            * s6PolyBound (k.val + l.val) := by
  unfold s6EnvHermiteLinear
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

/-- **Kernel-norm telescoping.**  The complex scaled kernel is dominated by the C++ envelope
quantities, with `6 H²` on the Yukawa contact (`u`-free) part and `6 H² · W` on the Hermite contact,
Hermite pair and Yukawa pair parts, where `H = (3/2) upper` and `W` bounds `‖w‖`. -/
theorem norm_cScaledKernelComplex_le (cs : ComplexCertSpec) {upper W : ℝ}
    (hupper : 0 ≤ upper) (hW : 0 ≤ W) {z w : ℂ}
    (hzH : ‖z‖ ≤ (3 / 2 : ℝ) * upper) (hwW : ‖w‖ ≤ W)
    (hE_mode : ∀ b : Fin cs.nBE, ‖(cs.E b).mode.cfactor z‖ ≤ s6ModeInflation (cs.E b).mode)
    (hY_mode : ∀ b : Fin cs.nBY, ‖(cs.Y b).mode.cfactor z‖ ≤ s6ModeInflation (cs.Y b).mode)
    (hE_sn : ∀ i k, ‖cHermiteScaledComplex cs.p z w (some (i, k)) none‖
      ≤ 3 * s6Pi32 (cs.p i) * s6PolyBound k.val * W)
    (hE_ns : ∀ j l, ‖cHermiteScaledComplex cs.p z w none (some (j, l))‖
      ≤ 3 * s6Pi32 (cs.p j) * ((3 / 2 : ℝ) * upper) ^ 3 * s6PolyBound l.val * W)
    (hE_ss : ∀ i k j l, ‖cHermiteScaledComplex cs.p z w (some (i, k)) (some (j, l))‖
      ≤ 3 * s6Pi32 (min (cs.p i) (cs.p j * ((3 / 2 : ℝ) * upper) ^ 2)) * s6PolyBound (k.val + l.val) * W)
    (hY_sn : ∀ i, ‖cYukawaScaledComplex cs.y z w (some i) none‖ ≤ 3 * (cs.y i) ^ 2 / (4 * Real.pi))
    (hY_ns : ∀ j, ‖cYukawaScaledComplex cs.y z w none (some j)‖
      ≤ 3 * (cs.y j) ^ 2 * ((3 / 2 : ℝ) * upper) ^ 2 / (4 * Real.pi))
    (hY_ss : ∀ i j, ‖cYukawaScaledComplex cs.y z w (some i) (some j)‖
      ≤ 3 * cs.y i * (cs.y j * ((3 / 2 : ℝ) * upper)) ^ 2 / (4 * Real.pi) * W) :
    ‖cScaledKernelComplex cs z w‖ ≤
      6 * ((3 / 2 : ℝ) * upper) ^ 2 * s6EnvYukawaContact cs upper +
      6 * ((3 / 2 : ℝ) * upper) ^ 2 *
        (s6EnvHermiteContact cs upper + s6EnvHermiteLinear cs upper + s6EnvYukawaLinear cs upper) * W := by
  have hHsq : ‖z‖ ^ 2 ≤ ((3 / 2 : ℝ) * upper) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hzH 2
  have hH2nn : (0 : ℝ) ≤ ((3 / 2 : ℝ) * upper) ^ 2 := by positivity
  have hEbound : ∀ i j, ‖cHermiteScaledComplex cs.p z w i j‖ ≤ s6HermEntryBound cs upper W i j := by
    intro i j
    rcases i with _ | ⟨i, k⟩ <;> rcases j with _ | ⟨j, l⟩
    · simp [cHermiteScaledComplex, s6HermEntryBound]
    · exact hE_ns j l
    · exact hE_sn i k
    · exact hE_ss i k j l
  have hYbound : ∀ i j, ‖cYukawaScaledComplex cs.y z w i j‖ ≤ s6YukEntryBound cs upper W i j := by
    intro i j
    rcases i with _ | i <;> rcases j with _ | j
    · simp [cYukawaScaledComplex, s6YukEntryBound]
    · exact hY_ns j
    · exact hY_sn i
    · exact hY_ss i j
  have hHermBlock : ∀ b : Fin cs.nBE, ‖cHermiteBlockC cs b z w‖
      ≤ 2 * ((3 / 2 : ℝ) * upper) ^ 2
          * (∑ i, ∑ j, cBlockEnvWeight (cs.E b) i j * s6HermEntryBound cs upper W i j) := by
    intro b
    have hg : ‖cHermiteBlockC cs b z w‖
        ≤ 2 * ‖z‖ ^ 2 * ∑ i, ∑ j, cBlockEnvWeight (cs.E b) i j
            * ‖cHermiteScaledComplex cs.p z w i j‖ := by
      unfold cHermiteBlockC
      exact norm_cBlockGram_le (cs.E b) (cHermiteScaledComplex cs.p z w) (hE_mode b)
    refine hg.trans ?_
    have hsum : (∑ i, ∑ j, cBlockEnvWeight (cs.E b) i j * ‖cHermiteScaledComplex cs.p z w i j‖)
        ≤ ∑ i, ∑ j, cBlockEnvWeight (cs.E b) i j * s6HermEntryBound cs upper W i j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hEbound i j) (cBlockEnvWeight_nonneg _ _ _)
    have hsum0 : (0 : ℝ) ≤ ∑ i, ∑ j, cBlockEnvWeight (cs.E b) i j
        * ‖cHermiteScaledComplex cs.p z w i j‖ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (cBlockEnvWeight_nonneg _ _ _) (norm_nonneg _)
    calc 2 * ‖z‖ ^ 2 * (∑ i, ∑ j, cBlockEnvWeight (cs.E b) i j
            * ‖cHermiteScaledComplex cs.p z w i j‖)
        ≤ 2 * ((3 / 2 : ℝ) * upper) ^ 2 * (∑ i, ∑ j, cBlockEnvWeight (cs.E b) i j
            * ‖cHermiteScaledComplex cs.p z w i j‖) :=
          mul_le_mul_of_nonneg_right (by linarith [hHsq]) hsum0
      _ ≤ 2 * ((3 / 2 : ℝ) * upper) ^ 2 * (∑ i, ∑ j, cBlockEnvWeight (cs.E b) i j
            * s6HermEntryBound cs upper W i j) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
  have hYukBlock : ∀ b : Fin cs.nBY, ‖cYukawaBlockC cs b z w‖
      ≤ 2 * ((3 / 2 : ℝ) * upper) ^ 2
          * (∑ i, ∑ j, cBlockEnvWeight (cs.Y b) i j * s6YukEntryBound cs upper W i j) := by
    intro b
    have hg : ‖cYukawaBlockC cs b z w‖
        ≤ 2 * ‖z‖ ^ 2 * ∑ i, ∑ j, cBlockEnvWeight (cs.Y b) i j
            * ‖cYukawaScaledComplex cs.y z w i j‖ := by
      unfold cYukawaBlockC
      exact norm_cBlockGram_le (cs.Y b) (cYukawaScaledComplex cs.y z w) (hY_mode b)
    refine hg.trans ?_
    have hsum : (∑ i, ∑ j, cBlockEnvWeight (cs.Y b) i j * ‖cYukawaScaledComplex cs.y z w i j‖)
        ≤ ∑ i, ∑ j, cBlockEnvWeight (cs.Y b) i j * s6YukEntryBound cs upper W i j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hYbound i j) (cBlockEnvWeight_nonneg _ _ _)
    have hsum0 : (0 : ℝ) ≤ ∑ i, ∑ j, cBlockEnvWeight (cs.Y b) i j
        * ‖cYukawaScaledComplex cs.y z w i j‖ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (cBlockEnvWeight_nonneg _ _ _) (norm_nonneg _)
    calc 2 * ‖z‖ ^ 2 * (∑ i, ∑ j, cBlockEnvWeight (cs.Y b) i j
            * ‖cYukawaScaledComplex cs.y z w i j‖)
        ≤ 2 * ((3 / 2 : ℝ) * upper) ^ 2 * (∑ i, ∑ j, cBlockEnvWeight (cs.Y b) i j
            * ‖cYukawaScaledComplex cs.y z w i j‖) :=
          mul_le_mul_of_nonneg_right (by linarith [hHsq]) hsum0
      _ ≤ 2 * ((3 / 2 : ℝ) * upper) ^ 2 * (∑ i, ∑ j, cBlockEnvWeight (cs.Y b) i j
            * s6YukEntryBound cs upper W i j) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
  have hHermSum : (∑ b, ‖cHermiteBlockC cs b z w‖)
      ≤ 2 * ((3 / 2 : ℝ) * upper) ^ 2
          * ∑ b, (∑ i, ∑ j, cBlockEnvWeight (cs.E b) i j * s6HermEntryBound cs upper W i j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => hHermBlock b
  have hYukSum : (∑ b, ‖cYukawaBlockC cs b z w‖)
      ≤ 2 * ((3 / 2 : ℝ) * upper) ^ 2
          * ∑ b, (∑ i, ∑ j, cBlockEnvWeight (cs.Y b) i j * s6YukEntryBound cs upper W i j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => hYukBlock b
  have hHermTot : (∑ b : Fin cs.nBE,
        (∑ i, ∑ j, cBlockEnvWeight (cs.E b) i j * s6HermEntryBound cs upper W i j))
      = 3 * W * s6EnvHermiteContact cs upper + 3 * W * s6EnvHermiteLinear cs upper := by
    rw [Finset.sum_congr rfl fun b _ => s6HermEntryBound_sum cs upper W b,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, s6EnvHermiteLinear_reorder]
    rfl
  have hYukTot : (∑ b : Fin cs.nBY,
        (∑ i, ∑ j, cBlockEnvWeight (cs.Y b) i j * s6YukEntryBound cs upper W i j))
      = 3 * s6EnvYukawaContact cs upper + 3 * W * s6EnvYukawaLinear cs upper := by
    rw [Finset.sum_congr rfl fun b _ => s6YukEntryBound_sum cs upper W b,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rfl
  rw [hHermTot] at hHermSum
  rw [hYukTot] at hYukSum
  unfold cScaledKernelComplex
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_sum_le _ _) (norm_sum_le _ _)).trans ?_
  exact (add_le_add hHermSum hYukSum).trans (le_of_eq (by ring))

/-! ### Step 3: the per-panel holomorphic envelope -/

/-- The half-plane cone `‖x‖ ≤ 2 Re x` is closed under addition. -/
theorem cone_add {x y : ℂ} (hx : ‖x‖ ≤ 2 * x.re) (hy : ‖y‖ ≤ 2 * y.re) :
    ‖x + y‖ ≤ 2 * (x + y).re := by
  calc ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
    _ ≤ 2 * x.re + 2 * y.re := by linarith
    _ = 2 * (x + y).re := by rw [Complex.add_re]; ring

/-- The half-plane cone `‖x‖ ≤ 2 Re x` is closed under inversion. -/
theorem cone_inv {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 2 * x.re) : ‖x⁻¹‖ ≤ 2 * (x⁻¹).re := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hnsq : Complex.normSq x = ‖x‖ ^ 2 := (Complex.sq_norm x).symm
  rw [norm_inv, Complex.inv_re, hnsq,
    show (2 : ℝ) * (x.re / ‖x‖ ^ 2) = (2 * x.re) / ‖x‖ ^ 2 from by ring,
    le_div_iff₀ (by positivity : (0 : ℝ) < ‖x‖ ^ 2),
    show ‖x‖⁻¹ * ‖x‖ ^ 2 = ‖x‖ from by rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]]
  exact hx

/-- **Composite-width cone bound.**  On the analytic disc (where `‖z‖² ≤ 2 Re(z²)`), the
Hermite–Laguerre composite width `s = PQz²/(P + Qz²)` stays in the half-plane cone `‖s‖ ≤ 2 Re s`,
so the Cauchy exponent of its exponential is nonpositive. -/
theorem norm_hermiteSz_le_two_re {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) {z : ℂ} (hzne : z ≠ 0)
    (hzre : 0 < (z ^ 2).re) (hzcone : ‖z‖ ^ 2 ≤ 2 * (z ^ 2).re) :
    ‖(P : ℂ) * (Q : ℂ) * z ^ 2 / ((P : ℂ) + (Q : ℂ) * z ^ 2)‖
      ≤ 2 * ((P : ℂ) * (Q : ℂ) * z ^ 2 / ((P : ℂ) + (Q : ℂ) * z ^ 2)).re := by
  have hPne : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have hz2ne : (z : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hzne
  have hQz2ne : (Q : ℂ) * z ^ 2 ≠ 0 := mul_ne_zero (by exact_mod_cast hQ.ne') hz2ne
  have hDre : 0 < ((P : ℂ) + (Q : ℂ) * z ^ 2).re := by
    rw [Complex.add_re, Complex.ofReal_re, re_ofReal_mul]; nlinarith [hzre, hP, hQ]
  have hDne : (P : ℂ) + (Q : ℂ) * z ^ 2 ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hDre; exact lt_irrefl _ hDre
  have hsumne : (P : ℂ)⁻¹ + ((Q : ℂ) * z ^ 2)⁻¹ ≠ 0 := by
    rw [inv_add_inv hPne hQz2ne]; exact div_ne_zero hDne (mul_ne_zero hPne hQz2ne)
  have hPcone : ‖(P : ℂ)‖ ≤ 2 * ((P : ℂ)).re := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP, Complex.ofReal_re]; linarith
  have hQz2cone : ‖(Q : ℂ) * z ^ 2‖ ≤ 2 * ((Q : ℂ) * z ^ 2).re := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQ, norm_pow, re_ofReal_mul]
    nlinarith [mul_le_mul_of_nonneg_left hzcone hQ.le]
  have hszinv_cone : ‖(P : ℂ)⁻¹ + ((Q : ℂ) * z ^ 2)⁻¹‖
      ≤ 2 * ((P : ℂ)⁻¹ + ((Q : ℂ) * z ^ 2)⁻¹).re :=
    cone_add (cone_inv hPne hPcone) (cone_inv hQz2ne hQz2cone)
  have hszinv_eq : (P : ℂ) * (Q : ℂ) * z ^ 2 / ((P : ℂ) + (Q : ℂ) * z ^ 2)
      = ((P : ℂ)⁻¹ + ((Q : ℂ) * z ^ 2)⁻¹)⁻¹ := by
    rw [inv_add_inv hPne hQz2ne, inv_div]; ring
  rw [hszinv_eq]
  exact cone_inv hsumne hszinv_cone

set_option maxHeartbeats 2000000 in
/-- **The per-panel holomorphic envelope of the pole-free scaled residual.**  Both slices extend to
the complex function `z ↦ z³ - α z³(1+z)w + cScaledKernelComplex cs z w`, holomorphic on the temporal
slit disc / entire on the radial disc, with the C++ panel amplitude `s6PanelM`. -/
theorem complexScaledSmoothResidual_holomorphic_envelope
    (cs : ComplexCertSpec) {α ta tb uc ud r0 : ℝ} (conservative : Bool)
    (hα : 0 ≤ α) (hta : 0 < ta) (htab : ta < tb) (htb1 : tb ≤ 1)
    (huc : 0 ≤ uc) (hucd : uc < ud) (hr0 : 0 < r0)
    (hr0p : ∀ i : Fin cs.nE, 2 * cs.p i * r0 ^ 2 ≤ 1)
    (hr0y : ∀ i : Fin cs.nY, cs.y i * r0 ≤ 1) :
    PhysEnvelope (complexScaledSmoothResidual cs α) ta tb uc ud
      (s6DctRt ta) (s6DctRu conservative r0 uc)
      (s6PanelM cs α tb ud uc r0 conservative) := by
  have hta0 : 0 ≤ ta := hta.le
  have htb0 : 0 ≤ tb := le_of_lt (lt_of_le_of_lt hta0 htab)
  have hH0 : (0 : ℝ) ≤ (3 / 2 : ℝ) * tb := by positivity
  have hud0 : 0 ≤ ud := le_of_lt (lt_of_le_of_lt huc hucd)
  have hru_pos : 0 < s6DctRu conservative r0 uc := s6DctRu_pos hr0 conservative
  have hru_ge : r0 ≤ s6DctRu conservative r0 uc := s6DctRu_ge conservative r0 uc
  set ru := s6DctRu conservative r0 uc with hru_def
  have hW0 : (0 : ℝ) ≤ ud + ru := by positivity
  -- panel amplitude in closed form
  have hM : s6PanelM cs α tb ud uc r0 conservative
      = (((3 / 2 : ℝ) * tb) ^ 3
          + α * ((3 / 2 : ℝ) * tb) ^ 3 * (1 + (3 / 2 : ℝ) * tb) * (ud + ru))
        + (6 * ((3 / 2 : ℝ) * tb) ^ 2 * s6EnvYukawaContact cs tb
          + 6 * ((3 / 2 : ℝ) * tb) ^ 2 * (s6EnvHermiteContact cs tb + s6EnvHermiteLinear cs tb
              + s6EnvYukawaLinear cs tb) * (ud + ru)) := by
    unfold s6PanelM s6EnvM s6EnvOfSpec
    rw [hru_def]; ring
  refine ⟨?_, ?_⟩
  · -- temporal slice: z varies on the slit disc, w = u is a real parameter
    intro u hu
    obtain ⟨hu1, hu2⟩ := hu
    have hu0 : 0 ≤ u := le_trans huc hu1
    have huW : u ≤ ud + ru := le_trans hu2 (by linarith [hru_pos])
    refine ⟨fun z => z ^ 3 - (α : ℂ) * z ^ 3 * (1 + z) * (u : ℂ) + cScaledKernelComplex cs z (u : ℂ),
      ?_, ?_, ?_⟩
    · -- real evaluation
      intro t ht
      obtain ⟨ht_a, _⟩ := ht
      have ht0 : 0 < t := lt_of_lt_of_le hta ht_a
      show complexScaledSmoothResidual cs α t u
        = ((t : ℂ) ^ 3 - (α : ℂ) * (t : ℂ) ^ 3 * (1 + (t : ℂ)) * (u : ℂ)
            + cScaledKernelComplex cs (t : ℂ) (u : ℂ)).re
      rw [Complex.add_re, cScaledKernelComplex_ofReal_re cs ht0,
        show (t : ℂ) ^ 3 - (α : ℂ) * (t : ℂ) ^ 3 * (1 + (t : ℂ)) * (u : ℂ)
            = ((t ^ 3 - α * t ^ 3 * (1 + t) * u : ℝ) : ℂ) from by push_cast; ring,
        Complex.ofReal_re]
      unfold complexScaledSmoothResidual
      ring
    · -- holomorphy on the slit disc
      intro ξ hξ
      obtain ⟨hξ1, hξ2⟩ := hξ
      have hξ0 : 0 < ξ := lt_of_lt_of_le hta hξ1
      have hsub : ∀ z : ℂ, z ∈ Metric.closedBall (ξ : ℂ) (s6DctRt ta) → z ∈ s6SlitZ := by
        intro z hz
        rw [Metric.mem_closedBall, dist_eq_norm, s6DctRt_eq] at hz
        have hz' : ‖z - (ξ : ℂ)‖ ≤ ξ / 2 := le_trans hz (by linarith)
        obtain ⟨hre, _, hzne, hsqre, _, _⟩ := disc_geom hξ0 hz'
        have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hzne
        exact ⟨lt_of_lt_of_le (by positivity) hre, lt_of_lt_of_le (by positivity) hsqre⟩
      have hdiffOn : DifferentiableOn ℂ
          (fun z => z ^ 3 - (α : ℂ) * z ^ 3 * (1 + z) * (u : ℂ) + cScaledKernelComplex cs z (u : ℂ))
          (Metric.closedBall (ξ : ℂ) (s6DctRt ta)) := by
        intro z hz
        refine DifferentiableAt.differentiableWithinAt ?_
        exact (by fun_prop : DifferentiableAt ℂ
            (fun z => z ^ 3 - (α : ℂ) * z ^ 3 * (1 + z) * (u : ℂ)) z).add
          (cScaledKernelComplex_differentiableAt_z cs (u : ℂ) (hsub z hz))
      refine ⟨hdiffOn.mono Metric.ball_subset_closedBall, ?_⟩
      rw [closure_ball (ξ : ℂ) (by rw [s6DctRt_eq]; positivity)]
      exact hdiffOn.continuousOn
    · -- norm bound on the temporal sphere
      intro ξ hξ z hz
      obtain ⟨hξ1, hξ2⟩ := hξ
      have hξ0 : 0 < ξ := lt_of_lt_of_le hta hξ1
      rw [Metric.mem_sphere, dist_eq_norm, s6DctRt_eq] at hz
      have hzdisc : ‖z - (ξ : ℂ)‖ ≤ ξ / 2 := by rw [hz]; linarith
      obtain ⟨hre, _, hzne, hsqre, _, harg⟩ := disc_geom hξ0 hzdisc
      have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hzne
      have hzrepos : 0 < z.re := lt_of_lt_of_le (half_pos hξ0) hre
      have hz2repos : 0 < (z ^ 2).re := lt_of_lt_of_le (by positivity) hsqre
      have hzcone : ‖z‖ ^ 2 ≤ 2 * (z ^ 2).re := by linarith
      have hzle : ‖z‖ ≤ (3 / 2 : ℝ) * tb := by
        have h2 := norm_add_le (z - (ξ : ℂ)) ((ξ : ℂ))
        rw [sub_add_cancel] at h2
        rw [hz, show ‖((ξ : ℂ))‖ = ξ from by rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hξ0.le]] at h2
        linarith
      have hz3le : ‖z‖ ^ 3 ≤ ((3 / 2 : ℝ) * tb) ^ 3 := pow_le_pow_left₀ (norm_nonneg z) hzle 3
      have hz2le : ‖z‖ ^ 2 ≤ ((3 / 2 : ℝ) * tb) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hzle 2
      have huc' : ‖(u : ℂ)‖ ≤ ud + ru := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]; exact huW
      -- kernel bound via the telescoping lemma, with c = 0 on the temporal disc
      have hkernel : ‖cScaledKernelComplex cs z (u : ℂ)‖
          ≤ 6 * ((3 / 2 : ℝ) * tb) ^ 2 * s6EnvYukawaContact cs tb
            + 6 * ((3 / 2 : ℝ) * tb) ^ 2 * (s6EnvHermiteContact cs tb + s6EnvHermiteLinear cs tb
                + s6EnvYukawaLinear cs tb) * (ud + ru) := by
        refine norm_cScaledKernelComplex_le cs htb0 hW0 hzle huc' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · exact fun b => CMode.norm_cfactor_le _ hzne harg
        · exact fun b => CMode.norm_cfactor_le _ hzne harg
        · intro i k
          have hpi0 : (0 : ℝ) ≤ cs.p i * u ^ 2 := mul_nonneg (cs.p_pos i).le (sq_nonneg u)
          have hc : ‖(cs.p i : ℂ) * (u : ℂ) ^ 2‖ / 2 - 0 ≤ ((cs.p i : ℂ) * (u : ℂ) ^ 2).re := by
            rw [show (cs.p i : ℂ) * (u : ℂ) ^ 2 = ((cs.p i * u ^ 2 : ℝ) : ℂ) from by push_cast; ring,
              Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs, abs_of_nonneg hpi0]
            linarith
          refine le_trans (norm_cHermiteSingle_someNone_le cs.p cs.p_pos (i, k) z (u : ℂ) le_rfl hc) ?_
          show s6Pi32 (cs.p i) * (Real.exp 0 * s6PolyBound k.val) * ‖(u : ℂ)‖
            ≤ 3 * s6Pi32 (cs.p i) * s6PolyBound k.val * (ud + ru)
          rw [Real.exp_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
          have h1 : (0 : ℝ) ≤ s6Pi32 (cs.p i) := s6Pi32_nonneg (cs.p_pos i).le
          have h2 : (0 : ℝ) ≤ s6PolyBound k.val := s6PolyBound_nonneg _
          nlinarith [mul_nonneg h1 h2, huW, hu0]
        · intro j l
          have hpj0 : (0 : ℝ) ≤ cs.p j * u ^ 2 := mul_nonneg (cs.p_pos j).le (sq_nonneg u)
          have hc : ‖(cs.p j : ℂ) * z ^ 2 * (u : ℂ) ^ 2‖ / 2 - 0
              ≤ ((cs.p j : ℂ) * z ^ 2 * (u : ℂ) ^ 2).re := by
            rw [show (cs.p j : ℂ) * z ^ 2 * (u : ℂ) ^ 2 = ((cs.p j * u ^ 2 : ℝ) : ℂ) * z ^ 2 from by
              push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg hpj0, norm_pow, re_ofReal_mul]
            nlinarith [mul_le_mul_of_nonneg_left hsqre hpj0]
          refine le_trans (norm_cHermiteSingle_noneSome_le cs.p cs.p_pos (j, l) z (u : ℂ) le_rfl hc) ?_
          show s6Pi32 (cs.p j) * ‖z‖ ^ 3 * (Real.exp 0 * s6PolyBound l.val) * ‖(u : ℂ)‖
            ≤ 3 * s6Pi32 (cs.p j) * ((3 / 2 : ℝ) * tb) ^ 3 * s6PolyBound l.val * (ud + ru)
          rw [Real.exp_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
          have h1 : (0 : ℝ) ≤ s6Pi32 (cs.p j) := s6Pi32_nonneg (cs.p_pos j).le
          have h2 : (0 : ℝ) ≤ s6PolyBound l.val := s6PolyBound_nonneg _
          have h4 : s6Pi32 (cs.p j) * ‖z‖ ^ 3 * (1 * s6PolyBound l.val) * u
              ≤ s6Pi32 (cs.p j) * ((3 / 2 : ℝ) * tb) ^ 3 * (1 * s6PolyBound l.val) * u := by
            gcongr
          nlinarith [h4, mul_nonneg (mul_nonneg h1 (by positivity : (0:ℝ) ≤ ((3 / 2 : ℝ) * tb) ^ 3))
            h2, huW, hu0]
        · intro i k j l
          have hc : ‖((cs.p i : ℂ) * (cs.p j : ℂ) * z ^ 2 / ((cs.p i : ℂ) + (cs.p j : ℂ) * z ^ 2))
                * (u : ℂ) ^ 2‖ / 2 - 0
              ≤ (((cs.p i : ℂ) * (cs.p j : ℂ) * z ^ 2 / ((cs.p i : ℂ) + (cs.p j : ℂ) * z ^ 2))
                * (u : ℂ) ^ 2).re := by
            have hcone := norm_hermiteSz_le_two_re (cs.p_pos i) (cs.p_pos j) hzne hz2repos hzcone
            rw [show (cs.p i : ℂ) * (cs.p j : ℂ) * z ^ 2 / ((cs.p i : ℂ) + (cs.p j : ℂ) * z ^ 2)
                  * (u : ℂ) ^ 2
                = ((u ^ 2 : ℝ) : ℂ)
                  * ((cs.p i : ℂ) * (cs.p j : ℂ) * z ^ 2 / ((cs.p i : ℂ) + (cs.p j : ℂ) * z ^ 2))
                from by push_cast; ring, norm_mul, re_ofReal_mul, Complex.norm_real,
                Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u)]
            nlinarith [mul_le_mul_of_nonneg_left hcone (sq_nonneg u)]
          refine le_trans (norm_cHermitePair_someSome_le cs.p cs.p_pos (i, k) (j, l) z (u : ℂ)
            ⟨lt_of_lt_of_le (by positivity) hre, hz2repos⟩ hzle le_rfl hc) ?_
          show s6Pi32 (min (cs.p i) (cs.p j * ((3 / 2 : ℝ) * tb) ^ 2))
              * (Real.exp 0 * s6PolyBound (k.val + l.val)) * ‖(u : ℂ)‖
            ≤ 3 * s6Pi32 (min (cs.p i) (cs.p j * ((3 / 2 : ℝ) * tb) ^ 2))
              * s6PolyBound (k.val + l.val) * (ud + ru)
          rw [Real.exp_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
          have h1 : (0 : ℝ) ≤ s6Pi32 (min (cs.p i) (cs.p j * ((3 / 2 : ℝ) * tb) ^ 2)) :=
            s6Pi32_nonneg (le_min (cs.p_pos i).le (mul_nonneg (cs.p_pos j).le (pow_nonneg hH0 2)))
          have h2 : (0 : ℝ) ≤ s6PolyBound (k.val + l.val) := s6PolyBound_nonneg _
          nlinarith [mul_nonneg h1 h2, huW, hu0]
        · intro i
          have hc : -(cs.y i) * ((u : ℂ)).re ≤ 0 := by
            rw [Complex.ofReal_re]; nlinarith [cs.y_pos i, hu0]
          refine (norm_cYukawaSingle_someNone_le cs.y cs.y_pos i z (u : ℂ) hc).trans ?_
          rw [Real.exp_zero, one_mul, mul_div_assoc]
          have hC : (0 : ℝ) ≤ (cs.y i) ^ 2 / (4 * Real.pi) := div_nonneg (sq_nonneg _) (by positivity)
          linarith
        · intro j
          have hc : -(cs.y j) * (z * (u : ℂ)).re ≤ 0 := by
            rw [show z * (u : ℂ) = (u : ℂ) * z from by ring, re_ofReal_mul]
            nlinarith [mul_nonneg (cs.y_pos j).le (mul_nonneg hu0 hzrepos.le)]
          refine (norm_cYukawaSingle_noneSome_le cs.y cs.y_pos j z (u : ℂ) hc).trans ?_
          rw [Real.exp_zero, one_mul,
            show (3 : ℝ) * (cs.y j) ^ 2 * ((3 / 2 : ℝ) * tb) ^ 2 / (4 * Real.pi)
              = 3 * ((cs.y j) ^ 2 / (4 * Real.pi)) * ((3 / 2 : ℝ) * tb) ^ 2 from by ring]
          have hC : (0 : ℝ) ≤ (cs.y j) ^ 2 / (4 * Real.pi) := div_nonneg (sq_nonneg _) (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left hz2le hC, mul_nonneg hC (pow_nonneg hH0 2)]
        · intro i j
          have hzre' : 0 ≤ z.re := hzrepos.le
          have hc : ∀ v ∈ Set.Icc (0 : ℝ) 1,
              (-(u : ℂ) * (((1 - v : ℝ) : ℂ) * (cs.y i : ℂ)
                + (v : ℂ) * (cs.y j : ℂ) * z)).re ≤ 0 := by
            intro v hv
            obtain ⟨hv0, hv1⟩ := hv
            rw [show -(u : ℂ) * (((1 - v : ℝ) : ℂ) * (cs.y i : ℂ) + (v : ℂ) * (cs.y j : ℂ) * z)
                = ((-u : ℝ) : ℂ) * (((1 - v : ℝ) : ℂ) * (cs.y i : ℂ)
                  + (v : ℂ) * (cs.y j : ℂ) * z) from by push_cast; ring, re_ofReal_mul]
            have hX : (((1 - v : ℝ) : ℂ) * (cs.y i : ℂ) + (v : ℂ) * (cs.y j : ℂ) * z).re
                = (1 - v) * cs.y i + v * cs.y j * z.re := by
              simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
            rw [hX]
            have : 0 ≤ (1 - v) * cs.y i + v * cs.y j * z.re := by
              have := cs.y_pos i; have := cs.y_pos j
              have : 0 ≤ v * cs.y j * z.re := by positivity
              nlinarith [cs.y_pos i, hv1, mul_nonneg (by linarith : (0:ℝ) ≤ 1 - v) (cs.y_pos i).le]
            nlinarith [hu0, this]
          refine (norm_cYukawaPair_someSome_le cs.y cs.y_pos i j z (u : ℂ) hzre' hc).trans ?_
          rw [Real.exp_zero, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
          have hbase : (0 : ℝ) ≤ cs.y i * (cs.y j) ^ 2 / (4 * Real.pi) :=
            div_nonneg (mul_nonneg (cs.y_pos i).le (sq_nonneg _)) (by positivity)
          have hstep : cs.y i * (cs.y j) ^ 2 / (4 * Real.pi) * ‖z‖ ^ 2 * u
              ≤ cs.y i * (cs.y j) ^ 2 / (4 * Real.pi) * ((3 / 2 : ℝ) * tb) ^ 2 * (ud + ru) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hz2le hbase) huW hu0
              (mul_nonneg hbase (pow_nonneg hH0 2))
          rw [show (3 : ℝ) * cs.y i * (cs.y j * ((3 / 2 : ℝ) * tb)) ^ 2 / (4 * Real.pi) * (ud + ru)
              = 3 * (cs.y i * (cs.y j) ^ 2 / (4 * Real.pi) * ((3 / 2 : ℝ) * tb) ^ 2 * (ud + ru))
            from by ring]
          nlinarith [hstep, mul_nonneg (mul_nonneg hbase (pow_nonneg hH0 2)) hW0]
      -- polynomial bound
      have hpoly : ‖z ^ 3 - (α : ℂ) * z ^ 3 * (1 + z) * (u : ℂ)‖
          ≤ ((3 / 2 : ℝ) * tb) ^ 3
            + α * ((3 / 2 : ℝ) * tb) ^ 3 * (1 + (3 / 2 : ℝ) * tb) * (ud + ru) := by
        have h1z : ‖(1 : ℂ) + z‖ ≤ 1 + (3 / 2 : ℝ) * tb :=
          le_trans (norm_add_le 1 z) (by rw [norm_one]; linarith)
        have hH3 : (0 : ℝ) ≤ ((3 / 2 : ℝ) * tb) ^ 3 := pow_nonneg hH0 3
        calc ‖z ^ 3 - (α : ℂ) * z ^ 3 * (1 + z) * (u : ℂ)‖
            ≤ ‖z ^ 3‖ + ‖(α : ℂ) * z ^ 3 * (1 + z) * (u : ℂ)‖ := norm_sub_le _ _
          _ = ‖z‖ ^ 3 + α * ‖z‖ ^ 3 * ‖(1 : ℂ) + z‖ * ‖(u : ℂ)‖ := by
              simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα]
          _ ≤ ((3 / 2 : ℝ) * tb) ^ 3
              + α * ((3 / 2 : ℝ) * tb) ^ 3 * (1 + (3 / 2 : ℝ) * tb) * (ud + ru) := by
              refine add_le_add hz3le ?_
              have e1 : α * ‖z‖ ^ 3 ≤ α * ((3 / 2 : ℝ) * tb) ^ 3 :=
                mul_le_mul_of_nonneg_left hz3le hα
              have e2 : α * ‖z‖ ^ 3 * ‖(1 : ℂ) + z‖
                  ≤ α * ((3 / 2 : ℝ) * tb) ^ 3 * (1 + (3 / 2 : ℝ) * tb) :=
                mul_le_mul e1 h1z (norm_nonneg _) (mul_nonneg hα hH3)
              exact mul_le_mul e2 huc' (norm_nonneg _)
                (mul_nonneg (mul_nonneg hα hH3) (by linarith))
      calc ‖z ^ 3 - (α : ℂ) * z ^ 3 * (1 + z) * (u : ℂ) + cScaledKernelComplex cs z (u : ℂ)‖
          ≤ ‖z ^ 3 - (α : ℂ) * z ^ 3 * (1 + z) * (u : ℂ)‖ + ‖cScaledKernelComplex cs z (u : ℂ)‖ :=
            norm_add_le _ _
        _ ≤ _ := by rw [hM]; exact add_le_add hpoly hkernel
  · -- radial slice: w varies, z = physNode t₀ is real
    intro iN
    obtain ⟨ht1, ht2⟩ : physNode ta tb iN ∈ Set.Icc ta tb := physNode_mem_Icc htab iN
    have ht0 : 0 < physNode ta tb iN := lt_of_lt_of_le hta ht1
    have htle1 : physNode ta tb iN ≤ 1 := le_trans ht2 htb1
    set t0 := physNode ta tb iN with ht0def
    have ht0ne : (t0 : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have ht0sq : t0 ^ 2 ≤ 1 := by nlinarith [htle1, ht0.le]
    have harg0 : |Complex.arg (t0 : ℂ)| ≤ Real.pi / 6 := by
      rw [Complex.arg_ofReal_of_nonneg ht0.le, abs_zero]; positivity
    have ht0le : ‖(t0 : ℂ)‖ ≤ (3 / 2 : ℝ) * tb := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0.le]; nlinarith [ht2, htb0]
    have ht0cube : t0 ^ 3 ≤ ((3 / 2 : ℝ) * tb) ^ 3 :=
      pow_le_pow_left₀ ht0.le (by nlinarith [ht2, htb0]) 3
    refine ⟨fun w => (t0 : ℂ) ^ 3 - (α : ℂ) * (t0 : ℂ) ^ 3 * (1 + (t0 : ℂ)) * w
        + cScaledKernelComplex cs (t0 : ℂ) w, ?_, ?_, ?_⟩
    · intro u _
      show complexScaledSmoothResidual cs α t0 u
        = ((t0 : ℂ) ^ 3 - (α : ℂ) * (t0 : ℂ) ^ 3 * (1 + (t0 : ℂ)) * (u : ℂ)
            + cScaledKernelComplex cs (t0 : ℂ) (u : ℂ)).re
      rw [Complex.add_re, cScaledKernelComplex_ofReal_re cs ht0,
        show (t0 : ℂ) ^ 3 - (α : ℂ) * (t0 : ℂ) ^ 3 * (1 + (t0 : ℂ)) * (u : ℂ)
            = ((t0 ^ 3 - α * t0 ^ 3 * (1 + t0) * u : ℝ) : ℂ) from by push_cast; ring,
        Complex.ofReal_re]
      unfold complexScaledSmoothResidual
      ring
    · intro η _
      have hd : Differentiable ℂ (fun w => (t0 : ℂ) ^ 3
          - (α : ℂ) * (t0 : ℂ) ^ 3 * (1 + (t0 : ℂ)) * w + cScaledKernelComplex cs (t0 : ℂ) w) :=
        (by fun_prop : Differentiable ℂ (fun w : ℂ => (t0 : ℂ) ^ 3
            - (α : ℂ) * (t0 : ℂ) ^ 3 * (1 + (t0 : ℂ)) * w)).add
          (cScaledKernelComplex_differentiable_w cs (t0 : ℂ))
      exact hd.diffContOnCl
    · intro η hη w hw
      obtain ⟨hη1, hη2⟩ := hη
      rw [Metric.mem_sphere, dist_eq_norm] at hw
      obtain ⟨hwnorm, hwre, hwsqre⟩ := udisc_geom conservative hr0 huc hη1 hη2 hw.le
      have hexp3 : ∀ {c : ℝ}, c ≤ 1 → Real.exp c ≤ 3 :=
        fun hc => le_trans (Real.exp_le_exp.mpr hc) exp_one_le_three
      have ht0slit : (t0 : ℂ) ∈ s6SlitZ := by
        refine ⟨by rw [Complex.ofReal_re]; exact ht0, ?_⟩
        rw [show ((t0 : ℂ)) ^ 2 = ((t0 ^ 2 : ℝ) : ℂ) from by push_cast; ring, Complex.ofReal_re]
        positivity
      have hkernel : ‖cScaledKernelComplex cs (t0 : ℂ) w‖
          ≤ 6 * ((3 / 2 : ℝ) * tb) ^ 2 * s6EnvYukawaContact cs tb
            + 6 * ((3 / 2 : ℝ) * tb) ^ 2 * (s6EnvHermiteContact cs tb + s6EnvHermiteLinear cs tb
                + s6EnvYukawaLinear cs tb) * (ud + ru) := by
        refine norm_cScaledKernelComplex_le cs htb0 hW0 ht0le hwnorm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · exact fun b => CMode.norm_cfactor_le _ ht0ne harg0
        · exact fun b => CMode.norm_cfactor_le _ ht0ne harg0
        · intro i k
          have hc0 : (0 : ℝ) ≤ 2 * cs.p i * r0 ^ 2 :=
            mul_nonneg (mul_nonneg (by norm_num) (cs.p_pos i).le) (sq_nonneg r0)
          have hc : ‖(cs.p i : ℂ) * w ^ 2‖ / 2 - 2 * cs.p i * r0 ^ 2
              ≤ ((cs.p i : ℂ) * w ^ 2).re := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cs.p_pos i).le,
              norm_pow, re_ofReal_mul]
            nlinarith [mul_le_mul_of_nonneg_left hwsqre (cs.p_pos i).le]
          refine le_trans (norm_cHermiteSingle_someNone_le cs.p cs.p_pos (i, k) (t0 : ℂ) w hc0 hc) ?_
          show s6Pi32 (cs.p i) * (Real.exp (2 * cs.p i * r0 ^ 2) * s6PolyBound k.val) * ‖w‖
            ≤ 3 * s6Pi32 (cs.p i) * s6PolyBound k.val * (ud + ru)
          have hprod : Real.exp (2 * cs.p i * r0 ^ 2) * ‖w‖ ≤ 3 * (ud + ru) :=
            mul_le_mul (hexp3 (hr0p i)) hwnorm (norm_nonneg w) (by norm_num)
          nlinarith [mul_le_mul_of_nonneg_left hprod
            (mul_nonneg (s6Pi32_nonneg (cs.p_pos i).le) (s6PolyBound_nonneg k.val))]
        · intro j l
          have hc0 : (0 : ℝ) ≤ 2 * cs.p j * t0 ^ 2 * r0 ^ 2 :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (cs.p_pos j).le) (sq_nonneg t0))
              (sq_nonneg r0)
          have hc1 : 2 * cs.p j * t0 ^ 2 * r0 ^ 2 ≤ 1 := by
            nlinarith [hr0p j, ht0sq, sq_nonneg t0,
              mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (cs.p_pos j).le) (sq_nonneg r0)]
          have hc : ‖(cs.p j : ℂ) * (t0 : ℂ) ^ 2 * w ^ 2‖ / 2 - 2 * cs.p j * t0 ^ 2 * r0 ^ 2
              ≤ ((cs.p j : ℂ) * (t0 : ℂ) ^ 2 * w ^ 2).re := by
            rw [show (cs.p j : ℂ) * (t0 : ℂ) ^ 2 * w ^ 2 = ((cs.p j * t0 ^ 2 : ℝ) : ℂ) * w ^ 2 from by
              push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (cs.p_pos j).le (sq_nonneg t0)), norm_pow, re_ofReal_mul]
            nlinarith [mul_le_mul_of_nonneg_left hwsqre
              (mul_nonneg (cs.p_pos j).le (sq_nonneg t0))]
          refine le_trans (norm_cHermiteSingle_noneSome_le cs.p cs.p_pos (j, l) (t0 : ℂ) w hc0 hc) ?_
          show s6Pi32 (cs.p j) * ‖(t0 : ℂ)‖ ^ 3 * (Real.exp (2 * cs.p j * t0 ^ 2 * r0 ^ 2)
              * s6PolyBound l.val) * ‖w‖
            ≤ 3 * s6Pi32 (cs.p j) * ((3 / 2 : ℝ) * tb) ^ 3 * s6PolyBound l.val * (ud + ru)
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0.le]
          have hA : (0 : ℝ) ≤ s6Pi32 (cs.p j) * s6PolyBound l.val :=
            mul_nonneg (s6Pi32_nonneg (cs.p_pos j).le) (s6PolyBound_nonneg _)
          have hprod : t0 ^ 3 * (Real.exp (2 * cs.p j * t0 ^ 2 * r0 ^ 2) * ‖w‖)
              ≤ ((3 / 2 : ℝ) * tb) ^ 3 * (3 * (ud + ru)) :=
            mul_le_mul ht0cube (mul_le_mul (hexp3 hc1) hwnorm (norm_nonneg w) (by norm_num))
              (mul_nonneg (Real.exp_pos _).le (norm_nonneg w)) (pow_nonneg hH0 3)
          nlinarith [mul_le_mul_of_nonneg_left hprod hA]
        · intro i k j l
          have hden : (0 : ℝ) < cs.p i + cs.p j * t0 ^ 2 :=
            add_pos_of_pos_of_nonneg (cs.p_pos i) (mul_nonneg (cs.p_pos j).le (sq_nonneg t0))
          set szR := cs.p i * cs.p j * t0 ^ 2 / (cs.p i + cs.p j * t0 ^ 2) with hszRdef
          have hszR0 : 0 ≤ szR :=
            div_nonneg (mul_nonneg (mul_nonneg (cs.p_pos i).le (cs.p_pos j).le) (sq_nonneg t0)) hden.le
          have hszR_le : szR ≤ cs.p i := by
            rw [hszRdef, div_le_iff₀ hden]
            nlinarith [sq_nonneg (cs.p i), mul_nonneg (cs.p_pos j).le (sq_nonneg t0)]
          have hszeq : (cs.p i : ℂ) * (cs.p j : ℂ) * (t0 : ℂ) ^ 2
              / ((cs.p i : ℂ) + (cs.p j : ℂ) * (t0 : ℂ) ^ 2) = (szR : ℂ) := by
            rw [hszRdef]; push_cast; ring
          have hc0 : (0 : ℝ) ≤ 2 * szR * r0 ^ 2 :=
            mul_nonneg (mul_nonneg (by norm_num) hszR0) (sq_nonneg r0)
          have hc1 : 2 * szR * r0 ^ 2 ≤ 1 := by
            nlinarith [hr0p i, hszR_le, sq_nonneg r0, mul_nonneg hszR0 (sq_nonneg r0)]
          have hc : ‖((cs.p i : ℂ) * (cs.p j : ℂ) * (t0 : ℂ) ^ 2
                / ((cs.p i : ℂ) + (cs.p j : ℂ) * (t0 : ℂ) ^ 2)) * w ^ 2‖ / 2 - 2 * szR * r0 ^ 2
              ≤ (((cs.p i : ℂ) * (cs.p j : ℂ) * (t0 : ℂ) ^ 2
                / ((cs.p i : ℂ) + (cs.p j : ℂ) * (t0 : ℂ) ^ 2)) * w ^ 2).re := by
            rw [hszeq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hszR0,
              norm_pow, re_ofReal_mul]
            nlinarith [mul_le_mul_of_nonneg_left hwsqre hszR0]
          refine le_trans (norm_cHermitePair_someSome_le cs.p cs.p_pos (i, k) (j, l) (t0 : ℂ) w
            ht0slit ht0le hc0 hc) ?_
          show s6Pi32 (min (cs.p i) (cs.p j * ((3 / 2 : ℝ) * tb) ^ 2))
              * (Real.exp (2 * szR * r0 ^ 2) * s6PolyBound (k.val + l.val)) * ‖w‖
            ≤ 3 * s6Pi32 (min (cs.p i) (cs.p j * ((3 / 2 : ℝ) * tb) ^ 2))
              * s6PolyBound (k.val + l.val) * (ud + ru)
          have hA : (0 : ℝ) ≤ s6Pi32 (min (cs.p i) (cs.p j * ((3 / 2 : ℝ) * tb) ^ 2))
              * s6PolyBound (k.val + l.val) :=
            mul_nonneg (s6Pi32_nonneg (le_min (cs.p_pos i).le
              (mul_nonneg (cs.p_pos j).le (pow_nonneg hH0 2)))) (s6PolyBound_nonneg _)
          have hprod : Real.exp (2 * szR * r0 ^ 2) * ‖w‖ ≤ 3 * (ud + ru) :=
            mul_le_mul (hexp3 hc1) hwnorm (norm_nonneg w) (by norm_num)
          nlinarith [mul_le_mul_of_nonneg_left hprod hA]
        · intro i
          have hc : -(cs.y i) * w.re ≤ cs.y i * r0 := by nlinarith [cs.y_pos i, hwre]
          refine le_trans (norm_cYukawaSingle_someNone_le cs.y cs.y_pos i (t0 : ℂ) w hc) ?_
          have hexp : Real.exp (cs.y i * r0) ≤ 3 := hexp3 (hr0y i)
          have hC : (0 : ℝ) ≤ (cs.y i) ^ 2 / (4 * Real.pi) := div_nonneg (sq_nonneg _) (by positivity)
          rw [show (3 : ℝ) * (cs.y i) ^ 2 / (4 * Real.pi)
              = 3 * ((cs.y i) ^ 2 / (4 * Real.pi)) from by ring]
          nlinarith [mul_le_mul_of_nonneg_right hexp hC, (Real.exp_pos (cs.y i * r0)).le]
        · intro j
          have hc : -(cs.y j) * ((t0 : ℂ) * w).re ≤ cs.y j * t0 * r0 := by
            rw [re_ofReal_mul]
            nlinarith [mul_nonneg (mul_nonneg (cs.y_pos j).le ht0.le)
              (show (0 : ℝ) ≤ r0 + w.re from by linarith [hwre])]
          refine le_trans (norm_cYukawaSingle_noneSome_le cs.y cs.y_pos j (t0 : ℂ) w hc) ?_
          have hexp : Real.exp (cs.y j * t0 * r0) ≤ 3 := by
            refine hexp3 ?_; nlinarith [hr0y j, htle1, ht0.le, mul_nonneg (cs.y_pos j).le hr0.le]
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0.le,
            show (3 : ℝ) * (cs.y j) ^ 2 * ((3 / 2 : ℝ) * tb) ^ 2 / (4 * Real.pi)
              = 3 * ((cs.y j) ^ 2 / (4 * Real.pi)) * ((3 / 2 : ℝ) * tb) ^ 2 from by ring]
          have hC : (0 : ℝ) ≤ (cs.y j) ^ 2 / (4 * Real.pi) := div_nonneg (sq_nonneg _) (by positivity)
          have hprod : Real.exp (cs.y j * t0 * r0) * t0 ^ 2 ≤ 3 * ((3 / 2 : ℝ) * tb) ^ 2 :=
            mul_le_mul hexp (by nlinarith [ht0sq, ht2, htb0]) (sq_nonneg t0) (by norm_num)
          nlinarith [mul_le_mul_of_nonneg_left hprod hC]
        · intro i j
          have hc : ∀ v ∈ Set.Icc (0 : ℝ) 1,
              (-w * (((1 - v : ℝ) : ℂ) * (cs.y i : ℂ) + (v : ℂ) * (cs.y j : ℂ) * (t0 : ℂ))).re ≤ 1 := by
            intro v hv
            obtain ⟨hv0, hv1⟩ := hv
            rw [show -w * (((1 - v : ℝ) : ℂ) * (cs.y i : ℂ) + (v : ℂ) * (cs.y j : ℂ) * (t0 : ℂ))
                = (((1 - v) * cs.y i + v * cs.y j * t0 : ℝ) : ℂ) * (-w) from by push_cast; ring,
              re_ofReal_mul]
            have hρ : 0 ≤ (1 - v) * cs.y i + v * cs.y j * t0 := by
              have h1 : 0 ≤ (1 - v) * cs.y i := mul_nonneg (by linarith) (cs.y_pos i).le
              have h2 : 0 ≤ v * cs.y j * t0 :=
                mul_nonneg (mul_nonneg hv0 (cs.y_pos j).le) ht0.le
              linarith
            have hub : ((1 - v) * cs.y i + v * cs.y j * t0) * r0 ≤ 1 := by
              nlinarith [mul_nonneg (sub_nonneg.mpr hv1) (sub_nonneg.mpr (hr0y i)),
                mul_nonneg hv0 (sub_nonneg.mpr (hr0y j)),
                mul_nonneg (mul_nonneg hv0 (mul_nonneg (cs.y_pos j).le hr0.le))
                  (sub_nonneg.mpr htle1)]
            have : ((1 - v) * cs.y i + v * cs.y j * t0) * (-w).re
                ≤ ((1 - v) * cs.y i + v * cs.y j * t0) * r0 :=
              mul_le_mul_of_nonneg_left (by rw [Complex.neg_re]; linarith [hwre]) hρ
            linarith
          refine le_trans (norm_cYukawaPair_someSome_le cs.y cs.y_pos i j (t0 : ℂ) w
            (by rw [Complex.ofReal_re]; exact ht0.le) hc) ?_
          rw [show (3 : ℝ) * cs.y i * (cs.y j * ((3 / 2 : ℝ) * tb)) ^ 2 / (4 * Real.pi) * (ud + ru)
              = 3 * (cs.y i * (cs.y j) ^ 2 / (4 * Real.pi) * ((3 / 2 : ℝ) * tb) ^ 2 * (ud + ru))
            from by ring]
          have hbase : (0 : ℝ) ≤ cs.y i * (cs.y j) ^ 2 / (4 * Real.pi) :=
            div_nonneg (mul_nonneg (cs.y_pos i).le (sq_nonneg _)) (by positivity)
          have hexp : Real.exp 1 ≤ 3 := exp_one_le_three
          have hzle2 : ‖(t0 : ℂ)‖ ^ 2 ≤ ((3 / 2 : ℝ) * tb) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ht0le 2
          have hstep : Real.exp 1 * (cs.y i * (cs.y j) ^ 2 / (4 * Real.pi)) * ‖(t0 : ℂ)‖ ^ 2 * ‖w‖
              ≤ 3 * (cs.y i * (cs.y j) ^ 2 / (4 * Real.pi)) * ((3 / 2 : ℝ) * tb) ^ 2 * (ud + ru) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hexp hbase) hzle2
              (sq_nonneg _) (mul_nonneg (by norm_num) hbase)) hwnorm (norm_nonneg w)
              (mul_nonneg (mul_nonneg (by norm_num) hbase) (pow_nonneg hH0 2))
          nlinarith [hstep]
      have hpoly : ‖(t0 : ℂ) ^ 3 - (α : ℂ) * (t0 : ℂ) ^ 3 * (1 + (t0 : ℂ)) * w‖
          ≤ ((3 / 2 : ℝ) * tb) ^ 3
            + α * ((3 / 2 : ℝ) * tb) ^ 3 * (1 + (3 / 2 : ℝ) * tb) * (ud + ru) := by
        have hH3 : (0 : ℝ) ≤ ((3 / 2 : ℝ) * tb) ^ 3 := pow_nonneg hH0 3
        have h1t : ‖(1 : ℂ) + (t0 : ℂ)‖ ≤ 1 + (3 / 2 : ℝ) * tb := by
          rw [show (1 : ℂ) + (t0 : ℂ) = ((1 + t0 : ℝ) : ℂ) from by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht0.le])]
          nlinarith [ht2, htb0]
        calc ‖(t0 : ℂ) ^ 3 - (α : ℂ) * (t0 : ℂ) ^ 3 * (1 + (t0 : ℂ)) * w‖
            ≤ ‖(t0 : ℂ) ^ 3‖ + ‖(α : ℂ) * (t0 : ℂ) ^ 3 * (1 + (t0 : ℂ)) * w‖ := norm_sub_le _ _
          _ = t0 ^ 3 + α * t0 ^ 3 * ‖(1 : ℂ) + (t0 : ℂ)‖ * ‖w‖ := by
              rw [show ((t0 : ℂ)) ^ 3 = ((t0 ^ 3 : ℝ) : ℂ) from by push_cast; ring]
              simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα,
                abs_of_nonneg (by positivity : (0 : ℝ) ≤ t0 ^ 3)]
          _ ≤ ((3 / 2 : ℝ) * tb) ^ 3
              + α * ((3 / 2 : ℝ) * tb) ^ 3 * (1 + (3 / 2 : ℝ) * tb) * (ud + ru) := by
              refine add_le_add ht0cube ?_
              have e1 : α * t0 ^ 3 ≤ α * ((3 / 2 : ℝ) * tb) ^ 3 :=
                mul_le_mul_of_nonneg_left ht0cube hα
              have e2 : α * t0 ^ 3 * ‖(1 : ℂ) + (t0 : ℂ)‖
                  ≤ α * ((3 / 2 : ℝ) * tb) ^ 3 * (1 + (3 / 2 : ℝ) * tb) :=
                mul_le_mul e1 h1t (norm_nonneg _) (mul_nonneg hα hH3)
              exact mul_le_mul e2 hwnorm (norm_nonneg _)
                (mul_nonneg (mul_nonneg hα hH3) (by linarith))
      calc ‖(t0 : ℂ) ^ 3 - (α : ℂ) * (t0 : ℂ) ^ 3 * (1 + (t0 : ℂ)) * w
              + cScaledKernelComplex cs (t0 : ℂ) w‖
          ≤ ‖(t0 : ℂ) ^ 3 - (α : ℂ) * (t0 : ℂ) ^ 3 * (1 + (t0 : ℂ)) * w‖
              + ‖cScaledKernelComplex cs (t0 : ℂ) w‖ := norm_add_le _ _
        _ ≤ _ := by rw [hM]; exact add_le_add hpoly hkernel
end S6HolomorphicEnvelope

/-! ## 8. Unconditional DCT-witness exchange bounds (no analytic envelope hypothesis) -/

/-- The variable-cutoff witness profile has finite first moment on the positive half-line. -/
theorem dctWitnessH_integrableOn :
    IntegrableOn (fun u : ℝ => u * dctWitnessH u) (Set.Ioi 0) := by
  have hgOn : IntegrableOn (fun u : ℝ => u) (Set.Ioc (0 : ℝ) 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
      (continuous_id.intervalIntegrable 0 2)
  have hF : Integrable ((Set.Ioc (0 : ℝ) 2).indicator (fun u : ℝ => u)) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr hgOn
  refine (hF.integrableOn (s := Set.Ioi (0 : ℝ))).congr_fun ?_ measurableSet_Ioi
  intro u hu
  have h0 : (0 : ℝ) < u := hu
  show (Set.Ioc (0 : ℝ) 2).indicator (fun u : ℝ => u) u = u * dctWitnessH u
  simp only [dctWitnessH]
  split_ifs with h1
  · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨h0, h1⟩)]; ring
  · rw [mul_zero, Set.indicator_of_notMem (fun h : u ∈ Set.Ioc 0 2 => h1 h.2)]

/-- The first moment of the witness profile is `∫₀^∞ u·𝟙_{u≤2} du = ∫₀² u du = 2`. -/
theorem dctWitnessH_integral : ∫ u in Set.Ioi (0 : ℝ), u * dctWitnessH u = 2 := by
  have hset : ∫ u in Set.Ioi (0 : ℝ), u * dctWitnessH u
      = ∫ u in Set.Ioi (0 : ℝ), (Set.Ioc (0 : ℝ) 2).indicator (fun u : ℝ => u) u := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have h0 : (0 : ℝ) < u := hu
    show u * dctWitnessH u = (Set.Ioc (0 : ℝ) 2).indicator (fun u : ℝ => u) u
    simp only [dctWitnessH]
    split_ifs with h1
    · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨h0, h1⟩)]; ring
    · rw [mul_zero, Set.indicator_of_notMem (fun h : u ∈ Set.Ioc 0 2 => h1 h.2)]
  rw [hset]
  have hfull : ∫ u in Set.Ioi (0 : ℝ), (Set.Ioc (0 : ℝ) 2).indicator (fun u : ℝ => u) u
      = ∫ u, (Set.Ioc (0 : ℝ) 2).indicator (fun u : ℝ => u) u := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
    have hu0 : ¬ (0 : ℝ) < u := by simpa using hu
    exact Set.indicator_of_notMem (fun h : u ∈ Set.Ioc 0 2 => hu0 h.1) _
  rw [hfull, integral_indicator₀ measurableSet_Ioc.nullMeasurableSet,
    ← intervalIntegral.integral_of_le (a := (0 : ℝ)) (b := 2) (by norm_num), integral_id]
  norm_num

/-- **Complex master exchange bound with the DCT–Cauchy–envelope interior enclosure, extended form.**
The complex-disc envelope is now *derived* internally from
`complexScaledSmoothResidual_holomorphic_envelope` using only the concrete C++ Cauchy-radius
hypotheses `hr0p`/`hr0y`; no `PhysEnvelope` hypothesis survives. -/
theorem complex_global_exchange_bound_ennreal_of_dct {N : ℕ}
    (γ : PerdewSunSchurPSD.FiniteRankRDM N) (cs : ComplexCertSpec) (s : S6RatSpec)
    (hOK : CompactInteriorOK s) (hSmall : SmallScaleOK s.small)
    (h : ℝ → ℝ) (hh : ∀ u, 0 ≤ h u)
    (hprof : ∀ u : ℝ, 0 < u → u ≤ (s.small.Uslab : ℝ) → (s.small.hmin : ℝ) ≤ h u)
    (conservative : Bool) (r0 : ℝ) (hr0 : 0 < r0)
    (hr0p : ∀ i : Fin cs.nE, 2 * cs.p i * r0 ^ 2 ≤ 1)
    (hr0y : ∀ i : Fin cs.nY, cs.y i * r0 ≤ 1)
    (htapos : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, (0 : ℝ) < (z.ta : ℝ))
    (sd yd ss ys : S6Box → ℝ)
    (hhat1 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ u ∈ Set.Icc (z.uc : ℝ) (z.ud : ℝ),
      sd z * u + yd z ≤ h u)
    (hhat2 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ t ∈ Set.Icc (z.ta : ℝ) (z.tb : ℝ),
      ∀ u ∈ Set.Icc (z.uc : ℝ) (z.ud : ℝ), ss z * (t * u) + ys z ≤ h (t * u))
    (G eps : S6Box → Fin 17 → Fin 17 → ℝ) (heps0 : ∀ z i j, 0 ≤ eps z i j)
    (U : S6Box → ℝ) (σ τ : S6Box → ℝ → ℝ) (m n : ℕ) (cc : S6Box → ℕ → ℕ → ℝ)
    (hU : ∀ z i j, cc z i j ≤ U z)
    (hσ0 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ θ : ℝ, 0 ≤ σ z θ)
    (hσ1 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ θ : ℝ, σ z θ ≤ 1)
    (hτ0 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ φ : ℝ, 0 ≤ τ z φ)
    (hτ1 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ φ : ℝ, τ z φ ≤ 1)
    (hbern : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
      physDct2InterpMid (z.ta : ℝ) (z.tb : ℝ) (z.uc : ℝ) (z.ud : ℝ) (G z) t u
        = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
            cc z i j * bernstein1D m i (σ z t) * bernstein1D n j (τ z u))
    (hnoise : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ i j,
      |complexScaledSmoothResidual cs (s.alpha : ℝ)
          (physNode (z.ta : ℝ) (z.tb : ℝ) i) (physNode (z.uc : ℝ) (z.ud : ℝ) j)
        - ((sd z * physNode (z.uc : ℝ) (z.ud : ℝ) j + yd z)
            + physNode (z.ta : ℝ) (z.tb : ℝ) i ^ 6
              * (ss z * (physNode (z.ta : ℝ) (z.tb : ℝ) i
                  * physNode (z.uc : ℝ) (z.ud : ℝ) j) + ys z))
        - G z i j| ≤ eps z i j)
    (hclose : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
      (z.ta : ℝ) < t → t ≤ (z.tb : ℝ) → (z.uc : ℝ) < u → u ≤ (z.ud : ℝ) →
        U z + s6DctRemainder conservative
            (s6PanelM cs (s.alpha : ℝ) (z.tb : ℝ) (z.ud : ℝ) (z.uc : ℝ) r0 conservative)
            ((z.tb : ℝ) - (z.ta : ℝ)) (s6DctRt (z.ta : ℝ)) ((z.ud : ℝ) - (z.uc : ℝ))
            (s6DctRu conservative r0 (z.uc : ℝ))
            (∑ i : Fin 17, ∑ j : Fin 17, (eps z i j) ^ 2)
          ≤ s6Eval z.poly t u + (z.rem : ℝ))
    (hTailK : ∀ sl ∈ s.tailSlabs, TailSlabKernelOK sl cs)
    (hS : SmallScaleKernelOK s.small cs)
    (hhint : IntegrableOn (fun u : ℝ => u * h u) (Set.Ioi 0)) :
    PerdewSunSchurPSD.extendedExchangeMagnitude γ ≤
      ENNReal.ofReal ((s.alpha : ℝ) + c0C cs +
        4 * Real.pi * ∫ u in Set.Ioi (0 : ℝ), u * h u) *
        PerdewSunSchurPSD.extendedDensityMoment γ := by
  have hα : (0 : ℝ) < (s.alpha : ℝ) := by
    have hpos := compactInteriorOK_alpha_pos hOK; exact_mod_cast hpos
  have hα0 : (0 : ℝ) ≤ (s.alpha : ℝ) := hα.le
  have henv : ∀ b ∈ s.bands, ∀ z ∈ b.boxes,
      PhysEnvelope (complexScaledSmoothResidual cs (s.alpha : ℝ))
        (z.ta : ℝ) (z.tb : ℝ) (z.uc : ℝ) (z.ud : ℝ)
        (s6DctRt (z.ta : ℝ)) (s6DctRu conservative r0 (z.uc : ℝ))
        (s6PanelM cs (s.alpha : ℝ) (z.tb : ℝ) (z.ud : ℝ) (z.uc : ℝ) r0 conservative) := by
    intro b hb z hz
    have hbandsall := compactInteriorOK_bands hOK
    rw [List.all_eq_true] at hbandsall
    have hcheck : S6Band.check b = true := hbandsall b hb
    obtain ⟨hvalid, htaeq, htbeq, _⟩ := bandCheck_boxes hcheck z hz
    obtain ⟨_, _, huc0q, _, _, _⟩ := (s6Box_valid_iff z).mp hvalid
    have huc0 : (0 : ℝ) ≤ (z.uc : ℝ) := by exact_mod_cast huc0q
    have htab : (z.ta : ℝ) < (z.tb : ℝ) := by
      rw [htaeq, htbeq]; exact_mod_cast bandCheck_tlo_lt hcheck
    have hucd : (z.uc : ℝ) < (z.ud : ℝ) := by
      exact_mod_cast (chainCheck_strict (b.boxes.map fun z => (z.uc, z.ud)) 0 b.Uslab
        (bandCheck_chain hcheck) (z.uc, z.ud) (List.mem_map.mpr ⟨z, hz, rfl⟩))
    have htb1 : (z.tb : ℝ) ≤ 1 := by
      have htree := compactInteriorOK_tree hOK
      have hsnd := chainCheck_snd_le (s.bands.map fun b => (b.tlo, b.thi)) s.t0 1
        (by simpa [replayTree] using htree) (b.tlo, b.thi) (List.mem_map_of_mem hb)
      rw [htbeq]; exact_mod_cast hsnd
    exact complexScaledSmoothResidual_holomorphic_envelope cs conservative hα0
      (htapos b hb z hz) htab htb1 huc0 hucd hr0 hr0p hr0y
  refine complex_master_of_reduced γ cs s hα h hh ?_ hhint
  intro θ hθ u hu
  have hbnd := compactInterior_sound_of_phys_dct cs s hOK h conservative r0 hr0 htapos sd yd ss ys
    hhat1 hhat2 G eps heps0 U σ τ m n cc hU hσ0 hσ1 hτ0 hτ1 hbern hnoise henv hclose
  exact reduced_slice_cs_of_complexResidual cs s hOK hSmall h hh hprof hbnd hTailK hS θ hθ u hu

/-- **Complex master exchange bound with the DCT–Cauchy–envelope interior enclosure, countable
form**, through `countable_trace_fatou`.  No `PhysEnvelope` hypothesis survives. -/
theorem complex_global_exchange_bound_countable_of_dct
    (γ : PerdewSunSchurPSD.CountableFiniteTraceRDM) (cs : ComplexCertSpec) (s : S6RatSpec)
    (hOK : CompactInteriorOK s) (hSmall : SmallScaleOK s.small)
    (h : ℝ → ℝ) (hh : ∀ u, 0 ≤ h u)
    (hprof : ∀ u : ℝ, 0 < u → u ≤ (s.small.Uslab : ℝ) → (s.small.hmin : ℝ) ≤ h u)
    (conservative : Bool) (r0 : ℝ) (hr0 : 0 < r0)
    (hr0p : ∀ i : Fin cs.nE, 2 * cs.p i * r0 ^ 2 ≤ 1)
    (hr0y : ∀ i : Fin cs.nY, cs.y i * r0 ≤ 1)
    (htapos : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, (0 : ℝ) < (z.ta : ℝ))
    (sd yd ss ys : S6Box → ℝ)
    (hhat1 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ u ∈ Set.Icc (z.uc : ℝ) (z.ud : ℝ),
      sd z * u + yd z ≤ h u)
    (hhat2 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ t ∈ Set.Icc (z.ta : ℝ) (z.tb : ℝ),
      ∀ u ∈ Set.Icc (z.uc : ℝ) (z.ud : ℝ), ss z * (t * u) + ys z ≤ h (t * u))
    (G eps : S6Box → Fin 17 → Fin 17 → ℝ) (heps0 : ∀ z i j, 0 ≤ eps z i j)
    (U : S6Box → ℝ) (σ τ : S6Box → ℝ → ℝ) (m n : ℕ) (cc : S6Box → ℕ → ℕ → ℝ)
    (hU : ∀ z i j, cc z i j ≤ U z)
    (hσ0 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ θ : ℝ, 0 ≤ σ z θ)
    (hσ1 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ θ : ℝ, σ z θ ≤ 1)
    (hτ0 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ φ : ℝ, 0 ≤ τ z φ)
    (hτ1 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ φ : ℝ, τ z φ ≤ 1)
    (hbern : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
      physDct2InterpMid (z.ta : ℝ) (z.tb : ℝ) (z.uc : ℝ) (z.ud : ℝ) (G z) t u
        = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
            cc z i j * bernstein1D m i (σ z t) * bernstein1D n j (τ z u))
    (hnoise : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ i j,
      |complexScaledSmoothResidual cs (s.alpha : ℝ)
          (physNode (z.ta : ℝ) (z.tb : ℝ) i) (physNode (z.uc : ℝ) (z.ud : ℝ) j)
        - ((sd z * physNode (z.uc : ℝ) (z.ud : ℝ) j + yd z)
            + physNode (z.ta : ℝ) (z.tb : ℝ) i ^ 6
              * (ss z * (physNode (z.ta : ℝ) (z.tb : ℝ) i
                  * physNode (z.uc : ℝ) (z.ud : ℝ) j) + ys z))
        - G z i j| ≤ eps z i j)
    (hclose : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
      (z.ta : ℝ) < t → t ≤ (z.tb : ℝ) → (z.uc : ℝ) < u → u ≤ (z.ud : ℝ) →
        U z + s6DctRemainder conservative
            (s6PanelM cs (s.alpha : ℝ) (z.tb : ℝ) (z.ud : ℝ) (z.uc : ℝ) r0 conservative)
            ((z.tb : ℝ) - (z.ta : ℝ)) (s6DctRt (z.ta : ℝ)) ((z.ud : ℝ) - (z.uc : ℝ))
            (s6DctRu conservative r0 (z.uc : ℝ))
            (∑ i : Fin 17, ∑ j : Fin 17, (eps z i j) ^ 2)
          ≤ s6Eval z.poly t u + (z.rem : ℝ))
    (hTailK : ∀ sl ∈ s.tailSlabs, TailSlabKernelOK sl cs)
    (hS : SmallScaleKernelOK s.small cs)
    (hhint : IntegrableOn (fun u : ℝ => u * h u) (Set.Ioi 0)) :
    PerdewSunSchurPSD.countableExchangeMagnitude γ ≤
      ENNReal.ofReal ((s.alpha : ℝ) + c0C cs +
        4 * Real.pi * ∫ u in Set.Ioi (0 : ℝ), u * h u) *
        PerdewSunSchurPSD.countableDensityMoment γ :=
  PerdewSunSchurPSD.countable_trace_fatou γ fun msec =>
    complex_global_exchange_bound_ennreal_of_dct (PerdewSunSchurPSD.traceSection γ msec) cs s hOK
      hSmall h hh hprof conservative r0 hr0 hr0p hr0y htapos sd yd ss ys hhat1 hhat2 G eps heps0
      U σ τ m n cc hU hσ0 hσ1 hτ0 hτ1 hbern hnoise hclose hTailK hS hhint

/-- The tagged tail cover of `dctWitnessSpec` discharges its obligation against the vanishing
certificate: all three slabs absorb trivially because `complexDirectCol`, `complexNonDirectKernel`
and `complexOffDiagKernel` of `zeroComplexSpec` vanish. -/
theorem dctWitness_tailSlabs_zeroKernelOK :
    ∀ sl ∈ dctWitnessSpec.tailSlabs, TailSlabKernelOK sl zeroComplexSpec := by
  intro sl hsl
  simp only [dctWitnessSpec, dctWitnessTailSlabs, List.mem_cons, List.not_mem_nil, or_false] at hsl
  rcases hsl with rfl | rfl | rfl
  · refine ⟨?_, ?_⟩
    · intro t u _ _ _; rw [zeroComplexSpec_directCol]
    · intro t u _ _ _; rw [zeroComplexSpec_nonDirect]; norm_num
  · intro t u _ _ _; rw [complexOffDiagKernel_zero]; norm_num
  · intro t u _ _ _; rw [complexOffDiagKernel_zero]; norm_num

/-- The witness profile meets the small-scale lower bound on its slab. -/
theorem dctWitness_hprof :
    ∀ u : ℝ, 0 < u → u ≤ (dctWitnessSpec.small.Uslab : ℝ) →
      (dctWitnessSpec.small.hmin : ℝ) ≤ dctWitnessH u := by
  intro u _ huU
  have hUs : (dctWitnessSpec.small.Uslab : ℝ) = 1 := by norm_num [dctWitnessSpec, microSmall]
  have hmin : (dctWitnessSpec.small.hmin : ℝ) = 1 / 2 := by norm_num [dctWitnessSpec, microSmall]
  rw [hmin, dctWitnessH_eq_one (by rw [hUs] at huU; linarith)]; norm_num



/-- **Real Laguerre decay bound**: `‖L_d(x)‖ e^{-x/2} ≤ poly_bound d` on `x ≥ 0`.  This is the
real-argument form of `norm_lag_map_eval_mul_exp_le`, proved directly from the coefficient sum and
the scalar peak bound `pow_mul_exp_neg_half_le`. -/
theorem lag_eval_abs_mul_exp_half_le (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |(lag d).eval x| * Real.exp (-(x / 2)) ≤ s6PolyBound d := by
  have hsum : (lag d).eval x * Real.exp (-(x / 2))
      = ∑ k ∈ Finset.range (d + 1), (lag d).coeff k * (x ^ k * Real.exp (-(x / 2))) := by
    rw [lag_eval_eq_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have habs : |(lag d).eval x| * Real.exp (-(x / 2))
      = |∑ k ∈ Finset.range (d + 1), (lag d).coeff k * (x ^ k * Real.exp (-(x / 2)))| := by
    rw [← hsum, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [habs, s6PolyBound]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hx k) (Real.exp_pos _).le)]
  calc |(lag d).coeff k| * (x ^ k * Real.exp (-(x / 2)))
      ≤ |(lag d).coeff k| * ((2 * (k : ℝ)) ^ k * Real.exp (-(k : ℝ))) :=
        mul_le_mul_of_nonneg_left (pow_mul_exp_neg_half_le k hx) (abs_nonneg _)
    _ = |(lag d).coeff k| * (2 * (k : ℝ)) ^ k * Real.exp (-(k : ℝ)) := by ring

/-- **Contact entry bound** of the Hermite–Laguerre certificate: the half-integer width factor
times the polynomial coefficient bound. -/
theorem hermiteSingle6_abs_le {p : ℝ} (hp : 0 < p) (m : ℕ) (r : ℝ) :
    |hermiteSingle6 p m r| ≤ s6Pi32 p * s6PolyBound m := by
  have hx : (0 : ℝ) ≤ p * r ^ 2 := by positivity
  have h1 := lag_eval_abs_mul_exp_half_le m hx
  have hp32 : (0 : ℝ) ≤ s6Pi32 p := s6Pi32_nonneg hp.le
  have he : hermiteSingle6 p m r
      = s6Pi32 p * ((lag m).eval (p * r ^ 2) * Real.exp (-(p * r ^ 2))) := by
    unfold hermiteSingle6 s6Pi32
    ring
  have h2 : |(lag m).eval (p * r ^ 2)| * Real.exp (-(p * r ^ 2)) ≤ s6PolyBound m := by
    calc |(lag m).eval (p * r ^ 2)| * Real.exp (-(p * r ^ 2))
        = (|(lag m).eval (p * r ^ 2)| * Real.exp (-(p * r ^ 2 / 2)))
            * Real.exp (-(p * r ^ 2 / 2)) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
      _ ≤ s6PolyBound m * Real.exp (-(p * r ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ s6PolyBound m * 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) (s6PolyBound_nonneg m)
      _ = s6PolyBound m := mul_one _
  rw [he, abs_mul, abs_of_nonneg hp32, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left h2 hp32

/-- **Contact entry bound with the Gaussian decay factor** kept, evaluated at the threshold `X`
with `X ≤ r`. -/
theorem hermiteSingle6_abs_le_exp {p : ℝ} (hp : 0 < p) (m : ℕ) {X r : ℝ}
    (hX0 : 0 ≤ X) (hr : X ≤ r) :
    |hermiteSingle6 p m r| ≤ s6Pi32 p * s6PolyBound m * Real.exp (-(p * X ^ 2 / 2)) := by
  have hx : (0 : ℝ) ≤ p * r ^ 2 := by positivity
  have h1 := lag_eval_abs_mul_exp_half_le m hx
  have hp32 : (0 : ℝ) ≤ s6Pi32 p := s6Pi32_nonneg hp.le
  have hXr : p * X ^ 2 ≤ p * r ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX0 hr 2) hp.le
  have he : hermiteSingle6 p m r
      = s6Pi32 p * ((lag m).eval (p * r ^ 2) * Real.exp (-(p * r ^ 2))) := by
    unfold hermiteSingle6 s6Pi32
    ring
  have h2 : |(lag m).eval (p * r ^ 2)| * Real.exp (-(p * r ^ 2))
      ≤ s6PolyBound m * Real.exp (-(p * X ^ 2 / 2)) := by
    calc |(lag m).eval (p * r ^ 2)| * Real.exp (-(p * r ^ 2))
        = (|(lag m).eval (p * r ^ 2)| * Real.exp (-(p * r ^ 2 / 2)))
            * Real.exp (-(p * r ^ 2 / 2)) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
      _ ≤ s6PolyBound m * Real.exp (-(p * r ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ s6PolyBound m * Real.exp (-(p * X ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (s6PolyBound_nonneg m)
  rw [he, abs_mul, abs_of_nonneg hp32, abs_mul, abs_of_pos (Real.exp_pos _)]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h2 hp32

/-- **Pair entry bound** of the Hermite–Laguerre certificate, with the exact composite width
`p q/(p + q)` in the Gaussian decay factor. -/
theorem hermitePair6_abs_le_exp {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (m n : ℕ) {X r : ℝ}
    (hX0 : 0 ≤ X) (hr : X ≤ r) :
    |hermitePair6 p q m n r|
      ≤ s6Pi32 (p * q / (p + q)) * s6PolyBound (m + n)
          * Real.exp (-(p * q / (p + q) * X ^ 2 / 2)) := by
  have hpq : (0 : ℝ) < p + q := by linarith
  have hA : (0 : ℝ) ≤ q / (p + q) := by positivity
  have hB : (0 : ℝ) ≤ p / (p + q) := by positivity
  have hA1 : q / (p + q) ≤ 1 := by
    rw [div_le_one hpq]; linarith
  have hB1 : p / (p + q) ≤ 1 := by
    rw [div_le_one hpq]; linarith
  have hw : (0 : ℝ) < p * q / (p + q) := by positivity
  have hsingle := hermiteSingle6_abs_le_exp hw (m + n) hX0 hr
  have hfac : |(q / (p + q)) ^ m * (p / (p + q)) ^ n * hermiteSingle6 (p * q / (p + q)) (m + n) r|
      = (q / (p + q)) ^ m * (p / (p + q)) ^ n
          * |hermiteSingle6 (p * q / (p + q)) (m + n) r| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hA m), abs_of_nonneg (pow_nonneg hB n)]
  have hwle : (q / (p + q)) ^ m * (p / (p + q)) ^ n ≤ 1 * 1 :=
    mul_le_mul (pow_le_one₀ hA hA1) (pow_le_one₀ hB hB1) (pow_nonneg hB n) zero_le_one
  unfold hermitePair6
  rw [hfac]
  have := mul_le_mul hwle hsingle (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 * 1)
  simpa using this

/-- Pair entry bound with the composite width replaced by `min p q`. -/
theorem hermitePair6_abs_le_min {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (m n : ℕ) {X r : ℝ}
    (hX0 : 0 ≤ X) (hr : X ≤ r) :
    |hermitePair6 p q m n r|
      ≤ s6Pi32 (min p q) * s6PolyBound (m + n)
          * Real.exp (-(p * q / (p + q) * X ^ 2 / 2)) := by
  refine (hermitePair6_abs_le_exp hp hq m n hX0 hr).trans ?_
  have hpq : (0 : ℝ) < p + q := by linarith
  have hw : (0 : ℝ) ≤ p * q / (p + q) := by positivity
  have hle : p * q / (p + q) ≤ min p q := by
    refine le_min ?_ ?_
    · rw [div_le_iff₀ hpq]; nlinarith
    · rw [div_le_iff₀ hpq]; nlinarith
  have h32 : s6Pi32 (p * q / (p + q)) ≤ s6Pi32 (min p q) := by
    unfold s6Pi32
    exact Real.rpow_le_rpow (div_nonneg hw Real.pi_pos.le)
      (div_le_div_of_nonneg_right hle Real.pi_pos.le) (by norm_num)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h32 (s6PolyBound_nonneg _))
    (Real.exp_pos _).le

/-- Width scaling of the half-integer factor: `(p t²/π)^{3/2} = t³ (p/π)^{3/2}` for `t > 0`. -/
theorem s6Pi32_mul_sq {p : ℝ} (hp : 0 < p) {t : ℝ} (ht : 0 < t) :
    s6Pi32 (p * t ^ 2) = t ^ 3 * s6Pi32 p := by
  unfold s6Pi32
  have e1 : p * t ^ 2 / Real.pi = t ^ 2 * (p / Real.pi) := by ring
  have e4 : (t ^ 2 : ℝ) ^ (3 / 2 : ℝ) = t ^ 3 := by
    rw [← Real.rpow_natCast t 2]
    rw [← Real.rpow_mul ht.le]
    rw [show ((2 : ℕ) : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) by norm_num]
    rw [Real.rpow_natCast]
  rw [e1, Real.mul_rpow (sq_nonneg t) (div_nonneg hp.le Real.pi_pos.le), e4]

/-- **Single Yukawa entry**: exact absolute value. -/
theorem yukawaSingle_abs_eq {a r : ℝ} (_ha : 0 < a) (hr : 0 < r) :
    |PerdewSunSchurPSD.yukawaSingle a r| = a ^ 2 * Real.exp (-a * r) / (4 * Real.pi * r) := by
  have hpos : (0 : ℝ) ≤ a ^ 2 / (4 * Real.pi * r) * Real.exp (-a * r) := by positivity
  unfold PerdewSunSchurPSD.yukawaSingle
  rw [abs_of_nonneg hpos]
  ring

/-- **Pair Yukawa entry**: bounded by the composite `a²b²/(4π(a+b))` with the slowest exponential
`e^{-min a b · r}`. -/
theorem yukawaPair_abs_le {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    |PerdewSunSchurPSD.yukawaPair a b r|
      ≤ a ^ 2 * b ^ 2 / (4 * Real.pi * (a + b)) * Real.exp (-min a b * r) := by
  have hbase : (0 : ℝ) ≤ a ^ 2 * b ^ 2 / (4 * Real.pi * (a + b)) := by positivity
  have hphi : PerdewSunSchurPSD.yukawaPhi (|b - a| * r) ≤ 1 :=
    yukawaPhi_le_one (mul_nonneg (abs_nonneg _) hr.le)
  have hphi0 : (0 : ℝ) ≤ PerdewSunSchurPSD.yukawaPhi (|b - a| * r) :=
    (PerdewSunSchurPSD.yukawaPhi_pos _).le
  unfold PerdewSunSchurPSD.yukawaPair
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg hbase (Real.exp_pos _).le) hphi0)]
  calc a ^ 2 * b ^ 2 / (4 * Real.pi * (a + b)) * Real.exp (-min a b * r)
        * PerdewSunSchurPSD.yukawaPhi (|b - a| * r)
      ≤ a ^ 2 * b ^ 2 / (4 * Real.pi * (a + b)) * Real.exp (-min a b * r) * 1 :=
        mul_le_mul_of_nonneg_left hphi (by positivity)
    _ = a ^ 2 * b ^ 2 / (4 * Real.pi * (a + b)) * Real.exp (-min a b * r) := mul_one _

/-! ### Block-kernel telescoping at `(a,b,r) = (1,t,u)` -/

/-- Norm of one block form, telescoped over the Hermitian Gram pairing. -/
theorem norm_cBlockForm_le {ι : Type} [Fintype ι] (B : CBlock ι) (l : Fin B.rank)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) (a b r : ℝ) :
    ‖cBlockForm B l K a b r‖ ≤ ∑ i, ∑ j, ‖B.coeff l i‖ * ‖B.coeff l j‖ * |K a b r i j| := by
  unfold cBlockForm
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_)
  exact Finset.sum_le_sum fun j _ => by
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]

/-- One summand of a block kernel at `(a,b,r) = (1,t,u)`: the Mellin factor contributes at most
one and the dilution factor `1/(ab) = 1/t` is pulled out. -/
theorem norm_cBlockTerm_le {ι : Type} [Fintype ι] (B : CBlock ι)
    {t : ℝ} (ht : 0 < t) (F : ℂ) :
    ‖B.mode.factor (t / 1) * (((1 * t : ℝ) : ℂ))⁻¹ * F‖ ≤ t⁻¹ * ‖F‖ := by
  rw [norm_mul, norm_mul]
  have hf1 : ‖B.mode.factor (t / 1)‖ ≤ 1 := by
    simpa using CMode.factor_norm_le_one B.mode t
  have hf2 : ‖(((1 * t : ℝ) : ℂ))⁻¹‖ = t⁻¹ := by
    rw [show (((1 * t : ℝ)) : ℂ)⁻¹ = ((t⁻¹ : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  rw [hf2]
  calc ‖B.mode.factor (t / 1)‖ * t⁻¹ * ‖F‖ ≤ 1 * t⁻¹ * ‖F‖ := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hf1 (le_of_lt (inv_pos.mpr ht))) (norm_nonneg F)
    _ = t⁻¹ * ‖F‖ := by ring

/-- **Real block-kernel modulus bound.** -/
theorem abs_cBlockReal_le {ι : Type} [Fintype ι] (B : CBlock ι)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) {t u : ℝ} (ht : 0 < t) :
    |cBlockReal B K 1 t u| ≤ t⁻¹ * ∑ i, ∑ j, cBlockAbsWeight B i j * |K 1 t u i j| := by
  have hfac : ∀ l : Fin B.rank,
      ‖B.mode.factor (t / 1) * (((1 * t : ℝ) : ℂ))⁻¹ * cBlockForm B l K 1 t u‖
        ≤ t⁻¹ * (∑ i, ∑ j, ‖B.coeff l i‖ * ‖B.coeff l j‖ * |K 1 t u i j|) := by
    intro l
    refine (norm_cBlockTerm_le B ht _).trans ?_
    exact mul_le_mul_of_nonneg_left (norm_cBlockForm_le B l K 1 t u) (le_of_lt (inv_pos.mpr ht))
  calc |cBlockReal B K 1 t u| = |(cBlockKernel B K 1 t u).re| := rfl
    _ ≤ ‖cBlockKernel B K 1 t u‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ l, t⁻¹ * (∑ i, ∑ j, ‖B.coeff l i‖ * ‖B.coeff l j‖ * |K 1 t u i j|) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => hfac l)
    _ = t⁻¹ * ∑ l, ∑ i, ∑ j, ‖B.coeff l i‖ * ‖B.coeff l j‖ * |K 1 t u i j| := by
        rw [← Finset.mul_sum]
    _ = t⁻¹ * ∑ i, ∑ j, cBlockAbsWeight B i j * |K 1 t u i j| := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [cBlockAbsWeight, Finset.sum_mul]

/-- **Real direct-column modulus bound.**  Only the `(some i, none)` entries survive. -/
theorem abs_cBlockRealDirect_le {ι : Type} [Fintype ι] (B : CBlock ι)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) {t u : ℝ} (ht : 0 < t) :
    |cBlockRealDirect B K 1 t u|
      ≤ t⁻¹ * ∑ i : ι, cBlockAbsWeight B (some i) none * |K 1 t u (some i) none| := by
  have hfac : ∀ l : Fin B.rank,
      ‖B.mode.factor (t / 1) * (((1 * t : ℝ) : ℂ))⁻¹ * cBlockDirectCol B l K 1 t u‖
        ≤ t⁻¹ * (∑ i : ι, ‖B.coeff l (some i)‖ * ‖B.coeff l none‖ * |K 1 t u (some i) none|) := by
    intro l
    refine (norm_cBlockTerm_le B ht _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (inv_pos.mpr ht))
    unfold cBlockDirectCol
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
  calc |cBlockRealDirect B K 1 t u| = |(cBlockKernelDirect B K 1 t u).re| := rfl
    _ ≤ ‖cBlockKernelDirect B K 1 t u‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ l, t⁻¹ * (∑ i : ι, ‖B.coeff l (some i)‖ * ‖B.coeff l none‖ * |K 1 t u (some i) none|) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => hfac l)
    _ = t⁻¹ * ∑ l, ∑ i : ι, ‖B.coeff l (some i)‖ * ‖B.coeff l none‖ * |K 1 t u (some i) none| := by
        rw [← Finset.mul_sum]
    _ = t⁻¹ * ∑ i : ι, cBlockAbsWeight B (some i) none * |K 1 t u (some i) none| := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [cBlockAbsWeight, Finset.sum_mul]

/-- **Real remaining-entries modulus bound.** -/
theorem abs_cBlockRealNonDirect_le {ι : Type} [Fintype ι] (B : CBlock ι)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) {t u : ℝ} (ht : 0 < t) :
    |cBlockRealNonDirect B K 1 t u|
      ≤ t⁻¹ * ((∑ j : ι, cBlockAbsWeight B none (some j) * |K 1 t u none (some j)|)
        + ∑ i : ι, ∑ j : ι, cBlockAbsWeight B (some i) (some j) * |K 1 t u (some i) (some j)|) := by
  have hfac : ∀ l : Fin B.rank,
      ‖B.mode.factor (t / 1) * (((1 * t : ℝ) : ℂ))⁻¹ * cBlockNonDirect B l K 1 t u‖
        ≤ t⁻¹ * ((∑ j : ι, ‖B.coeff l none‖ * ‖B.coeff l (some j)‖ * |K 1 t u none (some j)|)
          + ∑ i : ι, ∑ j : ι,
              ‖B.coeff l (some i)‖ * ‖B.coeff l (some j)‖ * |K 1 t u (some i) (some j)|) := by
    intro l
    refine (norm_cBlockTerm_le B ht _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (inv_pos.mpr ht))
    unfold cBlockNonDirect
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
      rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
  calc |cBlockRealNonDirect B K 1 t u| = |(cBlockKernelNonDirect B K 1 t u).re| := rfl
    _ ≤ ‖cBlockKernelNonDirect B K 1 t u‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ l, t⁻¹ * ((∑ j : ι, ‖B.coeff l none‖ * ‖B.coeff l (some j)‖ * |K 1 t u none (some j)|)
          + ∑ i : ι, ∑ j : ι,
              ‖B.coeff l (some i)‖ * ‖B.coeff l (some j)‖ * |K 1 t u (some i) (some j)|) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => hfac l)
    _ = t⁻¹ * ((∑ j : ι, cBlockAbsWeight B none (some j) * |K 1 t u none (some j)|)
          + ∑ i : ι, ∑ j : ι, cBlockAbsWeight B (some i) (some j) * |K 1 t u (some i) (some j)|) := by
        have hrow1 : (∑ l : Fin B.rank, ∑ j : ι,
              ‖B.coeff l none‖ * ‖B.coeff l (some j)‖ * |K 1 t u none (some j)|)
            = ∑ j : ι, cBlockAbsWeight B none (some j) * |K 1 t u none (some j)| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [cBlockAbsWeight, Finset.sum_mul]
        have hrow2 : (∑ l : Fin B.rank, ∑ i : ι, ∑ j : ι,
              ‖B.coeff l (some i)‖ * ‖B.coeff l (some j)‖ * |K 1 t u (some i) (some j)|)
            = ∑ i : ι, ∑ j : ι,
                cBlockAbsWeight B (some i) (some j) * |K 1 t u (some i) (some j)| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [cBlockAbsWeight, Finset.sum_mul]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, hrow1, hrow2]

/-! ### Finite-coefficient majorants of the certificate entries -/

/-- Small-scale majorant of the Hermite–Laguerre block entries, already carrying the factor `u ≤ U`
of the scaled kernel `t u K(t,u)`. -/
def s6HermSmall (cs : ComplexCertSpec) (t0 U : ℝ) :
    Option (Fin cs.nE × Fin 7) → Option (Fin cs.nE × Fin 7) → ℝ
  | none, none => 0
  | some (i, k), none => U * s6Pi32 (cs.p i) * s6PolyBound k.val
  | none, some (j, l) => U * s6Pi32 (cs.p j) * s6PolyBound l.val
  | some (i, k), some (j, l) =>
      U * s6Pi32 (min (cs.p i) (cs.p j * t0 ^ 2)) * s6PolyBound (k.val + l.val)

theorem s6HermSmall_some_none (cs : ComplexCertSpec) (t0 U : ℝ) (i : Fin cs.nE) (k : Fin 7) :
    s6HermSmall cs t0 U (some (i, k)) none = U * s6Pi32 (cs.p i) * s6PolyBound k.val := rfl

theorem s6HermSmall_none_some (cs : ComplexCertSpec) (t0 U : ℝ) (j : Fin cs.nE) (l : Fin 7) :
    s6HermSmall cs t0 U none (some (j, l)) = U * s6Pi32 (cs.p j) * s6PolyBound l.val := rfl

theorem s6HermSmall_some_some (cs : ComplexCertSpec) (t0 U : ℝ) (i : Fin cs.nE) (k : Fin 7)
    (j : Fin cs.nE) (l : Fin 7) :
    s6HermSmall cs t0 U (some (i, k)) (some (j, l))
      = U * s6Pi32 (min (cs.p i) (cs.p j * t0 ^ 2)) * s6PolyBound (k.val + l.val) := rfl

/-- Small-scale majorant of the Yukawa block entries of the scaled kernel `t u K(t,u)`. -/
def s6YukSmall (cs : ComplexCertSpec) (t0 U : ℝ) :
    Option (Fin cs.nY) → Option (Fin cs.nY) → ℝ
  | none, none => 0
  | some i, none => (cs.y i) ^ 2 / (4 * Real.pi)
  | none, some j => (cs.y j * t0) ^ 2 / (4 * Real.pi)
  | some i, some j => U * ((cs.y i) * (cs.y j * t0) ^ 2) / (4 * Real.pi)

theorem s6YukSmall_some_none (cs : ComplexCertSpec) (t0 U : ℝ) (i : Fin cs.nY) :
    s6YukSmall cs t0 U (some i) none = (cs.y i) ^ 2 / (4 * Real.pi) := rfl

theorem s6YukSmall_none_some (cs : ComplexCertSpec) (t0 U : ℝ) (j : Fin cs.nY) :
    s6YukSmall cs t0 U none (some j) = (cs.y j * t0) ^ 2 / (4 * Real.pi) := rfl

theorem s6YukSmall_some_some (cs : ComplexCertSpec) (t0 U : ℝ) (i j : Fin cs.nY) :
    s6YukSmall cs t0 U (some i) (some j)
      = U * ((cs.y i) * (cs.y j * t0) ^ 2) / (4 * Real.pi) := rfl

theorem hermiteEntry6_abs_le_small {cs : ComplexCertSpec} {t u t0 U : ℝ}
    (ht : 0 < t) (ht1 : t ≤ t0) (ht01 : t0 ≤ 1) (hu : 0 < u) (huU : u ≤ U) :
    ∀ i j, u * |hermiteEntry6 cs.p 1 t u i j| ≤ s6HermSmall cs t0 U i j := by
  have hU0 : (0 : ℝ) ≤ U := le_trans hu.le huU
  have ht01le : (0 : ℝ) ≤ t0 := le_trans ht.le ht1
  have ht3 : t ^ 3 ≤ 1 := by
    have h1 : t ^ 3 ≤ t0 ^ 3 := pow_le_pow_left₀ ht.le ht1 3
    have h2 : t0 ^ 3 ≤ 1 := by
      have h3 : t0 ^ 3 ≤ (1 : ℝ) ^ 3 := pow_le_pow_left₀ ht01le ht01 3
      simpa using h3
    linarith
  intro i j
  cases i with
  | none =>
    cases j with
    | none => simp only [hermiteEntry6, s6HermSmall, abs_zero, mul_zero, le_refl]
    | some jl =>
      obtain ⟨j, l⟩ := jl
      have hA : (0 : ℝ) ≤ s6Pi32 (cs.p j) * s6PolyBound l.val :=
        mul_nonneg (s6Pi32_nonneg (cs.p_pos j).le) (s6PolyBound_nonneg _)
      have h : |hermiteSingle6 (cs.p j * t ^ 2) l.val u| ≤ s6Pi32 (cs.p j) * s6PolyBound l.val := by
        have h1 := hermiteSingle6_abs_le (mul_pos (cs.p_pos j) (pow_pos ht 2)) l.val u
        rw [s6Pi32_mul_sq (cs.p_pos j) ht] at h1
        calc |hermiteSingle6 (cs.p j * t ^ 2) l.val u|
            ≤ t ^ 3 * s6Pi32 (cs.p j) * s6PolyBound l.val := h1
          _ = t ^ 3 * (s6Pi32 (cs.p j) * s6PolyBound l.val) := by ring
          _ ≤ 1 * (s6Pi32 (cs.p j) * s6PolyBound l.val) := mul_le_mul_of_nonneg_right ht3 hA
          _ = s6Pi32 (cs.p j) * s6PolyBound l.val := one_mul _
      rw [show u * |hermiteEntry6 cs.p 1 t u none (some (j, l))|
            = u * |hermiteSingle6 (cs.p j * t ^ 2) l.val u| from rfl, s6HermSmall_none_some]
      calc u * |hermiteSingle6 (cs.p j * t ^ 2) l.val u|
          ≤ U * |hermiteSingle6 (cs.p j * t ^ 2) l.val u| :=
            mul_le_mul_of_nonneg_right huU (abs_nonneg _)
        _ ≤ U * (s6Pi32 (cs.p j) * s6PolyBound l.val) := mul_le_mul_of_nonneg_left h hU0
        _ = U * s6Pi32 (cs.p j) * s6PolyBound l.val := by ring
  | some ik =>
    obtain ⟨i, k⟩ := ik
    cases j with
    | none =>
      have hA : (0 : ℝ) ≤ s6Pi32 (cs.p i) * s6PolyBound k.val :=
        mul_nonneg (s6Pi32_nonneg (cs.p_pos i).le) (s6PolyBound_nonneg _)
      have h : |hermiteSingle6 (cs.p i * 1 ^ 2) k.val u| ≤ s6Pi32 (cs.p i) * s6PolyBound k.val := by
        simpa using hermiteSingle6_abs_le (cs.p_pos i) k.val u
      rw [show u * |hermiteEntry6 cs.p 1 t u (some (i, k)) none|
            = u * |hermiteSingle6 (cs.p i * 1 ^ 2) k.val u| from rfl, s6HermSmall_some_none]
      calc u * |hermiteSingle6 (cs.p i * 1 ^ 2) k.val u|
          ≤ U * |hermiteSingle6 (cs.p i * 1 ^ 2) k.val u| :=
            mul_le_mul_of_nonneg_right huU (abs_nonneg _)
        _ ≤ U * (s6Pi32 (cs.p i) * s6PolyBound k.val) := mul_le_mul_of_nonneg_left h hU0
        _ = U * s6Pi32 (cs.p i) * s6PolyBound k.val := by ring
    | some jl =>
      obtain ⟨j, l⟩ := jl
      have hpt : cs.p j * t ^ 2 ≤ cs.p j * t0 ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le ht1 2) (cs.p_pos j).le
      have hmin : min (cs.p i * 1 ^ 2) (cs.p j * t ^ 2) ≤ min (cs.p i) (cs.p j * t0 ^ 2) := by
        have h1 : cs.p i * 1 ^ 2 = cs.p i := by norm_num
        rw [h1]
        exact min_le_min le_rfl hpt
      have h32 : s6Pi32 (min (cs.p i * 1 ^ 2) (cs.p j * t ^ 2))
          ≤ s6Pi32 (min (cs.p i) (cs.p j * t0 ^ 2)) := by
        unfold s6Pi32
        refine Real.rpow_le_rpow (div_nonneg ?_ Real.pi_pos.le)
          (div_le_div_of_nonneg_right hmin Real.pi_pos.le) (by norm_num)
        exact le_min (mul_nonneg (cs.p_pos i).le (pow_nonneg zero_le_one 2))
          (mul_nonneg (cs.p_pos j).le (sq_nonneg t))
      have hbase : |hermitePair6 (cs.p i * 1 ^ 2) (cs.p j * t ^ 2) k.val l.val u|
          ≤ s6Pi32 (min (cs.p i) (cs.p j * t0 ^ 2)) * s6PolyBound (k.val + l.val) := by
        have h1 := hermitePair6_abs_le_min (mul_pos (cs.p_pos i) (pow_pos one_pos 2))
          (mul_pos (cs.p_pos j) (pow_pos ht 2)) k.val l.val (le_refl (0:ℝ)) hu.le
        calc |hermitePair6 (cs.p i * 1 ^ 2) (cs.p j * t ^ 2) k.val l.val u|
            ≤ s6Pi32 (min (cs.p i * 1 ^ 2) (cs.p j * t ^ 2)) * s6PolyBound (k.val + l.val)
                * Real.exp (-((cs.p i * 1 ^ 2) * (cs.p j * t ^ 2)
                  / ((cs.p i * 1 ^ 2) + cs.p j * t ^ 2) * (0:ℝ) ^ 2 / 2)) := h1
          _ = s6Pi32 (min (cs.p i * 1 ^ 2) (cs.p j * t ^ 2)) * s6PolyBound (k.val + l.val) := by
              simp
          _ ≤ s6Pi32 (min (cs.p i) (cs.p j * t0 ^ 2)) * s6PolyBound (k.val + l.val) :=
              mul_le_mul_of_nonneg_right h32 (s6PolyBound_nonneg _)
      rw [show u * |hermiteEntry6 cs.p 1 t u (some (i, k)) (some (j, l))|
            = u * |hermitePair6 (cs.p i * 1 ^ 2) (cs.p j * t ^ 2) k.val l.val u| from rfl,
        s6HermSmall_some_some]
      calc u * |hermitePair6 (cs.p i * 1 ^ 2) (cs.p j * t ^ 2) k.val l.val u|
          ≤ U * |hermitePair6 (cs.p i * 1 ^ 2) (cs.p j * t ^ 2) k.val l.val u| :=
            mul_le_mul_of_nonneg_right huU (abs_nonneg _)
        _ ≤ U * (s6Pi32 (min (cs.p i) (cs.p j * t0 ^ 2)) * s6PolyBound (k.val + l.val)) :=
            mul_le_mul_of_nonneg_left hbase hU0
        _ = U * s6Pi32 (min (cs.p i) (cs.p j * t0 ^ 2)) * s6PolyBound (k.val + l.val) := by ring

theorem yukawaEntry6_abs_le_small {cs : ComplexCertSpec} {t u t0 U : ℝ}
    (ht : 0 < t) (ht1 : t ≤ t0) (_ht01 : t0 ≤ 1) (hu : 0 < u) (huU : u ≤ U) :
    ∀ i j, u * |yukawaEntry6 cs.y 1 t u i j| ≤ s6YukSmall cs t0 U i j := by
  have hU0 : (0 : ℝ) ≤ U := le_trans hu.le huU
  have hpi4 : (0 : ℝ) < 4 * Real.pi := by positivity
  intro i j
  cases i with
  | none =>
    cases j with
    | none => simp only [yukawaEntry6, s6YukSmall, abs_zero, mul_zero, le_refl]
    | some j =>
      have hb0 : (0 : ℝ) < cs.y j * t := mul_pos (cs.y_pos j) ht
      have hle : cs.y j * t ≤ cs.y j * t0 := mul_le_mul_of_nonneg_left ht1 (cs.y_pos j).le
      have hthis : u * |yukawaEntry6 cs.y 1 t u none (some j)|
          = (cs.y j * t) ^ 2 * Real.exp (-(cs.y j * t) * u) / (4 * Real.pi) := by
        simp only [yukawaEntry6]
        rw [yukawaSingle_abs_eq hb0 hu]
        field_simp
      rw [hthis, s6YukSmall_none_some]
      have he : Real.exp (-(cs.y j * t) * u) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith [mul_pos hb0 hu]
      have hs : (cs.y j * t) ^ 2 ≤ (cs.y j * t0) ^ 2 := pow_le_pow_left₀ hb0.le hle 2
      refine div_le_div_of_nonneg_right ?_ hpi4.le
      calc (cs.y j * t) ^ 2 * Real.exp (-(cs.y j * t) * u)
          ≤ (cs.y j * t0) ^ 2 * 1 := mul_le_mul hs he (Real.exp_pos _).le (sq_nonneg _)
        _ = (cs.y j * t0) ^ 2 := mul_one _
  | some i =>
    cases j with
    | none =>
      have ha0 : (0 : ℝ) < cs.y i := cs.y_pos i
      have hthis : u * |yukawaEntry6 cs.y 1 t u (some i) none|
          = (cs.y i) ^ 2 * Real.exp (-(cs.y i) * u) / (4 * Real.pi) := by
        simp only [yukawaEntry6, mul_one]
        rw [yukawaSingle_abs_eq ha0 hu]
        field_simp
      rw [hthis, s6YukSmall_some_none]
      have he : Real.exp (-(cs.y i) * u) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith [mul_pos ha0 hu]
      refine div_le_div_of_nonneg_right ?_ hpi4.le
      calc (cs.y i) ^ 2 * Real.exp (-(cs.y i) * u) ≤ (cs.y i) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left he (sq_nonneg _)
        _ = (cs.y i) ^ 2 := mul_one _
    | some j =>
      have ha0 : (0 : ℝ) < cs.y i := cs.y_pos i
      have hb0 : (0 : ℝ) < cs.y j * t := mul_pos (cs.y_pos j) ht
      have hb : cs.y j * t ≤ cs.y j * t0 := mul_le_mul_of_nonneg_left ht1 (cs.y_pos j).le
      have hsq : (cs.y j * t) ^ 2 ≤ (cs.y j * t0) ^ 2 := pow_le_pow_left₀ hb0.le hb 2
      have hsum : (0 : ℝ) < cs.y i * 1 + cs.y j * t := by linarith
      have hden : (0 : ℝ) < 4 * Real.pi * (cs.y i * 1 + cs.y j * t) := mul_pos hpi4 hsum
      have hcoef : (0 : ℝ) ≤ (cs.y i * 1) ^ 2 * (cs.y j * t) ^ 2
          / (4 * Real.pi * (cs.y i * 1 + cs.y j * t)) :=
        div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hden.le
      have hexp : Real.exp (-min (cs.y i * 1) (cs.y j * t) * u) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have ha1 : (0 : ℝ) < cs.y i * 1 := by simpa using ha0
        have hminpos : (0 : ℝ) < min (cs.y i * 1) (cs.y j * t) := lt_min ha1 hb0
        nlinarith [mul_pos hminpos hu]
      have hbase : |yukawaEntry6 cs.y 1 t u (some i) (some j)|
          ≤ (cs.y i * 1) ^ 2 * (cs.y j * t) ^ 2
              / (4 * Real.pi * (cs.y i * 1 + cs.y j * t)) := by
        simp only [yukawaEntry6]
        refine (yukawaPair_abs_le (mul_pos ha0 one_pos) hb0 hu).trans ?_
        simpa using mul_le_mul_of_nonneg_left hexp hcoef
      rw [s6YukSmall_some_some]
      refine (mul_le_mul_of_nonneg_left hbase hu.le).trans ?_
      have hmain : (cs.y i * 1) ^ 2 * (cs.y j * t) ^ 2
          ≤ (cs.y i) * (cs.y j * t0) ^ 2 * (cs.y i * 1 + cs.y j * t) := by
        have h1 : (cs.y i * 1) ^ 2 * (cs.y j * t) ^ 2
            ≤ (cs.y i * 1) ^ 2 * (cs.y j * t0) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        have h2 : (cs.y i * 1) ^ 2 * (cs.y j * t0) ^ 2
            ≤ (cs.y i) * (cs.y j * t0) ^ 2 * (cs.y i * 1 + cs.y j * t) := by
          nlinarith [sq_nonneg (cs.y j * t0), ha0.le, hb0.le,
            mul_nonneg (mul_nonneg ha0.le ha0.le) (sq_nonneg (cs.y j * t0)),
            mul_nonneg (mul_nonneg ha0.le hb0.le) (sq_nonneg (cs.y j * t0))]
        linarith
      have hkey : u * ((cs.y i * 1) ^ 2 * (cs.y j * t) ^ 2
            / (4 * Real.pi * (cs.y i * 1 + cs.y j * t)))
          ≤ U * ((cs.y i) * (cs.y j * t0) ^ 2) / (4 * Real.pi) := by
        rw [← mul_div_assoc, div_le_div_iff₀ hden hpi4]
        have h1 : u * ((cs.y i * 1) ^ 2 * (cs.y j * t) ^ 2)
            ≤ U * ((cs.y i) * (cs.y j * t0) ^ 2 * (cs.y i * 1 + cs.y j * t)) := by
          calc u * ((cs.y i * 1) ^ 2 * (cs.y j * t) ^ 2)
              ≤ U * ((cs.y i * 1) ^ 2 * (cs.y j * t) ^ 2) :=
                mul_le_mul_of_nonneg_right huU (by positivity)
            _ ≤ U * ((cs.y i) * (cs.y j * t0) ^ 2 * (cs.y i * 1 + cs.y j * t)) :=
                mul_le_mul_of_nonneg_left hmain hU0
        calc u * ((cs.y i * 1) ^ 2 * (cs.y j * t) ^ 2) * (4 * Real.pi)
            ≤ U * ((cs.y i) * (cs.y j * t0) ^ 2 * (cs.y i * 1 + cs.y j * t))
                * (4 * Real.pi) := mul_le_mul_of_nonneg_right h1 hpi4.le
          _ = U * ((cs.y i) * (cs.y j * t0) ^ 2) * (4 * Real.pi * (cs.y i * 1 + cs.y j * t)) := by
              ring
      exact hkey

/-! ### The finite-coefficient small-scale bound -/

/-- **Finite-coefficient small-scale bound** of the scaled kernel `t u K(t,u)` on the strip
`(0, t₀] × (0, U_slab]`.  Every term is read off the certificate: the block weights
`cBlockAbsWeight`, the Hermite widths `cs.p`, the Yukawa rates `cs.y`, the half-integer factor
`s6Pi32` and the Laguerre coefficient bound `s6PolyBound`. -/
def smallScaleSpecBound (cs : ComplexCertSpec) (t0 U : ℝ) : ℝ :=
  (∑ b : Fin cs.nBE, ∑ i, ∑ j, cBlockAbsWeight (cs.E b) i j * s6HermSmall cs t0 U i j)
    + ∑ b : Fin cs.nBY, ∑ i, ∑ j, cBlockAbsWeight (cs.Y b) i j * s6YukSmall cs t0 U i j

/-- **Small-scale kernel obligation from the finite-coefficient bound.**  The rational strip data
and the explicit certificate bound `smallScaleSpecBound cs t₀ U_slab ≤ boundM` are enough: no
pointwise hypothesis on `cs` survives. -/
theorem smallScaleKernelOK_of_specBound (cs : ComplexCertSpec) (d : SmallScaleData)
    (hd : SmallScaleOK d) (ht01 : (d.t0 : ℝ) ≤ 1)
    (hbd : smallScaleSpecBound cs (d.t0 : ℝ) (d.Uslab : ℝ) ≤ (d.boundM : ℝ)) :
    SmallScaleKernelOK d cs := by
  have hU0 : (0 : ℝ) ≤ (d.Uslab : ℝ) := by
    have := smallOK_Uslab_pos hd; exact_mod_cast this.le
  intro t u ht htu hu huU
  have hHerm' : ∀ i j, u * |hermiteEntry6 cs.p 1 t u i j|
      ≤ s6HermSmall cs (d.t0 : ℝ) (d.Uslab : ℝ) i j :=
    hermiteEntry6_abs_le_small (cs := cs) ht htu ht01 hu huU
  have hYuk' : ∀ i j, u * |yukawaEntry6 cs.y 1 t u i j|
      ≤ s6YukSmall cs (d.t0 : ℝ) (d.Uslab : ℝ) i j :=
    yukawaEntry6_abs_le_small (cs := cs) ht htu ht01 hu huU
  -- the kernel is dominated by the `1/t`-scaled absolute entry sums
  have hK : complexOffDiagKernel cs 1 t u
      ≤ t⁻¹ * ((∑ b : Fin cs.nBE, ∑ i, ∑ j,
            cBlockAbsWeight (cs.E b) i j * |hermiteEntry6 cs.p 1 t u i j|)
          + ∑ b : Fin cs.nBY, ∑ i, ∑ j,
            cBlockAbsWeight (cs.Y b) i j * |yukawaEntry6 cs.y 1 t u i j|) := by
    have hH : (∑ i, cBlockReal (cs.E i) (hermiteEntry6 cs.p) 1 t u)
        ≤ t⁻¹ * ∑ b : Fin cs.nBE, ∑ i, ∑ j,
            cBlockAbsWeight (cs.E b) i j * |hermiteEntry6 cs.p 1 t u i j| := by
      refine (Finset.sum_le_sum fun i _ =>
        (le_abs_self _).trans (abs_cBlockReal_le _ _ ht)).trans ?_
      rw [← Finset.mul_sum]
    have hY : (∑ i, cBlockReal (cs.Y i) (yukawaEntry6 cs.y) 1 t u)
        ≤ t⁻¹ * ∑ b : Fin cs.nBY, ∑ i, ∑ j,
            cBlockAbsWeight (cs.Y b) i j * |yukawaEntry6 cs.y 1 t u i j| := by
      refine (Finset.sum_le_sum fun i _ =>
        (le_abs_self _).trans (abs_cBlockReal_le _ _ ht)).trans ?_
      rw [← Finset.mul_sum]
    unfold complexOffDiagKernel
    calc (∑ i, cBlockReal (cs.E i) (hermiteEntry6 cs.p) 1 t u)
          + ∑ i, cBlockReal (cs.Y i) (yukawaEntry6 cs.y) 1 t u
        ≤ t⁻¹ * (∑ b : Fin cs.nBE, ∑ i, ∑ j,
              cBlockAbsWeight (cs.E b) i j * |hermiteEntry6 cs.p 1 t u i j|)
          + t⁻¹ * (∑ b : Fin cs.nBY, ∑ i, ∑ j,
              cBlockAbsWeight (cs.Y b) i j * |yukawaEntry6 cs.y 1 t u i j|) :=
          add_le_add hH hY
      _ = t⁻¹ * ((∑ b : Fin cs.nBE, ∑ i, ∑ j,
              cBlockAbsWeight (cs.E b) i j * |hermiteEntry6 cs.p 1 t u i j|)
          + ∑ b : Fin cs.nBY, ∑ i, ∑ j,
              cBlockAbsWeight (cs.Y b) i j * |yukawaEntry6 cs.y 1 t u i j|) := by ring
  have hscaled : t * u * (t⁻¹ * ((∑ b : Fin cs.nBE, ∑ i, ∑ j,
        cBlockAbsWeight (cs.E b) i j * |hermiteEntry6 cs.p 1 t u i j|)
      + ∑ b : Fin cs.nBY, ∑ i, ∑ j,
        cBlockAbsWeight (cs.Y b) i j * |yukawaEntry6 cs.y 1 t u i j|))
      = u * ((∑ b : Fin cs.nBE, ∑ i, ∑ j,
          cBlockAbsWeight (cs.E b) i j * |hermiteEntry6 cs.p 1 t u i j|)
        + ∑ b : Fin cs.nBY, ∑ i, ∑ j,
          cBlockAbsWeight (cs.Y b) i j * |yukawaEntry6 cs.y 1 t u i j|) := by
    field_simp
  have hHsplit : u * (∑ b : Fin cs.nBE, ∑ i, ∑ j,
        cBlockAbsWeight (cs.E b) i j * |hermiteEntry6 cs.p 1 t u i j|)
      = ∑ b : Fin cs.nBE, ∑ i, ∑ j,
          cBlockAbsWeight (cs.E b) i j * (u * |hermiteEntry6 cs.p 1 t u i j|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hYsplit : u * (∑ b : Fin cs.nBY, ∑ i, ∑ j,
        cBlockAbsWeight (cs.Y b) i j * |yukawaEntry6 cs.y 1 t u i j|)
      = ∑ b : Fin cs.nBY, ∑ i, ∑ j,
          cBlockAbsWeight (cs.Y b) i j * (u * |yukawaEntry6 cs.y 1 t u i j|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hHle : u * (∑ b : Fin cs.nBE, ∑ i, ∑ j,
        cBlockAbsWeight (cs.E b) i j * |hermiteEntry6 cs.p 1 t u i j|)
      ≤ ∑ b : Fin cs.nBE, ∑ i, ∑ j,
          cBlockAbsWeight (cs.E b) i j * s6HermSmall cs (d.t0 : ℝ) (d.Uslab : ℝ) i j := by
    rw [hHsplit]
    refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_left (hHerm' i j) (cBlockAbsWeight_nonneg _ _ _)
  have hYle : u * (∑ b : Fin cs.nBY, ∑ i, ∑ j,
        cBlockAbsWeight (cs.Y b) i j * |yukawaEntry6 cs.y 1 t u i j|)
      ≤ ∑ b : Fin cs.nBY, ∑ i, ∑ j,
          cBlockAbsWeight (cs.Y b) i j * s6YukSmall cs (d.t0 : ℝ) (d.Uslab : ℝ) i j := by
    rw [hYsplit]
    refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_left (hYuk' i j) (cBlockAbsWeight_nonneg _ _ _)
  have hsum0 : (0 : ℝ) ≤ (∑ b : Fin cs.nBE, ∑ i, ∑ j,
        cBlockAbsWeight (cs.E b) i j * |hermiteEntry6 cs.p 1 t u i j|)
      + ∑ b : Fin cs.nBY, ∑ i, ∑ j,
          cBlockAbsWeight (cs.Y b) i j * |yukawaEntry6 cs.y 1 t u i j| := by
    refine add_nonneg (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg (cBlockAbsWeight_nonneg _ _ _) (abs_nonneg _)) ?_
    exact Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg (cBlockAbsWeight_nonneg _ _ _) (abs_nonneg _)
  calc t * u * complexOffDiagKernel cs 1 t u
      ≤ t * u * (t⁻¹ * _) := mul_le_mul_of_nonneg_left hK (by positivity)
    _ = u * _ := hscaled
    _ = u * (∑ b : Fin cs.nBE, ∑ i, ∑ j,
          cBlockAbsWeight (cs.E b) i j * |hermiteEntry6 cs.p 1 t u i j|)
        + u * (∑ b : Fin cs.nBY, ∑ i, ∑ j,
          cBlockAbsWeight (cs.Y b) i j * |yukawaEntry6 cs.y 1 t u i j|) := by ring
    _ ≤ _ := add_le_add hHle hYle
    _ = smallScaleSpecBound cs (d.t0 : ℝ) (d.Uslab : ℝ) := rfl
    _ ≤ (d.boundM : ℝ) := hbd


/-! ### The finite-coefficient positive-endpoint tail bound -/

/-- Finite-coefficient majorant of the Hermite–Laguerre block entries on the positive-endpoint
tail slab `a₀ < t ≤ thi`, `u ≥ U`.  The exponent is evaluated at the worst admissible pair
`(t, u) = (a₀, U)`: for the `(none, some)` entry the `t³` dilation is bounded by `thi³` and the
Gaussian exponent by `p_j a₀² U²`; for the pair entry the composite width is bounded by its value
at the left endpoint, `p_i p_j a₀²/(p_i + p_j thi²)`. -/
def s6HermPos (cs : ComplexCertSpec) (a0 thi U : ℝ) :
    Option (Fin cs.nE × Fin 7) → Option (Fin cs.nE × Fin 7) → ℝ
  | none, none => 0
  | some (i, k), none => s6Pi32 (cs.p i) * s6PolyBound k.val * Real.exp (-(cs.p i * U ^ 2 / 2))
  | none, some (j, l) =>
      s6Pi32 (cs.p j) * thi ^ 3 * s6PolyBound l.val * Real.exp (-(cs.p j * a0 ^ 2 * U ^ 2 / 2))
  | some (i, k), some (j, l) =>
      s6Pi32 (min (cs.p i) (cs.p j * thi ^ 2)) * s6PolyBound (k.val + l.val)
        * Real.exp (-(cs.p i * cs.p j * a0 ^ 2 / (cs.p i + cs.p j * thi ^ 2) * U ^ 2 / 2))

theorem s6HermPos_some_none (cs : ComplexCertSpec) (a0 thi U : ℝ) (i : Fin cs.nE) (k : Fin 7) :
    s6HermPos cs a0 thi U (some (i, k)) none
      = s6Pi32 (cs.p i) * s6PolyBound k.val * Real.exp (-(cs.p i * U ^ 2 / 2)) := rfl

theorem s6HermPos_none_some (cs : ComplexCertSpec) (a0 thi U : ℝ) (j : Fin cs.nE) (l : Fin 7) :
    s6HermPos cs a0 thi U none (some (j, l))
      = s6Pi32 (cs.p j) * thi ^ 3 * s6PolyBound l.val
          * Real.exp (-(cs.p j * a0 ^ 2 * U ^ 2 / 2)) := rfl

theorem s6HermPos_some_some (cs : ComplexCertSpec) (a0 thi U : ℝ) (i : Fin cs.nE) (k : Fin 7)
    (j : Fin cs.nE) (l : Fin 7) :
    s6HermPos cs a0 thi U (some (i, k)) (some (j, l))
      = s6Pi32 (min (cs.p i) (cs.p j * thi ^ 2)) * s6PolyBound (k.val + l.val)
          * Real.exp (-(cs.p i * cs.p j * a0 ^ 2 / (cs.p i + cs.p j * thi ^ 2) * U ^ 2 / 2)) := rfl

/-- Finite-coefficient majorant of the Yukawa block entries on the positive-endpoint tail slab. -/
def s6YukPos (cs : ComplexCertSpec) (a0 thi U : ℝ) :
    Option (Fin cs.nY) → Option (Fin cs.nY) → ℝ
  | none, none => 0
  | some i, none => (cs.y i) ^ 2 / (4 * Real.pi * U) * Real.exp (-(cs.y i) * U)
  | none, some j => (cs.y j * thi) ^ 2 / (4 * Real.pi * U) * Real.exp (-(cs.y j * a0) * U)
  | some i, some j =>
      (cs.y i) * (cs.y j * thi) ^ 2 / (4 * Real.pi) * Real.exp (-(min (cs.y i) (cs.y j * a0)) * U)

theorem s6YukPos_some_none (cs : ComplexCertSpec) (a0 thi U : ℝ) (i : Fin cs.nY) :
    s6YukPos cs a0 thi U (some i) none
      = (cs.y i) ^ 2 / (4 * Real.pi * U) * Real.exp (-(cs.y i) * U) := rfl

theorem s6YukPos_none_some (cs : ComplexCertSpec) (a0 thi U : ℝ) (j : Fin cs.nY) :
    s6YukPos cs a0 thi U none (some j)
      = (cs.y j * thi) ^ 2 / (4 * Real.pi * U) * Real.exp (-(cs.y j * a0) * U) := rfl

theorem s6YukPos_some_some (cs : ComplexCertSpec) (a0 thi U : ℝ) (i j : Fin cs.nY) :
    s6YukPos cs a0 thi U (some i) (some j)
      = (cs.y i) * (cs.y j * thi) ^ 2 / (4 * Real.pi)
          * Real.exp (-(min (cs.y i) (cs.y j * a0)) * U) := rfl

theorem hermiteEntry6_abs_le_pos {cs : ComplexCertSpec} {t u a0 thi U : ℝ}
    (ha0 : 0 < a0) (hat : a0 < t) (htu : t ≤ thi) (hU : 0 < U) (huU : U ≤ u) :
    ∀ i j, |hermiteEntry6 cs.p 1 t u i j| ≤ s6HermPos cs a0 thi U i j := by
  have ht : (0 : ℝ) < t := lt_trans ha0 hat
  have hX0 : (0 : ℝ) ≤ a0 * U / t := by positivity
  have hXr : a0 * U / t ≤ u := by
    rw [div_le_iff₀ ht]
    nlinarith [ha0.le, hat.le, hU.le, huU]
  have hthi3 : t ^ 3 ≤ thi ^ 3 := pow_le_pow_left₀ ht.le htu 3
  intro i j
  cases i with
  | none =>
    cases j with
    | none => simp only [hermiteEntry6, s6HermPos, abs_zero, le_refl]
    | some jl =>
      obtain ⟨j, l⟩ := jl
      rw [show |hermiteEntry6 cs.p 1 t u none (some (j, l))|
            = |hermiteSingle6 (cs.p j * t ^ 2) l.val u| from rfl, s6HermPos_none_some]
      have h1 := hermiteSingle6_abs_le_exp (mul_pos (cs.p_pos j) (pow_pos ht 2)) l.val hX0 hXr
      -- replace the `t²`-scaled width and reduce the exponent to `p j * a₀² U²`
      have hwid : s6Pi32 (cs.p j * t ^ 2) = t ^ 3 * s6Pi32 (cs.p j) := s6Pi32_mul_sq (cs.p_pos j) ht
      have hexp : cs.p j * t ^ 2 * (a0 * U / t) ^ 2 = cs.p j * a0 ^ 2 * U ^ 2 := by
        field_simp
      rw [hwid, hexp] at h1
      have hA : (0 : ℝ) ≤ s6Pi32 (cs.p j) * s6PolyBound l.val
          * Real.exp (-(cs.p j * a0 ^ 2 * U ^ 2 / 2)) := by
        refine mul_nonneg (mul_nonneg (s6Pi32_nonneg (cs.p_pos j).le) (s6PolyBound_nonneg _)) ?_
        exact (Real.exp_pos _).le
      calc |hermiteSingle6 (cs.p j * t ^ 2) l.val u|
          ≤ t ^ 3 * s6Pi32 (cs.p j) * s6PolyBound l.val
              * Real.exp (-(cs.p j * a0 ^ 2 * U ^ 2 / 2)) := h1
        _ = t ^ 3 * (s6Pi32 (cs.p j) * s6PolyBound l.val
              * Real.exp (-(cs.p j * a0 ^ 2 * U ^ 2 / 2))) := by ring
        _ ≤ thi ^ 3 * (s6Pi32 (cs.p j) * s6PolyBound l.val
              * Real.exp (-(cs.p j * a0 ^ 2 * U ^ 2 / 2))) :=
            mul_le_mul_of_nonneg_right hthi3 hA
        _ = s6Pi32 (cs.p j) * thi ^ 3 * s6PolyBound l.val
              * Real.exp (-(cs.p j * a0 ^ 2 * U ^ 2 / 2)) := by ring
  | some ik =>
    obtain ⟨i, k⟩ := ik
    cases j with
    | none =>
      rw [show |hermiteEntry6 cs.p 1 t u (some (i, k)) none|
            = |hermiteSingle6 (cs.p i * 1 ^ 2) k.val u| from rfl, s6HermPos_some_none]
      have h1 : |hermiteSingle6 (cs.p i) k.val u|
          ≤ s6Pi32 (cs.p i) * s6PolyBound k.val * Real.exp (-(cs.p i * U ^ 2 / 2)) :=
        hermiteSingle6_abs_le_exp (cs.p_pos i) k.val hU.le huU
      simpa using h1
    | some jl =>
      obtain ⟨j, l⟩ := jl
      rw [show |hermiteEntry6 cs.p 1 t u (some (i, k)) (some (j, l))|
            = |hermitePair6 (cs.p i * 1 ^ 2) (cs.p j * t ^ 2) k.val l.val u| from rfl,
        s6HermPos_some_some]
      have h1 := hermitePair6_abs_le_min (mul_pos (cs.p_pos i) (pow_pos one_pos 2))
        (mul_pos (cs.p_pos j) (pow_pos ht 2)) k.val l.val hX0 hXr
      have hpt : cs.p j * t ^ 2 ≤ cs.p j * thi ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le htu 2) (cs.p_pos j).le
      have hmin : min (cs.p i * 1 ^ 2) (cs.p j * t ^ 2) ≤ min (cs.p i) (cs.p j * thi ^ 2) := by
        have h1' : cs.p i * 1 ^ 2 = cs.p i := by norm_num
        rw [h1']
        exact min_le_min le_rfl hpt
      have h32 : s6Pi32 (min (cs.p i * 1 ^ 2) (cs.p j * t ^ 2))
          ≤ s6Pi32 (min (cs.p i) (cs.p j * thi ^ 2)) := by
        unfold s6Pi32
        refine Real.rpow_le_rpow (div_nonneg ?_ Real.pi_pos.le)
          (div_le_div_of_nonneg_right hmin Real.pi_pos.le) (by norm_num)
        exact le_min (mul_nonneg (cs.p_pos i).le (pow_nonneg zero_le_one 2))
          (mul_nonneg (cs.p_pos j).le (sq_nonneg t))
      -- the composite-width exponent at `(a₀ U / t, u)` is bounded by its value at `thi`
      have hpexp : (cs.p i * 1 ^ 2) * (cs.p j * t ^ 2)
            / ((cs.p i * 1 ^ 2) + cs.p j * t ^ 2) * (a0 * U / t) ^ 2
          = cs.p i * cs.p j * a0 ^ 2 * U ^ 2 / (cs.p i + cs.p j * t ^ 2) := by
        field_simp
      have hden : cs.p i + cs.p j * t ^ 2 ≤ cs.p i + cs.p j * thi ^ 2 := by linarith
      have hdenpos : (0 : ℝ) < cs.p i + cs.p j * t ^ 2 :=
        add_pos (cs.p_pos i) (mul_pos (cs.p_pos j) (pow_pos ht 2))
      have hdenpos' : (0 : ℝ) < cs.p i + cs.p j * thi ^ 2 :=
        add_pos (cs.p_pos i) (mul_pos (cs.p_pos j) (pow_pos (by linarith) 2))
      have hexpmono : cs.p i * cs.p j * a0 ^ 2 * U ^ 2 / (cs.p i + cs.p j * thi ^ 2)
          ≤ cs.p i * cs.p j * a0 ^ 2 * U ^ 2 / (cs.p i + cs.p j * t ^ 2) := by
        refine div_le_div_of_nonneg_left ?_ hdenpos hden
        exact mul_nonneg (mul_nonneg (mul_nonneg (cs.p_pos i).le (cs.p_pos j).le)
          (sq_nonneg a0)) (sq_nonneg U)
      have hexpstep : Real.exp
            (-(((cs.p i * 1 ^ 2) * (cs.p j * t ^ 2) / ((cs.p i * 1 ^ 2) + cs.p j * t ^ 2))
              * (a0 * U / t) ^ 2 / 2))
          ≤ Real.exp (-(cs.p i * cs.p j * a0 ^ 2 / (cs.p i + cs.p j * thi ^ 2) * U ^ 2 / 2)) := by
        rw [hpexp]
        refine Real.exp_le_exp.mpr ?_
        have h2 : cs.p i * cs.p j * a0 ^ 2 * U ^ 2 / (cs.p i + cs.p j * thi ^ 2) / 2
            ≤ cs.p i * cs.p j * a0 ^ 2 * U ^ 2 / (cs.p i + cs.p j * t ^ 2) / 2 := by linarith
        have h3 : cs.p i * cs.p j * a0 ^ 2 / (cs.p i + cs.p j * thi ^ 2) * U ^ 2 / 2
            = cs.p i * cs.p j * a0 ^ 2 * U ^ 2 / (cs.p i + cs.p j * thi ^ 2) / 2 := by
          field_simp
        rw [h3]
        linarith
      have hA : (0 : ℝ) ≤ s6Pi32 (min (cs.p i) (cs.p j * thi ^ 2)) * s6PolyBound (k.val + l.val) :=
        mul_nonneg (s6Pi32_nonneg (le_min (cs.p_pos i).le (mul_nonneg (cs.p_pos j).le (sq_nonneg thi)))) (s6PolyBound_nonneg _)
      calc |hermitePair6 (cs.p i * 1 ^ 2) (cs.p j * t ^ 2) k.val l.val u|
          ≤ s6Pi32 (min (cs.p i * 1 ^ 2) (cs.p j * t ^ 2)) * s6PolyBound (k.val + l.val)
              * Real.exp (-(((cs.p i * 1 ^ 2) * (cs.p j * t ^ 2)
                / ((cs.p i * 1 ^ 2) + cs.p j * t ^ 2)) * (a0 * U / t) ^ 2 / 2)) := h1
        _ ≤ s6Pi32 (min (cs.p i) (cs.p j * thi ^ 2)) * s6PolyBound (k.val + l.val)
              * Real.exp (-(cs.p i * cs.p j * a0 ^ 2 / (cs.p i + cs.p j * thi ^ 2) * U ^ 2 / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h32 (s6PolyBound_nonneg _)) hexpstep
              (Real.exp_pos _).le hA

theorem yukawaEntry6_abs_le_pos {cs : ComplexCertSpec} {t u a0 thi U : ℝ}
    (ha0 : 0 < a0) (hat : a0 < t) (htu : t ≤ thi) (hU : 0 < U) (huU : U ≤ u) :
    ∀ i j, |yukawaEntry6 cs.y 1 t u i j| ≤ s6YukPos cs a0 thi U i j := by
  have ht : (0 : ℝ) < t := lt_trans ha0 hat
  have hu : (0 : ℝ) < u := lt_of_lt_of_le hU huU
  have hpi4 : (0 : ℝ) < 4 * Real.pi := by positivity
  intro i j
  cases i with
  | none =>
    cases j with
    | none => simp only [yukawaEntry6, s6YukPos, abs_zero, le_refl]
    | some j =>
      have hb0 : (0 : ℝ) < cs.y j * t := mul_pos (cs.y_pos j) ht
      rw [show |yukawaEntry6 cs.y 1 t u none (some j)|
            = |PerdewSunSchurPSD.yukawaSingle (cs.y j * t) u| from rfl, s6YukPos_none_some]
      rw [yukawaSingle_abs_eq hb0 hu]
      have hthi2 : (cs.y j * t) ^ 2 ≤ (cs.y j * thi) ^ 2 := by
        have : cs.y j * t ≤ cs.y j * thi := mul_le_mul_of_nonneg_left htu (cs.y_pos j).le
        exact pow_le_pow_left₀ hb0.le this 2
      have hexp : Real.exp (-(cs.y j * t) * u) ≤ Real.exp (-(cs.y j * a0) * U) := by
        refine Real.exp_le_exp.mpr ?_
        have : cs.y j * a0 ≤ cs.y j * t := mul_le_mul_of_nonneg_left hat.le (cs.y_pos j).le
        nlinarith [mul_le_mul this huU (le_of_lt hU) (by positivity : (0:ℝ) ≤ cs.y j * t)]
      have hden : 4 * Real.pi * U ≤ 4 * Real.pi * u := by
        have := mul_le_mul_of_nonneg_left huU hpi4.le
        linarith
      calc (cs.y j * t) ^ 2 * Real.exp (-(cs.y j * t) * u) / (4 * Real.pi * u)
          ≤ (cs.y j * thi) ^ 2 * Real.exp (-(cs.y j * a0) * U) / (4 * Real.pi * U) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have h1 : (cs.y j * t) ^ 2 * Real.exp (-(cs.y j * t) * u)
                ≤ (cs.y j * thi) ^ 2 * Real.exp (-(cs.y j * a0) * U) :=
              mul_le_mul hthi2 hexp (Real.exp_pos _).le (by positivity)
            calc (cs.y j * t) ^ 2 * Real.exp (-(cs.y j * t) * u) * (4 * Real.pi * U)
                ≤ ((cs.y j * thi) ^ 2 * Real.exp (-(cs.y j * a0) * U)) * (4 * Real.pi * U) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = (cs.y j * thi) ^ 2 * Real.exp (-(cs.y j * a0) * U) * (4 * Real.pi * U) := by ring
              _ ≤ (cs.y j * thi) ^ 2 * Real.exp (-(cs.y j * a0) * U) * (4 * Real.pi * u) :=
                  mul_le_mul_of_nonneg_left hden (by positivity)
        _ = (cs.y j * thi) ^ 2 / (4 * Real.pi * U) * Real.exp (-(cs.y j * a0) * U) := by
            field_simp
  | some i =>
    cases j with
    | none =>
      have ha0' : (0 : ℝ) < cs.y i * 1 := by simpa using cs.y_pos i
      rw [show |yukawaEntry6 cs.y 1 t u (some i) none|
            = |PerdewSunSchurPSD.yukawaSingle (cs.y i * 1) u| from rfl, s6YukPos_some_none]
      rw [yukawaSingle_abs_eq ha0' hu]
      have hexp : Real.exp (-(cs.y i * 1) * u) ≤ Real.exp (-(cs.y i) * U) := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith [cs.y_pos i, huU, hU]
      calc (cs.y i * 1) ^ 2 * Real.exp (-(cs.y i * 1) * u) / (4 * Real.pi * u)
          ≤ (cs.y i) ^ 2 * Real.exp (-(cs.y i) * U) / (4 * Real.pi * U) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hexp' : Real.exp (-(cs.y i * 1) * u) ≤ Real.exp (-(cs.y i) * U) := hexp
            have h1 : (cs.y i * 1) ^ 2 * Real.exp (-(cs.y i * 1) * u)
                ≤ (cs.y i) ^ 2 * Real.exp (-(cs.y i) * U) := by
              have hs : (cs.y i * 1) ^ 2 = (cs.y i) ^ 2 := by ring
              rw [hs]
              exact mul_le_mul_of_nonneg_left hexp' (sq_nonneg _)
            have hden : 4 * Real.pi * U ≤ 4 * Real.pi * u := by nlinarith [hpi4, huU]
            calc (cs.y i * 1) ^ 2 * Real.exp (-(cs.y i * 1) * u) * (4 * Real.pi * U)
                ≤ ((cs.y i) ^ 2 * Real.exp (-(cs.y i) * U)) * (4 * Real.pi * U) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ ≤ ((cs.y i) ^ 2 * Real.exp (-(cs.y i) * U)) * (4 * Real.pi * u) :=
                  mul_le_mul_of_nonneg_left hden (by positivity)
        _ = (cs.y i) ^ 2 / (4 * Real.pi * U) * Real.exp (-(cs.y i) * U) := by
            field_simp
    | some j =>
      have ha0' : (0 : ℝ) < cs.y i * 1 := by simpa using cs.y_pos i
      have hb0 : (0 : ℝ) < cs.y j * t := mul_pos (cs.y_pos j) ht
      rw [show |yukawaEntry6 cs.y 1 t u (some i) (some j)|
            = |PerdewSunSchurPSD.yukawaPair (cs.y i * 1) (cs.y j * t) u| from rfl, s6YukPos_some_some]
      have hp := yukawaPair_abs_le ha0' hb0 hu
      have hbmax : cs.y j * t ≤ cs.y j * thi := mul_le_mul_of_nonneg_left htu (cs.y_pos j).le
      have hsq : (cs.y j * t) ^ 2 ≤ (cs.y j * thi) ^ 2 := pow_le_pow_left₀ hb0.le hbmax 2
      have hmin : min (cs.y i * 1) (cs.y j * t) ≤ cs.y j * thi :=
        le_trans (min_le_right _ _) hbmax
      have hmin2 : min (cs.y i) (cs.y j * a0) ≤ min (cs.y i * 1) (cs.y j * t) := by
        refine le_min ?_ ?_
        · calc min (cs.y i) (cs.y j * a0) ≤ cs.y i := min_le_left _ _
            _ = cs.y i * 1 := (mul_one _).symm
        · calc min (cs.y i) (cs.y j * a0) ≤ cs.y j * a0 := min_le_right _ _
            _ ≤ cs.y j * t := mul_le_mul_of_nonneg_left hat.le (cs.y_pos j).le
      have hexp : Real.exp (-min (cs.y i * 1) (cs.y j * t) * u)
          ≤ Real.exp (-(min (cs.y i) (cs.y j * a0)) * U) := by
        refine Real.exp_le_exp.mpr ?_
        have hmin0 : (0 : ℝ) ≤ min (cs.y i * 1) (cs.y j * t) :=
          le_min (by simpa using (cs.y_pos i).le) hb0.le
        have h1 : min (cs.y i) (cs.y j * a0) * U ≤ min (cs.y i * 1) (cs.y j * t) * u :=
          mul_le_mul hmin2 huU hU.le hmin0
        linarith
      have hdenpos : (0 : ℝ) < 4 * Real.pi * (cs.y i * 1 + cs.y j * t) := by positivity
      calc |PerdewSunSchurPSD.yukawaPair (cs.y i * 1) (cs.y j * t) u|
          ≤ (cs.y i * 1) ^ 2 * (cs.y j * t) ^ 2
              / (4 * Real.pi * (cs.y i * 1 + cs.y j * t))
              * Real.exp (-min (cs.y i * 1) (cs.y j * t) * u) := hp
        _ ≤ (cs.y i) * (cs.y j * thi) ^ 2 / (4 * Real.pi)
              * Real.exp (-(min (cs.y i) (cs.y j * a0)) * U) := by
            have hfrac : (cs.y i * 1) ^ 2 * (cs.y j * t) ^ 2
                / (4 * Real.pi * (cs.y i * 1 + cs.y j * t)) ≤ (cs.y i) * (cs.y j * thi) ^ 2 / (4 * Real.pi) := by
              rw [div_le_div_iff₀ hdenpos hpi4]
              have hkey : (cs.y i * 1) ^ 2 * (cs.y j * t) ^ 2
                  ≤ (cs.y i) * (cs.y j * thi) ^ 2 * (cs.y i * 1 + cs.y j * t) := by
                nlinarith [hsq, ha0'.le, hb0.le, hmin, sq_nonneg (cs.y j * thi),
                  mul_nonneg (mul_nonneg ha0'.le ha0'.le) (sq_nonneg (cs.y j * thi)),
                  mul_nonneg (mul_nonneg ha0'.le hb0.le) (sq_nonneg (cs.y j * thi))]
              calc (cs.y i * 1) ^ 2 * (cs.y j * t) ^ 2 * (4 * Real.pi)
                  ≤ ((cs.y i) * (cs.y j * thi) ^ 2 * (cs.y i * 1 + cs.y j * t)) * (4 * Real.pi) :=
                    mul_le_mul_of_nonneg_right hkey hpi4.le
                _ = (cs.y i) * (cs.y j * thi) ^ 2 * (4 * Real.pi * (cs.y i * 1 + cs.y j * t)) := by
                    ring
            exact mul_le_mul hfrac hexp (Real.exp_pos _).le
              (div_nonneg (mul_nonneg (cs.y_pos i).le (sq_nonneg _)) (by positivity))

/-- **Finite-coefficient positive-endpoint tail bound.** -/
def posTailSpecBound (cs : ComplexCertSpec) (a0 thi U : ℝ) : ℝ :=
  a0⁻¹ * ((∑ b : Fin cs.nBE, ∑ i, ∑ j, cBlockAbsWeight (cs.E b) i j * s6HermPos cs a0 thi U i j)
    + ∑ b : Fin cs.nBY, ∑ i, ∑ j, cBlockAbsWeight (cs.Y b) i j * s6YukPos cs a0 thi U i j)

/-- **Positive-endpoint tail obligation from the finite-coefficient bound.** -/
theorem posTailSlabKernelOK_of_specBound (cs : ComplexCertSpec) {U alpha a0 thi den : ℚ}
    (hOK : TailSlabOK ⟨U, alpha, .posEndpoint a0 thi den⟩)
    (hbd : posTailSpecBound cs (a0 : ℝ) (thi : ℝ) (U : ℝ) ≤ (den : ℝ)) :
    TailSlabKernelOK ⟨U, alpha, .posEndpoint a0 thi den⟩ cs := by
  obtain ⟨hU, -⟩ : (0 : ℚ) < U ∧ (0 : ℚ) < alpha := by
    exact ⟨(tailSlabOK_pos hOK).1, (tailSlabOK_pos hOK).2.1⟩
  obtain ⟨-, -, ha0, ha0thi, -, -, -⟩ := tailSlabOK_pos hOK
  have hU' : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  have ha0' : (0 : ℝ) < (a0 : ℝ) := by exact_mod_cast ha0
  intro t u hat htu hu
  have ht : (0 : ℝ) < t := lt_trans ha0' hat
  have hHerm' : ∀ i j, |hermiteEntry6 cs.p 1 t u i j|
      ≤ s6HermPos cs (a0 : ℝ) (thi : ℝ) (U : ℝ) i j :=
    hermiteEntry6_abs_le_pos (cs := cs) ha0' hat htu hU' hu
  have hYuk' : ∀ i j, |yukawaEntry6 cs.y 1 t u i j|
      ≤ s6YukPos cs (a0 : ℝ) (thi : ℝ) (U : ℝ) i j :=
    yukawaEntry6_abs_le_pos (cs := cs) ha0' hat htu hU' hu
  have hK : complexOffDiagKernel cs 1 t u
      ≤ t⁻¹ * ((∑ b : Fin cs.nBE, ∑ i, ∑ j,
            cBlockAbsWeight (cs.E b) i j * |hermiteEntry6 cs.p 1 t u i j|)
          + ∑ b : Fin cs.nBY, ∑ i, ∑ j,
            cBlockAbsWeight (cs.Y b) i j * |yukawaEntry6 cs.y 1 t u i j|) := by
    have hH : (∑ i, cBlockReal (cs.E i) (hermiteEntry6 cs.p) 1 t u)
        ≤ t⁻¹ * ∑ b : Fin cs.nBE, ∑ i, ∑ j,
            cBlockAbsWeight (cs.E b) i j * |hermiteEntry6 cs.p 1 t u i j| := by
      refine (Finset.sum_le_sum fun i _ =>
        (le_abs_self _).trans (abs_cBlockReal_le _ _ ht)).trans ?_
      rw [← Finset.mul_sum]
    have hY : (∑ i, cBlockReal (cs.Y i) (yukawaEntry6 cs.y) 1 t u)
        ≤ t⁻¹ * ∑ b : Fin cs.nBY, ∑ i, ∑ j,
            cBlockAbsWeight (cs.Y b) i j * |yukawaEntry6 cs.y 1 t u i j| := by
      refine (Finset.sum_le_sum fun i _ =>
        (le_abs_self _).trans (abs_cBlockReal_le _ _ ht)).trans ?_
      rw [← Finset.mul_sum]
    unfold complexOffDiagKernel
    calc (∑ i, cBlockReal (cs.E i) (hermiteEntry6 cs.p) 1 t u)
          + ∑ i, cBlockReal (cs.Y i) (yukawaEntry6 cs.y) 1 t u
        ≤ t⁻¹ * (∑ b : Fin cs.nBE, ∑ i, ∑ j,
              cBlockAbsWeight (cs.E b) i j * |hermiteEntry6 cs.p 1 t u i j|)
          + t⁻¹ * (∑ b : Fin cs.nBY, ∑ i, ∑ j,
              cBlockAbsWeight (cs.Y b) i j * |yukawaEntry6 cs.y 1 t u i j|) :=
          add_le_add hH hY
      _ = t⁻¹ * ((∑ b : Fin cs.nBE, ∑ i, ∑ j,
              cBlockAbsWeight (cs.E b) i j * |hermiteEntry6 cs.p 1 t u i j|)
          + ∑ b : Fin cs.nBY, ∑ i, ∑ j,
              cBlockAbsWeight (cs.Y b) i j * |yukawaEntry6 cs.y 1 t u i j|) := by ring
  have hHle : (∑ b : Fin cs.nBE, ∑ i, ∑ j,
        cBlockAbsWeight (cs.E b) i j * |hermiteEntry6 cs.p 1 t u i j|)
      ≤ ∑ b : Fin cs.nBE, ∑ i, ∑ j, cBlockAbsWeight (cs.E b) i j * s6HermPos cs (a0 : ℝ) (thi : ℝ) (U : ℝ) i j :=
    Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hHerm' i j) (cBlockAbsWeight_nonneg _ _ _)
  have hYle : (∑ b : Fin cs.nBY, ∑ i, ∑ j,
        cBlockAbsWeight (cs.Y b) i j * |yukawaEntry6 cs.y 1 t u i j|)
      ≤ ∑ b : Fin cs.nBY, ∑ i, ∑ j, cBlockAbsWeight (cs.Y b) i j * s6YukPos cs (a0 : ℝ) (thi : ℝ) (U : ℝ) i j :=
    Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hYuk' i j) (cBlockAbsWeight_nonneg _ _ _)
  have hsum0 : (0 : ℝ) ≤ (∑ b : Fin cs.nBE, ∑ i, ∑ j,
        cBlockAbsWeight (cs.E b) i j * |hermiteEntry6 cs.p 1 t u i j|)
      + ∑ b : Fin cs.nBY, ∑ i, ∑ j,
          cBlockAbsWeight (cs.Y b) i j * |yukawaEntry6 cs.y 1 t u i j| := by
    refine add_nonneg (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg (cBlockAbsWeight_nonneg _ _ _) (abs_nonneg _)) ?_
    exact Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg (cBlockAbsWeight_nonneg _ _ _) (abs_nonneg _)
  have hinv : t⁻¹ ≤ (a0 : ℝ)⁻¹ := by
    have h := one_div_le_one_div_of_le ha0' hat.le
    simpa [one_div] using h
  calc complexOffDiagKernel cs 1 t u
      ≤ t⁻¹ * _ := hK
    _ ≤ (a0 : ℝ)⁻¹ * _ := mul_le_mul_of_nonneg_right hinv hsum0
    _ ≤ (a0 : ℝ)⁻¹ * ((∑ b : Fin cs.nBE, ∑ i, ∑ j,
          cBlockAbsWeight (cs.E b) i j * s6HermPos cs (a0 : ℝ) (thi : ℝ) (U : ℝ) i j)
        + ∑ b : Fin cs.nBY, ∑ i, ∑ j,
          cBlockAbsWeight (cs.Y b) i j * s6YukPos cs (a0 : ℝ) (thi : ℝ) (U : ℝ) i j) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr ha0').le
        exact add_le_add hHle hYle
    _ = posTailSpecBound cs (a0 : ℝ) (thi : ℝ) (U : ℝ) := rfl
    _ ≤ (den : ℝ) := hbd


/-! ### The signed direct contact column of the zero-endpoint tail -/

/-- **Gaussian decay beats the slowest Yukawa exponential**: with `a ≤ p U/2` and `p U² ≥ 2`,
`e^{-p u²/2} ≤ U e^{-a u}/u` for every `u ≥ U`.  Proved elementarily from
`u/U = 1 + (u-U)/U ≤ exp((u-U)/U) ≤ exp(p u²/2 - a u)`. -/
theorem gauss_decay_le_slow {p a U u : ℝ} (hU : 0 < U) (huU : U ≤ u)
    (ha : 0 ≤ a) (hcond : a ≤ p * U / 2) (hwide : 2 ≤ p * U ^ 2) :
    Real.exp (-(p * u ^ 2 / 2)) ≤ U * Real.exp (-a * u) / u := by
  have hu : (0 : ℝ) < u := lt_of_lt_of_le hU huU
  have h1 : u / U ≤ Real.exp ((u - U) / U) := by
    have h2 : 1 + (u - U) / U ≤ Real.exp ((u - U) / U) := by
      have h := Real.add_one_le_exp ((u - U) / U)
      linarith
    have h3 : 1 + (u - U) / U = u / U := by field_simp; ring
    linarith
  have h4 : (u - U) / U ≤ p * u ^ 2 / 2 - a * u := by
    rcases eq_or_lt_of_le huU with heq | hlt
    · rw [← heq]
      have hz : ((U - U) / U : ℝ) = 0 := by ring
      rw [hz]
      have hAU : a * U ≤ p * U ^ 2 / 2 := by nlinarith [hcond, hU.le]
      linarith
    · rw [div_le_iff₀ hU]
      have hpu : 2 ≤ p * U * u := by nlinarith [hwide, hU.le, huU]
      have hstep : (p * u ^ 2 / 2 - a * u) * U ≥ (u - U) := by
        have ha' : a * u ≤ (p * U / 2) * u := by nlinarith [ha, hcond, hu]
        have hfac : (p * u ^ 2 / 2 - (p * U / 2) * u) * U = (u - U) * (p * U * u / 2) := by ring
        have h1' : (p * u ^ 2 / 2 - a * u) * U ≥ (p * u ^ 2 / 2 - (p * U / 2) * u) * U := by
          nlinarith [ha']
        have h2' : (1 : ℝ) ≤ p * U * u / 2 := by linarith
        have h3' : (u - U) ≤ (u - U) * (p * U * u / 2) := by nlinarith [hlt.le]
        linarith
      exact hstep
  have h5 : Real.exp ((u - U) / U) ≤ Real.exp (p * u ^ 2 / 2 - a * u) := Real.exp_le_exp.mpr h4
  have h6 : u / U ≤ Real.exp (p * u ^ 2 / 2 - a * u) := le_trans h1 h5
  have h7 : u ≤ Real.exp (p * u ^ 2 / 2 - a * u) * U := by
    have := mul_le_mul_of_nonneg_right h6 hU.le
    rwa [div_mul_cancel₀ u hU.ne'] at this
  have h8 : (Real.exp (p * u ^ 2 / 2 - a * u) * U) * Real.exp (-(p * u ^ 2 / 2))
      = U * Real.exp (-a * u) := by
    have e : p * u ^ 2 / 2 - a * u + -(p * u ^ 2 / 2) = -a * u := by ring
    calc (Real.exp (p * u ^ 2 / 2 - a * u) * U) * Real.exp (-(p * u ^ 2 / 2))
        = U * (Real.exp (p * u ^ 2 / 2 - a * u) * Real.exp (-(p * u ^ 2 / 2))) := by ring
      _ = U * Real.exp (-a * u) := by rw [← Real.exp_add, e]
  have h9 : u * Real.exp (-(p * u ^ 2 / 2)) ≤ U * Real.exp (-a * u) := by
    calc u * Real.exp (-(p * u ^ 2 / 2))
        ≤ (Real.exp (p * u ^ 2 / 2 - a * u) * U) * Real.exp (-(p * u ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le
      _ = U * Real.exp (-a * u) := h8
  rw [le_div_iff₀ hu]
  linarith [h9]

section
open Classical

/-- Signed slowest-rate coefficient of a Yukawa block's direct contact column: for the real base
mode `phasor 0` the exact signed sum `∑_l Re(star v_l v₀_l)`, and for every other mode the
absolute weight (which dominates the modulus of the modulated sum). -/
noncomputable def cBlockSlowestCoeff {ι : Type} [Fintype ι] (B : CBlock ι) (i : Option ι) : ℝ :=
  if B.mode = CMode.phasor 0 then ∑ l, (star (B.coeff l i) * B.coeff l none).re
  else cBlockAbsWeight B i none

/-- The modulated direct coefficient is dominated by the absolute weight. -/
theorem cBlockCoeff_sum_le_abs {ι : Type} [Fintype ι] (B : CBlock ι) (i : Option ι) (t : ℝ) :
    (∑ l : Fin B.rank, (B.mode.factor t * (star (B.coeff l i) * B.coeff l none)).re)
      ≤ cBlockAbsWeight B i none := by
  refine (Finset.sum_le_sum fun l _ => Complex.re_le_norm _).trans ?_
  rw [cBlockAbsWeight]
  refine Finset.sum_le_sum fun l _ => ?_
  have h1 : ‖B.mode.factor t * (star (B.coeff l i) * B.coeff l none)‖
      = ‖B.mode.factor t‖ * (‖B.coeff l i‖ * ‖B.coeff l none‖) := by
    rw [norm_mul, norm_mul, norm_star]
  rw [h1]
  calc ‖B.mode.factor t‖ * (‖B.coeff l i‖ * ‖B.coeff l none‖)
      ≤ 1 * (‖B.coeff l i‖ * ‖B.coeff l none‖) :=
        mul_le_mul_of_nonneg_right (CMode.factor_norm_le_one B.mode t) (by positivity)
    _ = ‖B.coeff l i‖ * ‖B.coeff l none‖ := one_mul _

/-- The modulated direct coefficient is dominated by the signed slowest-rate coefficient. -/
theorem cBlockCoeff_sum_le_slowest {ι : Type} [Fintype ι] (B : CBlock ι) (i : Option ι) (t : ℝ) :
    (∑ l : Fin B.rank, (B.mode.factor t * (star (B.coeff l i) * B.coeff l none)).re)
      ≤ cBlockSlowestCoeff B i := by
  by_cases hm : B.mode = CMode.phasor 0
  · have hfac : ∀ l : Fin B.rank, B.mode.factor t = 1 := by
      intro l
      rw [hm]
      simp only [CMode.factor, phase_zero]
    simp only [cBlockSlowestCoeff]
    rw [ite_eq_left hm]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [hfac l, one_mul]
  · simp only [cBlockSlowestCoeff]
    rw [ite_eq_right hm]
    exact cBlockCoeff_sum_le_abs B i t

end

theorem cBlockDirectCol_yukawa_eq {n : ℕ} (B : CBlock (Fin n)) (l : Fin B.rank)
    (y : Fin n → ℝ) (t u : ℝ) :
    cBlockDirectCol B l (yukawaEntry6 y) 1 t u
      = ∑ i : Fin n, star (B.coeff l (some i)) * B.coeff l none
          * (PerdewSunSchurPSD.yukawaSingle (y i) u : ℂ) := by
  unfold cBlockDirectCol
  exact Finset.sum_congr rfl fun i _ => by simp only [yukawaEntry6, mul_one]


/-- `yukawaSingle` in closed form (it is positive for positive rate and radius). -/
theorem yukawaSingle_eq_div {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    PerdewSunSchurPSD.yukawaSingle a u
      = a ^ 2 * Real.exp (-a * u) / (4 * Real.pi * u) := by
  rw [← yukawaSingle_abs_eq ha hu, abs_of_pos (yukawaSingle_pos ha hu)]

/-- Split a double `Option` sum into the `(none, some)` and `(some, some)` pieces. -/
theorem sum_option_option_nondirect {ι : Type} [Fintype ι] (W F : Option ι → Option ι → ℝ)
    (h00 : F none none = 0) (hsn : ∀ i, F (some i) none = 0) :
    (∑ i, ∑ j, W i j * F i j)
      = (∑ j : ι, W none (some j) * F none (some j))
        + ∑ i : ι, ∑ j : ι, W (some i) (some j) * F (some i) (some j) := by
  have hrow : ∀ i : Option ι,
      (∑ j : Option ι, W i j * F i j)
        = W i none * F i none + ∑ j : ι, W i (some j) * F i (some j) :=
    fun i => Fintype.sum_option _
  simp only [hrow, h00, mul_zero, zero_add, hsn, Finset.sum_add_distrib, Finset.sum_const_zero,
    add_zero, Fintype.sum_option]

/-! ### The finite-coefficient zero-endpoint tail bound -/

/-- Majorant of `t⁻¹ ‖hermiteEntry6‖` on the zero-endpoint tail slab: the `t³` dilation of the
`(none, some)` and `(some, some)` entries cancels one factor of `t`, leaving `t² ≤ thi²`. -/
def s6HermZeroND (cs : ComplexCertSpec) (thi : ℝ) :
    Option (Fin cs.nE × Fin 7) → Option (Fin cs.nE × Fin 7) → ℝ
  | none, none => 0
  | some _, none => 0
  | none, some (j, l) => thi ^ 2 * s6Pi32 (cs.p j) * s6PolyBound l.val
  | some (_, k), some (j, l) => thi ^ 2 * s6Pi32 (cs.p j) * s6PolyBound (k.val + l.val)

theorem s6HermZeroND_none_none (cs : ComplexCertSpec) (thi : ℝ) :
    s6HermZeroND cs thi none none = 0 := rfl

theorem s6HermZeroND_some_none (cs : ComplexCertSpec) (thi : ℝ)
    (i : Fin cs.nE × Fin 7) : s6HermZeroND cs thi (some i) none = 0 := rfl

theorem s6HermZeroND_none_some (cs : ComplexCertSpec) (thi : ℝ) (j : Fin cs.nE) (l : Fin 7) :
    s6HermZeroND cs thi none (some (j, l)) = thi ^ 2 * s6Pi32 (cs.p j) * s6PolyBound l.val := rfl

theorem s6HermZeroND_some_some (cs : ComplexCertSpec) (thi : ℝ) (i : Fin cs.nE) (k : Fin 7)
    (j : Fin cs.nE) (l : Fin 7) :
    s6HermZeroND cs thi (some (i, k)) (some (j, l))
      = thi ^ 2 * s6Pi32 (cs.p j) * s6PolyBound (k.val + l.val) := rfl

/-- Majorant of `t⁻¹ ‖yukawaEntry6‖` on the zero-endpoint tail slab. -/
def s6YukZeroND (cs : ComplexCertSpec) (thi U : ℝ) :
    Option (Fin cs.nY) → Option (Fin cs.nY) → ℝ
  | none, none => 0
  | some _, none => 0
  | none, some j => (cs.y j) ^ 2 * thi / (4 * Real.pi * U)
  | some i, some j => (cs.y i) * (cs.y j) ^ 2 * thi / (4 * Real.pi)

theorem s6YukZeroND_none_none (cs : ComplexCertSpec) (thi U : ℝ) :
    s6YukZeroND cs thi U none none = 0 := rfl

theorem s6YukZeroND_some_none (cs : ComplexCertSpec) (thi U : ℝ) (i : Fin cs.nY) :
    s6YukZeroND cs thi U (some i) none = 0 := rfl

theorem s6YukZeroND_none_some (cs : ComplexCertSpec) (thi U : ℝ) (j : Fin cs.nY) :
    s6YukZeroND cs thi U none (some j) = (cs.y j) ^ 2 * thi / (4 * Real.pi * U) := rfl

theorem s6YukZeroND_some_some (cs : ComplexCertSpec) (thi U : ℝ) (i j : Fin cs.nY) :
    s6YukZeroND cs thi U (some i) (some j)
      = (cs.y i) * (cs.y j) ^ 2 * thi / (4 * Real.pi) := rfl

theorem hermiteEntry6_inv_abs_none_some {cs : ComplexCertSpec} {t u thi : ℝ}
    (ht : 0 < t) (ht1 : t ≤ thi) (_hthi : 0 ≤ thi) (j : Fin cs.nE) (l : Fin 7) :
    t⁻¹ * |hermiteEntry6 cs.p 1 t u none (some (j, l))|
      ≤ s6HermZeroND cs thi none (some (j, l)) := by
  have ht2 : t ^ 2 ≤ thi ^ 2 := pow_le_pow_left₀ ht.le ht1 2
  rw [show t⁻¹ * |hermiteEntry6 cs.p 1 t u none (some (j, l))|
        = t⁻¹ * |hermiteSingle6 (cs.p j * t ^ 2) l.val u| from rfl, s6HermZeroND_none_some]
  have h1 := hermiteSingle6_abs_le (mul_pos (cs.p_pos j) (pow_pos ht 2)) l.val u
  rw [s6Pi32_mul_sq (cs.p_pos j) ht] at h1
  have hA : (0 : ℝ) ≤ s6Pi32 (cs.p j) * s6PolyBound l.val :=
    mul_nonneg (s6Pi32_nonneg (cs.p_pos j).le) (s6PolyBound_nonneg _)
  have h2 : t⁻¹ * (t ^ 3 * s6Pi32 (cs.p j) * s6PolyBound l.val)
      = t ^ 2 * (s6Pi32 (cs.p j) * s6PolyBound l.val) := by
    field_simp
  calc t⁻¹ * |hermiteSingle6 (cs.p j * t ^ 2) l.val u|
      ≤ t⁻¹ * (t ^ 3 * s6Pi32 (cs.p j) * s6PolyBound l.val) :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt (inv_pos.mpr ht))
    _ = t ^ 2 * (s6Pi32 (cs.p j) * s6PolyBound l.val) := h2
    _ ≤ thi ^ 2 * (s6Pi32 (cs.p j) * s6PolyBound l.val) := mul_le_mul_of_nonneg_right ht2 hA
    _ = thi ^ 2 * s6Pi32 (cs.p j) * s6PolyBound l.val := by ring

theorem hermiteEntry6_inv_abs_some_some {cs : ComplexCertSpec} {t u thi : ℝ}
    (ht : 0 < t) (ht1 : t ≤ thi) (hu : 0 < u) (i : Fin cs.nE) (k : Fin 7)
    (j : Fin cs.nE) (l : Fin 7) :
    t⁻¹ * |hermiteEntry6 cs.p 1 t u (some (i, k)) (some (j, l))|
      ≤ s6HermZeroND cs thi (some (i, k)) (some (j, l)) := by
  have ht2 : t ^ 2 ≤ thi ^ 2 := pow_le_pow_left₀ ht.le ht1 2
  rw [show t⁻¹ * |hermiteEntry6 cs.p 1 t u (some (i, k)) (some (j, l))|
        = t⁻¹ * |hermitePair6 (cs.p i * 1 ^ 2) (cs.p j * t ^ 2) k.val l.val u| from rfl,
    s6HermZeroND_some_some]
  have h1 := hermitePair6_abs_le_min (X := 0) (r := u)
    (mul_pos (cs.p_pos i) (pow_pos one_pos 2)) (mul_pos (cs.p_pos j) (pow_pos ht 2))
    k.val l.val (le_refl (0:ℝ)) hu.le
  have hstep : |hermitePair6 (cs.p i * 1 ^ 2) (cs.p j * t ^ 2) k.val l.val u|
      ≤ s6Pi32 (min (cs.p i * 1 ^ 2) (cs.p j * t ^ 2)) * s6PolyBound (k.val + l.val) := by
    refine h1.trans ?_
    simp
  have h2 : s6Pi32 (min (cs.p i * 1 ^ 2) (cs.p j * t ^ 2)) ≤ s6Pi32 (cs.p j * t ^ 2) := by
    unfold s6Pi32
    refine Real.rpow_le_rpow (div_nonneg ?_ Real.pi_pos.le)
      (div_le_div_of_nonneg_right (min_le_right _ _) Real.pi_pos.le) (by norm_num)
    exact le_min (mul_nonneg (cs.p_pos i).le (pow_nonneg zero_le_one 2))
      (mul_nonneg (cs.p_pos j).le (sq_nonneg t))
  have h3 : s6Pi32 (cs.p j * t ^ 2) = t ^ 3 * s6Pi32 (cs.p j) := s6Pi32_mul_sq (cs.p_pos j) ht
  have hA : (0 : ℝ) ≤ s6Pi32 (cs.p j) * s6PolyBound (k.val + l.val) :=
    mul_nonneg (s6Pi32_nonneg (cs.p_pos j).le) (s6PolyBound_nonneg _)
  have hbound : t⁻¹ * |hermitePair6 (cs.p i * 1 ^ 2) (cs.p j * t ^ 2) k.val l.val u|
      ≤ t ^ 2 * (s6Pi32 (cs.p j) * s6PolyBound (k.val + l.val)) := by
    refine (mul_le_mul_of_nonneg_left hstep (le_of_lt (inv_pos.mpr ht))).trans ?_
    have h1' : t⁻¹ * (s6Pi32 (min (cs.p i * 1 ^ 2) (cs.p j * t ^ 2))
          * s6PolyBound (k.val + l.val))
        ≤ t⁻¹ * (s6Pi32 (cs.p j * t ^ 2) * s6PolyBound (k.val + l.val)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (s6PolyBound_nonneg _))
        (le_of_lt (inv_pos.mpr ht))
    refine h1'.trans ?_
    rw [h3]
    refine le_of_eq ?_
    field_simp
  refine hbound.trans ?_
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right ht2 hA

theorem yukawaEntry6_inv_abs_none_some {cs : ComplexCertSpec} {t u thi U : ℝ}
    (ht : 0 < t) (ht1 : t ≤ thi) (hthi : 0 ≤ thi) (hU : 0 < U) (huU : U ≤ u) (j : Fin cs.nY) :
    t⁻¹ * |yukawaEntry6 cs.y 1 t u none (some j)| ≤ s6YukZeroND cs thi U none (some j) := by
  have hu : (0 : ℝ) < u := lt_of_lt_of_le hU huU
  have hb0 : (0 : ℝ) < cs.y j * t := mul_pos (cs.y_pos j) ht
  rw [show t⁻¹ * |yukawaEntry6 cs.y 1 t u none (some j)|
        = t⁻¹ * |PerdewSunSchurPSD.yukawaSingle (cs.y j * t) u| from rfl,
    s6YukZeroND_none_some, yukawaSingle_eq_div hb0 hu,
    abs_of_pos (div_pos (mul_pos (pow_pos hb0 2) (Real.exp_pos _)) (by positivity))]
  have hstep : t⁻¹ * ((cs.y j * t) ^ 2 * Real.exp (-(cs.y j * t) * u) / (4 * Real.pi * u))
      = (cs.y j) ^ 2 * t * Real.exp (-(cs.y j * t) * u) / (4 * Real.pi * u) := by
    field_simp
  rw [hstep]
  have hexp : Real.exp (-(cs.y j * t) * u) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [mul_pos hb0 hu]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : (0 : ℝ) < 4 * Real.pi := by positivity
  calc (cs.y j) ^ 2 * t * Real.exp (-(cs.y j * t) * u) * (4 * Real.pi * U)
      ≤ (cs.y j) ^ 2 * thi * 1 * (4 * Real.pi * U) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left ht1 (sq_nonneg _)) hexp
          (Real.exp_pos _).le (by positivity)
    _ = (cs.y j) ^ 2 * thi * (4 * Real.pi * U) := by ring
    _ ≤ (cs.y j) ^ 2 * thi * (4 * Real.pi * u) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [h4, huU]

theorem yukawaEntry6_inv_abs_some_some {cs : ComplexCertSpec} {t u thi U : ℝ}
    (ht : 0 < t) (ht1 : t ≤ thi) (_hthi : 0 ≤ thi) (_hthi1 : thi ≤ 1) (hU : 0 < U)
    (huU : U ≤ u) (i j : Fin cs.nY) :
    t⁻¹ * |yukawaEntry6 cs.y 1 t u (some i) (some j)|
      ≤ s6YukZeroND cs thi U (some i) (some j) := by
  have hu : (0 : ℝ) < u := lt_of_lt_of_le hU huU
  have ha0 : (0 : ℝ) < cs.y i := cs.y_pos i
  have hb0 : (0 : ℝ) < cs.y j * t := mul_pos (cs.y_pos j) ht
  rw [show t⁻¹ * |yukawaEntry6 cs.y 1 t u (some i) (some j)|
        = t⁻¹ * |PerdewSunSchurPSD.yukawaPair (cs.y i * 1) (cs.y j * t) u| from rfl,
    s6YukZeroND_some_some]
  have hp := yukawaPair_abs_le (a := cs.y i * 1) (b := cs.y j * t) (by simpa using ha0) hb0 hu
  have hexp : Real.exp (-min (cs.y i * 1) (cs.y j * t) * u) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have h1 : (0 : ℝ) < min (cs.y i * 1) (cs.y j * t) :=
      lt_min (by simpa using ha0) hb0
    nlinarith [mul_pos h1 hu]
  have hcoef : (0 : ℝ) ≤ (cs.y i * 1) ^ 2 * (cs.y j * t) ^ 2
      / (4 * Real.pi * (cs.y i * 1 + cs.y j * t)) := by
    have hden : (0 : ℝ) < 4 * Real.pi * (cs.y i * 1 + cs.y j * t) := by positivity
    exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hden.le
  have hbound : t⁻¹ * |PerdewSunSchurPSD.yukawaPair (cs.y i * 1) (cs.y j * t) u|
      ≤ t⁻¹ * ((cs.y i * 1) ^ 2 * (cs.y j * t) ^ 2
          / (4 * Real.pi * (cs.y i * 1 + cs.y j * t))) := by
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (inv_pos.mpr ht))
    refine hp.trans ?_
    simpa [mul_one] using mul_le_mul_of_nonneg_left hexp hcoef
  refine hbound.trans ?_
  have hden : (0 : ℝ) < cs.y i * 1 + cs.y j * t := by positivity
  have hfrac : (cs.y i * 1) ^ 2 * (cs.y j * t) ^ 2 / (cs.y i * 1 + cs.y j * t)
      ≤ (cs.y i) * (cs.y j) ^ 2 * t ^ 2 := by
    rw [div_le_iff₀ hden]
    have h1 : (cs.y i * 1) ^ 2 * (cs.y j * t) ^ 2
        = (cs.y i) * (cs.y j) ^ 2 * t ^ 2 * (cs.y i) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (by linarith [hb0.le]) (by positivity)
  have hrew : t⁻¹ * ((cs.y i * 1) ^ 2 * (cs.y j * t) ^ 2
        / (4 * Real.pi * (cs.y i * 1 + cs.y j * t)))
      = t⁻¹ * ((cs.y i * 1) ^ 2 * (cs.y j * t) ^ 2 / (cs.y i * 1 + cs.y j * t))
        / (4 * Real.pi) := by
    field_simp
  rw [hrew]
  have h4 : (0 : ℝ) < 4 * Real.pi := by positivity
  refine div_le_div_of_nonneg_right ?_ h4.le
  calc t⁻¹ * ((cs.y i * 1) ^ 2 * (cs.y j * t) ^ 2 / (cs.y i * 1 + cs.y j * t))
      ≤ t⁻¹ * ((cs.y i) * (cs.y j) ^ 2 * t ^ 2) :=
        mul_le_mul_of_nonneg_left hfrac (le_of_lt (inv_pos.mpr ht))
    _ = (cs.y i) * (cs.y j) ^ 2 * t := by
        field_simp
    _ ≤ (cs.y i) * (cs.y j) ^ 2 * thi :=
        mul_le_mul_of_nonneg_left ht1 (by positivity)

/-- **Finite-coefficient zero-endpoint tail bound** of the non-direct entries. -/
def zeroTailNonDirectBound (cs : ComplexCertSpec) (thi U : ℝ) : ℝ :=
  (∑ b : Fin cs.nBE, ∑ i, ∑ j, cBlockAbsWeight (cs.E b) i j * s6HermZeroND cs thi i j)
    + ∑ b : Fin cs.nBY, ∑ i, ∑ j, cBlockAbsWeight (cs.Y b) i j * s6YukZeroND cs thi U i j

/-! ### The signed sign condition on the direct contact column -/

/-- Hermite contact charge of the direct column, expressed in the units
`e^{-a₀ u}/(4π u)` of the slowest Yukawa mode. -/
def s6DirectHermCharge (cs : ComplexCertSpec) (U : ℝ) : ℝ :=
  4 * Real.pi * U * (∑ b : Fin cs.nBE, ∑ i, ∑ k,
    cBlockAbsWeight (cs.E b) (some (i, k)) none * s6Pi32 (cs.p i) * s6PolyBound k.val)

/-- Signed charge of the slowest Yukawa rate of the direct column. -/
def s6DirectSlowest (cs : ComplexCertSpec) (i0 : Fin cs.nY) : ℝ :=
  (cs.y i0) ^ 2 * (∑ b : Fin cs.nBY, cBlockSlowestCoeff (cs.Y b) (some i0))

/-- Absolute charge of the strictly faster Yukawa rates of the direct column. -/
def s6DirectFaster (cs : ComplexCertSpec) (i0 : Fin cs.nY) (U : ℝ) : ℝ :=
  ∑ i : Fin cs.nY, if i = i0 then 0 else
    (cs.y i) ^ 2 * Real.exp (-((cs.y i) - (cs.y i0)) * U)
      * (∑ b : Fin cs.nBY, cBlockAbsWeight (cs.Y b) (some i) none)

/-- **Total finite-coefficient charge of the direct contact column**: the Hermite contact term
dominated by the slowest Yukawa exponential, the signed slowest-rate term, and the absolute
faster-rate terms. -/
def directTailCharge (cs : ComplexCertSpec) (i0 : Fin cs.nY) (U : ℝ) : ℝ :=
  s6DirectHermCharge cs U + s6DirectSlowest cs i0 + s6DirectFaster cs i0 U

/-- **Finite-coefficient sign condition on the direct contact column.**  Either every direct
entry vanishes, or there is a slowest Yukawa rate `i0` with a nonpositive total charge — the Hermite
widths large enough (`p_i U² ≥ 13`) and the slowest rate slow enough (`y_i0 ≤ p_i U/2`) that the
Gaussian contact terms are absorbed by the slowest Yukawa exponential. -/
def DirectTailSignOK (cs : ComplexCertSpec) (U : ℝ) : Prop :=
  ((∀ (b : Fin cs.nBE) (l : Fin (cs.E b).rank) (i : Fin cs.nE × Fin 7),
        (cs.E b).v l i = 0 ∨ (cs.E b).v0 l = 0)
    ∧ ∀ (b : Fin cs.nBY) (l : Fin (cs.Y b).rank) (i : Fin cs.nY),
        (cs.Y b).v l i = 0 ∨ (cs.Y b).v0 l = 0)
  ∨ ∃ i0 : Fin cs.nY,
      (∀ i : Fin cs.nY, cs.y i0 ≤ cs.y i)
        ∧ (∀ i : Fin cs.nE, cs.y i0 ≤ cs.p i * U / 2)
        ∧ (∀ i : Fin cs.nE, 13 ≤ cs.p i * U ^ 2)
        ∧ directTailCharge cs i0 U ≤ 0

theorem re_mul_ofReal (z : ℂ) (c : ℝ) : (z * (c : ℂ)).re = z.re * c := by
  simp [Complex.mul_re]

theorem cBlockRealNonDirect_le_of_entry_le {ι : Type} [Fintype ι] (B : CBlock ι)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) (M : Option ι → Option ι → ℝ)
    {t u : ℝ} (ht : 0 < t) (h00 : M none none = 0) (hsn : ∀ i, M (some i) none = 0)
    (hM1 : ∀ j, t⁻¹ * |K 1 t u none (some j)| ≤ M none (some j))
    (hM2 : ∀ i j, t⁻¹ * |K 1 t u (some i) (some j)| ≤ M (some i) (some j)) :
    cBlockRealNonDirect B K 1 t u ≤ ∑ i, ∑ j, cBlockAbsWeight B i j * M i j := by
  have hA : t⁻¹ * (∑ j : ι, cBlockAbsWeight B none (some j) * |K 1 t u none (some j)|)
      = ∑ j : ι, cBlockAbsWeight B none (some j) * (t⁻¹ * |K 1 t u none (some j)|) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hB : t⁻¹ * (∑ i : ι, ∑ j : ι,
        cBlockAbsWeight B (some i) (some j) * |K 1 t u (some i) (some j)|)
      = ∑ i : ι, ∑ j : ι,
        cBlockAbsWeight B (some i) (some j) * (t⁻¹ * |K 1 t u (some i) (some j)|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  calc cBlockRealNonDirect B K 1 t u
      ≤ t⁻¹ * ((∑ j : ι, cBlockAbsWeight B none (some j) * |K 1 t u none (some j)|)
          + ∑ i : ι, ∑ j : ι,
              cBlockAbsWeight B (some i) (some j) * |K 1 t u (some i) (some j)|) :=
        (le_abs_self _).trans (abs_cBlockRealNonDirect_le B K ht)
    _ = t⁻¹ * (∑ j : ι, cBlockAbsWeight B none (some j) * |K 1 t u none (some j)|)
        + t⁻¹ * (∑ i : ι, ∑ j : ι,
              cBlockAbsWeight B (some i) (some j) * |K 1 t u (some i) (some j)|) := by
        rw [mul_add]
    _ = ∑ j : ι, cBlockAbsWeight B none (some j) * (t⁻¹ * |K 1 t u none (some j)|)
        + ∑ i : ι, ∑ j : ι,
              cBlockAbsWeight B (some i) (some j) * (t⁻¹ * |K 1 t u (some i) (some j)|) := by
        rw [hA, hB]
    _ ≤ ∑ j : ι, cBlockAbsWeight B none (some j) * M none (some j)
        + ∑ i : ι, ∑ j : ι, cBlockAbsWeight B (some i) (some j) * M (some i) (some j) := by
        refine add_le_add ?_ ?_
        · exact Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hM1 j) (cBlockAbsWeight_nonneg _ _ _)
        · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hM2 i j) (cBlockAbsWeight_nonneg _ _ _)
    _ = ∑ i, ∑ j, cBlockAbsWeight B i j * M i j := by
        rw [sum_option_option_nondirect (cBlockAbsWeight B) M h00 hsn]

theorem zeroTailNonDirectKernel_le_of_bound (cs : ComplexCertSpec) {t u thi U : ℝ}
    (ht : 0 < t) (ht1 : t ≤ thi) (hthi : 0 ≤ thi) (hthi1 : thi ≤ 1)
    (hU : 0 < U) (huU : U ≤ u) :
    complexNonDirectKernel cs t u ≤ zeroTailNonDirectBound cs thi U := by
  have hu : (0 : ℝ) < u := lt_of_lt_of_le hU huU
  have hHerm : ∀ b : Fin cs.nBE,
      cBlockRealNonDirect (cs.E b) (hermiteEntry6 cs.p) 1 t u
        ≤ ∑ i, ∑ j, cBlockAbsWeight (cs.E b) i j * s6HermZeroND cs thi i j := by
    intro b
    refine cBlockRealNonDirect_le_of_entry_le (cs.E b) (hermiteEntry6 cs.p)
      (s6HermZeroND cs thi) ht (s6HermZeroND_none_none cs thi)
      (s6HermZeroND_some_none cs thi) ?_ ?_
    · intro j
      exact hermiteEntry6_inv_abs_none_some ht ht1 hthi j.1 j.2
    · intro i j
      exact hermiteEntry6_inv_abs_some_some ht ht1 hu i.1 i.2 j.1 j.2
  have hYuk : ∀ b : Fin cs.nBY,
      cBlockRealNonDirect (cs.Y b) (yukawaEntry6 cs.y) 1 t u
        ≤ ∑ i, ∑ j, cBlockAbsWeight (cs.Y b) i j * s6YukZeroND cs thi U i j := by
    intro b
    refine cBlockRealNonDirect_le_of_entry_le (cs.Y b) (yukawaEntry6 cs.y)
      (s6YukZeroND cs thi U) ht (s6YukZeroND_none_none cs thi U)
      (s6YukZeroND_some_none cs thi U) ?_ ?_
    · intro j
      exact yukawaEntry6_inv_abs_none_some ht ht1 hthi hU huU j
    · intro i j
      exact yukawaEntry6_inv_abs_some_some ht ht1 hthi hthi1 hU huU i j
  unfold complexNonDirectKernel zeroTailNonDirectBound
  exact add_le_add (Finset.sum_le_sum fun b _ => hHerm b)
    (Finset.sum_le_sum fun b _ => hYuk b)


/-- **Exact signed expansion of the Yukawa direct column of one block** in the units of the
single-rate Yukawa kernel `yukawaSingle`. -/
theorem cBlockRealDirect_yukawa_eq {n : ℕ} (B : CBlock (Fin n)) (y : Fin n → ℝ)
    {t u : ℝ} (ht : 0 < t) :
    t * cBlockRealDirect B (yukawaEntry6 y) 1 t u
      = ∑ i : Fin n, (∑ l : Fin B.rank,
          (B.mode.factor t * (star (B.coeff l (some i)) * B.coeff l none)).re)
          * PerdewSunSchurPSD.yukawaSingle (y i) u := by
  have htne : t ≠ 0 := ht.ne'
  have hker : cBlockRealDirect B (yukawaEntry6 y) 1 t u
      = ∑ l : Fin B.rank, ((((t⁻¹ : ℝ)) : ℂ) *
          (B.mode.factor (t / 1) * cBlockDirectCol B l (yukawaEntry6 y) 1 t u)).re := by
    unfold cBlockRealDirect cBlockKernelDirect
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show ((1 * t : ℝ) : ℂ)⁻¹ = (((t⁻¹ : ℝ)) : ℂ) by
      rw [show (1 * t : ℝ) = t by ring, ← Complex.ofReal_inv]]
    rw [show B.mode.factor (t / 1) * (((t⁻¹ : ℝ)) : ℂ)
          * cBlockDirectCol B l (yukawaEntry6 y) 1 t u
        = (((t⁻¹ : ℝ)) : ℂ)
          * (B.mode.factor (t / 1) * cBlockDirectCol B l (yukawaEntry6 y) 1 t u) from by ring]
  have hstep : ∀ l : Fin B.rank,
      t * (((((t⁻¹ : ℝ)) : ℂ) *
          (B.mode.factor (t / 1) * cBlockDirectCol B l (yukawaEntry6 y) 1 t u)).re)
        = (B.mode.factor (t / 1) * cBlockDirectCol B l (yukawaEntry6 y) 1 t u).re := by
    intro l
    rw [re_ofReal_mul, ← mul_assoc, mul_inv_cancel₀ htne, one_mul]
  have hstep2 : ∀ l : Fin B.rank,
      (B.mode.factor (t / 1) * cBlockDirectCol B l (yukawaEntry6 y) 1 t u).re
        = ∑ i : Fin n,
            (B.mode.factor t * (star (B.coeff l (some i)) * B.coeff l none)).re
            * PerdewSunSchurPSD.yukawaSingle (y i) u := by
    intro l
    rw [cBlockDirectCol_yukawa_eq B l y t u, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_one, ← mul_assoc]
    exact re_mul_ofReal _ _
  calc t * cBlockRealDirect B (yukawaEntry6 y) 1 t u
      = t * ∑ l : Fin B.rank, ((((t⁻¹ : ℝ)) : ℂ) *
          (B.mode.factor (t / 1) * cBlockDirectCol B l (yukawaEntry6 y) 1 t u)).re := by
        rw [hker]
    _ = ∑ l : Fin B.rank, t * (((((t⁻¹ : ℝ)) : ℂ) *
          (B.mode.factor (t / 1) * cBlockDirectCol B l (yukawaEntry6 y) 1 t u)).re) := by
        rw [Finset.mul_sum]
    _ = ∑ l : Fin B.rank,
          (B.mode.factor (t / 1) * cBlockDirectCol B l (yukawaEntry6 y) 1 t u).re :=
        Finset.sum_congr rfl fun l _ => hstep l
    _ = ∑ l : Fin B.rank, ∑ i : Fin n,
          (B.mode.factor t * (star (B.coeff l (some i)) * B.coeff l none)).re
          * PerdewSunSchurPSD.yukawaSingle (y i) u :=
        Finset.sum_congr rfl fun l _ => hstep2 l
    _ = ∑ i : Fin n, ∑ l : Fin B.rank,
          (B.mode.factor t * (star (B.coeff l (some i)) * B.coeff l none)).re
          * PerdewSunSchurPSD.yukawaSingle (y i) u := Finset.sum_comm
    _ = ∑ i : Fin n, (∑ l : Fin B.rank,
          (B.mode.factor t * (star (B.coeff l (some i)) * B.coeff l none)).re)
          * PerdewSunSchurPSD.yukawaSingle (y i) u := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]


/-- **Per-block Hermite direct-column bound**: the contact column of a Hermite block is dominated by
the slowest Yukawa exponential `e^{-a u}/(4πu)` with the width of the block as its charge. -/
theorem cBlockRealDirect_hermite_le {n : ℕ} (B : CBlock (Fin n × Fin 7)) (p : Fin n → ℝ)
    (hp : ∀ i, 0 < p i) {a t u U : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (hU : 0 < U) (huU : U ≤ u)
    (hhalf : ∀ i, a ≤ p i * U / 2) (hwide : ∀ i, 2 ≤ p i * U ^ 2) :
    t * cBlockRealDirect B (hermiteEntry6 p) 1 t u
      ≤ Real.exp (-a * u) / (4 * Real.pi * u)
        * (4 * Real.pi * U * ∑ i : Fin n × Fin 7,
            cBlockAbsWeight B (some i) none * (s6Pi32 (p i.1) * s6PolyBound i.2.val)) := by
  have hu : (0 : ℝ) < u := lt_of_lt_of_le hU huU
  have h4piu : (0 : ℝ) < 4 * Real.pi * u := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ h4piu]
  have h1 : t * cBlockRealDirect B (hermiteEntry6 p) 1 t u
      ≤ ∑ i : Fin n × Fin 7,
          cBlockAbsWeight B (some i) none * |hermiteEntry6 p 1 t u (some i) none| := by
    refine (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_cBlockRealDirect_le B (hermiteEntry6 p) ht)) ht.le).trans ?_
    rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  have hentry : ∀ i : Fin n × Fin 7,
      |hermiteEntry6 p 1 t u (some i) none| * (4 * Real.pi * u)
        ≤ 4 * Real.pi * U * (s6Pi32 (p i.1) * s6PolyBound i.2.val) * Real.exp (-a * u) := by
    intro i
    have hsingle : |hermiteEntry6 p 1 t u (some i) none|
        = |hermiteSingle6 (p i.1) i.2.val u| := by
      simp [hermiteEntry6, mul_one]
    have hP : (0 : ℝ) ≤ s6Pi32 (p i.1) * s6PolyBound i.2.val :=
      mul_nonneg (s6Pi32_nonneg (hp i.1).le) (s6PolyBound_nonneg _)
    have hdec := gauss_decay_le_slow (p := p i.1) (a := a) (U := U) (u := u)
      hU huU ha (hhalf i.1) (hwide i.1)
    have hstep : |hermiteSingle6 (p i.1) i.2.val u|
        ≤ s6Pi32 (p i.1) * s6PolyBound i.2.val * (U * Real.exp (-a * u) / u) := by
      refine (hermiteSingle6_abs_le_exp (hp i.1) i.2.val hu.le le_rfl).trans ?_
      exact mul_le_mul_of_nonneg_left hdec hP
    rw [hsingle]
    calc |hermiteSingle6 (p i.1) i.2.val u| * (4 * Real.pi * u)
        ≤ (s6Pi32 (p i.1) * s6PolyBound i.2.val * (U * Real.exp (-a * u) / u))
            * (4 * Real.pi * u) := mul_le_mul_of_nonneg_right hstep h4piu.le
      _ = 4 * Real.pi * U * (s6Pi32 (p i.1) * s6PolyBound i.2.val) * Real.exp (-a * u) := by
          field_simp
  calc (t * cBlockRealDirect B (hermiteEntry6 p) 1 t u) * (4 * Real.pi * u)
      ≤ (∑ i : Fin n × Fin 7,
          cBlockAbsWeight B (some i) none * |hermiteEntry6 p 1 t u (some i) none|)
          * (4 * Real.pi * u) := mul_le_mul_of_nonneg_right h1 h4piu.le
    _ = ∑ i : Fin n × Fin 7, cBlockAbsWeight B (some i) none
          * (|hermiteEntry6 p 1 t u (some i) none| * (4 * Real.pi * u)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i : Fin n × Fin 7, cBlockAbsWeight B (some i) none
          * (4 * Real.pi * U * (s6Pi32 (p i.1) * s6PolyBound i.2.val) * Real.exp (-a * u)) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hentry i) (cBlockAbsWeight_nonneg _ _ _)
    _ = Real.exp (-a * u) * (4 * Real.pi * U * ∑ i : Fin n × Fin 7,
          cBlockAbsWeight B (some i) none * (s6Pi32 (p i.1) * s6PolyBound i.2.val)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring


/-- **Per-block signed Yukawa direct-column bound**: the slowest rate `i0` carries its signed charge
and every strictly faster rate is bounded absolutely, all in the units of the slowest exponential
`e^{-y i0 u}/(4πu)`. -/
theorem cBlockRealDirect_yukawa_le {n : ℕ} (B : CBlock (Fin n)) (y : Fin n → ℝ)
    (hypos : ∀ i, 0 < y i) {t u U : ℝ} (ht : 0 < t) (hU : 0 < U) (huU : U ≤ u)
    (i0 : Fin n) (hslow : ∀ i : Fin n, y i0 ≤ y i) :
    t * cBlockRealDirect B (yukawaEntry6 y) 1 t u
      ≤ Real.exp (-y i0 * u) / (4 * Real.pi * u)
        * ((y i0) ^ 2 * cBlockSlowestCoeff B (some i0)
          + ∑ i : Fin n, if i = i0 then 0 else
              (y i) ^ 2 * Real.exp (-((y i) - (y i0)) * U)
                * cBlockAbsWeight B (some i) none) := by
  have hu : (0 : ℝ) < u := lt_of_lt_of_le hU huU
  have h4piu : (0 : ℝ) < 4 * Real.pi * u := by positivity
  rw [cBlockRealDirect_yukawa_eq B y ht, div_mul_eq_mul_div, le_div_iff₀ h4piu]
  rw [Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have hys0 : PerdewSunSchurPSD.yukawaSingle (y i0) u * (4 * Real.pi * u)
      = (y i0) ^ 2 * Real.exp (-y i0 * u) := by
    rw [yukawaSingle_eq_div (hypos i0) hu, div_mul_cancel₀ _ h4piu.ne']
  have hterm0 : (∑ l : Fin B.rank,
        (B.mode.factor t * (star (B.coeff l (some i0)) * B.coeff l none)).re)
        * PerdewSunSchurPSD.yukawaSingle (y i0) u * (4 * Real.pi * u)
      ≤ Real.exp (-y i0 * u) * ((y i0) ^ 2 * cBlockSlowestCoeff B (some i0)) := by
    have h1 := cBlockCoeff_sum_le_slowest B (some i0) t
    rw [mul_assoc, hys0]
    calc (∑ l : Fin B.rank,
          (B.mode.factor t * (star (B.coeff l (some i0)) * B.coeff l none)).re)
          * ((y i0) ^ 2 * Real.exp (-y i0 * u))
        = (y i0) ^ 2 * Real.exp (-y i0 * u)
            * (∑ l : Fin B.rank,
              (B.mode.factor t * (star (B.coeff l (some i0)) * B.coeff l none)).re) := by ring
      _ ≤ (y i0) ^ 2 * Real.exp (-y i0 * u) * cBlockSlowestCoeff B (some i0) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Real.exp (-y i0 * u) * ((y i0) ^ 2 * cBlockSlowestCoeff B (some i0)) := by ring
  have hterme : ∀ i ∈ Finset.univ.erase i0,
      (∑ l : Fin B.rank,
        (B.mode.factor t * (star (B.coeff l (some i)) * B.coeff l none)).re)
        * PerdewSunSchurPSD.yukawaSingle (y i) u * (4 * Real.pi * u)
      ≤ Real.exp (-y i0 * u)
          * ((y i) ^ 2 * Real.exp (-((y i) - (y i0)) * U)
            * cBlockAbsWeight B (some i) none) := by
    intro i _
    have h1 := cBlockCoeff_sum_le_abs B (some i) t
    have hys : PerdewSunSchurPSD.yukawaSingle (y i) u * (4 * Real.pi * u)
        = (y i) ^ 2 * Real.exp (-y i * u) := by
      rw [yukawaSingle_eq_div (hypos i) hu, div_mul_cancel₀ _ h4piu.ne']
    have hdec : Real.exp (-y i * u)
        ≤ Real.exp (-((y i) - (y i0)) * U) * Real.exp (-y i0 * u) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hk : (0 : ℝ) ≤ y i - y i0 := by linarith [hslow i]
      have hm : (y i - y i0) * (U - u) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hk (by linarith)
      linarith
    calc (∑ l : Fin B.rank,
          (B.mode.factor t * (star (B.coeff l (some i)) * B.coeff l none)).re)
          * PerdewSunSchurPSD.yukawaSingle (y i) u * (4 * Real.pi * u)
        = (∑ l : Fin B.rank,
            (B.mode.factor t * (star (B.coeff l (some i)) * B.coeff l none)).re)
            * (PerdewSunSchurPSD.yukawaSingle (y i) u * (4 * Real.pi * u)) := by ring
      _ = (∑ l : Fin B.rank,
            (B.mode.factor t * (star (B.coeff l (some i)) * B.coeff l none)).re)
            * ((y i) ^ 2 * Real.exp (-y i * u)) := by rw [hys]
      _ ≤ cBlockAbsWeight B (some i) none * ((y i) ^ 2 * Real.exp (-y i * u)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ cBlockAbsWeight B (some i) none
            * ((y i) ^ 2 * (Real.exp (-((y i) - (y i0)) * U) * Real.exp (-y i0 * u))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hdec (by positivity)) (cBlockAbsWeight_nonneg _ _ _)
      _ = Real.exp (-y i0 * u)
            * ((y i) ^ 2 * Real.exp (-((y i) - (y i0)) * U)
              * cBlockAbsWeight B (some i) none) := by ring
  have hsumE : ∑ i ∈ Finset.univ.erase i0,
        (∑ l : Fin B.rank,
          (B.mode.factor t * (star (B.coeff l (some i)) * B.coeff l none)).re)
          * PerdewSunSchurPSD.yukawaSingle (y i) u * (4 * Real.pi * u)
      ≤ ∑ i ∈ Finset.univ.erase i0, Real.exp (-y i0 * u)
          * ((y i) ^ 2 * Real.exp (-((y i) - (y i0)) * U)
            * cBlockAbsWeight B (some i) none) :=
    Finset.sum_le_sum hterme
  have hif : ∑ i ∈ Finset.univ.erase i0,
        ((y i) ^ 2 * Real.exp (-((y i) - (y i0)) * U) * cBlockAbsWeight B (some i) none)
      = ∑ i : Fin n, if i = i0 then 0 else
          ((y i) ^ 2 * Real.exp (-((y i) - (y i0)) * U)
            * cBlockAbsWeight B (some i) none) := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun i => if i = i0 then 0 else
        ((y i) ^ 2 * Real.exp (-((y i) - (y i0)) * U) * cBlockAbsWeight B (some i) none))
      (Finset.mem_univ i0)]
    rw [ite_eq_left rfl, zero_add]
    exact (Finset.sum_congr rfl fun i hi => by
      rw [ite_eq_right (Finset.ne_of_mem_erase hi)]).symm
  have hsumR : ∑ i ∈ Finset.univ.erase i0, Real.exp (-y i0 * u)
        * ((y i) ^ 2 * Real.exp (-((y i) - (y i0)) * U) * cBlockAbsWeight B (some i) none)
      = Real.exp (-y i0 * u) * ∑ i : Fin n, if i = i0 then 0 else
          ((y i) ^ 2 * Real.exp (-((y i) - (y i0)) * U)
            * cBlockAbsWeight B (some i) none) := by
    rw [← hif, Finset.mul_sum]
  refine (add_le_add hterm0 hsumE).trans ?_
  rw [hsumR, mul_add]


/-- The `(i, k)`-flattened Hermite charge of one block equals its `Fin nE × Fin 7` form. -/
theorem s6HermChargeSum_eq (cs : ComplexCertSpec) (b : Fin cs.nBE) :
    (∑ i : Fin cs.nE × Fin 7, cBlockAbsWeight (cs.E b) (some i) none
        * (s6Pi32 (cs.p i.1) * s6PolyBound i.2.val))
      = ∑ i : Fin cs.nE, ∑ k : Fin 7,
          cBlockAbsWeight (cs.E b) (some (i, k)) none * s6Pi32 (cs.p i) * s6PolyBound k.val := by
  rw [← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Exchanging the block sum with the rate sum of the faster-rate charge. -/
theorem sum_ite_mul_sum {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (i0 : ι) (A : ι → ℝ)
    (W : κ → ι → ℝ) :
    (∑ b : κ, ∑ i : ι, if i = i0 then 0 else A i * W b i)
      = ∑ i : ι, if i = i0 then 0 else A i * ∑ b : κ, W b i := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = i0
  · simp [h]
  · have hif : ∀ x : κ, (if i = i0 then (0 : ℝ) else A i * W x i) = A i * W x i :=
      fun x => ite_eq_right h
    have hR : (if i = i0 then (0 : ℝ) else A i * ∑ b : κ, W b i) = A i * ∑ b : κ, W b i :=
      ite_eq_right h
    rw [Finset.sum_congr rfl fun x _ => hif x, hR, Finset.mul_sum]

/-- **The signed direct contract column is nonpositive on the tail slab** once the finite-coefficient
sign condition holds: the Gaussian contact terms are absorbed by the slowest Yukawa exponential and
the remaining faster rates are bounded absolutely. -/
theorem directTailNonpos_of_signOK (cs : ComplexCertSpec) {U thi : ℝ} (hU : 0 < U)
    (hSign : DirectTailSignOK cs U) : DirectTailNonpos cs U thi := by
  intro t u ht htu huU
  rcases hSign with ⟨hE0, hY0⟩ | ⟨i0, hslow, hhalf, hwide, hcharge⟩
  · have hE : ∀ b : Fin cs.nBE,
        cBlockRealDirect (cs.E b) (hermiteEntry6 cs.p) 1 t u = 0 := by
      intro b
      have hcol : ∀ l : Fin (cs.E b).rank,
          cBlockDirectCol (cs.E b) l (hermiteEntry6 cs.p) 1 t u = 0 := by
        intro l
        unfold cBlockDirectCol
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [CBlock.coeff]
        rcases hE0 b l i with h | h
        · rw [h, star_zero, zero_mul, zero_mul]
        · rw [h, mul_zero, zero_mul]
      unfold cBlockRealDirect cBlockKernelDirect
      rw [Complex.re_sum]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [hcol l]
      simp
    have hY : ∀ b : Fin cs.nBY,
        cBlockRealDirect (cs.Y b) (yukawaEntry6 cs.y) 1 t u = 0 := by
      intro b
      have hcol : ∀ l : Fin (cs.Y b).rank,
          cBlockDirectCol (cs.Y b) l (yukawaEntry6 cs.y) 1 t u = 0 := by
        intro l
        unfold cBlockDirectCol
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [CBlock.coeff]
        rcases hY0 b l i with h | h
        · rw [h, star_zero, zero_mul, zero_mul]
        · rw [h, mul_zero, zero_mul]
      unfold cBlockRealDirect cBlockKernelDirect
      rw [Complex.re_sum]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [hcol l]
      simp
    unfold complexDirectCol
    rw [Finset.sum_eq_zero fun b _ => hE b, Finset.sum_eq_zero fun b _ => hY b]
    simp
  · have hu : (0 : ℝ) < u := lt_of_lt_of_le hU huU
    have ha : (0 : ℝ) ≤ cs.y i0 := (cs.y_pos i0).le
    have hw : ∀ i : Fin cs.nE, 2 ≤ cs.p i * U ^ 2 := fun i => by linarith [hwide i]
    have hHerm : (∑ b : Fin cs.nBE,
          t * cBlockRealDirect (cs.E b) (hermiteEntry6 cs.p) 1 t u)
        ≤ Real.exp (-cs.y i0 * u) / (4 * Real.pi * u) * s6DirectHermCharge cs U := by
      have hsum : (∑ b : Fin cs.nBE,
            t * cBlockRealDirect (cs.E b) (hermiteEntry6 cs.p) 1 t u)
          ≤ ∑ b : Fin cs.nBE, Real.exp (-cs.y i0 * u) / (4 * Real.pi * u)
              * (4 * Real.pi * U * ∑ i : Fin cs.nE × Fin 7,
                cBlockAbsWeight (cs.E b) (some i) none
                  * (s6Pi32 (cs.p i.1) * s6PolyBound i.2.val)) :=
        Finset.sum_le_sum fun b _ =>
          cBlockRealDirect_hermite_le (cs.E b) cs.p cs.p_pos ha ht hU huU hhalf hw
      refine hsum.trans ?_
      have hSb : (∑ b : Fin cs.nBE, ∑ i : Fin cs.nE × Fin 7,
            cBlockAbsWeight (cs.E b) (some i) none
              * (s6Pi32 (cs.p i.1) * s6PolyBound i.2.val))
          = ∑ b : Fin cs.nBE, ∑ i : Fin cs.nE, ∑ k : Fin 7,
              cBlockAbsWeight (cs.E b) (some (i, k)) none * s6Pi32 (cs.p i)
                * s6PolyBound k.val :=
        Finset.sum_congr rfl fun b _ => s6HermChargeSum_eq cs b
      rw [← Finset.mul_sum, ← Finset.mul_sum, s6DirectHermCharge, hSb]
    have hYuk : (∑ b : Fin cs.nBY,
          t * cBlockRealDirect (cs.Y b) (yukawaEntry6 cs.y) 1 t u)
        ≤ Real.exp (-cs.y i0 * u) / (4 * Real.pi * u)
            * (s6DirectSlowest cs i0 + s6DirectFaster cs i0 U) := by
      have hsum : (∑ b : Fin cs.nBY,
            t * cBlockRealDirect (cs.Y b) (yukawaEntry6 cs.y) 1 t u)
          ≤ ∑ b : Fin cs.nBY, Real.exp (-cs.y i0 * u) / (4 * Real.pi * u)
              * ((cs.y i0) ^ 2 * cBlockSlowestCoeff (cs.Y b) (some i0)
                + ∑ i : Fin cs.nY, if i = i0 then 0 else
                    (cs.y i) ^ 2 * Real.exp (-((cs.y i) - (cs.y i0)) * U)
                      * cBlockAbsWeight (cs.Y b) (some i) none) :=
        Finset.sum_le_sum fun b _ =>
          cBlockRealDirect_yukawa_le (cs.Y b) cs.y cs.y_pos ht hU huU i0 hslow
      refine hsum.trans ?_
      rw [← Finset.mul_sum]
      rw [Finset.sum_add_distrib]
      have hA : (∑ b : Fin cs.nBY, (cs.y i0) ^ 2 * cBlockSlowestCoeff (cs.Y b) (some i0))
          = (cs.y i0) ^ 2 * ∑ b : Fin cs.nBY,
              cBlockSlowestCoeff (cs.Y b) (some i0) := by
        rw [Finset.mul_sum]
      have hB : (∑ b : Fin cs.nBY, ∑ i : Fin cs.nY, if i = i0 then 0 else
            (cs.y i) ^ 2 * Real.exp (-((cs.y i) - (cs.y i0)) * U)
              * cBlockAbsWeight (cs.Y b) (some i) none)
          = ∑ i : Fin cs.nY, if i = i0 then 0 else
            (cs.y i) ^ 2 * Real.exp (-((cs.y i) - (cs.y i0)) * U)
              * ∑ b : Fin cs.nBY, cBlockAbsWeight (cs.Y b) (some i) none :=
        sum_ite_mul_sum i0
          (fun i : Fin cs.nY => (cs.y i) ^ 2 * Real.exp (-((cs.y i) - (cs.y i0)) * U))
          (fun b i => cBlockAbsWeight (cs.Y b) (some i) none)
      rw [hA, hB,
        show s6DirectSlowest cs i0
            = (cs.y i0) ^ 2 * ∑ b : Fin cs.nBY, cBlockSlowestCoeff (cs.Y b) (some i0) from rfl,
        show s6DirectFaster cs i0 U = ∑ i : Fin cs.nY, if i = i0 then 0 else
            (cs.y i) ^ 2 * Real.exp (-((cs.y i) - (cs.y i0)) * U)
              * ∑ b : Fin cs.nBY, cBlockAbsWeight (cs.Y b) (some i) none from rfl]
    have hmain : t * complexDirectCol cs t u
        ≤ Real.exp (-cs.y i0 * u) / (4 * Real.pi * u) * directTailCharge cs i0 U := by
      rw [complexDirectCol, mul_add, Finset.mul_sum, Finset.mul_sum]
      refine (add_le_add hHerm hYuk).trans ?_
      rw [directTailCharge]
      exact le_of_eq (by ring)
    have hG0 : (0 : ℝ) ≤ Real.exp (-cs.y i0 * u) / (4 * Real.pi * u) := by positivity
    have hstep : t * complexDirectCol cs t u ≤ 0 :=
      hmain.trans (mul_nonpos_of_nonneg_of_nonpos hG0 hcharge)
    by_contra hc
    have hc' : (0 : ℝ) < complexDirectCol cs t u := not_le.mp hc
    clear hc
    have hpos : 0 < t * complexDirectCol cs t u := mul_pos ht hc'
    linarith

/-! ### The finite-coefficient tail obligations of a tagged cover -/

/-- **The finite-coefficient tail obligation of one tagged slab.**  On the zero-endpoint branch it
is the signed sign condition of the direct contact column together with the finite-coefficient bound
of the remaining entries; on the positive-endpoint branch it is the finite-coefficient bound of the
whole kernel. -/
def TailSlabSpecBoundOK (cs : ComplexCertSpec) (s : TailSlabData) : Prop :=
  match s.branch with
  | .zeroEndpoint thi remDen =>
      DirectTailSignOK cs (s.Uslab : ℝ) ∧
        zeroTailNonDirectBound cs (thi : ℝ) (s.Uslab : ℝ) ≤ (remDen : ℝ)
  | .posEndpoint a0 thi den =>
      posTailSpecBound cs (a0 : ℝ) (thi : ℝ) (s.Uslab : ℝ) ≤ (den : ℝ)

/-- **The finite-coefficient tail obligations of a tagged cover.** -/
def TailCoverSpecBoundsOK (cs : ComplexCertSpec) (slabs : List TailSlabData) : Prop :=
  ∀ sl ∈ slabs, TailSlabSpecBoundOK cs sl

/-- **Zero-endpoint slab obligation from the finite-coefficient bounds**: the signed sign condition
absorbs the direct contact column and the finite-coefficient bound absorbs the remaining entries. -/
theorem zeroTailSlabKernelOK_of_specBound (cs : ComplexCertSpec) {U alpha thi remDen : ℚ}
    (hOK : TailSlabOK ⟨U, alpha, .zeroEndpoint thi remDen⟩)
    (hSign : DirectTailSignOK cs (U : ℝ))
    (hbd : zeroTailNonDirectBound cs (thi : ℝ) (U : ℝ) ≤ (remDen : ℝ)) :
    TailSlabKernelOK ⟨U, alpha, .zeroEndpoint thi remDen⟩ cs := by
  obtain ⟨hU, -, hthi, hthi1, -, -⟩ := tailSlabOK_zero hOK
  have hU' : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  have hthi' : (0 : ℝ) ≤ (thi : ℝ) := by
    have h : (0 : ℚ) < thi := hthi
    exact_mod_cast h.le
  have hthi1' : (thi : ℝ) ≤ 1 := by exact_mod_cast hthi1
  simp only [TailSlabKernelOK]
  refine ⟨directTailNonpos_of_signOK cs hU' hSign, ?_⟩
  intro t u ht htu huU
  exact (zeroTailNonDirectKernel_le_of_bound cs ht htu hthi' hthi1' hU' huU).trans hbd

/-- **Every slab of a tagged cover satisfies its kernel obligation** as soon as the
finite-coefficient tail obligations hold: no pointwise kernel hypothesis survives. -/
theorem tailCover_kernelOK_of_specBounds {alpha : ℚ} {slabs : List TailSlabData}
    {cs : ComplexCertSpec} (hcov : TailCoverOK alpha slabs)
    (hspec : TailCoverSpecBoundsOK cs slabs) :
    ∀ sl ∈ slabs, TailSlabKernelOK sl cs := by
  intro sl hsl
  obtain ⟨-, hOK⟩ := tailCoverFrom_mem alpha 0 true slabs hcov sl hsl
  have hs := hspec sl hsl
  obtain ⟨U, a, b⟩ := sl
  cases b with
  | zeroEndpoint thi remDen =>
      obtain ⟨hSign, hbd⟩ := hs
      exact zeroTailSlabKernelOK_of_specBound cs hOK hSign hbd
  | posEndpoint a0 thi den =>
      exact posTailSlabKernelOK_of_specBound cs hOK hs

/-- **Complex master exchange bound with the DCT-Cauchy-envelope interior enclosure**, with the tail
and strip obligations supplied through the finite-coefficient bounds of the certificate: the tagged
cover obligation follows from `TailCoverSpecBoundsOK` and the strip obligation from the single
arithmetic inequality `smallScaleSpecBound cs t0 Uslab ≤ boundM`. -/
theorem complex_global_exchange_bound_ennreal_of_spec_dct {N : ℕ}
    (γ : PerdewSunSchurPSD.FiniteRankRDM N) (cs : ComplexCertSpec) (s : S6RatSpec)
    (hOK : CompactInteriorOK s) (hSmall : SmallScaleOK s.small)
    (h : ℝ → ℝ) (hh : ∀ u, 0 ≤ h u)
    (hprof : ∀ u : ℝ, 0 < u → u ≤ (s.small.Uslab : ℝ) → (s.small.hmin : ℝ) ≤ h u)
    (conservative : Bool) (r0 : ℝ) (hr0 : 0 < r0)
    (hr0p : ∀ i : Fin cs.nE, 2 * cs.p i * r0 ^ 2 ≤ 1)
    (hr0y : ∀ i : Fin cs.nY, cs.y i * r0 ≤ 1)
    (htapos : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, (0 : ℝ) < (z.ta : ℝ))
    (sd yd ss ys : S6Box → ℝ)
    (hhat1 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ u ∈ Set.Icc (z.uc : ℝ) (z.ud : ℝ),
      sd z * u + yd z ≤ h u)
    (hhat2 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ t ∈ Set.Icc (z.ta : ℝ) (z.tb : ℝ),
      ∀ u ∈ Set.Icc (z.uc : ℝ) (z.ud : ℝ), ss z * (t * u) + ys z ≤ h (t * u))
    (G eps : S6Box → Fin 17 → Fin 17 → ℝ) (heps0 : ∀ z i j, 0 ≤ eps z i j)
    (U : S6Box → ℝ) (σ τ : S6Box → ℝ → ℝ) (m n : ℕ) (cc : S6Box → ℕ → ℕ → ℝ)
    (hU : ∀ z i j, cc z i j ≤ U z)
    (hσ0 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ θ : ℝ, 0 ≤ σ z θ)
    (hσ1 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ θ : ℝ, σ z θ ≤ 1)
    (hτ0 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ φ : ℝ, 0 ≤ τ z φ)
    (hτ1 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ φ : ℝ, τ z φ ≤ 1)
    (hbern : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
      physDct2InterpMid (z.ta : ℝ) (z.tb : ℝ) (z.uc : ℝ) (z.ud : ℝ) (G z) t u
        = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
            cc z i j * bernstein1D m i (σ z t) * bernstein1D n j (τ z u))
    (hnoise : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ i j,
      |complexScaledSmoothResidual cs (s.alpha : ℝ)
          (physNode (z.ta : ℝ) (z.tb : ℝ) i) (physNode (z.uc : ℝ) (z.ud : ℝ) j)
        - ((sd z * physNode (z.uc : ℝ) (z.ud : ℝ) j + yd z)
            + physNode (z.ta : ℝ) (z.tb : ℝ) i ^ 6
              * (ss z * (physNode (z.ta : ℝ) (z.tb : ℝ) i
                  * physNode (z.uc : ℝ) (z.ud : ℝ) j) + ys z))
        - G z i j| ≤ eps z i j)
    (hclose : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
      (z.ta : ℝ) < t → t ≤ (z.tb : ℝ) → (z.uc : ℝ) < u → u ≤ (z.ud : ℝ) →
        U z + s6DctRemainder conservative
            (s6PanelM cs (s.alpha : ℝ) (z.tb : ℝ) (z.ud : ℝ) (z.uc : ℝ) r0 conservative)
            ((z.tb : ℝ) - (z.ta : ℝ)) (s6DctRt (z.ta : ℝ)) ((z.ud : ℝ) - (z.uc : ℝ))
            (s6DctRu conservative r0 (z.uc : ℝ))
            (∑ i : Fin 17, ∑ j : Fin 17, (eps z i j) ^ 2)
          ≤ s6Eval z.poly t u + (z.rem : ℝ))
    (hTailSpec : TailCoverSpecBoundsOK cs s.tailSlabs)
    (hSmallSpec : smallScaleSpecBound cs (s.small.t0 : ℝ) (s.small.Uslab : ℝ)
      ≤ (s.small.boundM : ℝ))
    (hhint : IntegrableOn (fun u : ℝ => u * h u) (Set.Ioi 0)) :
    PerdewSunSchurPSD.extendedExchangeMagnitude γ ≤
      ENNReal.ofReal ((s.alpha : ℝ) + c0C cs +
        4 * Real.pi * ∫ u in Set.Ioi (0 : ℝ), u * h u) *
        PerdewSunSchurPSD.extendedDensityMoment γ :=
  complex_global_exchange_bound_ennreal_of_dct γ cs s hOK hSmall h hh hprof conservative r0 hr0
    hr0p hr0y htapos sd yd ss ys hhat1 hhat2 G eps heps0 U σ τ m n cc hU hσ0 hσ1 hτ0 hτ1 hbern
    hnoise hclose
    (tailCover_kernelOK_of_specBounds (compactInteriorOK_cover hOK) hTailSpec)
    (smallScaleKernelOK_of_specBound cs s.small hSmall
      (by exact_mod_cast smallOK_t0_le_one hSmall) hSmallSpec)
    hhint

/-- **Complex master exchange bound with the DCT-Cauchy-envelope interior enclosure, countable
form**, with the tail and strip obligations supplied through the finite-coefficient bounds. -/
theorem complex_global_exchange_bound_countable_of_spec_dct
    (γ : PerdewSunSchurPSD.CountableFiniteTraceRDM) (cs : ComplexCertSpec) (s : S6RatSpec)
    (hOK : CompactInteriorOK s) (hSmall : SmallScaleOK s.small)
    (h : ℝ → ℝ) (hh : ∀ u, 0 ≤ h u)
    (hprof : ∀ u : ℝ, 0 < u → u ≤ (s.small.Uslab : ℝ) → (s.small.hmin : ℝ) ≤ h u)
    (conservative : Bool) (r0 : ℝ) (hr0 : 0 < r0)
    (hr0p : ∀ i : Fin cs.nE, 2 * cs.p i * r0 ^ 2 ≤ 1)
    (hr0y : ∀ i : Fin cs.nY, cs.y i * r0 ≤ 1)
    (htapos : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, (0 : ℝ) < (z.ta : ℝ))
    (sd yd ss ys : S6Box → ℝ)
    (hhat1 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ u ∈ Set.Icc (z.uc : ℝ) (z.ud : ℝ),
      sd z * u + yd z ≤ h u)
    (hhat2 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ t ∈ Set.Icc (z.ta : ℝ) (z.tb : ℝ),
      ∀ u ∈ Set.Icc (z.uc : ℝ) (z.ud : ℝ), ss z * (t * u) + ys z ≤ h (t * u))
    (G eps : S6Box → Fin 17 → Fin 17 → ℝ) (heps0 : ∀ z i j, 0 ≤ eps z i j)
    (U : S6Box → ℝ) (σ τ : S6Box → ℝ → ℝ) (m n : ℕ) (cc : S6Box → ℕ → ℕ → ℝ)
    (hU : ∀ z i j, cc z i j ≤ U z)
    (hσ0 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ θ : ℝ, 0 ≤ σ z θ)
    (hσ1 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ θ : ℝ, σ z θ ≤ 1)
    (hτ0 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ φ : ℝ, 0 ≤ τ z φ)
    (hτ1 : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ φ : ℝ, τ z φ ≤ 1)
    (hbern : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
      physDct2InterpMid (z.ta : ℝ) (z.tb : ℝ) (z.uc : ℝ) (z.ud : ℝ) (G z) t u
        = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
            cc z i j * bernstein1D m i (σ z t) * bernstein1D n j (τ z u))
    (hnoise : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ i j,
      |complexScaledSmoothResidual cs (s.alpha : ℝ)
          (physNode (z.ta : ℝ) (z.tb : ℝ) i) (physNode (z.uc : ℝ) (z.ud : ℝ) j)
        - ((sd z * physNode (z.uc : ℝ) (z.ud : ℝ) j + yd z)
            + physNode (z.ta : ℝ) (z.tb : ℝ) i ^ 6
              * (ss z * (physNode (z.ta : ℝ) (z.tb : ℝ) i
                  * physNode (z.uc : ℝ) (z.ud : ℝ) j) + ys z))
        - G z i j| ≤ eps z i j)
    (hclose : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
      (z.ta : ℝ) < t → t ≤ (z.tb : ℝ) → (z.uc : ℝ) < u → u ≤ (z.ud : ℝ) →
        U z + s6DctRemainder conservative
            (s6PanelM cs (s.alpha : ℝ) (z.tb : ℝ) (z.ud : ℝ) (z.uc : ℝ) r0 conservative)
            ((z.tb : ℝ) - (z.ta : ℝ)) (s6DctRt (z.ta : ℝ)) ((z.ud : ℝ) - (z.uc : ℝ))
            (s6DctRu conservative r0 (z.uc : ℝ))
            (∑ i : Fin 17, ∑ j : Fin 17, (eps z i j) ^ 2)
          ≤ s6Eval z.poly t u + (z.rem : ℝ))
    (hTailSpec : TailCoverSpecBoundsOK cs s.tailSlabs)
    (hSmallSpec : smallScaleSpecBound cs (s.small.t0 : ℝ) (s.small.Uslab : ℝ)
      ≤ (s.small.boundM : ℝ))
    (hhint : IntegrableOn (fun u : ℝ => u * h u) (Set.Ioi 0)) :
    PerdewSunSchurPSD.countableExchangeMagnitude γ ≤
      ENNReal.ofReal ((s.alpha : ℝ) + c0C cs +
        4 * Real.pi * ∫ u in Set.Ioi (0 : ℝ), u * h u) *
        PerdewSunSchurPSD.countableDensityMoment γ :=
  complex_global_exchange_bound_countable_of_dct γ cs s hOK hSmall h hh hprof conservative r0 hr0
    hr0p hr0y htapos sd yd ss ys hhat1 hhat2 G eps heps0 U σ τ m n cc hU hσ0 hσ1 hτ0 hτ1 hbern
    hnoise hclose
    (tailCover_kernelOK_of_specBounds (compactInteriorOK_cover hOK) hTailSpec)
    (smallScaleKernelOK_of_specBound cs s.small hSmall
      (by exact_mod_cast smallOK_t0_le_one hSmall) hSmallSpec)
    hhint

/-! ### The witness premises of the variable-cutoff certificate -/

theorem dctWitness_htapos :
    ∀ b ∈ dctWitnessSpec.bands, ∀ z ∈ b.boxes, (0 : ℝ) < (z.ta : ℝ) := by
  intro b hb z hz
  rcases dctWitness_boxes hb hz with rfl | rfl <;>
    norm_num [dctWitnessBoxLo, dctWitnessBoxHi]

theorem dctWitness_hhat1 :
    ∀ b ∈ dctWitnessSpec.bands, ∀ z ∈ b.boxes, ∀ u ∈ Set.Icc (z.uc : ℝ) (z.ud : ℝ),
      (0 : ℝ) * u + 1 ≤ dctWitnessH u := by
  intro b hb z hz u hu
  have hud : (z.ud : ℝ) ≤ 2 := by
    rcases dctWitness_boxes hb hz with rfl | rfl <;>
      norm_num [dctWitnessBoxLo, dctWitnessBoxHi]
  rw [dctWitnessH_eq_one (le_trans hu.2 hud)]
  norm_num

theorem dctWitness_hhat2 :
    ∀ b ∈ dctWitnessSpec.bands, ∀ z ∈ b.boxes, ∀ t ∈ Set.Icc (z.ta : ℝ) (z.tb : ℝ),
      ∀ u ∈ Set.Icc (z.uc : ℝ) (z.ud : ℝ), (0 : ℝ) * (t * u) + 1 ≤ dctWitnessH (t * u) := by
  intro b hb z hz t ht u hu
  have htb : (z.tb : ℝ) ≤ 1 := by
    rcases dctWitness_boxes hb hz with rfl | rfl <;>
      norm_num [dctWitnessBoxLo, dctWitnessBoxHi]
  have hud : (z.ud : ℝ) ≤ 2 := by
    rcases dctWitness_boxes hb hz with rfl | rfl <;>
      norm_num [dctWitnessBoxLo, dctWitnessBoxHi]
  have hta0 : (0 : ℝ) ≤ (z.ta : ℝ) := by
    rcases dctWitness_boxes hb hz with rfl | rfl <;>
      norm_num [dctWitnessBoxLo, dctWitnessBoxHi]
  have ht1 : t ≤ 1 := le_trans ht.2 htb
  have ht0 : (0 : ℝ) ≤ t := le_trans hta0 ht.1
  rw [dctWitnessH_eq_one (by nlinarith [hu.2, hud, ht1, ht0])]
  norm_num

theorem dctWitness_heps0 : ∀ (z : S6Box) (i j : Fin 17), 0 ≤ dctWitnessEps z i j := by
  intro z i j
  simp [dctWitnessEps]

theorem dctWitness_hsig0 :
    ∀ b ∈ dctWitnessSpec.bands, ∀ z ∈ b.boxes, ∀ θ : ℝ, 0 ≤ dctWitnessSigma z θ := by
  intro b hb z hz θ
  rcases dctWitness_boxes hb hz with rfl | rfl
  · have h := (s6Clamp_mem_Icc (a := (1 / 2 : ℝ)) (b := (3 / 4 : ℝ)) (by norm_num) θ).1
    have h' : (0 : ℝ) ≤ s6Clamp (1 / 2 : ℝ) (3 / 4 : ℝ) θ := by linarith
    simpa [dctWitnessSigma, dctWitnessBoxLo] using h'
  · have h := (s6Clamp_mem_Icc (a := (3 / 4 : ℝ)) (b := (1 : ℝ)) (by norm_num) θ).1
    have h' : (0 : ℝ) ≤ s6Clamp (3 / 4 : ℝ) (1 : ℝ) θ := by linarith
    simpa [dctWitnessSigma, dctWitnessBoxHi] using h'

theorem dctWitness_hsig1 :
    ∀ b ∈ dctWitnessSpec.bands, ∀ z ∈ b.boxes, ∀ θ : ℝ, dctWitnessSigma z θ ≤ 1 := by
  intro b hb z hz θ
  rcases dctWitness_boxes hb hz with rfl | rfl
  · have h := (s6Clamp_mem_Icc (a := (1 / 2 : ℝ)) (b := (3 / 4 : ℝ)) (by norm_num) θ).2
    have h' : s6Clamp (1 / 2 : ℝ) (3 / 4 : ℝ) θ ≤ 1 := by linarith
    simpa [dctWitnessSigma, dctWitnessBoxLo] using h'
  · have h := (s6Clamp_mem_Icc (a := (3 / 4 : ℝ)) (b := (1 : ℝ)) (by norm_num) θ).2
    have h' : s6Clamp (3 / 4 : ℝ) (1 : ℝ) θ ≤ 1 := by linarith
    simpa [dctWitnessSigma, dctWitnessBoxHi] using h'

theorem dctWitness_htau0 :
    ∀ b ∈ dctWitnessSpec.bands, ∀ z ∈ b.boxes, ∀ φ : ℝ, 0 ≤ dctWitnessTau z φ := by
  intro b hb z hz φ
  rcases dctWitness_boxes hb hz with rfl | rfl
  · simpa [dctWitnessTau, dctWitnessBoxLo] using
      (dctWitnessTau_mem (c := (0 : ℝ)) (d := (1 : ℝ)) (by norm_num) φ).1
  · simpa [dctWitnessTau, dctWitnessBoxHi] using
      (dctWitnessTau_mem (c := (0 : ℝ)) (d := (2 : ℝ)) (by norm_num) φ).1

theorem dctWitness_htau1 :
    ∀ b ∈ dctWitnessSpec.bands, ∀ z ∈ b.boxes, ∀ φ : ℝ, dctWitnessTau z φ ≤ 1 := by
  intro b hb z hz φ
  rcases dctWitness_boxes hb hz with rfl | rfl
  · simpa [dctWitnessTau, dctWitnessBoxLo] using
      (dctWitnessTau_mem (c := (0 : ℝ)) (d := (1 : ℝ)) (by norm_num) φ).2
  · simpa [dctWitnessTau, dctWitnessBoxHi] using
      (dctWitnessTau_mem (c := (0 : ℝ)) (d := (2 : ℝ)) (by norm_num) φ).2

theorem dctWitness_hbern :
    ∀ b ∈ dctWitnessSpec.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
      physDct2InterpMid (z.ta : ℝ) (z.tb : ℝ) (z.uc : ℝ) (z.ud : ℝ) (dctWitnessGz z) t u
        = ∑ i ∈ Finset.range 17, ∑ j ∈ Finset.range 17,
            dctWitnessCc z i j * bernstein1D 16 i (dctWitnessSigma z t)
              * bernstein1D 16 j (dctWitnessTau z u) := by
  intro b hb z hz t u
  rcases dctWitness_boxes hb hz with rfl | rfl
  · have h := dctWitnessBern_lo t u
    have hgoal : physDct2InterpMid ((dctWitnessBoxLo.ta : ℚ) : ℝ) ((dctWitnessBoxLo.tb : ℚ) : ℝ)
          ((dctWitnessBoxLo.uc : ℚ) : ℝ) ((dctWitnessBoxLo.ud : ℚ) : ℝ)
          (dctWitnessGz dctWitnessBoxLo) t u
        = ∑ i ∈ Finset.range 17, ∑ j ∈ Finset.range 17,
            dctWitnessCc dctWitnessBoxLo i j * bernstein1D 16 i (dctWitnessSigma dctWitnessBoxLo t)
              * bernstein1D 16 j (dctWitnessTau dctWitnessBoxLo u) := by
      rw [show physDct2InterpMid ((dctWitnessBoxLo.ta : ℚ) : ℝ) ((dctWitnessBoxLo.tb : ℚ) : ℝ)
            ((dctWitnessBoxLo.uc : ℚ) : ℝ) ((dctWitnessBoxLo.ud : ℚ) : ℝ)
            (dctWitnessGz dctWitnessBoxLo)
          = physDct2InterpMid (1 / 2) (3 / 4) 0 1 (dctWitnessG (1 / 2) (3 / 4) 0 1) from by
        funext t u
        norm_num [dctWitnessBoxLo, dctWitnessGz]]
      rw [h]
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      have hi' : i ≤ 16 := by have := Finset.mem_range.mp hi; omega
      have hj' : j ≤ 16 := by have := Finset.mem_range.mp hj; omega
      have hcc : dctWitnessCc dctWitnessBoxLo i j = dctWitnessW 1 i j := by
        unfold dctWitnessCc dctWitnessW
        rw [ite_eq_left (show i ≤ 16 ∧ j ≤ 16 ∧ 0 ≤ dctWitnessBoxLo.ud from
          ⟨hi', hj', by norm_num [dctWitnessBoxLo]⟩)]
        norm_num [dctWitnessBoxLo]
      have hσ : dctWitnessSigma dctWitnessBoxLo t = s6Clamp (1 / 2) (3 / 4) t := by
        unfold dctWitnessSigma
        norm_num [dctWitnessBoxLo]
      have hτ : dctWitnessTau dctWitnessBoxLo u = (s6Clamp 0 1 u - 0) / (1 - 0) := by
        unfold dctWitnessTau
        norm_num [dctWitnessBoxLo]
      rw [hcc, hσ, hτ]
    exact hgoal
  · have h := dctWitnessBern_hi t u
    have hgoal : physDct2InterpMid ((dctWitnessBoxHi.ta : ℚ) : ℝ) ((dctWitnessBoxHi.tb : ℚ) : ℝ)
          ((dctWitnessBoxHi.uc : ℚ) : ℝ) ((dctWitnessBoxHi.ud : ℚ) : ℝ)
          (dctWitnessGz dctWitnessBoxHi) t u
        = ∑ i ∈ Finset.range 17, ∑ j ∈ Finset.range 17,
            dctWitnessCc dctWitnessBoxHi i j * bernstein1D 16 i (dctWitnessSigma dctWitnessBoxHi t)
              * bernstein1D 16 j (dctWitnessTau dctWitnessBoxHi u) := by
      rw [show physDct2InterpMid ((dctWitnessBoxHi.ta : ℚ) : ℝ) ((dctWitnessBoxHi.tb : ℚ) : ℝ)
            ((dctWitnessBoxHi.uc : ℚ) : ℝ) ((dctWitnessBoxHi.ud : ℚ) : ℝ)
            (dctWitnessGz dctWitnessBoxHi)
          = physDct2InterpMid (3 / 4) 1 0 2 (dctWitnessG (3 / 4) 1 0 2) from by
        funext t u
        norm_num [dctWitnessBoxHi, dctWitnessGz]]
      rw [h]
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      have hi' : i ≤ 16 := by have := Finset.mem_range.mp hi; omega
      have hj' : j ≤ 16 := by have := Finset.mem_range.mp hj; omega
      have hcc : dctWitnessCc dctWitnessBoxHi i j = dctWitnessW 2 i j := by
        unfold dctWitnessCc dctWitnessW
        rw [ite_eq_left (show i ≤ 16 ∧ j ≤ 16 ∧ 0 ≤ dctWitnessBoxHi.ud from
          ⟨hi', hj', by norm_num [dctWitnessBoxHi]⟩)]
        norm_num [dctWitnessBoxHi]
      have hσ : dctWitnessSigma dctWitnessBoxHi t = s6Clamp (3 / 4) 1 t := by
        unfold dctWitnessSigma
        norm_num [dctWitnessBoxHi]
      have hτ : dctWitnessTau dctWitnessBoxHi u = (s6Clamp 0 2 u - 0) / (2 - 0) := by
        unfold dctWitnessTau
        norm_num [dctWitnessBoxHi]
      rw [hcc, hσ, hτ]
    exact hgoal

theorem dctWitness_hnoise :
    ∀ b ∈ dctWitnessSpec.bands, ∀ z ∈ b.boxes, ∀ i j,
      |complexScaledSmoothResidual zeroComplexSpec (dctWitnessSpec.alpha : ℝ)
          (physNode (z.ta : ℝ) (z.tb : ℝ) i) (physNode (z.uc : ℝ) (z.ud : ℝ) j)
        - ((0 * physNode (z.uc : ℝ) (z.ud : ℝ) j + 1)
            + physNode (z.ta : ℝ) (z.tb : ℝ) i ^ 6
              * (0 * (physNode (z.ta : ℝ) (z.tb : ℝ) i
                  * physNode (z.uc : ℝ) (z.ud : ℝ) j) + 1))
        - dctWitnessGz z i j| ≤ dctWitnessEps z i j := by
  intro b hb z hz i j
  have halpha : ((dctWitnessSpec.alpha : ℚ) : ℝ) = 1 := by norm_num [dctWitnessSpec]
  have hzero : complexScaledSmoothResidual zeroComplexSpec ((dctWitnessSpec.alpha : ℚ) : ℝ)
        (physNode (z.ta : ℝ) (z.tb : ℝ) i) (physNode (z.uc : ℝ) (z.ud : ℝ) j)
      - ((0 * physNode (z.uc : ℝ) (z.ud : ℝ) j + 1)
          + physNode (z.ta : ℝ) (z.tb : ℝ) i ^ 6
            * (0 * (physNode (z.ta : ℝ) (z.tb : ℝ) i * physNode (z.uc : ℝ) (z.ud : ℝ) j)
              + 1))
      - dctWitnessGz z i j = 0 := by
    rw [halpha, zeroComplexSpec_scaledResidual]
    unfold dctWitnessGz dctWitnessG dctWitnessF
    ring
  simp only [dctWitnessEps]
  rw [hzero, abs_zero]

theorem dctWitness_hclose :
    ∀ b ∈ dctWitnessSpec.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
      (z.ta : ℝ) < t → t ≤ (z.tb : ℝ) → (z.uc : ℝ) < u → u ≤ (z.ud : ℝ) →
        dctWitnessU + s6DctRemainder true
            (s6PanelM zeroComplexSpec (dctWitnessSpec.alpha : ℝ) (z.tb : ℝ) (z.ud : ℝ)
              (z.uc : ℝ) 1 true)
            ((z.tb : ℝ) - (z.ta : ℝ)) (s6DctRt (z.ta : ℝ)) ((z.ud : ℝ) - (z.uc : ℝ))
            (s6DctRu true 1 (z.uc : ℝ))
            (∑ i : Fin 17, ∑ j : Fin 17, (dctWitnessEps z i j) ^ 2)
          ≤ s6Eval z.poly t u + (z.rem : ℝ) := by
  intro b hb z hz t u h1 h2 h3 h4
  rcases dctWitness_boxes hb hz with rfl | rfl
  · exact dctWitnessClose_lo t u
  · exact dctWitnessClose_hi t u

theorem zeroComplexSpec_zeroTailBound (thi U : ℝ) :
    zeroTailNonDirectBound zeroComplexSpec thi U = 0 := by
  unfold zeroTailNonDirectBound
  rw [Finset.sum_eq_zero
      (fun b (_ : b ∈ (Finset.univ : Finset (Fin zeroComplexSpec.nBE))) => b.elim0),
    Finset.sum_eq_zero
      (fun b (_ : b ∈ (Finset.univ : Finset (Fin zeroComplexSpec.nBY))) => b.elim0)]
  ring

theorem zeroComplexSpec_posTailBound (a0 thi U : ℝ) :
    posTailSpecBound zeroComplexSpec a0 thi U = 0 := by
  unfold posTailSpecBound
  rw [Finset.sum_eq_zero
      (fun b (_ : b ∈ (Finset.univ : Finset (Fin zeroComplexSpec.nBE))) => b.elim0),
    Finset.sum_eq_zero
      (fun b (_ : b ∈ (Finset.univ : Finset (Fin zeroComplexSpec.nBY))) => b.elim0)]
  ring

theorem zeroComplexSpec_smallScaleBound (t0 U : ℝ) :
    smallScaleSpecBound zeroComplexSpec t0 U = 0 := by
  unfold smallScaleSpecBound
  rw [Finset.sum_eq_zero
      (fun b (_ : b ∈ (Finset.univ : Finset (Fin zeroComplexSpec.nBE))) => b.elim0),
    Finset.sum_eq_zero
      (fun b (_ : b ∈ (Finset.univ : Finset (Fin zeroComplexSpec.nBY))) => b.elim0)]
  ring

theorem dctWitness_tailSpecBoundsOK :
    TailCoverSpecBoundsOK zeroComplexSpec dctWitnessSpec.tailSlabs := by
  intro sl hsl
  simp only [dctWitnessSpec, dctWitnessTailSlabs, List.mem_cons, List.not_mem_nil, or_false] at hsl
  rcases hsl with rfl | rfl | rfl
  · simp only [TailSlabSpecBoundOK, DirectTailSignOK]
    refine ⟨Or.inl ⟨fun b => b.elim0, fun b => b.elim0⟩, ?_⟩
    rw [zeroComplexSpec_zeroTailBound]
    norm_num
  · simp only [TailSlabSpecBoundOK]
    rw [zeroComplexSpec_posTailBound]
    norm_num
  · simp only [TailSlabSpecBoundOK]
    rw [zeroComplexSpec_posTailBound]
    norm_num

theorem dctWitness_smallSpecBound :
    smallScaleSpecBound zeroComplexSpec (dctWitnessSpec.small.t0 : ℝ)
      (dctWitnessSpec.small.Uslab : ℝ) ≤ (dctWitnessSpec.small.boundM : ℝ) := by
  rw [zeroComplexSpec_smallScaleBound]
  norm_num [dctWitnessSpec, microSmall]

theorem dct_witness_exchange_bound_ennreal {N : ℕ}
    (γ : PerdewSunSchurPSD.FiniteRankRDM N) :
    PerdewSunSchurPSD.extendedExchangeMagnitude γ ≤
      ENNReal.ofReal (1 + 8 * Real.pi) * PerdewSunSchurPSD.extendedDensityMoment γ := by
  have hbnd := complex_global_exchange_bound_ennreal_of_spec_dct γ zeroComplexSpec dctWitnessSpec
    dctWitness_compact_ok micro_small_ok dctWitnessH dctWitnessH_nonneg dctWitness_hprof
    true 1 one_pos (fun i => i.elim0) (fun i => i.elim0)
    dctWitness_htapos
    (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 1)
    dctWitness_hhat1 dctWitness_hhat2
    dctWitnessGz dctWitnessEps dctWitness_heps0
    (fun _ => dctWitnessU) dctWitnessSigma dctWitnessTau 16 16 dctWitnessCc
    (fun z i j => dctWitnessCc_le z i j)
    dctWitness_hsig0 dctWitness_hsig1 dctWitness_htau0 dctWitness_htau1
    dctWitness_hbern dctWitness_hnoise dctWitness_hclose
    dctWitness_tailSpecBoundsOK dctWitness_smallSpecBound dctWitnessH_integrableOn
  rw [show (dctWitnessSpec.alpha : ℝ) + c0C zeroComplexSpec
        + 4 * Real.pi * ∫ u in Set.Ioi (0 : ℝ), u * dctWitnessH u = 1 + 8 * Real.pi from by
      rw [c0C_zero, dctWitnessH_integral,
        show (dctWitnessSpec.alpha : ℝ) = 1 from by norm_num [dctWitnessSpec]]; ring] at hbnd
  exact hbnd

theorem dct_witness_exchange_bound_countable
    (γ : PerdewSunSchurPSD.CountableFiniteTraceRDM) :
    PerdewSunSchurPSD.countableExchangeMagnitude γ ≤
      ENNReal.ofReal (1 + 8 * Real.pi) * PerdewSunSchurPSD.countableDensityMoment γ := by
  have hbnd := complex_global_exchange_bound_countable_of_spec_dct γ zeroComplexSpec dctWitnessSpec
    dctWitness_compact_ok micro_small_ok dctWitnessH dctWitnessH_nonneg dctWitness_hprof
    true 1 one_pos (fun i => i.elim0) (fun i => i.elim0)
    dctWitness_htapos
    (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 1)
    dctWitness_hhat1 dctWitness_hhat2
    dctWitnessGz dctWitnessEps dctWitness_heps0
    (fun _ => dctWitnessU) dctWitnessSigma dctWitnessTau 16 16 dctWitnessCc
    (fun z i j => dctWitnessCc_le z i j)
    dctWitness_hsig0 dctWitness_hsig1 dctWitness_htau0 dctWitness_htau1
    dctWitness_hbern dctWitness_hnoise dctWitness_hclose
    dctWitness_tailSpecBoundsOK dctWitness_smallSpecBound dctWitnessH_integrableOn
  rw [show (dctWitnessSpec.alpha : ℝ) + c0C zeroComplexSpec
        + 4 * Real.pi * ∫ u in Set.Ioi (0 : ℝ), u * dctWitnessH u = 1 + 8 * Real.pi from by
      rw [c0C_zero, dctWitnessH_integral,
        show (dctWitnessSpec.alpha : ℝ) = 1 from by norm_num [dctWitnessSpec]]; ring] at hbnd
  exact hbnd

end PerdewSunSchurPSD6
