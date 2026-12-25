module

public import FormalChemResearch.UniversalIonization.Screening.WaveGrid

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Universal

open MeasureTheory

theorem quadratic_nonneg {A B C t : ℝ} (ht : -1 ≤ t) (ht' : t ≤ 1)
    (hm : 0 ≤ A - B + C) (hp : 0 ≤ A + B + C)
    (hv : 0 < C → |B| ≤ 3*C → B^2 ≤ 6*C*(A-C/2)) :
    0 ≤ A + B*t + C*((3*t^2-1)/2) :=
  residual_quadratic_nonneg ht ht' hm hp hv

abbrev Direction := Fin 3 → ℝ

def directionDot (x y : Direction) : ℝ := ∑ a, x a * y a

noncomputable def quadFeature (x : Direction) (a b : Fin 3) : ℝ :=
  x a * x b - if a = b then 1/3 else 0

theorem legendre_two_features (x y : Direction) (hx : directionDot x x = 1)
    (hy : directionDot y y = 1) :
    (3 * directionDot x y ^ 2 - 1)/2 =
      3/2 * ∑ a, ∑ b, quadFeature x a b * quadFeature y a b := by
  simp [directionDot, quadFeature, Fin.sum_univ_three] at *
  linarith only [hx, hy]

def FinitePSD {ι : Type*} [Fintype ι] (K : ι → ι → ℝ) : Prop :=
  ∀ w : ι → ℝ, 0 ≤ ∑ i, ∑ j, w i * w j * K i j

private theorem rank_one {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    FinitePSD (fun i j => v i * v j) := by
  intro w
  simp_rw [show ∀ i j, w i * w j * (v i * v j) = (w i * v i) * (w j * v j) by
    intro i j; ring, ← Finset.mul_sum, ← Finset.sum_mul]
  exact mul_self_nonneg _

theorem cosine_psd {ι : Type*} [Fintype ι] (u : ι → ℝ) (f : ℝ) :
    FinitePSD (fun i j => Real.cos (f*(u i-u j))) := by
  intro w
  simp_rw [mul_sub, Real.cos_sub, mul_add, Finset.sum_add_distrib]
  exact add_nonneg (rank_one (fun i => Real.cos (f*u i)) w)
    (rank_one (fun i => Real.sin (f*u i)) w)

noncomputable def cut (r x : ℝ) : ℝ := (Set.Ioc 0 r).indicator (fun _ => 1) x

private theorem cut_mul (a b x : ℝ) : cut a x * cut b x = cut (min a b) x := by
  simp only [cut, Set.indicator, Set.mem_Ioc, le_min_iff]
  split_ifs <;> simp_all

private theorem min_psd {ι : Type*} [Fintype ι] (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    FinitePSD (fun i j => min (r i) (r j)) := by
  classical
  intro w
  let g (i j : ι) (x : ℝ) := w i * w j * cut (min (r i) (r j)) x
  have hint (a : ℝ) : Integrable (cut a) := by
    apply (integrable_indicator_iff measurableSet_Ioc).2
    exact integrableOn_const (hs := by simp [Real.volume_Ioc])
  have hij (i j : ι) : Integrable (g i j) := (hint _).const_mul _
  have hval (i j : ι) : ∫ x, g i j x = w i*w j*min (r i) (r j) := by
    simp only [g, integral_const_mul]
    congr 1
    change (∫ x, (Set.Ioc 0 (min (r i) (r j))).indicator (1 : ℝ → ℝ) x) = _
    rw [integral_indicator_one measurableSet_Ioc,
      Real.volume_real_Ioc_of_le (le_min (hr i) (hr j)), sub_zero]
  simp_rw [← hval]
  simp_rw [← integral_finsetSum _ (fun j _ => hij _ j)]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hij i j))]
  apply integral_nonneg
  intro x
  change (0:ℝ) ≤ ∑ i, ∑ j, g i j x
  simpa only [g, ← cut_mul] using rank_one (fun i => cut (r i) x) w

theorem scale_psd {ι : Type*} [Fintype ι] {K : ι → ι → ℝ}
    (h : FinitePSD K) (v : ι → ℝ) : FinitePSD (fun i j => K i j * (v i * v j)) := by
  intro w
  convert h (fun i => w i * v i) using 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem laplace_psd {ι : Type*} [Fintype ι] (u : ι → ℝ) (f : ℝ) (hf : 0 ≤ f) :
    FinitePSD (fun i j => Real.exp (-f*|u i-u j|)) := by
  let r i := Real.exp (2*f*u i)
  let v i := Real.exp (-f*u i)
  have h (i j) : Real.exp (-f*|u i-u j|) = min (r i) (r j) * (v i*v j) := by
    rcases le_total (u i) (u j) with h | h
    · rw [min_eq_left (show r i ≤ r j by dsimp [r]; gcongr), abs_of_nonpos (sub_nonpos.mpr h)]
      simp only [r, v, ← Real.exp_add]
      congr 1
      ring
    · rw [min_eq_right (show r j ≤ r i by dsimp [r]; gcongr), abs_of_nonneg (sub_nonneg.mpr h)]
      simp only [r, v, ← Real.exp_add]
      congr 1
      ring
  simp_rw [h]
  exact scale_psd (min_psd r (fun _ => (Real.exp_pos _).le)) v

private theorem feature_sum_psd {ι ν : Type*} [Fintype ι] [Fintype ν]
    {K : ι → ι → ℝ} (h : FinitePSD K) (v : ν → ι → ℝ) :
    FinitePSD (fun i j => K i j * ∑ a, v a i * v a j) := by
  intro w
  simp_rw [Finset.mul_sum]
  calc
    0 ≤ ∑ a, ∑ i, ∑ j, w i*w j*(K i j*(v a i*v a j)) :=
      Finset.sum_nonneg fun a _ => scale_psd h (v a) w
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem legendre_channels_psd {ι : Type*} [Fintype ι] {K : ι → ι → ℝ}
    (h : FinitePSD K) (x : ι → Direction) (hx : ∀ i, directionDot (x i) (x i) = 1) :
    FinitePSD K ∧ FinitePSD (fun i j => K i j * directionDot (x i) (x j)) ∧
      FinitePSD (fun i j => K i j * ((3 * directionDot (x i) (x j)^2-1)/2)) := by
  refine ⟨h, feature_sum_psd h (fun a i => x i a), ?_⟩
  intro w
  simp_rw [legendre_two_features _ _ (hx _) (hx _)]
  have hpos := feature_sum_psd h (fun (p : Fin 3 × Fin 3) i => quadFeature (x i) p.1 p.2) w
  simp only [Fintype.sum_prod_type] at hpos
  have rearr (i j : ι) (z : ℝ) : w i*w j*(K i j*(3/2*z)) = 3/2*(w i*w j*(K i j*z)) := by ring
  simp_rw [rearr, ← Finset.mul_sum]
  exact mul_nonneg (by norm_num) hpos

/-- Both certificate formats enclose the same three-channel residual. -/
inductive ThreeChannelCert where
  | taylor (data : TaylorCertificate)
  | grid (data : WaveCertificate)

def ThreeChannelCert.exponent : ThreeChannelCert → ℚ
  | .taylor c => c.exponent
  | .grid c => c.exponent

def ThreeChannelCert.kappa : ThreeChannelCert → ℚ
  | .taylor c => c.kappa
  | .grid c => c.kappa

def ThreeChannelCert.dictionary : ThreeChannelCert → List DampedTerm
  | .taylor c => c.dictionary
  | .grid c => c.dictionary

def check3ChCert : ThreeChannelCert → Bool
  | .taylor c => checkTaylorCert c
  | .grid c => checkWaveCert c

theorem check3ChCert_sound {c : ThreeChannelCert} (hc : check3ChCert c = true)
    (u t : ℝ) (hu : 0 ≤ u) (ht : |t| ≤ 1) :
    0 ≤ scaledResidual c.exponent c.kappa c.dictionary u t := by
  cases c with
  | taylor c => exact checkTaylorCert_sound hc u t hu ht
  | grid c => exact checkWaveCert_sound c hc u t hu ht

end AtomicIonization.Universal
