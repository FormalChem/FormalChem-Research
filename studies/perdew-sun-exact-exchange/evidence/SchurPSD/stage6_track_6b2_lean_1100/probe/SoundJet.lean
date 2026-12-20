import PerdewSunSchurPSD6Cert.M1IntTaylor
import PerdewSunSchurPSD6Cert.M1IntBernsteinReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set PerdewSunSchurPSD PerdewSunSchurPSD.MellinInterval
namespace PerdewSunSchurPSD6Cert.HermiteTaylor
open M1IntCore

def wordMajor (X Y : ℝ) (M : List Term → ℝ) : ℕ → List Term → ℝ
  | 0, P => M P
  | n+1, P => X * wordMajor X Y M n (stepT P) + Y * wordMajor X Y M n (stepU P)

def boxBounds (a b c d : ℝ) (M : List Term → ℝ) : ℕ → List Term → Prop
  | 0, P => ∀ t ∈ Icc a b, ∀ u ∈ Icc c d, |value P t u| ≤ M P
  | n+1, P => boxBounds a b c d M n (stepT P) ∧ boxBounds a b c d M n (stepU P)

theorem mixed_box {X Y a b c d t u x y s : ℝ} {M : List Term → ℝ}
    (hx : |x| ≤ X) (hy : |y| ≤ Y)
    (ht : t+s*x ∈ Icc a b) (hu : u+s*y ∈ Icc c d)
    (n : ℕ) (P : List Term) (h : boxBounds a b c d M n P) :
    |along t u x y n P s| ≤ wordMajor X Y M n P := by
  induction n generalizing P with
  | zero => exact h _ ht _ hu
  | succ n ih =>
    rw [boxBounds] at h
    rw [along, wordMajor]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul hx (ih _ h.1) (abs_nonneg _) ((abs_nonneg _).trans hx)
    · rw [abs_mul]
      exact mul_le_mul hy (ih _ h.2) (abs_nonneg _) ((abs_nonneg _).trans hy)

theorem closed_path {a b t x s : ℝ} (h : t ∈ Icc a b) (he : t+x ∈ Icc a b)
    (hs : s ∈ Icc (0:ℝ) 1) : t+s*x ∈ Icc a b := by
  constructor
  · nlinarith only [h.1, he.1, hs.1, hs.2]
  · nlinarith only [h.2, he.2, hs.1, hs.2]

theorem positive_path {t x s : ℝ} (h : 0 < t) (he : 0 < t+x)
    (hs : s ∈ Icc (0:ℝ) 1) : 0 < t+s*x := by
  rcases le_total 0 x with h'|h'
  · exact add_pos_of_pos_of_nonneg h (mul_nonneg hs.1 h')
  · nlinarith only [he, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) h']

theorem box_remainder {X Y a b c d t u x y : ℝ} {M : List Term → ℝ}
    (hx : |x| ≤ X) (hy : |y| ≤ Y)
    (ht : t ∈ Icc a b) (hu : u ∈ Icc c d)
    (hte : t+x ∈ Icc a b) (hue : u+y ∈ Icc c d)
    (htp : 0 < t) (hup : 0 < u) (htf : 0 < t+x) (huf : 0 < u+y)
    (n : ℕ) (P : List Term) (h : boxBounds a b c d M (n+1) P) :
    value P (t+x) (u+y) ≤ moving (fun j => along t u x y j P) n 0 +
      wordMajor X Y M (n+1) P / (n+1).factorial := by
  apply high_degree_upper _ _ _ _ _ _ _ (fun _ => positive_path htp htf)
    (fun _ => positive_path hup huf)
  intro s hs
  exact (le_abs_self _).trans (mixed_box hx hy (closed_path ht hte hs)
    (closed_path hu hue hs) (n+1) P h)

theorem round_sum {ι : Type} (s : Finset ι) (p v e z : ι → ℝ)
    (hc : ∀ i ∈ s, |v i-p i| ≤ e i) (hz : ∀ i ∈ s, |z i| ≤ 1) :
    ∑ i ∈ s, v i * z i ≤ (∑ i ∈ s, p i * z i) + ∑ i ∈ s, e i := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have h := mul_le_mul (hc i hi) (hz i hi) (abs_nonneg _) ((abs_nonneg _).trans (hc i hi))
  rw [mul_one, ← abs_mul] at h
  linarith only [(le_abs_self _).trans h]

theorem one_sided_envelope {X Y C rhs exactValue envelope : ℝ} {w : ℕ}
    {T z p : MatrixZ} (hx : positiveColumns X w T) (hy : positiveColumns Y w T)
    (hc : certified w T z p = true) (hC : 0 < C)
    (hr : exactValue ≤ envelope)
    (he : evalTensor X Y p ≤ C * (rhs-envelope)) :
    exactValue ≤ rhs := by
  have hv := (tensor_sound hx hy hc).trans he
  exact hr.trans (sub_nonneg.mp (nonneg_of_mul_nonneg_right hv hC))

end PerdewSunSchurPSD6Cert.HermiteTaylor
