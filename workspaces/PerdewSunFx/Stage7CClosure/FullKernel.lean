import Stage7CClosure.FullGram
import Stage7CClosure.SignedGram
import Stage7CClosure.TailWeights

noncomputable section
namespace Stage7C.Full
open PerdewSunSchurPSD6 Signed
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def entry (b : Block) (i j : ℕ) (t : ℝ) :=
  let θ := (b.freq : ℝ)/8 * Real.log t
  Real.cos θ * ((gram false b i j : ℝ)/2^104) -
    Real.sin θ * ((gram true b i j : ℝ)/2^104)

def matrix (bs : List Block) (i j : ℕ) (t : ℝ) :=
  ∑ b : Fin bs.length, entry (block bs b.val) i j t

theorem entry_eq (b : Block) (i j : ℕ) (t : ℝ) :
    entry b i j t =
      ∑ l : Fin b.rows.length, (phase (b.freq/8) t * (star ((row b l.val).coord i) *
        (row b l.val).coord j)).re := by
  simp only [entry,gram,isum_fin,Bool.false_eq_true,↓reduceIte,Finset.sum_div,
    Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [phase_eq_cos_add_sin]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.star_def,
    Complex.conj_re,Complex.conj_im,row_re,row_im,Int.cast_mul,Int.cast_add,Int.cast_sub]
  ring

variable {ι : Type} [Fintype ι]

def field (bs : List Block) (ix : ι → ℕ) (t : ℝ) (i : Option ι) (j : ι) :=
  matrix bs (Dyad.slot ix i) (ix j+1) t

theorem field_abs (bs : List Block) (ix : ι → ℕ) (t : ℝ) (i : Option ι) (j : ι) :
    |field bs ix t i j| ≤
    ∑ b : Fin bs.length, cBlockAbsWeight (decode ix (block bs b.val)) i (some j) := by
  unfold field matrix
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [entry_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,phase_norm,one_mul,norm_mul,norm_star]
  cases i <;> exact le_rfl

theorem block_eq (ix : ι → ℕ) (b : Block)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) {t u : ℝ} (ht : 0 < t) :
    t * cBlockRealNonDirect (decode ix b) K 1 t u =
      ∑ i : Option ι, ∑ j : ι, entry b (Dyad.slot ix i) (ix j+1) t * K 1 t u i (some j) := by
  have split (l : Fin (decode ix b).rank) : cBlockNonDirect (decode ix b) l K 1 t u =
      ∑ i : Option ι, ∑ j : ι, star ((row b l.val).coord (Dyad.slot ix i)) *
        (row b l.val).coord (ix j+1) * (K 1 t u i (some j) : ℂ) := by
    rw [Fintype.sum_option]; rfl
  rw [cBlockRealNonDirect,cBlockKernelNonDirect,Complex.re_sum,Finset.mul_sum]
  simp only [split,Finset.mul_sum,Complex.re_sum,entry_eq,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  let x := star ((row b l.val).coord (Dyad.slot ix i)) * (row b l.val).coord (ix j+1)
  change t * (phase (b.freq/8) (t/1) * (↑(1*t:ℝ) : ℂ)⁻¹ *
    (x * (K 1 t u i (some j) : ℂ))).re = (phase (b.freq/8) t * x).re * _
  rw [div_one,one_mul,← Complex.ofReal_inv,mul_right_comm _ (_ : ℂ) _,
    ← mul_assoc,Complex.mul_re,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  field_simp

theorem matrix_eq (bs : List Block) (ix : ι → ℕ)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) {t u : ℝ} (ht : 0 < t) :
    t * (∑ b : Fin bs.length, cBlockRealNonDirect (decode ix (block bs b.val)) K 1 t u) =
      ∑ i : Option ι, ∑ j : ι, field bs ix t i j * K 1 t u i (some j) := by
  rw [Finset.mul_sum]
  simp_rw [block_eq _ _ _ ht,field,matrix,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The absolute weight is used only for the analytic remainder. -/
theorem transfer {x a b m e : ℝ} (hx : |x| ≤ m) (he : |a-b| ≤ e) :
    x*a ≤ x*b + m*e := by
  rw [← sub_le_iff_le_add',← mul_sub]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hx he (abs_nonneg _) ((abs_nonneg _).trans hx))

end Stage7C.Full
