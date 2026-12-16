import Stage7CClosure.PhaseBounds
import Stage7CClosure.Remaining

noncomputable section
namespace Stage7C.Phase
open PerdewSunSchurPSD6 Full
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {ι : Type} [Fintype ι]

/-- All entries, including both contact columns, retain the same signed
frequency coefficient. The scale t cancels the Mellin denominator. -/
theorem phased_block (ix : ι → ℕ) (b : Block)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) {t u : ℝ} (ht : 0 < t) :
    t * cBlockReal (decode ix b) K 1 t u =
      ∑ i : Option ι, ∑ j : Option ι, entry b (Dyad.slot ix i) (Dyad.slot ix j) t * K 1 t u i j := by
  have coord (l : Fin (decode ix b).rank) (i : Option ι) :
      (decode ix b).coeff l i = (row b l.val).coord (Dyad.slot ix i) := by cases i <;> rfl
  rw [cBlockReal,cBlockKernel,Complex.re_sum,Finset.mul_sum]
  simp only [cBlockForm,coord,Finset.mul_sum,Complex.re_sum,entry_eq,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  let x := star ((row b l.val).coord (Dyad.slot ix i)) * (row b l.val).coord (Dyad.slot ix j)
  change t * (PerdewSunSchurPSD6.phase (b.freq/8) (t/1) * (↑(1*t:ℝ) : ℂ)⁻¹ *
    (x * (K 1 t u i j : ℂ))).re = (PerdewSunSchurPSD6.phase (b.freq/8) t * x).re * _
  rw [div_one,one_mul,← Complex.ofReal_inv,mul_right_comm _ (_ : ℂ) _,
    ← mul_assoc,Complex.mul_re,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  field_simp

def contraction (bs : List Block) (ix : ι → ℕ) (t : ℝ)
    (K : Option ι → Option ι → ℝ) :=
  ∑ i : Option ι, ∑ j : Option ι, matrix bs (Dyad.slot ix i) (Dyad.slot ix j) t * K i j

theorem phased_matrix (bs : List Block) (ix : ι → ℕ)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) {t u : ℝ} (ht : 0 < t) :
    t * (∑ b : Fin bs.length, cBlockReal (decode ix (block bs b.val)) K 1 t u) =
      contraction bs ix t (K 1 t u) := by
  rw [Finset.mul_sum]
  simp_rw [phased_block _ _ _ ht,contraction,matrix,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem split_matrix (bs : List Block) (ix : ι → ℕ)
    (t : ℝ) (K : Option ι → Option ι → ℝ) (h : K none none = 0) :
    contraction bs ix t K =
      (∑ i, matrix bs (ix i+1) 0 t * K (some i) none) +
      (∑ j, matrix bs 0 (ix j+1) t * K none (some j)) +
      ∑ i, ∑ j, matrix bs (ix i+1) (ix j+1) t * K (some i) (some j) := by
  simp only [contraction,Fintype.sum_option,Finset.sum_add_distrib,Dyad.slot,h,mul_zero,zero_add]
  ring

def gaussian (t u : ℝ) :=
  contraction blocksE eIndex t (hermiteScaledEntry6 rateE 1 t u)
def yukawa (t u : ℝ) :=
  contraction blocksY Fin.val t (yukawaScaledEntry6 rateY 1 t u)

theorem residual_eq {t u : ℝ} (ht : 0 < t) :
    complexScaledSmoothResidual certificate spec.alpha t u =
      t^2*(t*(1-(spec.alpha:ℝ)*(1+t)*u) + 2*(gaussian t u + yukawa t u)) := by
  have hm : t * complexScaledSmoothKernel certificate t u = gaussian t u + yukawa t u := by
    rw [complexScaledSmoothKernel,mul_add]
    exact congrArg₂ (· + ·) (phased_matrix blocksE eIndex (hermiteScaledEntry6 rateE) ht)
      (phased_matrix blocksY Fin.val (yukawaScaledEntry6 rateY) ht)
  rw [complexScaledSmoothResidual,← hm]
  ring

def netValue (t u sd yd ss ys : ℝ) :=
  t^2*(t*(1-(spec.alpha:ℝ)*(1+t)*u) + 2*(gaussian t u + yukawa t u))
    - ((yd + t^6*ys) + (sd+t^7*ss)*u)

theorem net_eq (w : Sample) {t u : ℝ} (ht : 0 < t) :
    netValue t u w.sd w.yd w.ss w.ys =
      complexScaledSmoothResidual certificate spec.alpha t u - w.hat t u := by
  rw [residual_eq ht,netValue,Sample.hat]
  ring

theorem leaf {b : S6Band} (hb : b ∈ spec.bands) {z : S6Box} (hz : z ∈ b.boxes)
    {w : Sample} (hd : lineOK z.uc z.ud w.sd w.yd = true)
    (hs : lineOK (z.ta*z.uc) (z.tb*z.ud) w.ss w.ys = true)
    (hc : ∀ i j, (w.net i j : ℝ) ≤ s6Eval z.poly 0 0)
    (he : remainder z ≤ z.rem)
    (hn : ∀ i j, |netValue (physNode z.ta z.tb i) (physNode z.uc z.ud j)
      w.sd w.yd w.ss w.ys - grid w.net i j| ≤ eps) : LeafBound z := by
  refine leaf_of_sample hb hz (w := w) ⟨hd,hs,?_,hc,he⟩
  intro i j
  have ht := (corners hb hz).1.trans_le (physNode_mem_Icc (corners hb hz).2.1 i).1
  simpa only [net_eq w ht,Sample.nodeOK] using hn i j

end Stage7C.Phase
