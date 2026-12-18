import Stage7CClosure.SignedTaylor
import Stage7CClosure.Certificate
import PerdewSunSchurPSD6.S6TailSlab

noncomputable section
namespace Stage7C.Signed
open PerdewSunSchurPSD6
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

theorem isum_fin (f : ℕ → ℤ) (n : ℕ) :
    (isum f n : ℝ) = ∑ i : Fin n, (f i.val : ℝ) := by
  induction n with
  | zero => simp [isum]
  | succ n ih => rw [isum,Int.cast_add,ih,Fin.sum_univ_castSucc]; rfl

theorem component_eq (b x : ℕ) : signed b x = (component b x : ℝ)/2^52 := by
  simp only [component,beq_iff_eq,signed]
  split <;> simp [neg_div]

theorem row_re (r : Row) (i : ℕ) : (r.coord i).re = (re r i : ℝ)/2^52 := component_eq _ _
theorem row_im (r : Row) (i : ℕ) : (r.coord i).im = (im r i : ℝ)/2^52 := component_eq _ _

def scalar (b : Block) (i : ℕ) (t : ℝ) :=
  let θ := (b.freq : ℝ)/8 * Real.log t
  Real.cos θ * ((contact false b i : ℝ)/2^104) -
    Real.sin θ * ((contact true b i : ℝ)/2^104)

theorem direct_eq {ι : Type} [Fintype ι] (ix : ι → ℕ) (b : Block)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) {t u : ℝ} (ht : 0 < t) :
    t * cBlockRealDirect (decode ix b) K 1 t u =
      ∑ i : ι, scalar b (ix i+1) t * K 1 t u (some i) none := by
  rw [cBlockRealDirect,cBlockKernelDirect,Complex.re_sum,Finset.mul_sum]
  simp only [cBlockDirectCol,Finset.mul_sum,Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [scalar,contact,isum_fin,Bool.false_eq_true,↓reduceIte,Finset.sum_div,
    Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  let r := row b l.val
  change t * (phase (b.freq / 8) (t/1) * ((↑(1*t:ℝ) : ℂ))⁻¹ *
    (star (r.coord (ix i+1)) * r.coord 0 * (K 1 t u (some i) none : ℂ))).re = _
  rw [div_one,one_mul,← Complex.ofReal_inv,phase_eq_cos_add_sin]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.star_def,
    Complex.conj_re,Complex.conj_im,row_re,row_im,Int.cast_mul,Int.cast_add,Int.cast_sub,r]
  field_simp
  ring

theorem sign_eq (k j : ℕ) (hk : k ≤ 12) :
    (component (j%2) (coeffN k j) : ℝ) / 4096 = (lag k).coeff j := by
  simp only [lag_coeff k hk,component,beq_iff_eq]
  split
  · rename_i h; rw [(Nat.even_iff.mpr h).neg_one_pow]; simp
  · rename_i h
    rw [(Nat.not_even_iff_odd.mp (mt Nat.even_iff.mp h)).neg_one_pow]
    simp

theorem mono_eq (b : Block) (i j : ℕ) (s : Bool) :
    (monomial s b i j : ℝ)/2^116 =
      ∑ k : Fin 7, ((contact s b (Dyad.here i k.val) : ℝ)/2^104) *
        (lag k.val).coeff j := by
  rw [monomial,isum_fin,Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sign_eq _ _ (by omega),Int.cast_mul]
  ring

theorem waveE (b : Fin blocksE.length) (i : Fin 8) (j : Fin 7) (t : ℝ) :
    wave gaussian (7*i.val+j.val) b.val t =
      ∑ k : Fin 7, scalar (block blocksE b.val) (Dyad.here i.val k.val) t *
        (lag k.val).coeff j.val := by
  have h := each_lt (each_lt (each_lt tableE_ok b.isLt) i.isLt) j.isLt
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  simp only [wave,coord,gaussian,Family.freq,h.1,h.2,mono_eq,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold scalar; ring

theorem waveY (b : Fin blocksY.length) (i : Fin 14) (t : ℝ) :
    wave yukawa i.val b.val t = scalar (block blocksY b.val) (i.val+1) t := by
  have h := each_lt (each_lt tableY_ok b.isLt) i.isLt
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  simp only [wave,coord,yukawa,Family.freq,h.1,h.2,scalar,Int.cast_mul,Int.cast_ofNat]
  ring

def radial (t u : ℝ) (i : Fin 8) :=
  let x := rateE i*u^2
  (∑ j : Fin 7, combined gaussian (7*i.val+j.val) t*x^j.val) *
    s6Pi32 (rateE i) * Real.exp (-x)

def screened (t u : ℝ) (i : Fin 14) :=
  combined yukawa i.val t * ((rateY i)^2/(4*Real.pi)) * Real.exp (-(rateY i*u))

theorem radial_eq {t u : ℝ} (ht : 0 < t) :
    t * (∑ b, cBlockRealDirect (certificate.E b) (hermiteEntry6 certificate.p) 1 t u) =
      ∑ i, radial t u i := by
  rw [Finset.mul_sum]
  change (∑ b : Fin blocksE.length, t * cBlockRealDirect (decode eIndex (block blocksE b.val))
    (hermiteEntry6 rateE) 1 t u) = _
  simp_rw [direct_eq _ _ _ ht,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [radial,combined,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [waveE b i,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hermiteEntry6,one_pow,mul_one,hermiteSingle6,
    Polynomial.eval_eq_sum_range' ((lag_natDegree_le k.val).trans_lt k.isLt),Finset.sum_range,
    Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold eIndex Dyad.here s6Pi32; ring

theorem screened_eq {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    u * (t * (∑ b, cBlockRealDirect (certificate.Y b) (yukawaEntry6 certificate.y) 1 t u)) =
      ∑ i, screened t u i := by
  rw [Finset.mul_sum]
  change u * (∑ b : Fin blocksY.length, t * cBlockRealDirect (decode Fin.val (block blocksY b.val))
    (yukawaEntry6 rateY) 1 t u) = _
  simp_rw [direct_eq _ _ _ ht]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [screened,combined,Finset.sum_mul,Finset.mul_sum,yukawaEntry6,mul_one,
    PerdewSunSchurPSD.yukawaSingle]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [neg_mul,waveY b i]
  field_simp

theorem scaled_direct {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    t*u*complexDirectCol certificate t u =
      u*(∑ i, radial t u i) + ∑ i, screened t u i := by
  rw [complexDirectCol,mul_comm t, mul_assoc,mul_add,mul_add,radial_eq ht,screened_eq ht hu]

end Stage7C.Signed
