import Stage7CClosure.Sign80Horner
import Stage7CClosure.Sign80Eval
import Stage7CClosure.PhaseGaussian

noncomputable section
namespace Stage7C.Sign80
open Phase PerdewSunSchurPSD6
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

theorem mono64 {x : ℝ} (hx : 64 ≤ x) {k : ℕ} (hk : k ≤ 12) :
    x^k * Real.exp (-x) ≤ 64^k * realUnit tail64 := by
  have hh : (k:ℝ) ≤ 64 := by exact_mod_cast (by omega : k ≤ 64)
  have he := PerdewSunSchurPSD.MellinInterval.joint_antitone (by norm_num : (0:ℝ)<64) hh hx
  exact he.trans (mul_le_mul_of_nonneg_left tail64_le (by positivity))

theorem tail80 {g : Gaussian} {n : ℕ} (hn : n ≤ 13)
    {f : ℕ → ℝ} (h : ∀ k < n, Holds (g.coeff k) (f k)) (hd : g.degree = n)
    (x : ℝ) (hx : 64 ≤ x) :
    Holds ((point 0).inflate (tailWeight80 g))
      ((∑ k : Fin n, f k.val*x^k.val)*Real.exp (-x)) := by
  apply zero80.inflate
  rw [sub_zero,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let b := fun k => (g.coeff k).radius * 64^k
  have he : (∑ k : Fin n, |f k.val*x^k.val*Real.exp (-x)|) ≤
      (∑ k : Fin n, (b k.val:ℝ)) * tail64 / unit / unit80 := by
    rw [Finset.sum_mul,Finset.sum_div,Finset.sum_div]
    refine Finset.sum_le_sum fun k _ => ?_
    have hx0 : 0 ≤ x := by linarith
    rw [mul_assoc,abs_mul,abs_of_nonneg (mul_nonneg (pow_nonneg hx0 _) (Real.exp_pos _).le)]
    refine (mul_le_mul (h k k.isLt).radius (mono64 hx (by omega)) (by positivity)
      (div_nonneg (by positivity) pos80.le)).trans_eq ?_
    simp only [val80,realUnit,Int.cast_natCast,b,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  refine he.trans ?_
  rw [tailWeight80,hd,val80,Int.cast_natCast]
  apply div_le_div_of_nonneg_right _ pos80.le
  have ht := (div_le_iff₀ upos).mpr (Dyad.up_spec (total b n * tail64) unit upos)
  rw [Nat.cast_mul,total_fin] at ht
  exact ht

variable {a U : Box} {t u : ℝ}

theorem term80 {g : Gaussian} {n : ℕ} (hn : n ≤ 13)
    {p : ℝ} {w : Fin n → ℝ} (h : Model g p n w) (hp : 0 ≤ p)
    (hu : Holds U u) :
    Holds (evaluateG80 (roundedG g) (mul80 U U)) (∑ k, w k * hermiteSingle6 p k.val u) := by
  let f := fun j => s6Pi32 p * ∑ k, w k * (lag k.val).coeff j
  have hc (k) (hk : k < n) : Holds ((roundedG g).coeff k) (f k) := by
    simp only [roundedG,tab_eq]
    exact narrow_has (h.2.2 k hk)
  have hd : (roundedG g).degree = n := h.2.1
  have hz : Holds (mul80 (roundedG g).rate (mul80 U U)) (p*(u*u)) := (narrow_has h.1).mul (hu.mul hu)
  rw [← sq] at hz
  have eq : (∑ k, w k * hermiteSingle6 p k.val u) =
      (∑ j : Fin n, f j.val * (p*u^2)^j.val)*Real.exp (-(p*u^2)) := by
    simp only [f,Finset.mul_sum,Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hermiteSingle6,s6Pi32,Polynomial.eval_eq_sum_range'
      ((lag_natDegree_le k.val).trans_lt k.isLt),Finset.sum_range,
      Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [eq,evaluateG80]
  split
  · rename_i hk
    refine tail80 hn hc hd _ (le_trans ?_ hz.1)
    rw [val80,le_div_iff₀ pos80]
    exact_mod_cast hk
  · rw [hd,Horner80.correct (v := f) hz hc]
    have hh := Sign80.series_has (F := (roundedG g).coeff) (f := f) hz 0 n
      (fun j _ h' => hc j (by simpa using h'))
    simp only [Nat.zero_add] at hh
    exact hh.mul (exp80_has hz (by positivity))

theorem gauss80_has (h : Time a t) (hu : Holds U u) :
    Holds (gauss80 (rounded (frame a)) U) (gaussian t u) := by
  rw [← rowE_eq]
  refine Holds.mul ?_ hu
  refine Sign80.sum_has ?_
  intro i
  let m := amplitude blocksE (waves blocksE a)
  have hp : 0 < rateE i := certificate.p_pos i
  have h1 : Model (Phase.direct m i.val) (rateE i) 7 (fun k => matrixE t (ix i.val k.val) 0) := by
    unfold Phase.direct
    simp only [tab_eq]
    refine poly_has (by decide) (gaussian_has i) hp.le ?_
    intro k
    exact amplitude_has blocksE h _ _
  have h2 : Model (reverseCol m a i.val) (rateE i*t^2) 7
      (fun k => matrixE t 0 (ix i.val k.val)) := by
    have hw := (gaussian_has i).mul (h.1.mul h.1)
    rw [← sq] at hw
    unfold reverseCol
    simp only [tab_eq]
    refine poly_has (by decide) hw (by positivity) ?_
    intro k
    exact amplitude_has blocksE h _ _
  have he := (term80 (by decide) h1 hp.le hu).add (term80 (by decide) h2 (by positivity) hu)
  have hs : Holds (Signed.sum (fun j => evaluateG80 (roundedG (pair m a i.val j)) (mul80 U U)) 8)
      (∑ j : Fin 8, ∑ r, pairCoeff t i j r * hermiteSingle6 (joint t i j) r.val u) :=
    Sign80.sum_has fun j => term80 le_rfl (pair_model h i j) (joint_nn _ _ _) hu
  simp only [rounded,frame,bankE,cached_eq,tab_eq]
  exact he.add hs

end Stage7C.Sign80
