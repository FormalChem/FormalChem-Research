import Stage7CClosure.FullKernel
import Stage7CClosure.FullGaussian

noncomputable section
namespace Stage7C.Full
open PerdewSunSchurPSD6
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def order : Option EI → ℕ
  | none => 0
  | some i => i.2.val

def modelE (i : Option EI) (j : EI) :=
  if order i = 0 then Dyad.lagZero j.2.val * s6Pi32 (rateE j.1) else 0

def errorE (i : Option EI) (j : EI) :=
  Dyad.lagZero (order i + j.2.val) * s6Pi32 (rateE j.1) * weight (order i)

theorem entry_error {t u : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2^17) (hu : 0 < u)
    (hc : t*u ≤ 5/8192) (i : Option EI) (j : EI) :
    |hermiteEntry6 rateE 1 t u i (some j) - modelE i j * t^3| ≤ errorE i j * t^3 := by
  have hp : 0 < rateE j.1 := certificate.p_pos j.1
  have hq := mul_pos hp (pow_pos ht 2)
  have hx : rateE j.1*t^2*u^2 ≤ 5/16384 := by
    rw [mul_assoc,← mul_pow]
    exact (mul_le_mul (rateE_range j.1).2 (pow_le_pow_left₀ (mul_pos ht hu).le hc 2)
      (sq_nonneg _) (by norm_num)).trans (by norm_num)
  cases i with
  | none =>
    have h := leading hq (mul_le_of_le_one_right hq.le (by norm_num)) le_rfl hx
      (by norm_num : (99999:ℝ)/100000 ≤ 1) le_rfl j.2
    rw [one_pow,one_mul,s6Pi32_mul_sq hp ht] at h
    simp only [modelE,errorE,order,weight,ite_true,zero_add,hermiteEntry6]
    convert h using 1 <;> ring_nf
  | some i =>
    have h := pair_error (rateE_range i.1).1 hq
      (mul_le_mul (rateE_range j.1).2 (pow_le_pow_left₀ ht.le ht' 2)
        (sq_nonneg _) (by norm_num)) hx i.2 j.2
    rw [s6Pi32_mul_sq hp ht] at h
    simp only [modelE,errorE,order,hermiteEntry6,one_pow,mul_one]
    by_cases hz : i.2.val = 0 <;> simp only [hz, ↓reduceIte, zero_mul] at h ⊢ <;>
      convert h using 1 <;> ring_nf

open Dyad in
def errorN (i k j l : ℕ) :=
  mul (mul (radialWeight i (here j l)) (prefactor j))
    (if k = 0 then up D 512 else powUp (up D 800000) k)

open Dyad in
def contactN := total (fun j => total (fun l =>
  mul (mul (radialWeight (here j l) 0) (prefactor j)) (up D 512)) 7) 8

open Dyad in
def matrixN := total (fun i => total (fun k =>
  total (fun j => total (fun l => errorN (here i k) k j l) 7) 8) 7) 8

theorem error_checked : contactN + matrixN ≤ 62000 * Dyad.D := by decide +kernel

theorem weight_up (k : ℕ) :
    Dyad.Up (weight k) (if k = 0 then Dyad.up Dyad.D 512 else Dyad.powUp (Dyad.up Dyad.D 800000) k) := by
  unfold weight
  by_cases h : k = 0
  · simp only [h,ite_true]
    constructor
    · norm_num
    · rw [Dyad.val,div_le_div_iff₀ (by norm_num) Dyad.dpos]
      have hv := Dyad.up_spec Dyad.D 512 (by norm_num)
      push_cast at hv; linarith only [hv]
  · simp only [ite_eq_right h]
    apply Dyad.Up.powUp
    constructor
    · norm_num
    · rw [Dyad.val,div_le_div_iff₀ (by norm_num) Dyad.dpos]
      have hv := Dyad.up_spec Dyad.D 800000 (by norm_num)
      push_cast at hv; linarith only [hv]

theorem e_bound : (∑ i : Option EI, ∑ j : EI, Dyad.E i (some j) * errorE i j) ≤ 62000 := by
  suffices h : Dyad.Up (∑ i : Option EI, ∑ j : EI, Dyad.E i (some j) * errorE i j) (contactN + matrixN) by
    simpa only [Dyad.nat_val,Nat.cast_ofNat] using (h.weaken error_checked).2
  rw [Fintype.sum_option]
  simp only [Fintype.sum_prod_type]
  apply Dyad.Up.add
  · refine Dyad.Up.sum fun j => Dyad.Up.sum fun l => ?_
    have hh := each_lt (each_lt Dyad.weights_ok j.isLt) l.isLt
    rw [Bool.and_eq_true] at hh
    have hw := ((Dyad.e_up (some (j,l)) none).mul (Dyad.zero_cap l.val)).weaken
      (of_decide_eq_true hh.1)
    rw [Dyad.e_symm none,errorE,order,zero_add,← mul_assoc,← mul_assoc]
    exact (hw.mul (Dyad.pref_up j)).mul (weight_up 0)
  · refine Dyad.Up.sum fun i => Dyad.Up.sum fun k =>
      Dyad.Up.sum fun j => Dyad.Up.sum fun l => ?_
    rw [errorE,order,← mul_assoc,← mul_assoc]
    exact ((Dyad.weighted_up i j k l).mul (Dyad.pref_up j)).mul (weight_up k.val)

def eCoeff (t : ℝ) (j : Fin 8) :=
  ∑ l : Fin 7, (field blocksE eIndex t none (j,l) +
    ∑ i : Fin 8, field blocksE eIndex t (some (i,0)) (j,l)) * Dyad.lagZero l.val

theorem model_sum (t : ℝ) :
    (∑ i : Option EI, ∑ j : EI, field blocksE eIndex t i j * modelE i j) =
      ∑ j : Fin 8, eCoeff t j * s6Pi32 (rateE j) := by
  rw [Finset.sum_comm,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eCoeff,Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [modelE,order,ite_true,mul_ite,mul_zero,Fin.val_eq_zero_iff,Finset.sum_ite_eq',
    Finset.mem_univ,Finset.sum_mul,add_mul,mul_assoc]

theorem e_le {t u : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2^17) (hu : 0 < u)
    (hc : t*u ≤ 5/8192) :
    t * (∑ b, cBlockRealNonDirect (certificate.E b) (hermiteEntry6 rateE) 1 t u) ≤
      (∑ j : Fin 8, eCoeff t j * s6Pi32 (rateE j)) * t^3 + 62000*t^3 := by
  rw [show (∑ b, cBlockRealNonDirect (certificate.E b) (hermiteEntry6 rateE) 1 t u) =
    ∑ b : Fin blocksE.length, cBlockRealNonDirect (decode eIndex (block blocksE b.val))
      (hermiteEntry6 rateE) 1 t u by rfl,matrix_eq _ _ _ ht,← model_sum]
  refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right e_bound (pow_pos ht 3).le))
  simp only [Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [mul_assoc,mul_assoc (Dyad.E _ _)]
  exact transfer (field_abs _ _ _ _ _) (entry_error ht ht' hu hc i j)

end Stage7C.Full
