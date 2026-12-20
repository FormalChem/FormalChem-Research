import Stage8Universal.Analytic.Charts
import Stage8Universal.Analytic.SineMoments
import Stage8Universal.Analytic.Packing

noncomputable section
namespace Stage8Universal.Laguerre
open Stage8Universal.Core Finset
set_option maxHeartbeats 900000

/-- Coefficients of (1+z)^(i+3) times the Laguerre witness polynomial in 1+z. -/
def change : ℕ → List ℤ → ℕ → ℤ
  | _, [], _ => 0
  | i, c::cs, j => c * (i+3).choose j + change (i+1) cs j

theorem horner_shift (z : ℤ) (i : ℕ) (cs : List ℤ) {N : ℕ} (h : i+cs.length+3 ≤ N) :
    (1+z)^(i+3) * horner (1+z) cs = ∑ j ∈ range N, change i cs j * z^j := by
  induction cs generalizing i with
  | nil => simp [horner,change]
  | cons c cs ih =>
    simp only [List.length_cons] at h
    have e : (1+z)^(i+3) = ∑ j ∈ range N, ((i+3).choose j:ℤ) * z^j := by
      rw [add_comm, add_pow]
      simp only [one_pow, mul_one]
      rw [← sum_subset (range_mono (show i+3+1 ≤ N by omega)) (f := fun j =>
        ((i+3).choose j:ℤ) * z^j) (by
          intro j _ hj
          rw [Nat.choose_eq_zero_of_lt (show i+3 < j by simp at hj; omega),Nat.cast_zero,zero_mul])]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    rw [horner, mul_add, ← mul_assoc, ← pow_succ, show i+3+1 = i+1+3 by omega,
      ih (i+1) (by omega),e]
    simp only [change,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
    congr 1
    exact sum_congr rfl fun _ _ => by ring

theorem change_eq (i : ℕ) (cs : List ℤ) (j : ℕ) :
    monomial i cs j = (change i cs (j+3):ℝ) * (-1)^j / j.factorial := by
  induction cs generalizing i with
  | nil => simp [monomial,change]
  | cons c cs ih =>
    rw [monomial,change,ih]
    push_cast
    rcases le_or_gt j i with h|h
    · rw [coeff_eq h]; ring
    · rw [coeff_zero h,Nat.choose_eq_zero_of_lt (Nat.add_lt_add_right h 3)]
      simp

def factorMode (cs : List ℤ) (j : ℕ) := (-2:ℤ)^j * change 0 cs (j+3)

theorem mode_eq (cs : List ℤ) (a : ℝ) (j : ℕ) :
    mode cs a j = (factorMode cs j:ℝ) * a^(j+2) / ((j.factorial:ℝ)*10^22) := by
  rw [mode,change_eq,factorMode]
  push_cast
  rw [show (-2:ℝ) = -1*2 by norm_num, mul_pow]
  ring

theorem fac_eq (n : ℕ) : fac n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fac,ih,Nat.factorial_succ]

theorem binom_eq {n k : ℕ} (hk : k ≤ n) : binom n k = n.choose k := by
  simp only [binom,fac_eq,Nat.choose_eq_factorial_div_factorial hk]

theorem factorial_ratio (i j : ℕ) :
    ((fac (i+j+3) / (fac i * fac j) : ℕ):ℝ) =
      ((i+j+3).factorial:ℝ) / (i.factorial * (j.factorial:ℝ)) := by
  have e : i.factorial*j.factorial ∣ (i+j+3).factorial := by
    apply dvd_trans _ (Nat.factorial_dvd_factorial (show i+j ≤ i+j+3 by omega))
    exact ⟨(i+j).choose j, by rw [← Nat.add_choose_mul_factorial_mul_factorial i j]; ring⟩
  simp only [fac_eq]
  rw [Nat.cast_div e, Nat.cast_mul]
  exact_mod_cast (Nat.mul_ne_zero (Nat.factorial_ne_zero i) (Nat.factorial_ne_zero j))

theorem chebyshev_chart {z : ℂ} {r : ℝ} (hz : z+z⁻¹ = 2*r) (hne : z ≠ 0)
    (i j : ℕ) :
    (z+1)^(2*(i+2)) * (-((z-1)^2))^(j+2) =
      (4*z)^(i+j+4) * (((1+r)/2:ℝ):ℂ)^(i+2) * (((1-r)/2:ℝ):ℂ)^(j+2) := by
  have e := congrArg (fun w : ℂ => w*z) hz
  rw [add_mul,inv_mul_cancel₀ hne] at e
  have a : (z+1)^2 = 4*z*(((1+r)/2:ℝ):ℂ) := by push_cast; linear_combination e
  have b : -((z-1)^2) = 4*z*(((1-r)/2:ℝ):ℂ) := by push_cast; linear_combination -e
  rw [pow_mul,a,b,show i+j+4 = i+2+(j+2) by omega,pow_add (4*z),mul_pow,mul_pow]
  ring

end Stage8Universal.Laguerre

namespace Stage8Universal
open Stage8Universal.Core Finset
set_option maxHeartbeats 800000

private theorem low_part (b : ℤ) (hb : 0 < b) (v : ℕ → ℤ) (k : ℕ)
    (h : ∀ j < k, 2*|v j|+1 ≤ b) :
    2*|∑ j ∈ range k, v j * b^j| < b^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hl := ih fun j hj => h j (by omega)
    have hh := mul_le_mul_of_nonneg_right (h k (by omega)) (pow_nonneg hb.le k)
    rw [sum_range_succ,pow_succ]
    have h1 := abs_add_le (∑ j ∈ range k, v j * b^j) (v k * b^k)
    rw [abs_mul, abs_of_pos (pow_pos hb k)] at h1
    linarith only [h1,hh,hl]

theorem digit_sum {bits N k : ℕ} (v : ℕ → ℤ) (hk : k < N)
    (h : ∀ j < N, 2*|v j|+1 ≤ (2:ℤ)^bits) :
    digit bits k (∑ j ∈ range N, v j * ((2:ℤ)^bits)^j) = v k := by
  let b : ℤ := 2^bits
  let l := ∑ j ∈ range k, v j * b^j
  let u := ∑ j ∈ range (N-(k+1)), v (k+1+j)*b^j
  have hb : 0 < b := by unfold b; positivity
  have he : (∑ j ∈ range N, v j * b^j) = l + v k * b^k + u * b * b^k := by
    conv_lhs => rw [← Nat.add_sub_of_le hk, sum_range_add, sum_range_succ]
    unfold l u
    rw [Finset.sum_mul, Finset.sum_mul]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [pow_add,pow_succ]
    ring
  have hl : 2*|l| < b^k := low_part b hb v k (fun j hj => h j (by omega))
  have hv : 2*|v k|+1 ≤ b := h k hk
  have h1 : 0 ≤ l + b^k/2 ∧ l + b^k/2 < b^k := by
    have := neg_le_abs l
    have := le_abs_self l
    omega
  have h2 : 0 ≤ v k + b / 2 ∧ v k + b / 2 < b := by
    have := neg_le_abs (v k)
    have := le_abs_self (v k)
    omega
  apply digit_eq (upper := u) _ _ h2.1 h2.2
  · rw [pow_mul,he]
    change v k*b^k ≤ l + v k*b^k + u*b*b^k + b^k/2 - u*b*b^k
    linarith only [h1.1]
  · rw [pow_mul,he]
    change l + v k*b^k + u*b*b^k + b^k/2 - u*b*b^k < (v k+1)*b^k
    linarith only [h1.2]

end Stage8Universal

namespace Stage8Universal.Laguerre
open Stage8Universal.Core Finset
set_option maxHeartbeats 1200000

def rawGram (i j : ℕ) : List Factor → ℤ
  | [] => 0
  | f::fs => f.weight * change 0 f.coeff (i+3) * change 0 f.coeff j + rawGram i j fs

theorem gramLine_eq {N bits i : ℕ} {fs : List Factor} (hi : i+3 < N)
    (hlen : ∀ f ∈ fs, f.coeff.length+3 ≤ N)
    (hbits : ∀ f ∈ fs, ∀ j < N, 2*|change 0 f.coeff j|+1 ≤ (2:ℤ)^bits) :
    gramLine bits i (packedFactors bits fs) =
      ∑ j ∈ range N, rawGram i j fs * ((2:ℤ)^bits)^j := by
  induction fs with
  | nil => simp [packedFactors,gramLine,rawGram]
  | cons f fs ih =>
    have he := horner_shift ((2:ℤ)^bits) 0 f.coeff (N := N)
      (by simpa using hlen f (by simp))
    have hrec := ih (fun g h => hlen g (by simp [h])) (fun g h => hbits g (by simp [h]))
    rw [packedFactors,gramLine, he,digit_sum _ hi (hbits f (by simp)), hrec]
    simp only [rawGram, add_mul, Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

theorem gramEntry_eq {N bits d i j : ℕ} {fs : List Factor} (hi : i < d) (hi' : i+3 < N)
    (hj : j+3 < N) (hlen : ∀ f ∈ fs, f.coeff.length+3 ≤ N)
    (hv : ∀ f ∈ fs, ∀ k < N, 2*|change 0 f.coeff k|+1 ≤ (2:ℤ)^bits)
    (hg : ∀ k < N, 2*|rawGram i k fs|+1 ≤ (2:ℤ)^bits) :
    gramEntry bits i j ((List.range d).map fun l => gramLine bits l (packedFactors bits fs)) =
      rawGram i (j+3) fs * (-2:ℤ)^(i+j) := by
  simp only [gramEntry, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
  rw [gramLine_eq hi' hlen hv, digit_sum _ hj hg]

theorem change_bound {A : ℤ} (hA : 0 ≤ A) (cs : List ℤ) (i j D : ℕ)
    (hd : i + cs.length ≤ D) (ha : ∀ c ∈ cs, |c| ≤ A) :
    |change i cs j| ≤ cs.length * A * (2:ℤ)^(D+3) := by
  induction cs generalizing i with
  | nil => simp [change]
  | cons c cs ih =>
    simp only [List.length_cons] at hd ⊢
    have he := ih (i+1) (by omega) (fun x h => ha x (by simp [h]))
    have hb : ((i+3).choose j:ℤ) ≤ (2:ℤ)^(D+3) := by
      exact_mod_cast ((Nat.choose_le_two_pow (i+3) j).trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) (show i+3 ≤ D+3 by omega)))
    rw [change]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (show (0:ℤ) ≤ (i+3).choose j by positivity)]
    have hc := mul_le_mul (ha c (by simp)) hb (Nat.cast_nonneg _) hA
    push_cast
    linarith only [hc,he]

theorem rawGram_bound {A W : ℤ} (hA : 0 ≤ A) (hW : 0 ≤ W) (fs : List Factor)
    (i j : ℕ) (hw : ∀ f ∈ fs, (f.weight:ℤ) ≤ W)
    (hv : ∀ f ∈ fs, ∀ k, |change 0 f.coeff k| ≤ A) :
    |rawGram i j fs| ≤ fs.length * W * A^2 := by
  induction fs with
  | nil => simp [rawGram]
  | cons f fs ih =>
    have he := ih (fun g h => hw g (by simp [h])) (fun g h => hv g (by simp [h]))
    rw [rawGram]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _), List.length_cons, Nat.cast_add, Nat.cast_one]
    have h : (f.weight:ℤ)*|change 0 f.coeff (i+3)| * |change 0 f.coeff j| ≤ W*A*A := by
      gcongr
      · exact hw f (by simp)
      · exact hv f (by simp) _
      · exact hv f (by simp) _
    linarith only [he,h]

end Stage8Universal.Laguerre

namespace Stage8Universal.Laguerre
open Stage8Universal.Core
set_option maxHeartbeats 1000000

theorem gram_no_carry {d bits i j w c : ℕ} {fs : List Factor}
    (hi : i < d) (hj : j < d)
    (hd : (fs.all fun f => f.coeff.length == d) = true)
    (hw : (fs.all fun f => decide (f.weight ≤ w) &&
      f.coeff.all fun x => decide (x.natAbs ≤ c)) = true)
    (hl : 2*(d*c*2^(d+3))+1 ≤ 2^bits)
    (hg : 2*(fs.length*w*(d*c*2^(d+3))^2)+1 ≤ 2^bits) :
    gramEntry bits i j ((List.range d).map fun l => gramLine bits l (packedFactors bits fs)) =
      rawGram i (j+3) fs * (-2:ℤ)^(i+j) := by
  simp only [List.all_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hd hw
  let A := (d:ℤ)*c*2^(d+3)
  have h (f : Factor) (hf : f ∈ fs) (k : ℕ) : |change 0 f.coeff k| ≤ A := by
    have hx (x : ℤ) (he : x ∈ f.coeff) : |x| ≤ (c:ℤ) := by
      rw [← Int.natCast_natAbs]
      exact Int.ofNat_le.mpr ((hw f hf).2 x he)
    have h := change_bound (Int.natCast_nonneg c) f.coeff 0 k d (by simp [hd f hf]) hx
    rwa [hd f hf] at h
  apply gramEntry_eq (N := d+3) hi (by omega) (by omega)
  · exact fun f hf => by rw [hd f hf]
  · intro f hf k _
    have h1 : 2*A+1 ≤ (2:ℤ)^bits := by unfold A; exact_mod_cast hl
    linarith only [h f hf k,h1]
  · intro k _
    have h1 := rawGram_bound (show 0 ≤ A by unfold A; positivity) (Int.natCast_nonneg w)
      fs i k (fun f hf => Int.ofNat_le.mpr (hw f hf).1) h
    have h2 : 2*(fs.length*(w:ℤ)*A^2)+1 ≤ (2:ℤ)^bits := by unfold A; exact_mod_cast hg
    linarith only [h1,h2]

end Stage8Universal.Laguerre

namespace Stage8Universal.Laguerre
open Stage8Universal.Core Finset
set_option maxHeartbeats 1200000

def momentTerm (wd i j : ℕ) (a b w : ℝ) (z : ℤ) :=
  ((z:ℝ) * ((fac (i+j+3) / (fac i * fac j) : ℕ):ℝ)) *
    a^(i+2) * b^(j+2) * shifted (i+j+4) w / ((wd:ℝ)*10^44)

theorem moment_add (wd i j : ℕ) (a b w : ℝ) (z t : ℤ) :
    momentTerm wd i j a b w (z+t) =
      momentTerm wd i j a b w z + momentTerm wd i j a b w t := by
  simp only [momentTerm, Int.cast_add]
  ring

theorem mode_product (wd i j : ℕ) (a b w : ℝ) (f : Factor) :
    (f.weight:ℝ)/wd * (mode f.coeff a i * mode f.coeff b j *
      ((i+j+3).factorial * shifted (i+j+4) w)) =
    momentTerm wd i j a b w (f.weight * change 0 f.coeff (i+3) * change 0 f.coeff (j+3) *
      (-2:ℤ)^(i+j)) := by
  rw [momentTerm, factorial_ratio,mode_eq,mode_eq,factorMode,factorMode,pow_add (-2:ℤ)]
  push_cast
  ring

theorem kernel_moments (wd D : ℕ) (fs : List Factor) (a b w : ℝ)
    (hab : a+b=1) (hd : ∀ f ∈ fs, f.coeff.length = D) :
    kernelSum wd a b w fs = ∑ i ∈ range D, ∑ j ∈ range D,
      momentTerm wd i j a b w (rawGram i (j+3) fs * (-2:ℤ)^(i+j)) := by
  induction fs with
  | nil => simp [kernelSum,momentTerm,rawGram]
  | cons f fs ih =>
    rw [kernelSum,row_shift _ hab,hd f (by simp),ih (fun g h => hd g (by simp [h]))]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [mode_product,rawGram,add_mul,moment_add]

theorem kernel_gram {D bits wd c w : ℕ} {fs : List Factor}
    (hd : (fs.all fun f => f.coeff.length == D) = true)
    (hw : (fs.all fun f => decide (f.weight ≤ w) &&
      f.coeff.all fun x => decide (x.natAbs ≤ c)) = true)
    (hl : 2*(D*c*2^(D+3))+1 ≤ 2^bits)
    (hg : 2*(fs.length*w*(D*c*2^(D+3))^2)+1 ≤ 2^bits)
    {a b : ℝ} (hab : a+b=1) (u : ℝ) :
    kernelSum wd a b u fs = ∑ i ∈ range D, ∑ j ∈ range D,
      momentTerm wd i j a b u (gramEntry bits i j
        ((List.range D).map fun l => gramLine bits l (packedFactors bits fs))) := by
  rw [kernel_moments wd D fs a b u hab (by simpa using hd)]
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => congrArg (momentTerm wd i j a b u)
    (gram_no_carry (mem_range.mp hi) (mem_range.mp hj) hd hw hl hg).symm

end Stage8Universal.Laguerre

namespace Stage8Universal.Laguerre
open Stage8Universal.Core Finset

def seriesKernel (D bits wd : ℕ) (lines : List ℤ) (y x : ℝ) :=
  if x+y = 0 then 0 else
    ∑ i ∈ range D, ∑ j ∈ range D,
      momentTerm wd i j (y/(x+y)) (x/(x+y)) (6*x*y/(x+y)) (gramEntry bits i j lines)

theorem G_series {D bits c w : ℕ} {fs : List Factor}
    (hd : (fs.all fun f => f.coeff.length == D) = true)
    (hw : (fs.all fun f => decide (f.weight ≤ w) &&
      f.coeff.all fun x => decide (x.natAbs ≤ c)) = true)
    (hl : 2*(D*c*2^(D+3))+1 ≤ 2^bits)
    (hg : 2*(fs.length*w*(D*c*2^(D+3))^2)+1 ≤ 2^bits)
    (wd : ℕ) :
    G wd fs = seriesKernel D bits wd
      ((List.range D).map fun l => gramLine bits l (packedFactors bits fs)) := by
  funext y x
  unfold G seriesKernel
  split
  next h =>
    have hz (ls : List Factor) : kernelSum wd 0 0 0 ls = 0 := by
      induction ls with
      | nil => rfl
      | cons f fs ih => simp [kernelSum,ih,rowG]
    simp [h,hz]
  next h =>
    exact kernel_gram hd hw hl hg (by rw [← add_div,add_comm y x,div_self h]) _

end Stage8Universal.Laguerre

namespace Stage8Universal.Laguerre
open Stage8Universal.Core Finset
set_option maxHeartbeats 1000000

theorem sum_diagonals {R : Type} [AddCommMonoid R] (d : ℕ) (f : ℕ → ℕ → R) :
    (∑ n ∈ range (2*d-1), ∑ i ∈ range (n+1),
      if i < d ∧ n-i < d then f i (n-i) else 0) =
      ∑ i ∈ range d, ∑ j ∈ range d, f i j := by
  have he (n : ℕ) : (∑ i ∈ range (n+1), if i < d ∧ n-i < d then f i (n-i) else 0) =
      ∑ i ∈ range d, if i ≤ n ∧ n-i < d then f i (n-i) else 0 := by
    rw [← sum_filter,← sum_filter]
    congr 1
    ext i
    simp only [mem_filter,mem_range]
    omega
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter]
  have hi' := mem_range.mp hi
  refine sum_bij (fun n _ => n-i) ?_ ?_ ?_ ?_
  · intro n hn
    exact mem_range.mpr (mem_filter.mp hn).2.2
  · intro n hn m hm h
    have := (mem_filter.mp hn).2.1
    have := (mem_filter.mp hm).2.1
    omega
  · intro j hj
    have hj' := mem_range.mp hj
    exact ⟨i+j,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,by simp⟩
  · intro n _
    rfl

def momentInt (bits : ℕ) (ls : List ℤ) (i j : ℕ) : ℤ :=
  gramEntry bits i j ls * (fac (i+j+3)/(fac i * fac j) : ℕ)

theorem homogeneous_eval (d bits n : ℕ) (ls : List ℤ) (z : ℤ) (m : ℕ) (hm : m ≤ n+1) :
    homogeneous d bits n ls z m =
      ∑ i ∈ range m, if i < d ∧ n-i < d then
        momentInt bits ls i (n-i) * ((z+1)^2)^(m-1-i) * (-((z-1)^2))^i else 0 := by
  induction m with
  | zero => simp [homogeneous]
  | succ m ih =>
    rw [homogeneous,ih (by omega),sum_range_succ, Finset.mul_sum]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      split
      · rw [show m+1-1-i = (m-1-i)+1 by omega,pow_succ]
        ring
      · ring
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one]
      split
      · unfold momentInt
        rw [Nat.add_sub_of_le (by omega : m ≤ n)]
      · ring

def wave (d bits width : ℕ) (ls : List ℤ) (i j : ℕ) : ℤ :=
  let z : ℤ := 2^width
  let r := 2*d+2-(i+j+4)
  momentInt bits ls i j * ((z+1)^2)^(j+2) * (-((z-1)^2))^(i+2) * 2^((width+3)*r)

theorem moment_eval (d bits width : ℕ) (ls : List ℤ) (n : ℕ) :
    momentPacked d bits width ls n = ∑ i ∈ range (n+1),
      if i < d ∧ n-i < d then wave d bits width ls i (n-i) else 0 := by
  unfold momentPacked
  dsimp only
  rw [homogeneous_eval _ _ _ _ _ _ le_rfl,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  split
  · unfold wave
    dsimp only
    rw [Nat.add_sub_of_le (by omega : i ≤ n), Nat.add_sub_cancel,
      pow_add _ (n-i) 2,pow_add _ i 2]
    ring
  · ring

theorem shift_eval (d bits width k : ℕ) (ls : List ℤ) (m : ℕ) :
    shiftPacked d bits width k ls m = ∑ n ∈ range m,
      momentPacked d bits width ls n * ((n+4).choose k : ℤ) := by
  induction m with
  | zero => simp [shiftPacked]
  | succ m ih =>
    rw [shiftPacked, ih, sum_range_succ]
    split
    next h => rw [binom_eq h]
    next h => rw [Nat.choose_eq_zero_of_lt (by omega : m+4 < k),Nat.cast_zero,mul_zero,add_zero]

theorem shift_double_sum (d bits width k : ℕ) (ls : List ℤ) :
    shiftPacked d bits width k ls (2*d-1) =
      ∑ i ∈ range d, ∑ j ∈ range d, wave d bits width ls i j * ((i+j+4).choose k : ℤ) := by
  rw [shift_eval, ← sum_diagonals]
  refine sum_congr rfl fun n _ => ?_
  rw [moment_eval,Finset.sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  split
  · rw [Nat.add_sub_of_le (by omega : i ≤ n)]
  · simp

end Stage8Universal.Laguerre

namespace Stage8Universal.Laguerre
open Stage8Universal.Core Finset Polynomial
set_option maxHeartbeats 1200000

noncomputable def wavePoly (d bits k : ℕ) (ls : List ℤ) (i j : ℕ) : ℤ[X] :=
  let r := 2*d+2-(i+j+4)
  C (momentInt bits ls i j * ((i+j+4).choose k:ℤ) * 2^(3*r)) *
    ((X+1)^2)^(j+2) * (-((X-1)^2))^(i+2) * X^r

noncomputable def spectrum (d bits k : ℕ) (ls : List ℤ) : ℤ[X] :=
  ∑ i ∈ range d, ∑ j ∈ range d, wavePoly d bits k ls i j

theorem spectrum_eval (d bits width k : ℕ) (ls : List ℤ) :
    (spectrum d bits k ls).eval (2^width) = shiftPacked d bits width k ls (2*d-1) := by
  rw [shift_double_sum, spectrum,eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_finsetSum]
  refine sum_congr rfl fun j _ => ?_
  simp only [wavePoly,wave,eval_mul,eval_C,eval_pow,eval_X,eval_add,eval_sub,eval_one,eval_neg,
    Nat.add_mul, pow_add (2:ℤ),pow_mul (2:ℤ)]
  ring

theorem spectrum_degree (d bits k : ℕ) (ls : List ℤ) :
    (spectrum d bits k ls).natDegree ≤ 2*(2*d+2) := by
  unfold spectrum
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  unfold wavePoly
  dsimp only
  apply natDegree_mul_le.trans
  apply le_trans (Nat.add_le_add_right natDegree_mul_le _)
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right natDegree_mul_le _) _)
  have h : (X - 1:ℤ[X]).natDegree = 1 := by simpa using (natDegree_X_sub_C (R := ℤ) 1)
  rw [natDegree_C]
  simp [natDegree_pow,h]
  omega

theorem neg_coeff (f : ℤ[X]) (n : ℕ) :
    (f.comp (-X)).coeff n = (-1)^n * f.coeff n := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,coeff_add,coeff_add,hp,hq,mul_add]
  | monomial i c =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,neg_pow,
      ← mul_assoc, ← map_one C, ← map_neg, ← map_pow, ← map_mul,
      C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial,coeff_monomial,coeff_monomial]
    by_cases he : i = n <;> simp [he]; ring

theorem spectrum_even (d bits k : ℕ) (ls : List ℤ)
    (hs : ∀ i < d, ∀ j < d, gramEntry bits i j ls = gramEntry bits j i ls) :
    (spectrum d bits k ls).comp (-X) = spectrum d bits k ls := by
  unfold spectrum
  rw [Polynomial.sum_comp, sum_comm (f := fun i j => wavePoly d bits k ls i j)]
  refine sum_congr rfl fun i hi => ?_
  rw [Polynomial.sum_comp]
  refine sum_congr rfl fun j hj => ?_
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have em : momentInt bits ls j i = momentInt bits ls i j := by
    rw [momentInt,momentInt,hs j hj' i hi',Nat.add_comm j i,mul_comm (fac j)]
  simp only [wavePoly, em, Nat.add_comm j i,mul_comp,C_comp,pow_comp,X_comp,
    add_comp,sub_comp,one_comp,neg_comp]
  let r := 2*d+2-(i+j+4)
  have e : (-1 : ℤ[X])^(i+2) * (-1)^(j+2) * (-1)^r = 1 := by
    rw [← pow_add,← pow_add,show i+2+(j+2)+r = 2*(d+1) by unfold r; omega]
    simp
  rw [show (-X+1:ℤ[X])^2 = (X-1)^2 by ring,show (-X-1:ℤ[X])^2 = (X+1)^2 by ring,
    neg_pow, neg_pow (X:ℤ[X])]
  rw [neg_pow ((X-1:ℤ[X])^2)]
  have es : (-1 : ℤ[X])^(i+2) * (-1)^r = (-1)^(j+2) := by
    apply mul_right_cancel₀ (show (-1:ℤ[X])^(j+2) ≠ 0 by simp)
    rw [mul_right_comm, e,← pow_add,← two_mul]
    simp
  unfold r at es
  linear_combination (C (momentInt bits ls i j * ((i+j+4).choose k:ℤ) * 2^(3*(2*d+2-(i+j+4)))) *
    ((X-1)^2)^(j+2) * ((X+1)^2)^(i+2) * X^(2*d+2-(i+j+4))) * es

end Stage8Universal.Laguerre

namespace Stage8Universal.Laguerre
open Stage8Universal.Core Finset Polynomial
set_option maxHeartbeats 900000

theorem spectrum_digit {d bits k width j : ℕ} (ls : List ℤ)
    (hs : ∀ i < d, ∀ j < d, gramEntry bits i j ls = gramEntry bits j i ls)
    (hb : ∀ l < 2*d+3, 2*|(spectrum d bits k ls).coeff (2*l)|+1 ≤ (2:ℤ)^(2*width))
    (hj : j < d+2) :
    digit (2*width) (d+1+j) (shiftPacked d bits width k ls (2*d-1)) =
      (spectrum d bits k ls).coeff (2*(d+1+j)) := by
  let p := spectrum d bits k ls
  have odd (l : ℕ) : p.coeff (2*l+1) = 0 := by
    have e := neg_coeff p (2*l+1)
    rw [show p.comp (-X) = p from spectrum_even d bits k ls hs,pow_succ,
      Even.neg_one_pow (show Even (2*l) by exact even_two_mul l)] at e
    omega
  have he : p.eval (2^width) =
      ∑ i ∈ range (2*d+3), p.coeff (2*i) * ((2:ℤ)^(2*width))^i := by
    have hd : p.natDegree < 2*(2*d+3) := by
      have h : p.natDegree ≤ _ := spectrum_degree d bits k ls
      omega
    rw [eval_eq_sum_range' hd]
    suffices ∀ n : ℕ, (∑ i ∈ range (2*n), p.coeff i * (2^width:ℤ)^i) =
        ∑ i ∈ range n, p.coeff (2*i) * ((2:ℤ)^(2*width))^i from this _
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,sum_range_succ,sum_range_succ,odd,zero_mul,add_zero,ih,sum_range_succ,
        pow_mul (2^width:ℤ) 2 n, ← pow_mul (2:ℤ) width 2,Nat.mul_comm width]
  rw [← spectrum_eval, he]
  exact digit_sum (fun l => p.coeff (2*l)) (by omega) hb

end Stage8Universal.Laguerre

namespace Stage8Universal.Laguerre
open Stage8Universal.Core Finset Polynomial
set_option maxHeartbeats 1200000

private theorem mul_linear_bound {p : ℤ[X]} {M a : ℤ} (hM : 0 ≤ M)
    (h : ∀ n, |p.coeff n| ≤ M) (ha : |a| ≤ 1) (k n : ℕ) :
    |(p * (X+C a)^k).coeff n| ≤ M*2^k := by
  induction k generalizing n with
  | zero => simpa using h n
  | succ k ih =>
    rw [pow_succ,← mul_assoc,mul_add,coeff_add,coeff_mul_C]
    apply (abs_add_le _ _).trans
    have he : |(p*(X+C a)^k * X).coeff n| ≤ M*2^k := by
      cases n with
      | zero => rw [coeff_mul_X_zero,abs_zero]; positivity
      | succ n => rw [coeff_mul_X]; exact ih _
    rw [abs_mul,pow_succ]
    linarith only [he, (mul_le_of_le_one_right (abs_nonneg _) ha).trans (ih n)]

private theorem basis_bound (i j r n : ℕ) :
    |((((X+1:ℤ[X])^2)^(j+2) * (-((X-1)^2))^(i+2) * X^r).coeff n)| ≤
      (2:ℤ)^(2*(i+j+4)) := by
  have h (l : ℕ) : |((1:ℤ[X]).coeff l)| ≤ 1 := by simp [coeff_one]; split <;> simp
  have hl := mul_linear_bound (by decide : (0:ℤ) ≤ 1) h (a := 1) (by simp) (2*(j+2))
  simp only [map_one,one_mul] at hl
  have hu := mul_linear_bound (by positivity) hl (a := -1) (by simp) (2*(i+2)) (n-r)
  simp only [map_neg,map_one,← sub_eq_add_neg,← pow_add] at hu
  rw [coeff_mul_X_pow']
  split
  · rw [neg_pow, mul_left_comm,← pow_mul,← pow_mul,
      show (-1:ℤ[X]) = C (-1) by simp,← map_pow,coeff_C_mul,abs_mul,
      abs_pow,abs_neg,abs_one,one_pow,one_mul]
    rwa [show 2*(i+j+4) = 2*(j+2)+2*(i+2) by omega]
  · rw [abs_zero]; positivity

theorem ratio_nat (i j : ℕ) :
    fac (i+j+3)/(fac i * fac j) = (i+j+3)*(i+j+2)*(i+j+1)*(i+j).choose j := by
  simp only [fac_eq]
  apply Nat.div_eq_of_eq_mul_left (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  rw [Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ,
    ← Nat.add_choose_mul_factorial_mul_factorial i j]
  ring

private theorem gram_abs (bits i j : ℕ) (ls : List ℤ) :
    |gramEntry bits i j ls| ≤ (2:ℤ)^bits * 2^(i+j) := by
  rw [gramEntry,abs_mul,abs_pow,abs_neg,abs_of_pos (by decide : (0:ℤ) < 2)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold digit
  dsimp only
  have hp : (0:ℤ) < 2^bits := by positivity
  generalize _ / (2:ℤ)^(bits*(j+3)) + 2^bits/2 = a
  have hl := Int.emod_nonneg a hp.ne'
  have hh := Int.emod_lt_of_pos a hp
  rw [abs_le]
  omega

theorem wave_bound (d bits k : ℕ) (ls : List ℤ)
    {i j : ℕ} (hi : i < d) (hj : j < d) (n : ℕ) :
    |(wavePoly d bits k ls i j).coeff n| ≤
      ((2*d+2:ℤ)^3 * 2^(bits + 4*d + 3*(2*d+2))) := by
  let r := 2*d+2-(i+j+4)
  have hr : i+j+4+r = 2*d+2 := by unfold r; omega
  have hr' : ((fac (i+j+3)/(fac i * fac j) : ℕ):ℤ) ≤ (2*d+2:ℤ)^3 * 2^(i+j) := by
    rw [ratio_nat, pow_succ _ 2,pow_two]
    push_cast
    have hl : (i:ℤ) + j + 3 ≤ 2*d+2 := by omega
    have hh : ((i+j).choose j:ℤ) ≤ 2^(i+j) := by exact_mod_cast Nat.choose_le_two_pow _ _
    gcongr <;> omega
  have hh : ((i+j+4).choose k:ℤ) ≤ 2^(i+j+4) := by exact_mod_cast Nat.choose_le_two_pow _ _
  unfold wavePoly
  dsimp only
  rw [mul_assoc (C _) _ _, mul_assoc (C _) _ _, coeff_C_mul,abs_mul]
  simp only [momentInt,abs_mul,Int.abs_natCast,abs_pow,abs_of_pos (by decide : (0:ℤ)<2)]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul (gram_abs bits i j ls) hr' (by positivity) (by positivity))
      hh (by positivity) (by positivity)) (by positivity)) (basis_bound i j r n)
      (abs_nonneg _) (by positivity))
  have he : (i+j)+(i+j)+(i+j+4)+3*r+2*(i+j+4) ≤ 4*d+3*(2*d+2) := by omega
  rw [Nat.add_assoc bits]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (Nat.add_le_add_left he bits)) (by positivity))
  dsimp [r]
  simp only [pow_add]
  exact le_of_eq (by ring)

end Stage8Universal.Laguerre

namespace Stage8Universal.Laguerre
open Stage8Universal.Core Finset Polynomial
set_option maxHeartbeats 1000000

def columnBound (d bits : ℕ) := d*d*((2*d+2)^3 * 2^(bits+4*d+3*(2*d+2)))

theorem spectrum_bound (d bits k : ℕ) (ls : List ℤ) (n : ℕ) :
    |(spectrum d bits k ls).coeff n| ≤ (columnBound d bits:ℤ) := by
  let B := (2*d+2:ℤ)^3 * 2^(bits+4*d+3*(2*d+2))
  unfold spectrum
  simp only [Polynomial.finsetSum_coeff]
  have aux (i : ℕ) (hi : i ∈ range d) :
      |∑ j ∈ range d, (wavePoly d bits k ls i j).coeff n| ≤ (d:ℤ)*B := by
    apply (abs_sum_le_sum_abs _ _).trans
    refine (sum_le_card_nsmul _ _ B fun j hj =>
      wave_bound d bits k ls (mem_range.mp hi) (mem_range.mp hj) n).trans ?_
    simp
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul _ _ _ aux).trans
  simp [columnBound, B,mul_assoc]

theorem extract {d bits k width j : ℕ} (ls : List ℤ)
    (hs : ∀ i < d, ∀ j < d, gramEntry bits i j ls = gramEntry bits j i ls)
    (hb : 2*columnBound d bits+1 ≤ 2^(2*width)) (hj : j < d+2) :
    digit (2*width) (d+1+j) (shiftPacked d bits width k ls (2*d-1)) =
      (spectrum d bits k ls).coeff (2*(d+1+j)) := by
  apply spectrum_digit ls hs _ hj
  intro l _
  have h : 2*(columnBound d bits:ℤ)+1 ≤ 2^(2*width) := by exact_mod_cast hb
  linarith only [h,spectrum_bound d bits k ls (2*l)]

end Stage8Universal.Laguerre

namespace Stage8Universal.Laguerre
open Stage8Universal.Core Finset Polynomial
set_option maxHeartbeats 1000000

private theorem reflect_pow {p : ℤ[X]} {m : ℕ} (hd : p.natDegree ≤ m)
    (hp : reflect m p = p) (n : ℕ) : reflect (n*m) (p^n) = p^n := by
  induction n with
  | zero => simp [reflect_one]
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul,reflect_mul _ _ (natDegree_pow_le.trans
      (Nat.mul_le_mul_left n hd)) hd, hp,ih]

private theorem wave_reflect (d bits k : ℕ) (ls : List ℤ)
    (i j : ℕ) (hi : i < d) (hj : j < d) :
    reflect (2*(2*d+2)) (wavePoly d bits k ls i j) = wavePoly d bits k ls i j := by
  let a := ((X+1:ℤ[X])^2)
  let b := (-((X-1:ℤ[X])^2))
  let r := 2*d+2-(i+j+4)
  have ha : a.natDegree ≤ 2 := by simp [a]
  have hb : b.natDegree ≤ 2 := by
    have h : (X-1:ℤ[X]).natDegree = 1 := by simpa using (natDegree_X_sub_C (R := ℤ) 1)
    simp [b,h]
  have ea : reflect 2 a = a := by
    have h : (X+1:ℤ[X]).natDegree ≤ 1 := by simp
    unfold a
    rw [pow_two,show 2 = 1+1 by rfl, reflect_mul _ _ h h, reflect_add, reflect_one_X,
      reflect_one, pow_one,add_comm (1:ℤ[X])]
  have eb : reflect 2 b = b := by
    have h : (X-1:ℤ[X]).natDegree ≤ 1 := by simpa using (natDegree_X_sub_C (R := ℤ) 1).le
    unfold b
    rw [reflect_neg,pow_two, show 2 = 1+1 by rfl,reflect_mul _ _ h h, reflect_sub,
      reflect_one_X,reflect_one,pow_one]
    ring
  have ea' : (a^(j+2)).natDegree ≤ (j+2)*2 :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ ha)
  have eb' : (b^(i+2)).natDegree ≤ (i+2)*2 :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ hb)
  have er : ((X:ℤ[X])^r).natDegree ≤ 2*r := by rw [natDegree_X_pow]; omega
  simp only [wavePoly,mul_assoc]
  rw [reflect_C_mul,show 2*(2*d+2) = (j+2)*2+((i+2)*2+2*r) by unfold r; omega,
    reflect_mul _ _ ea' (natDegree_mul_le.trans (Nat.add_le_add eb' er)),
    reflect_mul _ _ eb' er, reflect_pow ha ea,reflect_pow hb eb,reflect_monomial,
    revAt_le (by omega : r ≤ 2*r),show 2*r-r=r by omega]

theorem coeff_symmetric (d bits k : ℕ) (ls : List ℤ) {l : ℕ} (hl : l ≤ 2*(2*d+2)) :
    (spectrum d bits k ls).coeff (2*(2*d+2)-l) = (spectrum d bits k ls).coeff l := by
  unfold spectrum
  simp only [Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [← revAt_le hl,← coeff_reflect,wave_reflect d bits k ls i j (mem_range.mp hi) (mem_range.mp hj)]

theorem gram_symmetric {d bits c w : ℕ} {fs : List Factor}
    (hd : (fs.all fun f => f.coeff.length == d) = true)
    (hw : (fs.all fun f => decide (f.weight ≤ w) &&
      f.coeff.all fun x => decide (x.natAbs ≤ c)) = true)
    (hl : 2*(d*c*2^(d+3))+1 ≤ 2^bits)
    (hg : 2*(fs.length*w*(d*c*2^(d+3))^2)+1 ≤ 2^bits)
    (i : ℕ) (hi : i < d) (j : ℕ) (hj : j < d) :
    gramEntry bits i j ((List.range d).map fun l => gramLine bits l (packedFactors bits fs)) =
    gramEntry bits j i ((List.range d).map fun l => gramLine bits l (packedFactors bits fs)) := by
  have e (xs : List Factor) : rawGram i (j+3) xs = rawGram j (i+3) xs := by
    induction xs with
    | nil => rfl
    | cons f xs ih => rw [rawGram,rawGram,ih]; ring
  rw [gram_no_carry hi hj hd hw hl hg,gram_no_carry hj hi hd hw hl hg,Nat.add_comm i j,e]

end Stage8Universal.Laguerre

namespace Stage8Universal.Laguerre
open Stage8Universal.Core Finset Polynomial
set_option maxHeartbeats 1500000

def circle (φ : ℝ) := Complex.exp ((φ:ℂ)*Complex.I)

theorem circle_power (φ : ℝ) (n : ℕ) : circle φ ^ n = circle (n*φ) := by
  unfold circle
  rw [← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]

theorem circle_symm (φ : ℝ) : circle φ + (circle φ)⁻¹ = 2 * Real.cos φ := by
  unfold circle
  rw [← Complex.exp_neg,← neg_mul,← Complex.ofReal_neg,Complex.exp_ofReal_mul_I,
    Complex.exp_ofReal_mul_I,Real.sin_neg,Real.cos_neg]
  push_cast
  ring

theorem eval_even {p : ℤ[X]} {m : ℕ} (hd : p.natDegree ≤ 2*m) (he : p.comp (-X) = p)
    (z : ℂ) : p.eval₂ (Int.castRingHom ℂ) z =
      ∑ i ∈ range (m+1), (p.coeff (2*i):ℂ) * z^(2*i) := by
  have odd (l : ℕ) : p.coeff (2*l+1) = 0 := by
    have e := neg_coeff p (2*l+1)
    rw [he,pow_succ,Even.neg_one_pow (show Even (2*l) by exact even_two_mul l)] at e
    omega
  rw [eval₂_eq_sum_range]
  have hn : p.natDegree+1 ≤ 2*(m+1) := by omega
  rw [sum_subset (range_mono hn) (f := fun i => (Int.castRingHom ℂ) (p.coeff i) * z^i)
    (by intro i _ hi; rw [coeff_eq_zero_of_natDegree_lt (by simp at hi; omega),map_zero,zero_mul])]
  simp only [Int.coe_castRingHom]
  clear hd hn
  induction m with
  | zero => simp [sum_range_succ,show p.coeff 1 = 0 from odd 0]
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,odd,Int.cast_zero,zero_mul,add_zero,ih, sum_range_succ _ (n+1)]

def harmonic (d bits k : ℕ) (ls : List ℤ) (j : ℕ) : ℤ :=
  (spectrum d bits k ls).coeff (2*(d+1+j)) * if j=0 then 1 else 2

theorem spectrum_circle (d bits k : ℕ) (ls : List ℤ)
    (hs : ∀ i < d, ∀ j < d, gramEntry bits i j ls = gramEntry bits j i ls) (φ : ℝ) :
    ((spectrum d bits k ls).eval₂ (Int.castRingHom ℂ) (circle φ) /
      circle φ^(2*d+2)).re =
      ∑ j ∈ range (d+2), (harmonic d bits k ls j:ℝ) * Real.cos (2*j*φ) := by
  let p := spectrum d bits k ls
  let m := d+1
  let z := circle φ
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have er (j : ℕ) : (z^(2*j)).re = Real.cos (2*j*φ) := by
    unfold z
    rw [circle_power,circle,Complex.exp_ofReal_mul_I_re]
    push_cast
    rfl
  have el (j : ℕ) : ((z^(2*j))⁻¹).re = Real.cos (2*j*φ) := by
    unfold z
    rw [circle_power,circle,← Complex.exp_neg,← neg_mul,← Complex.ofReal_neg,
      Complex.exp_ofReal_mul_I_re,Real.cos_neg]
    push_cast
    rfl
  let f (i : ℕ) := (((p.coeff (2*i):ℂ)*z^(2*i))/z^(2*m)).re
  have eh (j : ℕ) : f (m+j) = (p.coeff (2*(m+j)):ℝ) * Real.cos (2*j*φ) := by
    dsimp only [f]
    rw [Nat.mul_add,pow_add,mul_left_comm (p.coeff _:ℂ), mul_div_cancel_left₀ _ (pow_ne_zero _ hz),
      ← Complex.ofReal_intCast, Complex.re_ofReal_mul, er]
  have elo (j : ℕ) (hj : j < m) : f (m-1-j) = f (m+(j+1)) := by
    rw [eh]
    dsimp only [f]
    have he : p.coeff (2*(m-1-j)) = p.coeff (2*(m+(j+1))) := by
      have e : 2*(m-1-j) = 2*(2*d+2)-2*(m+(j+1)) := by unfold m at *; omega
      rw [e]
      exact coeff_symmetric d bits k ls (by unfold m at *; omega)
    rw [he, show z^(2*m) = z^(2*(m-1-j))*z^(2*(j+1)) by
      rw [← pow_add,show 2*(m-1-j)+2*(j+1)=2*m by omega]]
    rw [mul_comm (p.coeff _:ℂ),mul_div_mul_left _ _ (pow_ne_zero _ hz),div_eq_mul_inv,← Complex.ofReal_intCast,
      Complex.re_ofReal_mul,el]
  rw [eval_even (spectrum_degree d bits k ls) (spectrum_even d bits k ls hs), Finset.sum_div,
    Complex.re_sum,show 2*d+2 = 2*m by unfold m; omega]
  change (∑ i ∈ range (2*m+1), f i) = ∑ j ∈ range (m+1), _
  rw [show 2*m+1 = m+(m+1) by omega, sum_range_add,← sum_range_reflect f m,
    sum_range_succ' (fun j => f (m+j)),sum_range_succ' (fun j =>
      (harmonic d bits k ls j:ℝ)* Real.cos (2*j*φ)), ← add_assoc]
  congr 1
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [elo j (mem_range.mp hj),eh]
    simp [harmonic,p,m]
    ring
  · rw [eh]
    simp [harmonic,p,m]

end Stage8Universal.Laguerre

namespace Stage8Universal.Laguerre
open Stage8Universal.Core Finset Polynomial Real
set_option maxHeartbeats 600000

def harmonicWeight (d bits k : ℕ) (ls : List ℤ) (φ : ℝ) :=
  ∑ j ∈ range (d+2), (harmonic d bits k ls j:ℝ) * cos (2*j*φ)

def circularMoment (bits k : ℕ) (ls : List ℤ) (φ : ℝ) (i j : ℕ) : ℝ :=
  (momentInt bits ls i j:ℝ) * (i+j+4).choose k * ((1+cos φ)/2)^(j+2) *
    ((1-cos φ)/2)^(i+2) / 2^(i+j+4)

private theorem wave_arith (a b x y z : ℂ) (hz : z ≠ 0) (r p n : ℕ) (h : n=r+p) :
    (a*b*2^(3*r)*((4*z)^p * x * y)*z^r) / z^n = 2^(3*n)*(a*b*x*y / 2^p) := by
  rw [h, mul_pow (4:ℂ),show (4:ℂ) = 2^2 by norm_num,← pow_mul (2:ℂ) 2 p,
    Nat.mul_add 3 r p,pow_add (2:ℂ) (3*r),pow_add z]
  field_simp
  ring

theorem wave_circle (d bits k : ℕ) (ls : List ℤ) (φ : ℝ)
    (i j : ℕ) (hi : i < d) (hj : j < d) :
    (wavePoly d bits k ls i j).eval₂ (Int.castRingHom ℂ) (circle φ) / circle φ^(2*d+2) =
      ((2^(3*(2*d+2)) * circularMoment bits k ls φ i j:ℝ):ℂ) := by
  let z := circle φ
  let p := i+j+4
  let r := 2*d-(i+j+2)
  have hp : 2*d+2 = r+p := by unfold r p; omega
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hu := chebyshev_chart (circle_symm φ) hz j i
  rw [pow_mul, Nat.add_comm j i] at hu
  simp only [wavePoly, eval₂_mul, eval₂_C, eval₂_pow, eval₂_add, eval₂_one, eval₂_X, eval₂_neg,
    eval₂_sub, Int.coe_castRingHom]
  rw [mul_assoc _ (((circle φ+1)^2)^(j+2)) _,hu]
  unfold circularMoment
  push_cast
  exact wave_arith _ _ _ _ z hz r p _ hp

theorem harmonic_weight_eq (d bits k : ℕ) (ls : List ℤ)
    (hs : ∀ i < d, ∀ j < d, gramEntry bits i j ls = gramEntry bits j i ls) (φ : ℝ) :
    harmonicWeight d bits k ls φ =
      2^(3*(2*d+2)) * ∑ i ∈ range d, ∑ j ∈ range d, circularMoment bits k ls φ i j := by
  rw [harmonicWeight,← spectrum_circle d bits k ls hs,spectrum,
    eval₂_finsetSum, Finset.sum_div, Complex.re_sum,Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [eval₂_finsetSum, Finset.sum_div,Complex.re_sum,Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [wave_circle d bits k ls φ i j (mem_range.mp hi) (mem_range.mp hj),Complex.ofReal_re]

theorem shifted_long {p P : ℕ} (hp : p ≤ P) (w : ℝ) :
    shifted p w = (∑ k ∈ range (P+1), (p.choose k:ℝ)*sin (k*(2*arctan w))) / 2^p := by
  unfold shifted
  congr 1
  exact sum_subset (range_mono (by omega)) fun j _ hj => by
    rw [Nat.choose_eq_zero_of_lt (show p < j by simp at hj; omega), Nat.cast_zero,zero_mul]

theorem moment_harmonic (d bits wd : ℕ) (ls : List ℤ) (φ w : ℝ)
    (hs : ∀ i < d, ∀ j < d, gramEntry bits i j ls = gramEntry bits j i ls)
    (i j : ℕ) (hi : i < d) (hj : j < d) :
    momentTerm wd i j ((1+cos φ)/2) ((1-cos φ)/2) w (gramEntry bits i j ls) =
      ∑ k ∈ range (2*d+2+1), circularMoment bits k ls φ j i *
        sin (k*(2*arctan w)) / (wd*10^44) := by
  unfold momentTerm circularMoment momentInt
  rw [hs i hi j hj,shifted_long (show i+j+4 ≤ 2*d+2 by omega)]
  simp only [Nat.add_comm j i, mul_comm (fac j) (fac i), Int.cast_mul,Int.cast_natCast,
    Finset.sum_div,Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  ring

end Stage8Universal.Laguerre

namespace Stage8Universal.Laguerre
open Stage8Universal.Core Finset Real
set_option maxHeartbeats 800000

def kernelSeries (d bits wd : ℕ) (ls : List ℤ) (φ w : ℝ) :=
  ∑ k ∈ range (2*d+2), harmonicWeight d bits (k+1) ls φ *
    sin ((k+1:ℕ)*(2*arctan w)) / (wd*10^44 * 2^(3*(2*d+2)))

theorem series_eq_harmonic (d bits wd : ℕ) (ls : List ℤ) (φ w : ℝ)
    (hs : ∀ i < d, ∀ j < d, gramEntry bits i j ls = gramEntry bits j i ls) :
    (∑ i ∈ range d, ∑ j ∈ range d,
      momentTerm wd i j ((1+cos φ)/2) ((1-cos φ)/2) w (gramEntry bits i j ls)) =
      kernelSeries d bits wd ls φ w := by
  let b (i j k : ℕ) := circularMoment bits k ls φ j i * sin (k*(2*arctan w)) / (wd*10^44)
  have eq (i : ℕ) (hi : i ∈ range d) (j : ℕ) (hj : j ∈ range d) :
      momentTerm wd i j ((1+cos φ)/2) ((1-cos φ)/2) w (gramEntry bits i j ls) =
        ∑ k ∈ range (2*d+2), b i j (k+1) := by
    rw [moment_harmonic d bits wd ls φ w hs i j (mem_range.mp hi) (mem_range.mp hj),
      sum_range_succ']
    simp [b]
  apply (sum_congr rfl fun i hi => sum_congr rfl fun j hj => eq i hi j hj).trans
  simp_rw [sum_comm (s := range d) (t := range (2*d+2))]
  unfold kernelSeries
  refine sum_congr rfl fun k _ => ?_
  rw [harmonic_weight_eq d bits _ ls hs, sum_comm]
  simp only [b,← Finset.sum_div,← Finset.sum_mul]
  generalize (∑ i ∈ range d, ∑ j ∈ range d, circularMoment bits (k+1) ls φ i j) = u
  rw [mul_comm (2^(3*(2*d+2)):ℝ) u, mul_right_comm u (2^(3*(2*d+2)):ℝ),
    mul_div_mul_right _ _ (by positivity : (2:ℝ)^(3*(2*d+2)) ≠ 0)]

theorem physical_series {d bits wd : ℕ} {ls : List ℤ}
    (hs : ∀ i < d, ∀ j < d, gramEntry bits i j ls = gramEntry bits j i ls)
    {y x : ℝ} (hx : 0 < x) (hy : 0 < y) :
    seriesKernel d bits wd ls y x =
      kernelSeries d bits wd ls (arccos ((y-x)/(x+y))) (6*x*y/(x+y)) := by
  rw [seriesKernel,ite_eq_right (by positivity : x+y ≠ 0),
    ← series_eq_harmonic d bits wd ls _ _ hs,
    cos_arccos (by rw [le_div_iff₀ (by positivity)]; linarith)
      (by rw [div_le_iff₀ (by positivity)]; linarith),
    show (1+(y-x)/(x+y))/2 = y/(x+y) by field_simp; ring,
    show (1-(y-x)/(x+y))/2 = x/(x+y) by field_simp; ring]

def roundedSeries (d : ℕ) (C : ℕ → ℕ → ℤ) (φ w : ℝ) :=
  ∑ k ∈ range (2*d+2), (∑ j ∈ range (d+2), ((C j (k+1):ℝ)/2^56) * cos (2*j*φ)) *
    sin ((k+1:ℕ)*(2*arctan w))

theorem series_error (d bits wd : ℕ) (ls : List ℤ) (C : ℕ → ℕ → ℤ)
    (hc : ∀ j < d+2, ∀ k < 2*d+2, |(harmonic d bits (k+1) ls j:ℝ) /
       (wd*10^44*2^(3*(2*d+2))) - (C j (k+1):ℝ)/2^56| ≤ 1/2^56)
    (φ w : ℝ) :
    |kernelSeries d bits wd ls φ w - roundedSeries d C φ w| ≤
      ((d:ℝ)+2)*(2*d+2)/2^56 := by
  unfold kernelSeries harmonicWeight roundedSeries
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_card_nsmul _ _ (((d:ℝ)+2)/2^56) ?_).trans ?_
  rotate_left
  · simp only [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    exact le_of_eq (by ring)
  intro k hk
  rw [mul_div_right_comm,← sub_mul,abs_mul]
  apply (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans
  rw [Finset.sum_div,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_card_nsmul _ _ (1/2^56:ℝ) ?_).trans ?_
  rotate_left
  · simp [nsmul_eq_mul,div_eq_mul_inv]
  intro j hj
  rw [mul_div_right_comm,← sub_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans
    (hc j (mem_range.mp hj) k (mem_range.mp hk))

theorem matrix_error {d bits width wd : ℕ} (ls : List ℤ) (hwd : 0 < wd)
    (hs : ∀ i < d, ∀ j < d, gramEntry bits i j ls = gramEntry bits j i ls)
    (hb : 2*columnBound d bits+1 ≤ 2^(2*width)) (φ w : ℝ) :
    |kernelSeries d bits wd ls φ w -
      roundedSeries d (fun j k => matrixEntry d width wd j
        (shiftPacked d bits width k ls (2*d-1))) φ w| ≤
      ((d:ℝ)+2)*(2*d+2)/2^56 := by
  refine series_error _ _ _ _ _ (fun j hj k _ => ?_) φ w
  have h := matrix_floor d width wd j hwd (shiftPacked d bits width (k+1) ls (2*d-1))
  dsimp only at h
  rw [extract ls hs hb hj] at h
  rw [harmonic,Int.cast_mul,apply_ite ((↑) : ℤ → ℝ),Int.cast_one,Int.cast_ofNat,
    abs_of_nonneg h.1]
  exact h.2.le

end Stage8Universal.Laguerre

namespace Stage8Universal.Profile
open Laguerre Real Stage8Universal.Core

theorem chart_mono {G H : ℝ → ℝ → ℝ} (h : ∀ y x, 0 < x → 0 < y → G y x ≤ H y x)
    (M : ℝ) (ps : List Piece) {r w : ℝ} (hr : r ∈ Set.Ico (0:ℝ) 1) (hw : 0 < w) :
    chart H M ps r w ≤ chart G M ps r w := by
  have hl := hr.1
  have hh := hr.2
  have h1 : 0 < 1-r := sub_pos.mpr hh
  have h2 : 0 ≤ 1-r^2 := sub_nonneg.mpr (pow_le_one₀ hl hh.le)
  unfold chart
  exact add_le_add (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (h _ _ (by positivity) (by positivity))) h2)) le_rfl

theorem charts_mono {G H : ℝ → ℝ → ℝ} {M : ℝ} {ps : List Piece} {T : ℕ}
    (h : ∀ y x, 0 < x → 0 < y → G y x ≤ H y x) (hh : ChartsHold H M ps T) :
    ChartsHold G M ps T := by
  intro r hr u hu
  obtain ⟨ha,hb⟩ := hh r hr u hu
  exact ⟨fun h' => (ha h').trans (chart_mono h M ps hr hu.1),
    fun h' => (hb h').trans (mul_le_mul_of_nonneg_left
      (chart_mono h M ps hr (inv_pos.mpr hu.1)) hu.1.le)⟩

def matrixUpper (d : ℕ) (C : ℕ → ℕ → ℤ) (y x : ℝ) :=
  roundedSeries d C (arccos ((y-x)/(x+y))) (6*x*y/(x+y)) + ((d:ℝ)+2)*(2*d+2)/2^56

theorem charts_of_matrix {d bits width wd : ℕ} (ls : List ℤ)
    (hs : ∀ i < d, ∀ j < d, gramEntry bits i j ls = gramEntry bits j i ls)
    (hwd : 0 < wd) (hb : 2*columnBound d bits+1 ≤ 2^(2*width))
    {M : ℝ} {ps : List Piece} {T : ℕ}
    (hc : ChartsHold (matrixUpper d (fun j k =>
      matrixEntry d width wd j (shiftPacked d bits width k ls (2*d-1)))) M ps T) :
    ChartsHold (seriesKernel d bits wd ls) M ps T := by
  refine charts_mono (fun y x hx hy => ?_) hc
  rw [physical_series hs hx hy,matrixUpper,add_comm (roundedSeries _ _ _ _),← sub_le_iff_le_add]
  exact (abs_le.mp (matrix_error ls hwd hs hb _ _)).2

end Stage8Universal.Profile

namespace Stage8Universal.Profile
open Laguerre Real Stage8Universal.Core

theorem matrixUpper_congr {d : ℕ} {a b : ℕ → ℕ → ℤ}
    (h : ∀ j < d+2, ∀ k < 2*d+2, a j (k+1) = b j (k+1)) :
    matrixUpper d a = matrixUpper d b := by
  funext y x
  unfold matrixUpper roundedSeries
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (Finset.mem_range.mp hj) k (Finset.mem_range.mp hk)]

end Stage8Universal.Profile

namespace Stage8Universal.Laguerre
open Finset Real
set_option maxHeartbeats 800000

private theorem product_error {a b A B ea eb : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hA : |a-A| ≤ ea) (hB : |b-B| ≤ eb) :
    |a*b-A*B| ≤ ea+eb+ea*eb := by
  have h1 := mul_le_mul hA hb (abs_nonneg _) ((abs_nonneg _).trans hA)
  have h2 := mul_le_mul ha hB (abs_nonneg _) zero_le_one
  have h3 := mul_le_mul hA hB (abs_nonneg _) ((abs_nonneg _).trans hA)
  rw [show a*b-A*B = (a-A)*b + a*(b-B) - (a-A)*(b-B) by ring]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  simp only [abs_mul]
  linarith only [h1,h2,h3]

def coefficientMass (d : ℕ) (C : ℕ → ℕ → ℤ) : ℝ :=
  ∑ j ∈ range (d+2), ∑ k ∈ range (2*d+2), |(C j (k+1):ℝ)/2^56|

def contractionError (d : ℕ) (C : ℕ → ℕ → ℤ) (ea eb : ℝ) :=
  coefficientMass d C * (ea+eb+ea*eb) + (d+2:ℝ)*(1+ea)/2^48 + 1/2^44

/-- Angular contraction at scale 2^48 followed by the radial dot product
at scale 2^44. The angular rounding is multiplied by the rounded radial norm. -/
theorem contraction_error (d : ℕ) (C : ℕ → ℕ → ℤ) (φ w : ℝ)
    (A B M : ℕ → ℝ) (g ea eb : ℝ)
    (hA : ∀ j < d+2, |cos (2*j*φ)-A j| ≤ ea)
    (hB : ∀ k < 2*d+2, |sin ((k+1:ℕ)*(2*arctan w))-B k| ≤ eb)
    (hM : ∀ j < d+2,
      |(∑ k ∈ range (2*d+2), (C j (k+1):ℝ)/2^56 * B k) - M j| ≤ 1/2^48)
    (hg : |(∑ j ∈ range (d+2), A j * M j) - g| ≤ 1/2^44) :
    |roundedSeries d C φ w - g| ≤ contractionError d C ea eb := by
  let s := range (d+2)
  let t := range (2*d+2)
  let D (j k : ℕ) := (C j (k+1):ℝ)/2^56
  let a (j : ℕ) := cos (2*j*φ)
  let b (k : ℕ) := sin ((k+1:ℕ)*(2*arctan w))
  let F (j : ℕ) := ∑ k ∈ t, D j k * a j * b k
  let H (j : ℕ) := A j * ∑ k ∈ t, D j k * B k
  have h1 (j : ℕ) (hj : j ∈ s) :
      |F j - H j| ≤ (∑ k ∈ t, |D j k|) * (ea+eb+ea*eb) := by
    unfold F H
    rw [Finset.mul_sum,← sum_sub_distrib, Finset.sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun k hk => ?_
    rw [show D j k * a j * b k - A j * (D j k * B k) =
      D j k * (a j*b k-A j*B k) by ring,abs_mul]
    exact mul_le_mul_of_nonneg_left (product_error (abs_cos_le_one _) (abs_sin_le_one _)
      (hA _ (mem_range.mp hj)) (hB _ (mem_range.mp hk))) (abs_nonneg _)
  have h2 (j : ℕ) (hj : j ∈ s) :
      |H j - A j * M j| ≤ (1+ea)/2^48 := by
    have ha : |A j| ≤ 1+ea := by
      have h := abs_sub_le (A j) (a j) 0
      rw [sub_zero,sub_zero,abs_sub_comm (A j)] at h
      exact h.trans (by rw [add_comm]; exact add_le_add (abs_cos_le_one _) (hA j (mem_range.mp hj)))
    unfold H
    rw [← mul_sub,abs_mul, div_eq_mul_one_div (1+ea)]
    exact mul_le_mul ha (hM j (mem_range.mp hj)) (abs_nonneg _) ((abs_nonneg _).trans ha)
  have e : roundedSeries d C φ w = ∑ j ∈ s, F j := by
    unfold roundedSeries
    simp only [Finset.sum_mul]
    exact sum_comm
  rw [e,contractionError]
  apply (abs_sub_le _ (∑ j ∈ s, A j * M j) _).trans
  refine add_le_add ?_ hg
  apply (abs_sub_le _ (∑ j ∈ s, H j) _).trans
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  apply add_le_add
  · unfold coefficientMass
    rw [Finset.sum_mul]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum h1)
  · exact (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ h2).trans
      (le_of_eq (by simp [s,nsmul_eq_mul,mul_div_assoc])))

end Stage8Universal.Laguerre

namespace Stage8Universal.Laguerre
open Finset Stage8Universal.Core
set_option maxHeartbeats 800000

theorem mass_le {d : ℕ} {C : ℕ → ℕ → ℤ}
    (h : ∀ j < d+2, ∀ k < 2*d+2, |C j (k+1)| ≤ 10*2^56) :
    coefficientMass d C ≤ ((d:ℝ)+2)*((2*d+2)*10) := by
  unfold coefficientMass
  have hh (j : ℕ) (hj : j ∈ range (d+2)) :
      (∑ k ∈ range (2*d+2), |(C j (k+1):ℝ)/2^56|) ≤ ((2*d+2:ℝ)*10) := by
    apply le_trans (sum_le_card_nsmul _ _ 10 ?_)
    · simp [nsmul_eq_mul]
    intro k hk
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<2^56),div_le_iff₀ (by positivity)]
    exact_mod_cast h j (mem_range.mp hj) k (mem_range.mp hk)
  exact (sum_le_card_nsmul _ _ _ hh).trans (le_of_eq (by simp [nsmul_eq_mul]))

def axisError (n charge : ℕ) : ℝ :=
  (charge:ℝ)/2^79 + ((n:ℝ)+1)*2^18/2^94 + 3/2^58

theorem budget {d n x y : ℕ} {C : ℕ → ℕ → ℤ}
    (h : ∀ j < d+2, ∀ k < 2*d+2, |C j (k+1)| ≤ 10*2^56)
    {b : ℝ}
    (he : let ea := axisError n x
          let eb := axisError n y
          ((d:ℝ)+2)*(2*d+2)/2^56 + (((d:ℝ)+2)*((2*d+2)*10)*(ea+eb+ea*eb) +
          (d+2:ℝ)*(1+ea)/2^48 + 1/2^44) ≤ b) :
    ((d:ℝ)+2)*(2*d+2)/2^56 + contractionError d C (axisError n x) (axisError n y) ≤ b := by
  apply le_trans _ he
  unfold contractionError
  have he1 : 0 ≤ axisError n x := by unfold axisError; positivity
  have he2 : 0 ≤ axisError n y := by unfold axisError; positivity
  gcongr
  exact mass_le h

theorem contracted_charts {d bits width wd n eA eB : ℕ} {ls : List ℤ} {C : ℕ → ℕ → ℤ}
    (hs : ∀ i < d, ∀ j < d, gramEntry bits i j ls = gramEntry bits j i ls)
    (hwd : 0 < wd) (hb : 2*columnBound d bits+1 ≤ 2^(2*width))
    (hc : ∀ j < d+2, ∀ k < 2*d+2, C j (k+1) =
      matrixEntry d width wd j (shiftPacked d bits width (k+1) ls (2*d-1)))
    {φ w g E : ℝ} {A B M : ℕ → ℝ}
    (hA : ∀ j < d+2, |Real.cos (2*j*φ)-A j| ≤ axisError n eA)
    (hB : ∀ k < 2*d+2, |Real.sin ((k+1:ℕ)*(2*Real.arctan w))-B k| ≤ axisError n eB)
    (hM : ∀ j < d+2,
      |(∑ k ∈ range (2*d+2), (C j (k+1):ℝ)/2^56 * B k) - M j| ≤ 1/2^48)
    (hg : |(∑ j ∈ range (d+2), A j * M j) - g| ≤ 1/2^44)
    (he : ((d:ℝ)+2)*(2*d+2)/2^56 + contractionError d C (axisError n eA) (axisError n eB) ≤ E) :
    kernelSeries d bits wd ls φ w ≤ g + E := by
  let T (j k : ℕ) := matrixEntry d width wd j (shiftPacked d bits width k ls (2*d-1))
  have h : roundedSeries d C φ w = roundedSeries d T φ w := by
    refine sum_congr rfl fun k hk => ?_
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [hc j (mem_range.mp hj) k (mem_range.mp hk)]
  rw [add_comm,← sub_le_iff_le_add]
  apply (le_abs_self _).trans
  apply le_trans _ he
  apply (abs_sub_le _ (roundedSeries d C φ w) _).trans
  exact add_le_add (by rw [h]; exact matrix_error ls hwd hs hb φ w)
    (contraction_error d C φ w A B M g _ _ hA hB hM hg)

end Stage8Universal.Laguerre
