import Stage8Universal.Core.Rows
import Stage8Universal.Analytic.RootBound
import Stage8Universal.D512.Core.Basis

noncomputable section
namespace Stage8Universal.D512.Bernstein
open Stage8Universal.Core Stage8Universal.D512.Basis Finset Stage8Universal.Bernstein
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

theorem signed_value (x : ℝ) (k : ℕ) :
    value x (fun i => (-1:ℝ)^(k-i)) k 0 = (2*x-1)^k := by
  have e (n j : ℕ) (h : j+n ≤ k) :
      value x (fun i => (-1:ℝ)^(k-i)) n j = (-1:ℝ)^(k-(j+n))*(2*x-1)^n := by
    induction n generalizing j with
    | zero => simp [value]
    | succ n ih =>
      rw [value, mix, ih j (by omega), ih (j+1) (by omega),
        show k-(j+n) = k-(j+n.succ)+1 by omega,
        show j+1+n = j+n.succ by omega, pow_succ, pow_succ]
      ring
  simpa using e k 0 (by omega)

theorem quantize (z : ℤ) {d : ℕ} (hd : 0 < d) :
    |((z * 2^94 / (d:ℤ) : ℤ):ℝ)/2^94 - (z:ℝ)/d| ≤ 1/2^94 := by
  have h : (0:ℤ) < d := by exact_mod_cast hd
  have hh : 0 ≤ z*2^94 - d*(z*2^94/d) ∧ z*2^94 - d*(z*2^94/d) < (d:ℤ) := by
    rw [← Int.emod_def]
    exact ⟨Int.emod_nonneg _ h.ne',Int.emod_lt_of_pos _ h⟩
  have hh' : 0 ≤ (z:ℝ)*2^94 - d*((z*2^94/(d:ℤ):ℤ):ℝ) ∧
      (z:ℝ)*2^94 - d*((z*2^94/(d:ℤ):ℤ):ℝ) < d := by exact_mod_cast hh
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem bern_error {k : ℕ} (hk : k ≤ 60) (i : ℕ) :
    |(bern i k:ℝ)/2^94 - ((60:ℕ).choose k:ℝ)⁻¹ * liftRow 60 k (fun j => (-1:ℝ)^(k-j)) i| ≤
      1/2^94 := by
  unfold bern
  dsimp only
  rw [Laguerre.binom_eq hk, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  have e : ((∑ j ∈ range (k+1),
      if j ≤ i ∧ k-j ≤ 60-i then (-1:ℤ)^(k-j) * (binom i j:ℤ) * binom (60-i) (k-j)
      else 0 : ℤ):ℝ) = liftRow 60 k (fun j => (-1:ℝ)^(k-j)) i := by
    rw [Int.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    split
    next h =>
      rw [Laguerre.binom_eq h.1, Laguerre.binom_eq h.2]
      push_cast
      ring
    next h =>
      rcases not_and_or.mp h with h|h
      · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
      · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
  rw [← e, ← div_eq_inv_mul]
  exact quantize _ (Nat.choose_pos hk)

theorem bern_value_error {k : ℕ} (hk : k ≤ 60) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |value x (fun i => (bern i k:ℝ)/2^94) 60 0 - (2*x-1)^k| ≤ 1/2^94 := by
  have h := value_error (n := 60) hx (fun i _ => bern_error hk i)
  rw [value_mul,lift_value _ _ _ _ hk, signed_value, inv_mul_cancel_left₀
    (by exact_mod_cast (Nat.choose_pos hk).ne')] at h
  exact h

private def update (p : ℤ × ℤ × ℤ × ℤ) (r : ℤ × ℤ) :=
  let (a,b,c,d) := p
  let (v,m) := r
  let x := v >>> (40:ℕ)
  let y := v % 2^40
  let h := m >>> (32:ℕ)
  let l := m % 2^32
  (a+x*h,b+y*h,c+x*l,d+y*l)

private def recombine (p : ℤ × ℤ × ℤ × ℤ) :=
  numerator p.1 p.2.1 p.2.2.1 p.2.2.2

private theorem update_eq (p : ℤ × ℤ × ℤ × ℤ) (v m : ℤ) :
    recombine (update p (v,m)) = recombine p + v*m := by
  rcases p with ⟨a,b,c,d⟩
  simp only [recombine, update, numerator, Int.shiftRight_eq_div_pow, Int.natCast_pow,
    Nat.cast_ofNat, Int.emod_def]
  ring

private theorem update_sum (xs : List (ℤ × ℤ)) (p : ℤ × ℤ × ℤ × ℤ) :
    recombine (xs.foldl update p) = recombine p + (xs.map fun z => z.1*z.2).sum := by
  induction xs generalizing p with
  | nil => simp
  | cons z xs ih =>
    rcases z with ⟨v,m⟩
    rw [List.foldl_cons,ih,update_eq,List.map_cons,List.sum_cons,add_assoc]

theorem fixed_error (f : ℕ → ℤ) (i : ℕ) :
    |(fixed (Rows.tab 60 f) (Rows.tab 60 (bern i)):ℝ)/2^58 -
      (∑ k ∈ range 61, (f k:ℝ)/2^79*((bern i k:ℝ)/2^94))| ≤ 2/2^58 := by
  let ps := (Rows.tab 60 f).zip (Rows.tab 60 (bern i))
  let z := ps.foldl update (0,0,0,0)
  have hz : recombine z = ∑ k ∈ range 61, f k * bern i k := by
    rw [show recombine z = _ from update_sum ps (0,0,0,0)]
    have he : ps.map (fun t => t.1*t.2) = (List.range 61).map (fun k => f k*bern i k) := by
      apply List.ext_getElem?
      intro k
      unfold ps Rows.tab
      rw [List.getElem?_map, List.getElem?_map, List.zip, List.getElem?_zipWith,
        List.getElem?_map, List.getElem?_map]
      rw [show 60+1 = 61 by rfl]
      cases (List.range 61)[k]? <;> rfl
    rw [he, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    exact zero_add _
  let a := store z.1 z.2.1 z.2.2.1 z.2.2.2
  have h : 0 ≤ recombine z - a * 2^115 ∧ recombine z - a * 2^115 < 2*2^115 :=
    store_error _ _ _ _
  have h' : 0 ≤ (recombine z:ℝ) - a * 2^115 ∧ (recombine z:ℝ) - a * 2^115 < 2*2^115 := by
    exact_mod_cast h
  have eq : (∑ k ∈ range 61, (f k:ℝ)/2^79*((bern i k:ℝ)/2^94)) =
      (recombine z:ℝ)/2^173 := by
    rw [hz]
    push_cast
    rw [sum_div]
    exact sum_congr rfl fun _ _ => by ring
  rw [eq]
  change |(a:ℝ)/2^58 - (recombine z:ℝ)/2^173| ≤ _
  rw [abs_le]
  constructor <;> linarith

def converted (f : ℕ → ℤ) (i : ℕ) := fixed (Rows.tab 60 f) (Rows.tab 60 (bern i))

def Conversion (f g : ℕ → ℤ) :=
  ∀ i ≤ 60, |(g i:ℝ)/2^58 -
      (∑ k ∈ range 61, (f k:ℝ)/2^79*((bern i k:ℝ)/2^94))| ≤ 2/2^58

theorem conversion_error (f : ℕ → ℤ) (hf : ∀ i ≤ 60, |f i| ≤ 2^97) {g : ℕ → ℤ} (hg : Conversion f g)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |sample 60 58 x g - eval 60 f (2*x-1) / 2^79| ≤
      2/2^58 + 61*2^18/2^94 := by
  let z (i k : ℕ) := (f k:ℝ)/2^79*((bern i k:ℝ)/2^94)
  have h : |sample 60 58 x g - value x (fun i => ∑ k ∈ range 61, z i k) 60 0| ≤
      2/2^58 := value_error hx hg
  apply (abs_sub_le _ _ _).trans
  refine add_le_add h ?_
  rw [value_sum]
  unfold eval
  rw [Finset.sum_div, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have hh (k : ℕ) (hk : k ∈ range 61) :
      |value x (fun i => z i k) 60 0 - (f k:ℝ)*(2*x-1)^k/2^79| ≤ 2^18/2^94 := by
    have hu := mem_range.mp hk
    have hab : |(f k:ℝ)| ≤ 2^97 := by exact_mod_cast hf k (by omega)
    have hab' : |(f k:ℝ)/2^79| ≤ 2^18 := by
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^79)]
      linarith
    unfold z
    rw [value_mul, mul_div_right_comm, ← mul_sub, abs_mul]
    have ht := mul_le_mul hab' (bern_value_error (k := k) (by omega) hx)
      (abs_nonneg _) (by positivity)
    exact ht.trans_eq (by ring)
  exact (sum_le_card_nsmul _ _ _ hh).trans_eq (by simp [nsmul_eq_mul]; ring)

theorem axis_error_of (f : ℕ → ℤ) (hf : ∀ i ≤ 60, |f i| ≤ 2^97) {g : ℕ → ℤ} (hg : Conversion f g)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (v : ℝ) {e : ℕ}
    (h : |eval 60 f (2*x-1) - 2^79*v| ≤ (e:ℝ)) :
    |v - sample 60 58 x g| ≤ Laguerre.axisError 60 e := by
  rw [abs_sub_comm]
  apply (abs_sub_le _ (eval 60 f (2*x-1)/2^79) _).trans
  have he := conversion_error f hf hg hx
  have hd : |eval 60 f (2*x-1)/2^79 - v| ≤ (e:ℝ)/2^79 := by
    rw [abs_le]
    rw [abs_le] at h
    constructor <;> linarith
  norm_num [Laguerre.axisError] at *
  linarith

theorem converted_error (f : ℕ → ℤ) (hf : ∀ i ≤ 60, |f i| ≤ 2^97)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |sample 60 58 x (converted f) - eval 60 f (2*x-1) / 2^79| ≤
      2/2^58 + 61*2^18/2^94 :=
  conversion_error f hf (fun i _ => fixed_error f i) hx

theorem axis_error (f : ℕ → ℤ) (hf : ∀ i ≤ 60, |f i| ≤ 2^97)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (v : ℝ) {e : ℕ}
    (h : |eval 60 f (2*x-1) - 2^79*v| ≤ (e:ℝ)) :
    |v - sample 60 58 x (converted f)| ≤ Laguerre.axisError 60 e :=
  axis_error_of f hf (fun i _ => fixed_error f i) hx v h

/-- The polynomial recurrence uses twice the physical coordinate. -/
theorem radial_eval {c : ℤ} {h : ℕ} (f : ℕ → ℕ → ℤ)
    (hs : ∀ i, f (i+2) = radialStep c h (f i) (f (i+1)))
    {t r : ℝ} (ht : |t| ≤ 1) (hr : |r| ≤ 1)
    (hp : ((c:ℝ)+h*t)/gridScale = 2*r)
    (h0 : eval 60 (f 0) t = 2^79) (h1 : eval 60 (f 1) t = 2^79*r)
    (j : ℕ) :
    |eval 60 (f (j+1)) t - 2^79 * Real.cos (((j+1:ℕ):ℝ) * Real.arccos r)| ≤
      ∑ i ∈ range j, ((j:ℝ)-i) * radialCharge 60 h (f (i+1) 60) := by
  let e (k : ℕ) := eval 60 (f k) t - 2^79 * Real.cos ((k:ℝ)*Real.arccos r)
  have hc := Real.cos_arccos (abs_le.mp hr).1 (abs_le.mp hr).2
  apply recurrence_bound e (fun i => (radialCharge 60 h (f (i+1) 60):ℝ)) hr
  · simp [e,h0]
  · simp [e,h1,hc]
  intro i
  have a := radial_residual c h 60 (f i) (f (i+1)) ht
  rw [hp, ← hs i] at a
  have b := Real.cos_add_cos (((i+2:ℕ):ℝ)*Real.arccos r) ((i:ℝ)*Real.arccos r)
  rw [show (((i+2:ℕ):ℝ)*Real.arccos r + i*Real.arccos r)/2 =
        ((i+1:ℕ):ℝ)*Real.arccos r by push_cast; ring,
      show (((i+2:ℕ):ℝ)*Real.arccos r - i*Real.arccos r)/2 = Real.arccos r by push_cast; ring,
      hc] at b
  apply le_trans _ a
  apply le_of_eq
  apply congrArg abs
  unfold e
  linear_combination -(2:ℝ)^79 * b

theorem reciprocal_sine (u : ℝ) (hu : 0 < u) (k : ℕ) :
    Real.sin (((k+1:ℕ):ℝ)*(2*Real.arctan u⁻¹)) =
      (-1:ℝ)^k*Real.sin (((k+1:ℕ):ℝ)*(2*Real.arctan u)) := by
  rw [Real.arctan_inv_of_pos hu,
    show ((k+1:ℕ):ℝ)*(2*(Real.pi/2-Real.arctan u)) =
      ((k+1:ℕ):ℝ)*Real.pi - ((k+1:ℕ):ℝ)*(2*Real.arctan u) by ring,
    Real.sin_nat_mul_pi_sub, pow_succ]
  ring

theorem angle_eval (c h j : ℤ) (x y : ℕ → ℤ)
    (hc : |(c:ℝ)| ≤ 2*gridScale)
    (hx : ∀ k < 60, x (k+1) = angleCoeff c h j k (x k) (prev x k) (-(y k)))
    (hy : ∀ k < 60, y (k+1) = angleCoeff c h j k (y k) (prev y k) (x k))
    {t : ℝ} (ht : |t| ≤ 1) {e : ℕ}
    (he : 2*60*(60+1:ℝ) + angularRemainder c h j x y 60 / (4*(gridScale:ℝ)^2) +
       ‖angularPolynomial 60 x y 0 - 2^79 * Complex.exp ((phase c h j 0:ℂ)*Complex.I)‖ ≤ e) :
    |eval 60 y t - 2^79*Real.sin (phase c h j t)| ≤ (e:ℝ) := by
  have a := (angular_error c h j x y 60 hc hx hy ht ((2:ℂ)^79)).trans he
  apply le_trans _ ((Complex.abs_im_le_norm _).trans a)
  rw [Complex.sub_im, show (2:ℂ)^79 = ((2^79:ℝ):ℂ) by push_cast; rfl, Complex.mul_im,
    Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im]
  simp [angularPolynomial]

end Stage8Universal.D512.Bernstein
