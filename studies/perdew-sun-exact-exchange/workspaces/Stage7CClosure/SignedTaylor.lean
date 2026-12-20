import Stage7CClosure.SignedPhase
import Stage7CClosure.LagMajorant

noncomputable section
namespace Stage7C.Signed
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def first (c s x y : ℝ) := c*x+s*y
def second (c s x y : ℝ) := c*y-s*x

def cubic (a b k d : ℝ) := a + d*(b*k + d*(-(a*k^2/2) + d*(-(b*k^3/6))))

theorem approx (x y c z r : ℝ) (hr : |z| ≤ r) (hz : r ≤ 1) :
    |(Real.cos (c+z)*x + Real.sin (c+z)*y) -
      (first (Real.cos c) (Real.sin c) x y * (1-z^2/2) +
       second (Real.cos c) (Real.sin c) x y * (z-z^3/6))| ≤
      (|x|+|y|)*r^4/12 := by
  have hn : 0 ≤ r := (abs_nonneg z).trans hr
  have p : |z| ≤ 1 := hr.trans hz
  have hc := (Real.cos_bound p).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) hr 4) (by norm_num))
  have hs := (Real.sin_bound p).trans (div_le_div_of_nonneg_right
    ((pow_le_pow_left₀ (abs_nonneg _) hr 5).trans
      (pow_le_pow_of_le_one hn hz (by decide : 4 ≤ 5))) (by norm_num))
  have w (a b : ℝ) : |Real.cos c * a + Real.sin c * b| ≤ |a|+|b| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one c)
    · exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one c)
  let A := first (Real.cos c) (Real.sin c) x y
  let B := second (Real.cos c) (Real.sin c) x y
  have ha : |A| ≤ |x|+|y| := w x y
  have hb : |B| ≤ |x|+|y| := by
    simpa [B,second,sub_eq_add_neg,add_comm] using w y (-x)
  have e : Real.cos (c+z)*x + Real.sin (c+z)*y -
      (A*(1-z^2/2)+B*(z-z^3/6)) =
      A*(Real.cos z - (1-z^2/2)) + B*(Real.sin z - (z-z^3/6)) := by
    rw [Real.cos_add,Real.sin_add]
    unfold A B first second; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul ha hc (abs_nonneg _) (by positivity))
    (mul_le_mul hb hs (abs_nonneg _) (by positivity))).trans ?_
  linarith only [show 0 ≤ (|x|+|y|)*r^4 by positivity]

variable {f : Family} {m a b : ℕ} {t : ℝ}

def coord (f : Family) (i b : ℕ) (s : Bool) : ℝ :=
  (unpack (f.table b) s i : ℝ) / 2^116

def rotated (f : Family) (m i b : ℕ) (s : Bool) : ℝ :=
  let v := val m * f.freq b
  (if s then second else first) (Real.cos v) (Real.sin v)
    (coord f i b false) (coord f i b true)

def wave (f : Family) (i b : ℕ) (t : ℝ) : ℝ :=
  let θ := (f.freq b : ℝ)/8 * Real.log t
  Real.cos θ * coord f i b false - Real.sin θ * coord f i b true

def combined (f : Family) (i : ℕ) (t : ℝ) :=
  ∑ b : Fin f.blocks.length, wave f i b.val t

def ratesOK (f : Family) := each (fun b => decide (f.freq b ≤ 89)) f.blocks.length

theorem rotate_has (hm : m ≤ 3*unit) (hk : f.freq b ≤ 89) (i : ℕ) (s : Bool) :
    Has (rotate f m i b s) (rotated f m i b s * 2^116) := by
  obtain ⟨hc,hs⟩ := trig hm hk
  cases s
  · simp only [rotate,rotated,Bool.false_eq_true,↓reduceIte,first,coord]
    convert (weighted_has hc (unpack (f.table b) false i)).add
      (weighted_has hs (unpack (f.table b) true i)) using 1
    ring
  · simp only [rotate,rotated,↓reduceIte,second,coord]
    convert (weighted_has hc (unpack (f.table b) true i)).sub
      (weighted_has hs (unpack (f.table b) false i)) using 1
    ring

def coeffTerm (f : Family) (m i j b : ℕ) :=
  rotated f m i b (j%2 == 1) * (f.freq b : ℝ)^j / j.factorial

theorem moment_has (hm : m ≤ 3*unit) (hf : ratesOK f = true) (i j : ℕ) :
    Has (moment f m i j) (∑ b : Fin f.blocks.length, coeffTerm f m i j b.val) := by
  have h := has_sum (F := fun b => (rotate f m i b (j%2 == 1)).scale (f.freq b ^ j))
    (f := fun b : Fin f.blocks.length =>
      (rotated f m i b.val (j%2 == 1) * 2^116) * (↑(f.freq b.val ^ j : ℕ) : ℝ))
    (fun b => (rotate_has hm (of_decide_eq_true (each_lt hf b.isLt)) i _).scale _)
  have hd : 0 < 2^116 * Dyad.factorialN j := by
    rw [Dyad.factorial_eq]; exact Nat.mul_pos (by positivity) (Nat.factorial_pos j)
  have he := h.down hd
  rw [Finset.sum_div] at he
  refine Eq.mp (congrArg (Has _) ?_) he
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Dyad.factorial_eq]
  unfold coeffTerm
  push_cast
  ring

def poly (f : Family) (m i : ℕ) (d : ℝ) :=
  ∑ b : Fin f.blocks.length, cubic (rotated f m i b.val false)
    (rotated f m i b.val true) (f.freq b.val) d

theorem poly_has (hm : m ≤ 3*unit) (hf : ratesOK f = true) (i : ℕ)
    {d : Range} {x : ℝ} (hd : Has d x) :
    Has (horner d (fun j => if j < 2 then moment f m i j else (moment f m i j).neg) 0 4)
      (poly f m i x) := by
  have h := moment_has hm hf i
  have hp := (h 0).add (hd.mul ((h 1).add (hd.mul
    ((h 2).neg.add (hd.mul ((h 3).neg.add (hd.mul zero_has)))))))
  simp only [horner, show 0+1=1 by rfl, show 1+1=2 by rfl, show 2+1=3 by rfl,
    show 0 < 2 by decide,show 1 < 2 by decide,show ¬ 2 < 2 by decide,show ¬ 3 < 2 by decide,
    ↓reduceIte]
  refine Eq.mp (congrArg (Has _) ?_) hp
  simp only [mul_zero,add_zero,poly,← Finset.sum_neg_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  norm_num [coeffTerm,Nat.factorial,cubic]

theorem term_error (hf : ratesOK f = true) (m i : ℕ) (b : Fin f.blocks.length)
    {r x : ℝ} (hd : |x| ≤ r) (hr : r * 89 ≤ 1) (he : x = displacement m t) :
    |wave f i b.val t - cubic (rotated f m i b.val false)
      (rotated f m i b.val true) (f.freq b.val) x| ≤
    ((((unpack (f.table b.val) false i).natAbs + (unpack (f.table b.val) true i).natAbs) *
      f.freq b.val ^ 4 : ℕ) : ℝ) * r^4 / (12 * 2^116) := by
  let k := f.freq b.val
  have hk : k ≤ 89 := of_decide_eq_true (each_lt hf b.isLt)
  have hu : (k:ℝ) ≤ 89 := by exact_mod_cast hk
  have hz : |(k:ℝ)*x| ≤ k*r := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
  have hv := approx (coord f i b.val false) (coord f i b.val true) (val m*k) (k*x)
    (k*r) hz ((mul_le_mul_of_nonneg_right hu ((abs_nonneg _).trans hd)).trans
    (by rwa [mul_comm]))
  rw [show val m*k + k*x = -(k/8 * Real.log t) by rw [he]; unfold displacement; ring,
    Real.cos_neg,Real.sin_neg,neg_mul,← sub_eq_add_neg] at hv
  have hc : cubic (rotated f m i b.val false) (rotated f m i b.val true) (f.freq b.val) x =
      first (Real.cos (val m*k)) (Real.sin (val m*k)) (coord f i b.val false)
        (coord f i b.val true) * (1-(k*x)^2/2) +
      second (Real.cos (val m*k)) (Real.sin (val m*k)) (coord f i b.val false)
        (coord f i b.val true) * (k*x-(k*x)^3/6) := by
    simp only [rotated,Bool.false_eq_true,↓reduceIte,k,cubic]
    ring
  rw [hc]
  refine hv.trans_eq ?_
  simp only [coord,k,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^116)]
  push_cast
  simp only [Nat.cast_natAbs,Int.cast_abs]
  ring

theorem coefficient_has (hf : ratesOK f = true) (i : ℕ) (hp : phaseOK m a b = true)
    (hl : val a < t) (hr : t ≤ val b) :
    Has (coefficient f m i (delta m a b)) (combined f i t) := by
  obtain ⟨hx,hm,hd⟩ := delta_has hp hl hr
  let r := (delta m a b).radius
  refine (poly_has hm hf i hx).inflate ?_
  rw [combined,poly,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun j _ => term_error hf m i j hx.radius hd rfl)).trans ?_)
  rw [← Finset.sum_div,← Finset.sum_mul,← total_fin (fun j => ((unpack (f.table j) false i).natAbs + (unpack (f.table j) true i).natAbs) * f.freq j ^ 4) f.blocks.length]
  let W := errorWeight f i
  change (W : ℝ) * (val r)^4 / (12 * 2^116) ≤ val (↑(W * r^4 / (12*2^116*unit^3) + 1 : ℕ) : ℤ)
  have hu := Dyad.up_spec (W*r^4) (12*2^116*unit^3) (by have := upos; push_cast; positivity)
  unfold Dyad.up at hu
  generalize W*r^4 / (12*2^116*unit^3) + 1 = z at hu ⊢
  unfold val
  push_cast at hu ⊢
  have := upos
  field_simp
  linarith only [hu]

end Stage7C.Signed
