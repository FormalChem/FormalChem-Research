import ExtremeWalk

set_option autoImplicit false

namespace RefinedBMV.AllNCubic

open Filter Finset
open scoped BigOperators Topology

noncomputable section

abbrev mass (n : ℕ) : ℝ := ((compositions n 3).card : ℝ)⁻¹

theorem mass_pos (n : ℕ) : 0 < mass n := by
  apply inv_pos.mpr
  rw [card_compositions n 3 (by decide +kernel)]
  exact_mod_cast Nat.choose_pos (by omega)

/-- Group the composition average by the total exponent on the first two entries. -/
theorem kernel_triangle (n : ℕ) (c s t : ℝ) :
    deltaKernel n 3 ![c,s,t] = mass n * (∑ k ∈ range (n+1),
      (∑ j ∈ range (k+1), s^j * c^(k-j)) * t^(n-k)) - (c*s*t)^((n:ℝ)/3) := by
  classical
  unfold deltaKernel kappaKernel
  rw [Fin.prod_univ_three]
  congr 2
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_sigma']
  have total {e : Fin 3 → ℕ} (he : e ∈ compositions n 3) : e 0 + e 1 + e 2 = n := by
    simpa [Fin.sum_univ_three] using mem_compositions.mp he
  apply Finset.sum_bij (fun (e : Fin 3 → ℕ) _ => (⟨e 0 + e 1,e 1⟩ : Σ _ : ℕ, ℕ))
  · intro e he
    simp only [mem_sigma, mem_range]
    have := total he
    omega
  · intro e he f hf h
    have h₁ := congrArg Sigma.fst h
    have h₂ := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) h
    dsimp at h₁ h₂
    have := total he
    have := total hf
    funext i; fin_cases i <;> dsimp <;> omega
  · rintro ⟨k,j⟩ h
    simp only [mem_sigma, mem_range] at h
    refine ⟨![k-j,j,n-k], mem_compositions.mpr ?_, ?_⟩
    · rw [Fin.sum_univ_three]
      change k-j+j+(n-k) = n
      omega
    · change (⟨k-j+j,j⟩ : Σ _ : ℕ, ℕ) = ⟨k,j⟩
      rw [Nat.sub_add_cancel (by omega : j ≤ k)]
  · intro e he
    rw [Fin.prod_univ_three]
    change c ^ e 0 * s ^ e 1 * t ^ e 2 =
      s ^ e 1 * c ^ (e 0 + e 1 - e 1) * t ^ (n-(e 0 + e 1))
    rw [Nat.add_sub_cancel, show n - (e 0 + e 1) = e 2 by have := total he; omega]
    ring

theorem kernel_geometric (n : ℕ) {c s : ℝ} (h : c < s) (t : ℝ) :
    deltaKernel n 3 ![c,s,t] = mass n * (∑ k ∈ range (n+1),
      ((s^(k+1)-c^(k+1))/(s-c)) * t^(n-k)) - (c*s*t)^((n:ℝ)/3) := by
  rw [kernel_triangle]
  congr 2
  apply sum_congr rfl
  intro k _
  congr 1
  apply (eq_div_iff (sub_ne_zero.mpr h.ne')).mpr
  simpa using geom_sum₂_mul s c (k+1)

theorem kernel_diagonal (n : ℕ) (c t : ℝ) :
    deltaKernel n 3 ![c,c,t] = mass n * (∑ k ∈ range (n+1),
      ((k:ℝ)+1) * c^k * t^(n-k)) - (c*c*t)^((n:ℝ)/3) := by
  rw [kernel_triangle]
  congr 2
  apply sum_congr rfl
  intro k _
  congr 1
  calc
    _ = ∑ _j ∈ range (k+1), c^k := by
      apply sum_congr rfl
      intro j hj
      rw [← pow_add, Nat.add_sub_of_le (by simpa using hj : j ≤ k)]
    _ = _ := by simp
private theorem sum_compositions_perm {M : Type*} [AddCommMonoid M] {n m : ℕ}
    (e : Equiv.Perm (Fin m)) (f : (Fin m → ℕ) → M) :
    ∑ c ∈ compositions n m, f (c ∘ e) = ∑ c ∈ compositions n m, f c := by
  apply Finset.sum_nbij' (fun c => c ∘ e) (fun c => c ∘ e.symm)
  · simp [Function.comp_def, e.sum_comp]
  · simp [Function.comp_def, e.symm.sum_comp]
  · intro c _; funext j; simp
  · intro c _; funext j; simp
  · intros; rfl

private theorem composition_geom_mean (n m : ℕ) (hm : 1 ≤ m) (x : Fin m → ℝ)
    (hx : ∀ j, 0 ≤ x j) :
    (∏ c ∈ compositions n m, (∏ j, x j ^ c j) ^ (((compositions n m).card : ℝ)⁻¹)) =
    (∏ j, x j) ^ ((n : ℝ) / m) := by
  classical
  let C := compositions n m
  have hC : 0 < C.card := by
    dsimp [C]; rw [card_compositions n m hm]; exact Nat.choose_pos (by omega)
  have hconst (j k : Fin m) : ∑ c ∈ C, c j = ∑ c ∈ C, c k := by
    simpa [Function.comp_def] using
      sum_compositions_perm (n := n) (Equiv.swap j k) (fun c => c k)
  have hsum (j : Fin m) : m * (∑ c ∈ C, c j) = C.card * n := by
    calc m * (∑ c ∈ C, c j) = ∑ _k : Fin m, ∑ c ∈ C, c j := by simp
         _ = ∑ k : Fin m, ∑ c ∈ C, c k := Finset.sum_congr rfl (fun k _ => hconst j k)
         _ = _ := by
           rw [Finset.sum_comm]
           simp [Finset.sum_congr rfl (fun c (hc : c ∈ C) => mem_compositions.mp hc)]
  have he (j : Fin m) : (x j ^ (∑ c ∈ C, c j)) ^ (C.card : ℝ)⁻¹ = x j ^ ((n : ℝ) / m) := by
    rw [← Real.rpow_natCast_mul (hx j)]
    congr 1
    have hh : (m : ℝ) * (∑ c ∈ C, c j : ℕ) = (C.card : ℝ) * n := by exact_mod_cast hsum j
    field_simp
    linarith
  rw [Real.finsetProd_rpow _ _ (fun c _ => Finset.prod_nonneg (fun j _ => pow_nonneg (hx j) _)),
    Finset.prod_comm]
  simp_rw [Finset.prod_pow_eq_pow_sum]
  rw [← Real.finsetProd_rpow _ _ (fun j _ => pow_nonneg (hx j) _) _]
  change (∏ j, (x j ^ (∑ c ∈ C, c j)) ^ (C.card : ℝ)⁻¹) = _
  simp_rw [he]
  exact Real.finsetProd_rpow _ _ (fun j _ => hx j) _


theorem kernel_diagonal_pos (n : ℕ) (hn : 1 ≤ n) {c t : ℝ} (hc : 0 ≤ c) (hct : c < t) :
    0 < deltaKernel n 3 ![c,c,t] := by
  let x := ![c,c,t]
  have hx (j : Fin 3) : 0 ≤ x j := by fin_cases j <;> first | exact hc | exact hc.trans hct.le
  have hw : (∑ _ ∈ compositions n 3, mass n) = 1 := by
    have hcard := inv_pos.mp (mass_pos n)
    simp [mass, hcard.ne']
  have h := (Real.geom_mean_lt_arith_mean_weighted_iff_of_pos (compositions n 3)
    (fun _ => mass n) (fun e => ∏ j, x j ^ e j) (fun _ _ => mass_pos n) hw
    (fun e _ => prod_nonneg fun j _ => pow_nonneg (hx j) _)).2
  have strict : ∃ j ∈ compositions n 3, ∃ k ∈ compositions n 3,
      (∏ i, x i ^ j i) ≠ ∏ i, x i ^ k i := by
    refine ⟨![n,0,0], mem_compositions.mpr ?_, ![0,0,n], mem_compositions.mpr ?_, ?_⟩
    · simp [Fin.sum_univ_three]
    · simp [Fin.sum_univ_three]
    · simpa [x, Fin.prod_univ_three] using (pow_lt_pow_left₀ hct hc (by omega : n ≠ 0)).ne
  specialize h strict
  change 0 < deltaKernel n 3 x
  unfold deltaKernel kappaKernel
  rw [← composition_geom_mean n 3 (by decide +kernel) x hx, Finset.mul_sum]
  exact sub_pos.mpr h

/-- Remove the square without any sign requirement on the subtracted numerator. -/
theorem div_sqrt_cube_le {z h p : ℝ} (hz : 0 ≤ z) (hh : 0 < h)
    (hc : 0 ≤ z^2*h^3-p^2) : p / (Real.sqrt h)^3 ≤ z := by
  have hs := Real.sqrt_pos.2 hh
  apply (div_le_iff₀ (pow_pos hs 3)).2
  have he : (z * Real.sqrt h ^ 3)^2 = z^2*h^3 := by
    rw [mul_pow, ← pow_mul, show 3*2 = 2*3 by decide +kernel, pow_mul, Real.sq_sqrt hh.le]
  have hp : 0 ≤ z * Real.sqrt h ^ 3 := by positivity
  nlinarith [sq_nonneg (p - z * Real.sqrt h ^ 3)]

def gapL (ε s : ℝ) : ℝ := (1 - Real.exp (-ε*s))/ε

theorem gapL_integral {ε : ℝ} (he : ε ≠ 0) (s : ℝ) :
    gapL ε s = s * ∫ t in (0:ℝ)..1, Real.exp ((-ε*s)*t) := by
  by_cases hs : s = 0
  · simp [hs, gapL]
  rw [intervalIntegral.integral_comp_mul_left Real.exp (mul_ne_zero (neg_ne_zero.mpr he) hs)]
  simp [gapL, smul_eq_mul]
  field_simp
  ring

theorem taylor_pos {a : ℕ → ℝ} {A w y : ℝ} (hw : 0 < w)
    (hs : HasSum (fun k => a k * w^k) (Real.exp (A*w)*y))
    (ha : ∀ k, 0 ≤ a k) (hp : ∃ k, 0 < a k) : 0 < y := by
  obtain ⟨k,hk⟩ := hp
  have h := hs.summable.tsum_pos (fun i => mul_nonneg (ha i) (pow_nonneg hw.le _))
    k (mul_pos hk (pow_pos hw _))
  rw [hs.tsum_eq] at h
  exact pos_of_mul_pos_right h (Real.exp_pos _).le

theorem taylor_pos_two {a : ℕ → ℕ → ℝ} {A B β q y : ℝ} (hb : 0 < β) (hq : 0 < q)
    (hs : HasSum (fun p : ℕ × ℕ => a p.1 p.2 * β^p.1 * q^p.2) (Real.exp (A*β+B*q)*y))
    (ha : ∀ k l, 0 ≤ a k l) (hp : ∃ k l, 0 < a k l) : 0 < y := by
  obtain ⟨k,l,hkl⟩ := hp
  have h := hs.summable.tsum_pos (fun p => mul_nonneg (mul_nonneg (ha _ _) (pow_nonneg hb.le _))
    (pow_nonneg hq.le _)) (k,l) (mul_pos (mul_pos hkl (pow_pos hb _)) (pow_pos hq _))
  rw [hs.tsum_eq] at h
  exact pos_of_mul_pos_right h (Real.exp_pos _).le

theorem degree_raising {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (j : ℕ) :
    (1-x)^j ≤ 1/(1+(j:ℝ)*x) := by
  have hpos : 0 < 1+(j:ℝ)*x := by positivity
  apply (le_div_iff₀ hpos).2
  calc
    (1-x)^j * (1+(j:ℝ)*x) ≤ (1-x)^j * (1+x)^j :=
      mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith) j) (pow_nonneg (by linarith) _)
    _ = ((1-x)*(1+x))^j := (mul_pow ..).symm
    _ ≤ 1 := pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg x])

/-- The part of the frozen mixed derivative predicate at a single center. -/
def mixedAt (n : ℕ) (c : ℝ) : Prop :=
  ∃ D : ℝ → ℝ → ℝ, ∀ s t : ℝ, c < s → s < t →
    HasDerivAt (fun u => upperF n c u t) (D s t) s ∧
    ∃ v : ℝ, HasDerivAt (D s) v t ∧ v ≤ 0

theorem mixedDeriv_of_branches (n : ℕ) (boundary : mixedAt n 0)
    (interior : ∀ c, 0 < c → mixedAt n c) : MixedDerivNonpos n := by
  intro c hc
  rcases hc.eq_or_lt with rfl | h
  · exact boundary
  · exact interior c h

/-- On positive arguments this difference is the log of the quotient. -/
def logGap (n : ℕ) (a b : ℝ) := (n:ℝ)*(Real.log b - Real.log a)

theorem logGap_eq (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logGap n a b = n*Real.log (b/a) := by rw [logGap, Real.log_div hb.ne' ha.ne']

theorem logGap_pos {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 < a) (hb : a < b) :
    0 < logGap n a b :=
  mul_pos (by exact_mod_cast (by omega : 0 < n)) (sub_pos.mpr (Real.log_lt_log ha hb))

private theorem logGap_left (n : ℕ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    HasDerivAt (fun x => logGap n x b) (-(n:ℝ)/a) a := by
  simpa [logGap, div_eq_mul_inv] using
    (((hasDerivAt_const a (Real.log b)).sub (Real.hasDerivAt_log ha.ne')).const_mul (n:ℝ))

private theorem logGap_right (n : ℕ) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    HasDerivAt (logGap n a) ((n:ℝ)/b) b := by
  unfold logGap
  simpa [div_eq_mul_inv] using
    (((Real.hasDerivAt_log hb.ne').sub_const (Real.log a)).const_mul (n:ℝ))

theorem boundary_of_log_convex {n : ℕ} (hn : 1 ≤ n) (f g h : ℝ → ℝ)
    (profile : ∀ s t, 0 < s → s < t → upperF n 0 s t = f (logGap n s t))
    (first : ∀ w, 0 < w → HasDerivAt f (g w) w)
    (second : ∀ w, 0 < w → HasDerivAt g (h w) w)
    (convex : ∀ w, 0 < w → 0 ≤ h w) : mixedAt n 0 := by
  refine ⟨fun s t => (-(n:ℝ)/s)*g (logGap n s t), ?_⟩
  intro s t hs ht
  have hw := logGap_pos hn hs ht
  have hp := hs.trans ht
  constructor
  · apply HasDerivAt.congr_of_eventuallyEq (f := fun u => f (logGap n u t))
    · simpa [mul_comm, Function.comp_def] using
        (first _ hw).comp s (logGap_left n hs t)
    · filter_upwards [lt_mem_nhds hs, gt_mem_nhds ht] with u hu hv
      exact profile u t hu hv
  · refine ⟨_, ((second _ hw).comp t (logGap_right n s hp)).const_mul (-(n:ℝ)/s), ?_⟩
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by simp) hs.le)
      (mul_nonneg (convex _ hw) (by positivity))

/-- Combine the two log-coordinate directions along fixed physical center and upper node. -/
theorem interior_of_log_deriv {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c)
    (f g : ℝ × ℝ → ℝ) (df dg : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ))
    (profile : ∀ s t, c < s → s < t →
      upperF n c s t = f (logGap n s t, logGap n c s))
    (first : ∀ β q, 0 < β → 0 < q → HasFDerivAt f (df (β,q)) (β,q))
    (direction : ∀ β q, 0 < β → 0 < q → df (β,q) (-1,1) = g (β,q))
    (second : ∀ β q, 0 < β → 0 < q → HasFDerivAt g (dg (β,q)) (β,q))
    (sign : ∀ β q, 0 < β → 0 < q → dg (β,q) (1,0) ≤ 0) : mixedAt n c := by
  refine ⟨fun s t => ((n:ℝ)/s) * g (logGap n s t, logGap n c s), ?_⟩
  intro s t hs ht
  have hsp := hc.trans hs
  have htp := hsp.trans ht
  have hb := logGap_pos hn hsp ht
  have hq := logGap_pos hn hc hs
  let p := (logGap n s t, logGap n c s)
  constructor
  · apply HasDerivAt.congr_of_eventuallyEq (f := fun u => f (logGap n u t, logGap n c u))
    · have h := (first _ _ hb hq).comp_hasDerivAt s
        ((logGap_left n hsp t).prodMk (logGap_right n c hsp))
      have he : (-(n:ℝ)/s, (n:ℝ)/s) = ((n:ℝ)/s) • ((-1,1) : ℝ × ℝ) := by
        ext <;> simp [neg_div]
      rw [he, map_smul, direction _ _ hb hq] at h
      exact h
    · filter_upwards [lt_mem_nhds hs, gt_mem_nhds ht] with u hu hv
      exact profile u t hu hv
  · have h := (second _ _ hb hq).comp_hasDerivAt t
        ((logGap_right n s htp).prodMk (hasDerivAt_const t (logGap n c s)))
    have he : ((n:ℝ)/t, (0:ℝ)) = ((n:ℝ)/t) • ((1,0) : ℝ × ℝ) := by ext <;> simp
    refine ⟨_, h.const_mul ((n:ℝ)/s), ?_⟩
    rw [he, map_smul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sign _ _ hb hq))

/-- Integral-independent last step in a rounded Bernstein enclosure.
The controls and the pointwise remainder are expressed in the same scale. -/
theorem rounded_bernstein_pos {d : ℕ} {x err y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (a : ℕ → ℝ) (hctrl : ∀ i ∈ range (d+1), err < a i)
    (hencl : (∑ i ∈ range (d+1), a i * ((d.choose i : ℝ)*x^i*(1-x)^(d-i))) - err ≤ y) :
    0 < y := by
  let b (i : ℕ) := (d.choose i : ℝ)*x^i*(1-x)^(d-i)
  have hb i : 0 ≤ b i := by dsimp [b]; positivity
  have hsum : ∑ i ∈ range (d+1), b i = 1 := by
    have h := add_pow x (1-x) d
    simp only [show x+(1-x) = 1 by ring, one_pow] at h
    refine Eq.trans ?_ h.symm
    apply sum_congr rfl
    intro i _
    dsimp [b]
    ring
  have hsome : ∃ i ∈ range (d+1), 0 < b i := by
    by_contra! hn
    have := sum_nonpos hn
    linarith
  obtain ⟨i,hi,hbi⟩ := hsome
  have hlt := Finset.sum_lt_sum
    (fun k (hk : k ∈ range (d+1)) => mul_le_mul_of_nonneg_right (hctrl k hk).le (hb k))
    ⟨i,hi,mul_lt_mul_of_pos_right (hctrl i hi) hbi⟩
  rw [← Finset.mul_sum, hsum, mul_one] at hlt
  exact lt_of_lt_of_le (sub_pos.mpr hlt) hencl

private abbrev K (n : ℕ) (x y z : ℝ) := deltaKernel n 3 ![x,y,z]

private theorem K_scale (n : ℕ) {s x y z : ℝ}
    (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    K n (s*x) (s*y) (s*z) = s^n * K n x y z := by
  let v := ![x,y,z]
  have hv (i : Fin 3) : 0 ≤ v i := by fin_cases i <;> assumption
  have he : ![s*x,s*y,s*z] = fun i : Fin 3 => s * v i := by funext i; fin_cases i <;> rfl
  have hm (e : Fin 3 → ℕ) (h : e ∈ compositions n 3) :
      (∏ j, (s * v j) ^ e j) = s ^ n * ∏ j, v j ^ e j := by
    simp [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mem_compositions.mp h]
  unfold K deltaKernel kappaKernel
  rw [he, Finset.sum_congr rfl hm, ← Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Real.mul_rpow (pow_nonneg hs _) (Finset.prod_nonneg (fun j _ => hv j)),
    ← Real.rpow_natCast_mul hs]
  norm_num
  ring_nf
  rw [Real.rpow_natCast]

theorem upperF_scale (n : ℕ) {u c s t : ℝ} (hu : 0 < u)
    (hc : 0 ≤ c) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    upperF n (u*c) (u*s) (u*t) = upperF n c s t := by
  simp only [upperF, K_scale n hu.le hc hs ht, K_scale n hu.le hc hc ht, K_scale n hu.le hs hs ht]
  rw [show u^n*K n c c t*(u^n*K n s s t) = (u^n*u^n)*(K n c c t*K n s s t) by ring,
    Real.sqrt_mul (mul_nonneg (pow_nonneg hu.le _) (pow_nonneg hu.le _)),
    Real.sqrt_mul_self (pow_nonneg hu.le n)]
  rw [show u*s*(u*t) = (u*u)*(s*t) by ring,
    Real.mul_rpow (mul_nonneg hu.le hu.le) (mul_nonneg hs ht), Real.mul_rpow hu.le hu.le,
    ← Real.rpow_add hu, show (n:ℝ)/2+n/2 = n by ring, Real.rpow_natCast, ← mul_sub]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hu.ne')


/-- Euler jets of the three-variable complete homogeneous polynomial, in the degree variable. -/
private abbrev Series := PowerSeries ℝ
private def geomSeries (x : ℝ) : Series := PowerSeries.mk (fun i => x^i)
private def tailSeries (x : ℝ) := geomSeries x - 1
private def momentSeries (x : ℝ) (k : ℕ) : Series :=
  PowerSeries.mk (fun i => (i:ℝ)^k * x^i)

private theorem coeff_geom_pow (x : ℝ) (d i : ℕ) :
    PowerSeries.coeff i (geomSeries x ^ (d+1)) = x^i * ((d+i).choose d : ℝ) := by
  have he : geomSeries x = PowerSeries.rescale x (PowerSeries.mk 1) := by
    ext k; simp [geomSeries, PowerSeries.coeff_rescale]
  rw [he, ← map_pow, PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_rescale,
    PowerSeries.coeff_mk]

private theorem geom_first (x : ℝ) :
    momentSeries x 1 = geomSeries x * tailSeries x := by
  ext i
  simp only [momentSeries, PowerSeries.coeff_mk, pow_one]
  rw [tailSeries, mul_sub, mul_one, ← sq, map_sub, coeff_geom_pow x 1]
  simp [geomSeries, PowerSeries.coeff_mk]
  ring

private theorem geom_second (x : ℝ) : momentSeries x 2 =
    geomSeries x * (2 * tailSeries x ^ 2 + tailSeries x) := by
  have hf : geomSeries x * (2 * tailSeries x ^ 2 + tailSeries x) =
      2 * geomSeries x ^ 3 - 3 * geomSeries x ^ 2 + geomSeries x := by unfold tailSeries; ring
  ext i
  rw [hf, map_add, map_sub, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul,
    coeff_geom_pow x 2, coeff_geom_pow x 1]
  simp only [momentSeries, geomSeries, PowerSeries.coeff_mk, Nat.choose_one_right, Nat.cast_add,
    Nat.cast_one]
  have hb := (Nat.add_one_mul_choose_eq (i+1) 1).symm
  have hh : (((2+i).choose 2 : ℕ):ℝ) * 2 = (i+2:ℝ)*((i:ℝ)+1) := by
    have h : (2+i).choose 2 * 2 = (i+2)*(i+1) := by
      rw [show 2+i = i+1+1 by omega]
      simpa only [Nat.choose_one_right] using hb
    exact_mod_cast h
  linear_combination -(x^i) * hh

private def coeffNN (f : Series) : Prop := ∀ i, 0 ≤ PowerSeries.coeff i f

private theorem nn_add {f g : Series} (hf : coeffNN f) (hg : coeffNN g) : coeffNN (f+g) := by
  intro i; rw [map_add]; exact add_nonneg (hf i) (hg i)

private theorem nn_mul {f g : Series} (hf : coeffNN f) (hg : coeffNN g) : coeffNN (f*g) := by
  intro i
  rw [PowerSeries.coeff_mul]
  exact sum_nonneg fun p _ => mul_nonneg (hf p.1) (hg p.2)

private theorem nn_tail {x : ℝ} (hx : 0 ≤ x) : coeffNN (tailSeries x) := by
  intro i
  simp only [tailSeries, map_sub, geomSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  split_ifs with h
  · simp [h]
  · simpa using pow_nonneg hx i

private theorem nn_gap {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    coeffNN (tailSeries y-tailSeries x) := by
  intro i
  simp only [tailSeries, sub_sub_sub_cancel_right, map_sub, geomSeries, PowerSeries.coeff_mk]
  exact sub_nonneg.mpr (pow_le_pow_left₀ hx h i)

private def eulerSeries (c s t : ℝ) : Series :=
    geomSeries c * geomSeries s * momentSeries t 2 +
    geomSeries c * momentSeries s 2 * geomSeries t -
    2 * geomSeries c * momentSeries s 1 * momentSeries t 1 -
    momentSeries c 2 * geomSeries s * geomSeries t

private def residualSeries (c s t : ℝ) : Series :=
    (tailSeries t - tailSeries s)^2 +
    (tailSeries t - tailSeries c)*(tailSeries t + tailSeries c) +
    (tailSeries s - tailSeries c)*(tailSeries s + tailSeries c) +
    (tailSeries s - tailSeries c)

private theorem euler_factor (c s t : ℝ) :
    eulerSeries c s t = (geomSeries c * geomSeries s * geomSeries t) *
       (residualSeries c s t + tailSeries t) := by
  simp only [eulerSeries, geom_first, geom_second, residualSeries]
  ring

/-- The unnormalized Z for the physical kernel. Its central-monomial correction is positive. -/
def orderedZ (n : ℕ) (c s t : ℝ) := PowerSeries.coeff n (eulerSeries c s t) +
  ((n:ℝ)/3)^2 * ((compositions n 3).card:ℝ) * (c*s*t)^((n:ℝ)/3)

theorem orderedZ_pos (n : ℕ) (hn : 1 ≤ n) {c s t : ℝ} (hc : 0 ≤ c) (hs : c < s) (ht : s < t) :
    0 < orderedZ n c s t := by
  have hsn := hc.trans hs.le
  have htp := hsn.trans_lt ht
  have hg {x : ℝ} (hx : 0 ≤ x) : coeffNN (geomSeries x) := fun k => by simpa [geomSeries] using pow_nonneg hx k
  let g := geomSeries c * geomSeries s * geomSeries t
  have hg' : coeffNN g := nn_mul (nn_mul (hg hc) (hg hsn)) (hg htp.le)
  have hr : coeffNN (residualSeries c s t) := by
    unfold residualSeries
    rw [sq]
    exact nn_add (nn_add (nn_add (nn_mul (nn_gap hsn ht.le) (nn_gap hsn ht.le))
      (nn_mul (nn_gap hc (hs.trans ht).le) (nn_add (nn_tail htp.le) (nn_tail hc))))
      (nn_mul (nn_gap hc hs.le) (nn_add (nn_tail hsn) (nn_tail hc)))) (nn_gap hc hs.le)
  have hgt : 0 < PowerSeries.coeff n (g * tailSeries t) := by
    rw [PowerSeries.coeff_mul]
    apply sum_pos'
    · intro p _
      exact mul_nonneg (hg' _) (nn_tail htp.le _)
    · refine ⟨(0,n), by simp, ?_⟩
      have hzero : PowerSeries.coeff 0 g = 1 := by simp [g, PowerSeries.coeff_mul, geomSeries]
      simpa [hzero, tailSeries, geomSeries, PowerSeries.coeff_one, show n ≠ 0 by omega] using
        pow_pos htp n
  unfold orderedZ
  rw [euler_factor, mul_add, map_add]
  exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (nn_mul hg' hr n) hgt)
    (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))

private theorem coeff_three (n : ℕ) (a b c : Series) :
    PowerSeries.coeff n (a*b*c) = ∑ l ∈ range (n+1), ∑ i ∈ range (l+1),
      PowerSeries.coeff i a * PowerSeries.coeff (l-i) b * PowerSeries.coeff (n-l) c := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro l _
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_mul]

/-- Explicit monomial formula for the homogeneous Euler numerator before root substitution. -/
theorem orderedZ_eq (n : ℕ) (c s t : ℝ) : orderedZ n c s t =
    (∑ l ∈ range (n+1), ∑ i ∈ range (l+1),
      ((((n-l:ℕ):ℝ)-((l-i:ℕ):ℝ))^2-(i:ℝ)^2) * c^i*s^(l-i)*t^(n-l)) +
      ((n:ℝ)/3)^2 * ((compositions n 3).card:ℝ) * (c*s*t)^((n:ℝ)/3) := by
  unfold orderedZ eulerSeries
  congr 1
  rw [show 2 * geomSeries c * momentSeries s 1 * momentSeries t 1 =
    2 * (geomSeries c * momentSeries s 1 * momentSeries t 1) by ring]
  simp only [map_sub, map_add, PowerSeries.coeff_ofNat_mul, coeff_three, geomSeries,
    momentSeries, PowerSeries.coeff_mk, pow_one, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro i _
  ring

/-- Absolute convergence on the whole real line is automatic for the finite sparse rate list. -/
private theorem hasSum_real_exp (x : ℝ) :
    HasSum (fun k : ℕ => x^k / k.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

theorem sparse_exp_pos {ι : Type*} (s : Finset ι) (a r : ι → ℝ) (A : ℝ)
    (hn : ∀ k : ℕ, 0 ≤ ∑ i ∈ s, a i * (A+r i)^k)
    (hp : ∃ k : ℕ, 0 < ∑ i ∈ s, a i * (A+r i)^k) {w : ℝ} (hw : 0 < w) :
    0 < ∑ i ∈ s, a i * Real.exp (r i*w) := by
  apply taylor_pos (a := fun k => (∑ i ∈ s, a i*(A+r i)^k) / k.factorial) (A := A) hw
  · have h := hasSum_sum (s := s) (fun i _ => (hasSum_real_exp ((A+r i)*w)).mul_left (a i))
    convert h using 1
    · funext k
      simp only [Finset.sum_div, Finset.sum_mul, mul_pow]
      apply sum_congr rfl; intro i _; ring
    · rw [mul_sum]
      apply sum_congr rfl; intro i _
      rw [add_mul,Real.exp_add]; ring
  · exact fun k => div_nonneg (hn k) (by positivity)
  · obtain ⟨k,hk⟩ := hp
    exact ⟨k,div_pos hk (by positivity)⟩

set_option maxHeartbeats 500000 in
theorem sparse_exp_pos_two {ι : Type*} (s : Finset ι) (a r u : ι → ℝ) (A B : ℝ)
    (hn : ∀ k l : ℕ, 0 ≤ ∑ i ∈ s, a i * (A+r i)^k*(B+u i)^l)
    (hp : ∃ k l : ℕ, 0 < ∑ i ∈ s, a i * (A+r i)^k*(B+u i)^l)
    {β q : ℝ} (hb : 0 < β) (hq : 0 < q) :
    0 < ∑ i ∈ s, a i * Real.exp (r i*β+u i*q) := by
  let coeff (k l : ℕ) := (∑ i ∈ s, a i * (A+r i)^k*(B+u i)^l) / (k.factorial*l.factorial : ℝ)
  apply taylor_pos_two (a := coeff) (A := A) (B := B) hb hq
  · have H (i : ι) :=
      let h := hasSum_real_exp ((A+r i)*β)
      let g := hasSum_real_exp ((B+u i)*q)
      (h.mul g (summable_mul_of_summable_norm h.summable.norm g.summable.norm)).mul_left (a i)
    have h := hasSum_sum (s := s) (fun i _ => H i)
    convert h using 1
    · funext p
      dsimp only [coeff]
      simp only [Finset.sum_div, Finset.sum_mul, mul_pow]
      apply sum_congr rfl; intro i _
      ring
    · rw [mul_sum]
      apply sum_congr rfl; intro i _
      simp only [add_mul,Real.exp_add]
      ring
  · intro k l; exact div_nonneg (hn k l) (by positivity)
  · obtain ⟨k,l,hkl⟩ := hp
    exact ⟨k,l,div_pos hkl (by positivity)⟩

/-- Integral over independent unit coordinates, recorded through their sum. -/
def cubeMean : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, a => f a
  | k+1, f, a => ∫ t in (0:ℝ)..1, cubeMean k f (a+t)

theorem cubeMean_continuous {f : ℝ → ℝ} (hf : Continuous f) (k : ℕ) :
    Continuous (cubeMean k f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact ih.comp (continuous_fst.add continuous_snd)

theorem cubeMean_scale (k : ℕ) (r : ℝ) (f : ℝ → ℝ) (a : ℝ) :
    cubeMean k (fun x => r * f x) a = r * cubeMean k f a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [cubeMean, ih, intervalIntegral.integral_const_mul]

theorem cubeMean_const (k : ℕ) (r a : ℝ) : cubeMean k (fun _ => r) a = r := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp [cubeMean, ih]

theorem cubeMean_mono (k : ℕ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (a : ℝ) (h : ∀ x ∈ Set.Icc a (a+k), f x ≤ g x) : cubeMean k f a ≤ cubeMean k g a := by
  induction k generalizing a with
  | zero => exact h a (by simp)
  | succ k ih =>
    apply intervalIntegral.integral_mono_on zero_le_one
      (((cubeMean_continuous hf k).comp (continuous_const.add continuous_id)).intervalIntegrable ..)
      (((cubeMean_continuous hg k).comp (continuous_const.add continuous_id)).intervalIntegrable ..)
    intro t ht
    apply ih
    intro x hx
    change a+t ≤ x ∧ x ≤ a+t+k at hx
    exact h x ⟨by linarith [ht.1,hx.1],by push_cast; linarith [ht.2,hx.2]⟩

theorem cubeMean_exp (k : ℕ) (r a : ℝ) :
    cubeMean k (fun x => Real.exp (r*x)) a =
      Real.exp (r*a) * (∫ t in (0:ℝ)..1, Real.exp (r*t))^k := by
  induction k generalizing a with
  | zero => simp [cubeMean]
  | succ k ih =>
    simp only [cubeMean, ih, mul_add, Real.exp_add, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul, pow_succ]
    ring

theorem gapL_pow_cubeMean (k : ℕ) {ε : ℝ} (hε : ε ≠ 0) (s : ℝ) :
    gapL ε s ^ k = s^k * cubeMean k (fun x => Real.exp ((-ε*s)*x)) 0 := by
  rw [gapL_integral hε, mul_pow, cubeMean_exp]
  simp

/-- The same k integration coordinates may be used on both sides of a moment comparison. -/
theorem coupled_moment_le (k j : ℕ) (a b ε δ u ρ : ℝ)
    (hn : ∀ x ∈ Set.Icc u (u+k), 0 ≤ a-ε*x)
    (h : ∀ x ∈ Set.Icc u (u+k), a-ε*x ≤ ρ*(b-δ*x)) :
    cubeMean k (fun x => (a-ε*x)^j) u ≤ ρ^j * cubeMean k (fun x => (b-δ*x)^j) u := by
  rw [← cubeMean_scale]
  apply cubeMean_mono k (by fun_prop) (by fun_prop)
  intro x hx
  rw [← mul_pow]
  exact pow_le_pow_left₀ (hn x hx) (h x hx) _

theorem tail_ratio_antitone_step {r : ℝ} (hr' : r ≤ 1) {k d N l : ℕ}
    (hN : N ≤ l) (h : r*((N:ℝ)-d+1) ≤ (N:ℝ)-k+1) :
    r*((l:ℝ)-d+1) ≤ (l:ℝ)-k+1 := by
  have hN' : (N:ℝ) ≤ l := by exact_mod_cast hN
  nlinarith [mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr hN')]


theorem mass_formula (n : ℕ) :
    mass n * (((n:ℝ)+1)*((n:ℝ)+2)/2) = 1 := by
  have hn := Nat.add_one_mul_choose_eq (n+1) 1
  simp only [Nat.choose_one_right] at hn
  have h : (((n+2).choose 2 : ℕ):ℝ)*2 = ((n:ℝ)+2)*((n:ℝ)+1) := by exact_mod_cast hn.symm
  have hh : (n+3-1).choose 2 = (n+2).choose 2 := by congr 1
  rw [mass,card_compositions n 3 (by decide +kernel),hh]
  rw [show ((n:ℝ)+1)*(n+2)/2 = (n+2).choose 2 by linarith]
  exact inv_mul_cancel₀ (by exact_mod_cast Nat.choose_ne_zero (by omega : 2 ≤ n+2))

theorem weighted_geometric (n : ℕ) (x : ℝ) :
    (1-x)^2 * (∑ i ∈ range (n+1), ((i:ℝ)+1)*x^i) =
      1-x^(n+1)*(1+((n:ℝ)+1)*(1-x)) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    rw [pow_succ x (n+1)]
    ring


end
end RefinedBMV.AllNCubic
