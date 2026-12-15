import BivariateExpPoly
import RoundedBernstein

namespace RefinedBMV.AllNCubic.Interior
open Finset Polynomial
noncomputable section

abbrev InRange (N : ℕ) (e : ℝ) := 0 < e ∧ e ≤ 1/(N:ℝ)

/-- Rational polynomial in x=Nε and a uniform absolute error, in the same units. -/
structure EpsJetEnclosure (d N : ℕ) where
  poly : Polynomial ℚ
  degree_le : poly.natDegree ≤ d
  err : ℚ
  err_nonneg : 0 ≤ err

def evalRat (p : Polynomial ℚ) (x : ℝ) : ℝ := aeval x p

def Encloses {d N : ℕ} (j : EpsJetEnclosure d N) (f : ℝ → ℝ) :=
  ∀ e, InRange N e → |f e - evalRat j.poly (N*e)| ≤ (j.err:ℝ)

private theorem unit_argument {N : ℕ} {e : ℝ} (h : InRange N e) : 0 ≤ (N:ℝ)*e ∧ (N:ℝ)*e ≤ 1 := by
  by_cases hn : N = 0
  · simp [hn]
  · have hp : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hn
    exact ⟨mul_nonneg hp.le h.1.le, by simpa [mul_comm] using (le_div_iff₀ hp).mp h.2⟩

def polyMass (p : Polynomial ℚ) : ℚ :=
  ∑ i ∈ range (p.natDegree+1), |p.coeff i|

private theorem mass_nonneg (p : Polynomial ℚ) : 0 ≤ polyMass p := sum_nonneg fun _ _ => abs_nonneg _

private theorem eval_le_mass (p : Polynomial ℚ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |evalRat p x| ≤ (polyMass p:ℝ) := by
  rw [evalRat,aeval_eq_sum_range,polyMass]
  push_cast
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i _
  rw [Rat.smul_def,abs_mul,abs_of_nonneg (pow_nonneg hx _)]
  simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hx hx') (abs_nonneg ((p.coeff i:ℚ):ℝ))

def truncateRat (d : ℕ) (p : Polynomial ℚ) :=
  PowerSeries.trunc (d+1) (p : PowerSeries ℚ)

def enclosePoly (d N : ℕ) (p : Polynomial ℚ) : EpsJetEnclosure d N :=
  ⟨truncateRat d p, Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt _ d),
    polyMass (p-truncateRat d p), mass_nonneg _⟩

theorem enclosePoly_sound (d N : ℕ) (p : Polynomial ℚ) :
    Encloses (enclosePoly d N p) (fun e => evalRat p (N*e)) := by
  intro e he
  obtain ⟨h,h'⟩ := unit_argument he
  simpa [enclosePoly,evalRat] using eval_le_mass (p-truncateRat d p) h h'

variable {d N : ℕ}

def jetAdd (a b : EpsJetEnclosure d N) : EpsJetEnclosure d N :=
  ⟨a.poly+b.poly,(natDegree_add_le ..).trans (max_le a.degree_le b.degree_le),
    a.err+b.err,add_nonneg a.err_nonneg b.err_nonneg⟩

def jetSub (a b : EpsJetEnclosure d N) : EpsJetEnclosure d N :=
  ⟨a.poly-b.poly,(natDegree_sub_le ..).trans (max_le a.degree_le b.degree_le),
    a.err+b.err,add_nonneg a.err_nonneg b.err_nonneg⟩

theorem jetAdd_sound {a b : EpsJetEnclosure d N} {f g : ℝ → ℝ}
    (ha : Encloses a f) (hb : Encloses b g) : Encloses (jetAdd a b) (fun e => f e+g e) := by
  intro e he
  have h := (abs_add_le (f e-evalRat a.poly (N*e)) (g e-evalRat b.poly (N*e))).trans
    (add_le_add (ha e he) (hb e he))
  simpa [jetAdd,evalRat,sub_eq_add_neg,add_assoc,add_left_comm,add_comm] using h

theorem jetSub_sound {a b : EpsJetEnclosure d N} {f g : ℝ → ℝ}
    (ha : Encloses a f) (hb : Encloses b g) : Encloses (jetSub a b) (fun e => f e-g e) := by
  intro e he
  have h := (abs_sub (f e-evalRat a.poly (N*e)) (g e-evalRat b.poly (N*e))).trans
    (add_le_add (ha e he) (hb e he))
  simpa [jetSub,evalRat,sub_eq_add_neg,add_assoc,add_left_comm,add_comm] using h

def jetMul (a b : EpsJetEnclosure d N) : EpsJetEnclosure d N :=
  let c := enclosePoly d N (a.poly*b.poly)
  { c with err := a.err*b.err + a.err*polyMass b.poly + polyMass a.poly*b.err + c.err
           err_nonneg := by have := a.err_nonneg; have := b.err_nonneg
                            have := mass_nonneg a.poly; have := mass_nonneg b.poly
                            have := c.err_nonneg; positivity }

theorem jetMul_sound {a b : EpsJetEnclosure d N} {f g : ℝ → ℝ}
    (ha : Encloses a f) (hb : Encloses b g) : Encloses (jetMul a b) (fun e => f e*g e) := by
  intro e he
  let x := (N:ℝ)*e
  let p := evalRat a.poly x
  let q := evalRat b.poly x
  let r := evalRat (truncateRat d (a.poly*b.poly)) x
  let u := f e-p
  let v := g e-q
  have hu : |u| ≤ (a.err:ℝ) := ha e he
  have hv : |v| ≤ (b.err:ℝ) := hb e he
  have h := unit_argument he
  have hp : |p| ≤ (polyMass a.poly:ℝ) := eval_le_mass _ h.1 h.2
  have hq : |q| ≤ (polyMass b.poly:ℝ) := eval_le_mass _ h.1 h.2
  have ht : |p*q-r| ≤ ((enclosePoly d N (a.poly*b.poly)).err:ℝ) := by
    simpa [p,q,r,x,enclosePoly,evalRat] using enclosePoly_sound d N (a.poly*b.poly) e he
  have uv := mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)
  have uq := mul_le_mul hu hq (abs_nonneg _) ((abs_nonneg _).trans hu)
  have pv := mul_le_mul hp hv (abs_nonneg _) ((abs_nonneg _).trans hp)
  change |f e*g e-r| ≤ _
  rw [show f e*g e-r = (u*v+u*q+p*v)+(p*q-r) by dsimp [u,v]; ring]
  have h₁ := abs_add_le (u*v) (u*q)
  have h₂ := abs_add_le (u*v+u*q) (p*v)
  have h₃ := abs_add_le (u*v+u*q+p*v) (p*q-r)
  rw [← abs_mul] at uv uq pv
  simp only [jetMul,Rat.cast_add,Rat.cast_mul]
  linarith only [h₁,h₂,h₃,uv,uq,pv,ht]

def jetSum {ι : Type*} (s : Finset ι) (a : ι → EpsJetEnclosure d N) : EpsJetEnclosure d N :=
  ⟨∑ i ∈ s, (a i).poly, by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [sum_insert hi]; exact (natDegree_add_le ..).trans (max_le (a i).degree_le ih),
    ∑ i ∈ s, (a i).err, sum_nonneg fun i _ => (a i).err_nonneg⟩

theorem jetSum_sound {ι : Type*} (s : Finset ι) (a : ι → EpsJetEnclosure d N)
    (f : ι → ℝ → ℝ) (h : ∀ i ∈ s, Encloses (a i) (f i)) :
    Encloses (jetSum s a) (fun e => ∑ i ∈ s, f i e) := by
  intro e he
  simp only [jetSum,evalRat,map_sum,Rat.cast_sum,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => h i hi e he)

/-- Ordinary Taylor coefficients. Each output uses the input rectangle [0,K]×[0,L]. -/
def cauchy (f g : ℕ → ℕ → ℝ) (K L : ℕ) :=
  ∑ i ∈ range (K+1), ∑ j ∈ range (L+1), f i j * g (K-i) (L-j)

def jetCauchy (a b : ℕ → ℕ → EpsJetEnclosure d N) (K L : ℕ) :=
  jetSum (range (K+1)) fun i => jetSum (range (L+1)) fun j => jetMul (a i j) (b (K-i) (L-j))

theorem jetCauchy_sound (a b : ℕ → ℕ → EpsJetEnclosure d N) (f g : ℝ → ℕ → ℕ → ℝ) (K L : ℕ)
    (ha : ∀ i ≤ K, ∀ j ≤ L, Encloses (a i j) (fun e => f e i j))
    (hb : ∀ i ≤ K, ∀ j ≤ L, Encloses (b i j) (fun e => g e i j)) :
    Encloses (jetCauchy a b K L) (fun e => cauchy (f e) (g e) K L) := by
  apply jetSum_sound
  intro i hi
  apply jetSum_sound
  intro j hj
  exact jetMul_sound (ha i (Nat.le_of_lt_succ (mem_range.mp hi)) j (Nat.le_of_lt_succ (mem_range.mp hj)))
    (hb _ (Nat.sub_le ..) _ (Nat.sub_le ..))

/-- Iterated entire power series; the inner sum is the coefficient of β^i. -/
def Represents (a : ℕ → ℕ → ℝ) (F : ℝ → ℝ → ℝ) :=
  ∀ β q, ∃ row : ℕ → ℝ,
    (∀ i, HasSum (fun j => a i j*q^j) (row i)) ∧
    HasSum (fun i => row i*β^i) (F β q)

private theorem product_series {a b : ℕ → ℝ} {x u v : ℝ}
    (ha : HasSum (fun i => a i*x^i) u) (hb : HasSum (fun i => b i*x^i) v) :
    HasSum (fun k => (∑ i ∈ range (k+1), a i*b (k-i))*x^k) (u*v) := by
  have h := hasSum_sum_range_mul_of_summable_norm ha.summable.norm hb.summable.norm
  rw [ha.tsum_eq,hb.tsum_eq] at h
  convert h using 1
  funext k; rw [sum_mul]
  apply sum_congr rfl; intro i hi
  have he : i+(k-i) = k := by have := mem_range.mp hi; omega
  rw [show x^k = x^i*x^(k-i) by rw [← pow_add,he]]
  ring

theorem cauchy_represents {a b : ℕ → ℕ → ℝ} {F G : ℝ → ℝ → ℝ}
    (ha : Represents a F) (hb : Represents b G) :
    Represents (cauchy a b) (fun β q => F β q*G β q) := by
  intro β q
  obtain ⟨u,hu,hu'⟩ := ha β q
  obtain ⟨v,hv,hv'⟩ := hb β q
  refine ⟨_,?_,product_series hu' hv'⟩
  intro K
  simpa [cauchy,sum_mul] using hasSum_sum (s := range (K+1))
    (fun i _ => product_series (hu i) (hv (K-i)))

theorem represents_add {a b : ℕ → ℕ → ℝ} {F G : ℝ → ℝ → ℝ}
    (ha : Represents a F) (hb : Represents b G) :
    Represents (fun i j => a i j+b i j) (fun β q => F β q+G β q) := by
  intro β q
  obtain ⟨u,hu,hU⟩ := ha β q
  obtain ⟨v,hv,hV⟩ := hb β q
  exact ⟨fun i => u i+v i, fun i => by simpa [add_mul] using (hu i).add (hv i),
    by simpa [add_mul] using hU.add hV⟩

theorem represents_sub {a b : ℕ → ℕ → ℝ} {F G : ℝ → ℝ → ℝ}
    (ha : Represents a F) (hb : Represents b G) :
    Represents (fun i j => a i j-b i j) (fun β q => F β q-G β q) := by
  intro β q
  obtain ⟨u,hu,hU⟩ := ha β q
  obtain ⟨v,hv,hV⟩ := hb β q
  exact ⟨fun i => u i-v i, fun i => by simpa [sub_mul] using (hu i).sub (hv i),
    by simpa [sub_mul] using hU.sub hV⟩

private theorem separable_series {a b : ℕ → ℝ} {f g : ℝ → ℝ}
    (ha : ∀ x, HasSum (fun i => a i*x^i) (f x))
    (hb : ∀ x, HasSum (fun i => b i*x^i) (g x)) :
    Represents (fun i j => a i*b j) (fun β q => f β*g q) := by
  intro β q
  exact ⟨fun i => a i*g q, fun i => by simpa [mul_assoc] using (hb q).mul_left (a i),
    by simpa [mul_right_comm] using (ha β).mul_right (g q)⟩

private theorem exp_series (a w : ℝ) :
    HasSum (fun k : ℕ => a^k/(k.factorial:ℝ)*w^k) (Real.exp (a*w)) := by
  have h : HasSum (fun k : ℕ => (a*w)^k/(k.factorial:ℝ)) (Real.exp (a*w)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
  simpa [mul_pow,div_eq_mul_inv,mul_right_comm] using h

private def deltaCoeff (i : ℕ) : ℝ := if i=0 then 1 else 0

private theorem one_series (w : ℝ) : HasSum (fun i => deltaCoeff i*w^i) 1 := by
  simpa +contextual [deltaCoeff,ite_mul] using (hasSum_ite_eq (0:ℕ) (1:ℝ))

def gapCoeff (e : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => (-e)^k/((k+1).factorial:ℝ)

private theorem gap_series {e : ℝ} (he : 0 < e) (w : ℝ) :
    HasSum (fun k => gapCoeff e k*w^k) (gapL e w) := by
  convert ((one_series w).sub (exp_series (-e) w)).mul_right e⁻¹ using 1
  · funext k
    cases k with
    | zero => simp [gapCoeff,deltaCoeff]
    | succ k =>
      simp only [gapCoeff,deltaCoeff,Nat.succ_ne_zero,ite_false,zero_mul,zero_sub,pow_succ (-e)]
      field_simp [he.ne']
  · simp only [gapL,div_eq_mul_inv]

/-- Polynomial rates are expressed in the normalized variable. Constant rates
give scalar exponential shifts, and affine rates include the sparse monomials. -/
def expFactor (P Q : Polynomial ℚ) (i j : ℕ) : Polynomial ℚ :=
  (P^i*C ((i.factorial:ℚ)⁻¹)) * (Q^j*C ((j.factorial:ℚ)⁻¹))

def gapFactor (N : ℕ) : ℕ → Polynomial ℚ
  | 0 => 0
  | k+1 => (-X*C ((N:ℚ)⁻¹))^k*C (((k+1).factorial:ℚ)⁻¹)

def betaGapFactor (N i j : ℕ) : Polynomial ℚ := if j=0 then gapFactor N i else 0
def qGapFactor (N i j : ℕ) : Polynomial ℚ := if i=0 then gapFactor N j else 0

theorem expFactor_series (P Q : Polynomial ℚ) (x : ℝ) :
    Represents (fun i j => evalRat (expFactor P Q i j) x)
      (fun β q => Real.exp (evalRat P x*β+evalRat Q x*q)) := by
  simpa [expFactor,evalRat,Real.exp_add,div_eq_mul_inv] using
    separable_series (exp_series (evalRat P x)) (exp_series (evalRat Q x))

private theorem gapFactor_eval (N : ℕ) (hN : 1 ≤ N) (e : ℝ) (k : ℕ) :
    evalRat (gapFactor N k) (N*e) = gapCoeff e k := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  cases k with
  | zero => simp [gapFactor,evalRat,gapCoeff]
  | succ k =>
    simp only [gapFactor,evalRat,gapCoeff,map_mul,map_pow,map_neg,aeval_X,aeval_C,
      map_inv₀,map_natCast,div_eq_mul_inv]
    congr 2
    field_simp

theorem betaGapFactor_series (N : ℕ) (hN : 1 ≤ N) {e : ℝ} (he : 0 < e) :
    Represents (fun i j => evalRat (betaGapFactor N i j) (N*e)) (fun β _ => gapL e β) := by
  have eqn (i j : ℕ) : evalRat (betaGapFactor N i j) (N*e) = gapCoeff e i*deltaCoeff j := by
    by_cases hj : j=0
    · simp [betaGapFactor,hj,gapFactor_eval N hN,deltaCoeff]
    · simp [betaGapFactor,hj,deltaCoeff,evalRat]
  simpa only [eqn,mul_one] using separable_series (gap_series he) one_series

theorem qGapFactor_series (N : ℕ) (hN : 1 ≤ N) {e : ℝ} (he : 0 < e) :
    Represents (fun i j => evalRat (qGapFactor N i j) (N*e)) (fun _ q => gapL e q) := by
  have eqn (i j : ℕ) : evalRat (qGapFactor N i j) (N*e) = deltaCoeff i*gapCoeff e j := by
    by_cases hi : i=0
    · simp [qGapFactor,hi,gapFactor_eval N hN,deltaCoeff]
    · simp [qGapFactor,hi,deltaCoeff,evalRat]
  simpa only [eqn,one_mul] using separable_series one_series (gap_series he)

/-- Product with an exact polynomial kernel, with every epsilon polynomial
truncated and every Cauchy summand carrying its own proved error. -/
theorem polynomial_factor_sound (a : ℕ → ℕ → EpsJetEnclosure d N)
    (P : ℕ → ℕ → Polynomial ℚ) (f : ℝ → ℕ → ℕ → ℝ) (K L : ℕ)
    (ha : ∀ i ≤ K, ∀ j ≤ L, Encloses (a i j) (fun e => f e i j)) :
    Encloses (jetCauchy a (fun i j => enclosePoly d N (P i j)) K L)
      (fun e => cauchy (f e) (fun i j => evalRat (P i j) (N*e)) K L) :=
  jetCauchy_sound _ _ _ _ _ _ ha (fun i _ j _ => enclosePoly_sound d N (P i j))

def lowerPoly (j : EpsJetEnclosure d N) := j.poly - C j.err

theorem jet_nonneg_of_lower {a : EpsJetEnclosure d N} {f : ℝ → ℝ} (ha : Encloses a f)
    (hp : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ evalRat (lowerPoly a) x)
    {e : ℝ} (he : InRange N e) : 0 ≤ f e := by
  have h := (abs_le.mp (ha e he)).1
  have hl := hp _ (unit_argument he)
  simp [lowerPoly,evalRat] at hl
  unfold evalRat at h; linarith

def powerLower (p : Polynomial ℚ) :=
  ∑ i ∈ range (p.natDegree+1), if i=0 then p.coeff i else min 0 (p.coeff i)

theorem power_bounds (p : Polynomial ℚ) {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) :
    (powerLower p:ℝ) ≤ evalRat p x := by
  rw [evalRat,aeval_eq_sum_range,powerLower,Rat.cast_sum]
  apply sum_le_sum; intro i _
  by_cases hi : i=0
  · simp [hi]
  · simp only [hi,ite_false]
    rcases le_total 0 (p.coeff i) with hc | hc
    · rw [min_eq_left hc]; simp; positivity [h.1]
    · rw [min_eq_right hc]
      have hc' : ((p.coeff i:ℚ):ℝ) ≤ 0 := by exact_mod_cast hc
      simpa [Rat.smul_def] using (mul_le_mul_of_nonpos_left (pow_le_one₀ h.1 h.2 (n := i)) hc')

theorem bernstein_controls (p : Polynomial ℚ) (D : ℕ) (hD : p.natDegree ≤ D)
    (hctrl : ∀ i ∈ range (D+1), 0 ≤ controlNumerator D i (fun j => (p.coeff j:ℝ)))
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 ≤ evalRat p x := by
  rw [evalRat,aeval_def,eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hD),power_to_bernstein]
  apply sum_nonneg; intro i hi
  exact mul_nonneg (mul_nonneg (hctrl i hi) (pow_nonneg hx.1 _)) (pow_nonneg (sub_nonneg.mpr hx.2) _)

private theorem scalar_unique {a b : ℕ → ℝ} {F : ℝ → ℝ}
    (ha : ∀ x, HasSum (fun i => a i*x^i) (F x))
    (hb : ∀ x, HasSum (fun i => b i*x^i) (F x)) : a = b := by
  have analytic (c : ℕ → ℝ) (hc : ∀ x, HasSum (fun i => c i*x^i) (F x)) :
      HasFPowerSeriesOnBall F (FormalMultilinearSeries.ofScalars ℝ c) 0 1 := by
    constructor
    · have h := (hc 1).summable.norm
      apply (FormalMultilinearSeries.ofScalars ℝ c).le_radius_of_summable (r := 1)
      simpa [FormalMultilinearSeries.ofScalars_norm] using h
    · norm_num
    · intro y _
      simpa [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,mul_comm] using hc y
  exact FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ
    ((analytic a ha).hasFPowerSeriesAt.eq_formalMultilinearSeries (analytic b hb).hasFPowerSeriesAt)

theorem represents_unique {a b : ℕ → ℕ → ℝ} {F : ℝ → ℝ → ℝ}
    (ha : Represents a F) (hb : Represents b F) : a = b := by
  let row (c : ℕ → ℕ → ℝ) (i : ℕ) (q : ℝ) := ∑' j, c i j*q^j
  have row_series (c : ℕ → ℕ → ℝ) (h : Represents c F) (q β : ℝ) :
      HasSum (fun i => row c i q*β^i) (F β q) := by
    obtain ⟨u,hu,hU⟩ := h β q
    simpa only [row,fun i => (hu i).tsum_eq] using hU
  have equal_row (q : ℝ) : (fun i => row a i q) = (fun i => row b i q) :=
    scalar_unique (row_series a ha q) (row_series b hb q)
  funext i
  apply scalar_unique (F := row a i)
  · intro q; obtain ⟨u,hu,_⟩ := ha 0 q; exact (hu i).summable.hasSum
  · intro q; rw [congrFun (equal_row q) i]
    obtain ⟨v,hv,_⟩ := hb 0 q; exact (hv i).summable.hasSum

theorem jetCauchy_product (a b : ℕ → ℕ → EpsJetEnclosure d N)
    (f g product : ℝ → ℕ → ℕ → ℝ) (F G : ℝ → ℝ → ℝ → ℝ) (K L : ℕ)
    (ha : ∀ i ≤ K, ∀ j ≤ L, Encloses (a i j) (fun e => f e i j))
    (hb : ∀ i ≤ K, ∀ j ≤ L, Encloses (b i j) (fun e => g e i j))
    (hf : ∀ e, InRange N e → Represents (f e) (F e))
    (hg : ∀ e, InRange N e → Represents (g e) (G e))
    (hp : ∀ e, InRange N e → Represents (product e) (fun β q => F e β q*G e β q)) :
    Encloses (jetCauchy a b K L) (fun e => product e K L) := by
  intro e he
  change |product e K L - evalRat (jetCauchy a b K L).poly (N*e)| ≤ _
  rw [represents_unique (hp e he) (cauchy_represents (hf e he) (hg e he))]
  exact jetCauchy_sound a b f g K L ha hb e he

theorem jet_pos_of_rounded_controls {j : EpsJetEnclosure d N} {f : ℝ → ℝ} (hN : 1 ≤ N)
    (h : Encloses j f) (lower : ℕ → ℤ)
    (rounding : ∀ i ∈ range (d+1), (lower i:ℝ)*(d.choose i:ℝ) ≤
      controlNumerator d i (fun k => (j.poly.coeff k:ℝ)))
    (margin : ∀ i ∈ range (d+1), (j.err:ℝ) < lower i) {e : ℝ} (he : InRange N e) : 0 < f e := by
  apply rounded_jet_pos d _ lower (by exact_mod_cast (by omega : 0 < N)) he.1.le he.2 rounding margin
  have hl := (abs_le.mp (h e he)).1
  have hpoly : evalRat j.poly (N*e) = ∑ k ∈ range (d+1), (j.poly.coeff k:ℝ)*(N*e)^k := by
    exact Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le j.degree_le) _
  linarith only [hl,hpoly]

def ordinaryCoeff {ι : Type*} (s : Finset ι) (t : ι → Term) (A B : ℕ) (e : ℝ) (i j : ℕ) :=
  coeff s t A B i j e / ((i.factorial:ℝ)*j.factorial)

theorem sparse_represents {ι : Type*} (s : Finset ι) (t : ι → Term) (A B : ℕ) {e : ℝ} (he : 0 < e) :
    Represents (ordinaryCoeff s t A B e)
      (fun β q => Real.exp (A*β+B*q)*∑ i ∈ s, (t i).value e β q) := by
  intro β q
  let a := ordinaryCoeff s t A B e
  have summ (i : ℕ) : Summable (fun j => a i j*q^j) := by
    simpa [a,ordinaryCoeff,termOfSeries] using (entire_hasSum s t A B he 1 q).summable.prod_factor i
  refine ⟨fun i => ∑' j, a i j*q^j, fun i => (summ i).hasSum, ?_⟩
  apply (entire_hasSum s t A B he β q).prod_fiberwise
  intro i
  simpa [a,ordinaryCoeff,termOfSeries,mul_right_comm] using (summ i).hasSum.mul_right (β^i)

theorem coeff_nonneg_of_jet {ι : Type*} (s : Finset ι) (t : ι → Term) (A B K L : ℕ)
    {j : EpsJetEnclosure d N} {a : ℝ → ℕ → ℕ → ℝ}
    (series : ∀ e, InRange N e → Represents (a e)
      (fun β q => Real.exp (A*β+B*q)*∑ i ∈ s, (t i).value e β q))
    (encl : Encloses j (fun e => a e K L)) (lo : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ evalRat (lowerPoly j) x)
    {e : ℝ} (he : InRange N e) : 0 ≤ coeff s t A B K L e := by
  have h := jet_nonneg_of_lower encl lo he
  rw [represents_unique (series e he) (sparse_represents s t A B he.1)] at h
  simpa using (le_div_iff₀ (by positivity : 0 < (K.factorial:ℝ)*L.factorial)).mp h

def finiteBox (kmin lmin tmin K₀ L₀ : ℕ) (lcut kcut : ℕ → ℕ) (K L : ℕ) : Prop :=
  kmin ≤ K ∧ lmin ≤ L ∧ tmin ≤ K+L ∧ (K < K₀ ∨ L < L₀) ∧
    (K < K₀ → L < lcut K) ∧ (L < L₀ → K < kcut L)

theorem finiteBox_bounded {kmin lmin tmin K₀ L₀ K L : ℕ} {lcut kcut : ℕ → ℕ}
    (h : finiteBox kmin lmin tmin K₀ L₀ lcut kcut K L) :
    K < max K₀ ((range L₀).sup kcut) ∧ L < max L₀ ((range K₀).sup lcut) := by
  obtain ⟨_,_,_,side,hb,hq⟩ := h
  constructor
  · rcases side with hk | hl
    · exact hk.trans_le (le_max_left ..)
    · exact (hq hl).trans_le ((le_sup (f := kcut) (mem_range.mpr hl)).trans (le_max_right ..))
  · rcases side with hk | hl
    · exact (hb hk).trans_le ((le_sup (f := lcut) (mem_range.mpr hk)).trans (le_max_right ..))
    · exact hl.trans_le (le_max_left ..)

theorem partition_coverage (c : ℕ → ℕ → ℝ) (kmin lmin tmin K₀ L₀ : ℕ) (lcut kcut : ℕ → ℕ)
    (vanish : ∀ K L, K < kmin ∨ L < lmin ∨ K+L < tmin → c K L = 0)
    (rectangle : ∀ K ≥ K₀, ∀ L ≥ L₀, 0 ≤ c K L)
    (betaStrip : ∀ K ≥ kmin, K < K₀ → ∀ L ≥ lcut K, 0 ≤ c K L)
    (qStrip : ∀ L ≥ lmin, L < L₀ → ∀ K ≥ kcut L, 0 ≤ c K L)
    (box : ∀ K L, finiteBox kmin lmin tmin K₀ L₀ lcut kcut K L → 0 ≤ c K L) :
    ∀ K L, 0 ≤ c K L := by
  intro K L
  by_cases hv : K < kmin ∨ L < lmin ∨ K+L < tmin
  · rw [vanish K L hv]
  by_cases hr : K₀ ≤ K ∧ L₀ ≤ L
  · exact rectangle K hr.1 L hr.2
  by_cases hb : K < K₀ ∧ lcut K ≤ L
  · exact betaStrip K (by omega) hb.1 L hb.2
  by_cases hq : L < L₀ ∧ kcut L ≤ K
  · exact qStrip L (by omega) hq.1 K hq.2
  apply box; unfold finiteBox; omega

end
end RefinedBMV.AllNCubic.Interior
