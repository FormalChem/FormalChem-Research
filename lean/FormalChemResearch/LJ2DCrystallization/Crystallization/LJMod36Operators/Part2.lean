module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJMod36Operators.Part1

@[expose] public section




/-!
The block system uses coefficients of the raw cardinals. In particular the
origin column is A₀, whose jet is (Q₀, Q₀ D₀). The unit jet coordinates used
by LJMod36Spectral.pairReal have a different origin column.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Complex Filter Set MeasureTheory LJBochnerKernel LJMod36AtomicCert
  LJ2DAnalyticBridgeAndUniqueness LJMod36Spectral
open scoped Topology FourierTransform ComplexConjugate

namespace LJMod36Operators

set_option synthInstance.maxHeartbeats 60000


theorem tSpec_matches (w : TailSpace) (n : Node) :
    Matches (tSpec w) n (atTail w n) := by
  have h (d : Fin 2) :
      scalarJet (tSpec w) n d = ∑' i, (w i:ℂ) * scalarJet (tColumn i) n d := by
    unfold scalarJet
    dsimp only
    split <;> exact (ContinuousLinearMap.apply ℂ ℂ _).map_tsum (tSpec_sum w)
  have hzero (i : TailCoord) (hne : n.val ≠ i.1.val.val) :
      scalarJet (tColumn i) n 0 = 0 ∧ scalarJet (tColumn i) n 1 = 0 := by
    simpa [Matches, tJet, hne] using tColumn_matches i n
  unfold Matches
  rw [h, h]
  by_cases hn : n.val ≥ 25
  · let m : TailNode := ⟨n,hn⟩
    have aux (d : Fin 2) : (∑' i, (w i:ℂ) * scalarJet (tColumn i) n d) =
        ∑ i ∈ ({(m,0),(m,1)} : Finset TailCoord), (w i:ℂ) * scalarJet (tColumn i) n d := by
      apply tsum_eq_sum
      intro i hi
      have hne : n.val ≠ i.1.val.val := by
        intro he
        have he' : m = i.1 := Subtype.ext (Subtype.ext he)
        apply hi
        rcases i with ⟨k,d⟩
        fin_cases d <;> simp [he']
      rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl
      · rw [(hzero i hne).1, mul_zero]
      · rw [(hzero i hne).2, mul_zero]
    rw [aux, aux]
    simp [(tColumn_matches _ n).1, (tColumn_matches _ n).2, tJet,
      atTail, hn, m]
    constructor <;> ring
  · have he (i : TailCoord) : n.val ≠ i.1.val.val := by
      have := i.1.property
      omega
    simp [fun i => (hzero i (he i)).1, fun i => (hzero i (he i)).2, atTail, hn]

theorem repeated_finite (u : FiniteSpace) (i : Fin 10) (d : Fin 2) :
    repeated u (fNode i) d = u (fIndex i d) := by
  have he : ∀ i d j, ((fNode i).val%36 = residue j ∧ d = fKind j) ↔ j = fIndex i d := by
    decide
  simp [repeated, fJet, he]


/-! ## Summing the repeated rows -/
abbrev Residue := ↥mod36Residues
def first (a : Residue) : ℤ := if a.val < 25 then a.val + 36 else a.val
def tailAddress (i : TailCoord) : (Residue × Fin 2) × ℕ :=
  ((⟨i.1.val.val%36, i.1.val.property.2⟩,i.2), ((i.1.val.val-25)/36).toNat)

theorem tailAddress_eq (i : TailCoord) :
    i.1.val.val = first (tailAddress i).1.1 + 36 * ((tailAddress i).2:ℤ) := by
  have := i.1.property
  unfold first tailAddress
  dsimp only
  split <;> omega

theorem tailAddress_inj : Function.Injective tailAddress := by
  intro i j h
  exact Prod.ext (Subtype.ext (Subtype.ext (by rw [tailAddress_eq i, h, ← tailAddress_eq j])))
    (congrArg (fun a => a.1.2) h)

def seriesCap (a : Residue → Fin 2 → ℝ) (r : ℝ) :=
  (∑ b : Residue, (a b 0 + a b 1)) / (1-r)

theorem period_sum_le (a : Residue → Fin 2 → ℝ) (ha : ∀ b d, 0 ≤ a b d) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (g : TailCoord → ℝ)
    (hg : ∀ i, g i ≤ a (tailAddress i).1.1 i.2 * r^(tailAddress i).2)
    (s : Finset TailCoord) : ∑ i ∈ s, g i ≤ seriesCap a r := by
  let f := fun i : (Residue × Fin 2) × ℕ => a i.1.1 i.1.2 * r^i.2
  have h0 (i) : 0 ≤ f i := mul_nonneg (ha _ _) (pow_nonneg hr _)
  have hsum : Summable f := (summable_prod_of_nonneg h0).mpr
    ⟨fun i => (summable_geometric_of_lt_one hr hr').mul_left (a i.1 i.2),
      (hasSum_fintype _).summable⟩
  calc
    _ ≤ ∑ i ∈ s, f (tailAddress i) := Finset.sum_le_sum (fun i _ => hg i)
    _ = ∑ i ∈ s.image tailAddress, f i := (Finset.sum_image tailAddress_inj.injOn).symm
    _ ≤ ∑' i, f i := hsum.sum_le_tsum _ (fun i _ => h0 i)
    _ = _ := by
      rw [hsum.tsum_prod, tsum_fintype, Fintype.sum_prod_type, seriesCap]
      simp only [f, tsum_mul_left, tsum_geometric_of_lt_one hr hr', Fin.sum_univ_two,
        ← Finset.sum_mul, div_eq_mul_inv]

def asTail (g : TailCoord → ℝ) {M : ℝ}
    (h : ∀ s : Finset TailCoord, ∑ i ∈ s, |g i| ≤ M) : TailSpace :=
  ⟨g, memℓp_gen (by simpa using summable_of_sum_le (fun i => abs_nonneg (g i)) h)⟩

theorem asTail_norm (g : TailCoord → ℝ) {M : ℝ}
    (h : ∀ s : Finset TailCoord, ∑ i ∈ s, |g i| ≤ M) : ‖asTail g h‖ ≤ M := by
  rw [tailSpace_norm]
  exact Real.tsum_le_of_sum_le (fun i => abs_nonneg (g i)) h

def eta := Real.pi * (HDamp - hDamp)
theorem eta_pos : 0 < eta := mul_pos Real.pi_pos (by norm_num [HDamp,hDamp])

def repRow (j : Fin 21) (i : TailCoord) :=
  Real.exp (-eta * radius i.1.val) * (fJet j i.1.val i.2 -
    if i.2 = 0 then 0 else eta * fJet j i.1.val 0)

def repCap := (1 + eta) / (Real.exp (36*eta) - 1)

theorem repRow_bound (j : Fin 21) (s : Finset TailCoord) :
    ∑ i ∈ s, |repRow j i| ≤ repCap := by
  let r := Real.exp (-eta * 36)
  have hr : 0 < r := Real.exp_pos _
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (by linarith [eta_pos])
  let a (b : Residue) (d : Fin 2) := if b.val = residue j then
    (if d = fKind j then 1 else 0) + (if d = 1 ∧ fKind j = 0 then eta else 0) else 0
  have ha (b d) : 0 ≤ a b d := by
    unfold a
    have := eta_pos
    split_ifs <;> positivity
  have h (i : TailCoord) : |repRow j i| ≤ a (tailAddress i).1.1 i.2 * r * r^(tailAddress i).2 := by

    by_cases hb : (tailAddress i).1.1.val = residue j
    · have hfirst : 36 ≤ first (tailAddress i).1.1 := by
        have hres : ∀ j, residue j < 25 := by decide
        unfold first
        rw [hb, ite_eq_left (hres j)]
        have := (residue_bounds (residue_mem j)).1
        omega
      have h0 : (36:ℝ) + 36 * ((tailAddress i).2:ℝ) ≤ radius i.1.val := by
        unfold radius
        exact_mod_cast (show (36:ℤ) + 36 * ((tailAddress i).2:ℤ) ≤ i.1.val.val by
          linarith [tailAddress_eq i])
      have he : Real.exp (-eta * radius i.1.val) ≤ r * r^(tailAddress i).2 := by
        unfold r
        rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
        nlinarith [mul_le_mul_of_nonneg_left h0 eta_pos.le]
      rw [repRow, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc, mul_comm (a _ _)]
      refine mul_le_mul he ?_ (abs_nonneg _) (by positivity)
      change i.1.val.val%36 = residue j at hb
      have ht := eta_pos
      rcases (show i.2 = 0 ∨ i.2 = 1 by omega) with hd|hd <;>
        rcases (show fKind j = 0 ∨ fKind j = 1 by omega) with hk|hk <;>
        simp [a, tailAddress, fJet, hb, hd, hk, abs_of_pos ht]
    · have hn : i.1.val.val%36 ≠ residue j := hb
      simp [a, hb, repRow, fJet, hn]
  refine (period_sum_le (fun b d => a b d * r) (fun b d => mul_nonneg (ha b d) hr.le)
    hr.le hr' _ h s).trans ?_
  have he : ∀ b : Residue, (a b 0 * r + a b 1 * r) =
      if b = (⟨residue j,residue_mem j⟩ : Residue) then
        (if fKind j = 0 then (1+eta)*r else r) else 0 := by
    intro b
    rcases (show fKind j = 0 ∨ fKind j = 1 by omega) with hk|hk <;>
      by_cases hb : b.val = residue j <;> simp [a, hk, Subtype.ext_iff, hb]
    ring
  simp only [seriesCap, he, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hr2 : Real.exp (36*eta) = r⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [repCap, hr2, show r⁻¹ - 1 = (1-r)/r by field_simp, div_div_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by linarith)
  split
  · exact le_rfl
  · nlinarith [eta_pos]

def A_op : FiniteSpace →L[ℝ] TailSpace :=
  fExtend (fun j => asTail (repRow j) (repRow_bound j))

theorem fExtend_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : Fin 21 → E)
    {M : ℝ} (h : ∀ i, ‖T i‖ ≤ M) : ‖fExtend T‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg (T 0)).trans (h 0)) fun u => ?_
  rw [fExtend_apply, finiteSpace_norm, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (h _) (abs_nonneg _)

theorem A_op_norm : ‖A_op‖ ≤ repCap := fExtend_norm _ fun _ => asTail_norm _ _

theorem A_op_apply (u : FiniteSpace) (i : TailCoord) :
    A_op u i = Real.exp (-eta * radius i.1.val) * (repeated u i.1.val i.2 -
      if i.2 = 0 then 0 else eta * repeated u i.1.val 0) := by
  simp only [A_op, fExtend_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul]
  change ∑ j, u j * repRow j i = _
  unfold repRow repeated
  split
  · simp only [sub_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring


/-! ## The transformed wave envelope -/
def shift (k v X : ℝ) := v^2 + (4/3 - 2*k*v)*X
def rate (k v X : ℝ) := Real.pi * (k*X-v)
def Xmin := Xwave hDamp (5/6)
def speed (k v X : ℝ) := Real.pi * √(shift k v X)

theorem Xwave_pos {k : ℝ} (hk : 0 < k) (t : ℝ) : 0 < Xwave k t :=
  div_pos (by norm_num) (waveDen_pos hk t)

theorem lambda_norm {k : ℝ} (hk : 0 < k) (t : ℝ) :
    ‖lambda k t‖ = √(Xwave k t) := by
  have hd := waveDen_pos hk t
  have hb := bGeom_pos
  rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm]
  congr 1
  rw [lambda, Complex.normSq_div, Complex.normSq_ofReal, Complex.normSq_apply]
  simp only [add_re, add_im, I_mul_re, I_mul_im, ofReal_im, ofReal_re, neg_zero,
    add_zero, zero_add, ← sq, mul_pow, bGeom_sq, Xwave]
  unfold waveDen at *
  field_simp

theorem zeta_norm {k : ℝ} (hk : 0 < k) (v t : ℝ) :
    ‖I * Real.pi * zeta k v t‖ = speed k v (Xwave k t) := by
  rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, speed]
  congr 1
  rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm]
  congr 1
  have hx : (k^2+t^2)*Xwave k t = 4/3 := by
    have hd := waveDen_pos hk t
    exact mul_div_cancel₀ _ hd.ne'
  simp [zeta, Complex.normSq_apply, shift]
  linear_combination Xwave k t * hx

theorem transformed_norm {k : ℝ} (hk : 0 < k) (v t s : ℝ) :
    ‖transformedWave k v t s‖ =
      √(Xwave k t) * Real.exp (-rate k v (Xwave k t)*s) := by
  rw [transformedWave, norm_mul, lambda_norm hk, Complex.norm_exp]
  congr 2
  simp [zeta, rate]

theorem Xwave_anti {k : ℝ} (hk : 0 < k) {t u : ℝ} (htu : |t| ≤ u) :
    Xwave k u ≤ Xwave k t := by
  apply div_le_div_of_nonneg_left (by norm_num) (waveDen_pos hk _)
  unfold waveDen
  nlinarith [abs_le.mp htu |>.1, abs_le.mp htu |>.2]

theorem Xmin_bound : 3/2 < Real.pi*hDamp*Xmin := by
  norm_num [hDamp,Xmin,Xwave,waveDen]
  linarith [Real.pi_gt_three]

theorem rate_pos {k : ℝ} (hk : k = HDamp ∨ k = hDamp) {t : ℝ} (ht : |t| ≤ 5/6) :
    0 < rate k hDamp (Xwave k t) := by
  have hp : 0 < k := by rcases hk with rfl|rfl; exact HDamp_pos; exact hDamp_pos
  apply mul_pos Real.pi_pos
  apply sub_pos.mpr
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (Xwave_anti hp ht) hp.le)
  rcases hk with rfl|rfl <;> norm_num [Xwave, waveDen, HDamp, hDamp]

theorem affine_exp {x y a b : ℝ} (hx : 0 < x) (hy : x ≤ y) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : a+b*y ≤ (a+b*x) * Real.exp ((y-x)/x) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hy ha]

theorem sqrt_affine_exp {x y a b : ℝ} (hx : 0 < x) (hy : x ≤ y) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : √(a+b*y) ≤ √(a+b*x) * Real.exp ((y-x)/x/2) := by
  refine (Real.sqrt_le_sqrt (affine_exp hx hy ha hb)).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.exp_half]

def psi (k v a b s X : ℝ) :=
  (a + b * speed k v X) * √X * Real.exp (-rate k v X * s)

theorem psi_monotone {v a b s : ℝ} (hv : v = HDamp ∨ v = hDamp)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 1 ≤ s) :
    AntitoneOn (psi hDamp v a b s) (Ici Xmin) := by
  intro x hx y _ hy
  have hx0 := (Xwave_pos hDamp_pos (5/6)).trans_le (mem_Ici.mp hx)
  have hc : 0 ≤ 4/3 - 2*hDamp*v := by rcases hv with rfl|rfl <;> norm_num [HDamp,hDamp]
  let u := (y-x)/x/2
  have hu : 0 ≤ u := by unfold u; exact div_nonneg (div_nonneg (sub_nonneg.mpr hy) hx0.le) (by norm_num)
  have he : √y ≤ √x * Real.exp u := by
    simpa [u] using sqrt_affine_exp hx0 hy (le_refl (0:ℝ)) (zero_le_one : (0:ℝ) ≤ 1)
  have hd : speed hDamp v y ≤ speed hDamp v x * Real.exp u := by
    unfold speed shift
    rw [mul_assoc Real.pi]
    exact mul_le_mul_of_nonneg_left (sqrt_affine_exp hx0 hy (sq_nonneg _) hc) Real.pi_pos.le
  have hg : a + b * speed hDamp v y ≤ (a + b * speed hDamp v x) * Real.exp u := by
    rw [add_mul, mul_assoc b]
    exact add_le_add (le_mul_of_one_le_right ha (Real.one_le_exp_iff.mpr hu))
      (mul_le_mul_of_nonneg_left hd hb)
  have hx1 : 1 ≤ Real.pi*hDamp*s*x := by
    have hp : 0 < Real.pi*hDamp := mul_pos Real.pi_pos hDamp_pos
    calc
      _ ≤ Real.pi*hDamp*Xmin := by linarith [Xmin_bound]
      _ ≤ Real.pi*hDamp*x := mul_le_mul_of_nonneg_left hx hp.le
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hp.le hs) hx0.le]
  have hf : u + u + -rate hDamp v y * s ≤ -rate hDamp v x * s := by
    have hm : (y-x)/x ≤ Real.pi*hDamp*s*(y-x) := by
      rw [div_le_iff₀ hx0]
      nlinarith [mul_le_mul_of_nonneg_right hx1 (sub_nonneg.mpr hy)]
    unfold u rate
    linarith
  have hpos : 0 ≤ speed hDamp v x := by unfold speed; positivity
  unfold psi
  calc
    _ ≤ (a+b*speed hDamp v x)*Real.exp u * (√x*Real.exp u) *
        Real.exp (-rate hDamp v y*s) := by gcongr
    _ = (a+b*speed hDamp v x)*√x * Real.exp (u+u + -rate hDamp v y*s) := by
      rw [Real.exp_add, Real.exp_add]
      ring
    _ ≤ _ := by gcongr

def envelope (k v : ℝ) (a : ℤ) (s : ℝ) (d : Fin 2) (t : ℝ) :=
  psi k v (if d = 0 then 1 else |D a|) (if d = 0 then 0 else 1) s (Xwave k t) / Q a

theorem envelope_nonneg (k v : ℝ) (a : ℤ) (ha : a ∈ mod36Residues) (s : ℝ)
    (d : Fin 2) (t : ℝ) : 0 ≤ envelope k v a s d t := by
  apply div_nonneg _ (Q_pos ha).le
  unfold psi speed
  split <;> positivity

theorem rowWave_bound (k v : ℝ) (hk : 0 < k) (n : Node) (d : Fin 2) (t : Spectrum) :
    ‖rowWave k v hk n d t‖ ≤ envelope k v (n.val%36) (radius n) d t.val := by
  simp only [rowWave, ContinuousMap.smul_apply, smul_eq_mul, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (theta_pos n)]
  rw [envelope, div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (theta_pos n).le)
  split
  · rw [transformedFunction_apply, transformed_norm hk]
    simp [psi]
  · simp only [ContinuousMap.sub_apply, ContinuousMap.mul_apply, ContinuousMap.smul_apply,
      smul_eq_mul, transformedFunction_apply]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, transformed_norm hk]
    change _ * ‖I * Real.pi * zeta k v t.val‖ + _ ≤ _
    rw [zeta_norm hk]
    unfold psi drift
    exact le_of_eq (by ring)

theorem rowWave_band (v : ℝ) (hv : v = HDamp ∨ v = hDamp) (n : Node) (d : Fin 2)
    (t : Spectrum) {u : ℝ} (hu : u ≤ 5/6) (ht : |t.val| ≤ u) :
    ‖rowWave hDamp v hDamp_pos n d t‖ ≤ envelope hDamp v (n.val%36) (radius n) d u := by
  refine (rowWave_bound _ _ _ _ _ _).trans ?_
  apply div_le_div_of_nonneg_right _ (theta_pos n).le
  have h₁ : Xwave hDamp u ∈ Ici Xmin := Xwave_anti hDamp_pos
    (by rw [abs_of_nonneg ((abs_nonneg _).trans ht)]; exact hu)
  have h₂ := Xwave_anti hDamp_pos ht
  exact psi_monotone hv (by split <;> positivity) (by split <;> positivity)
    (radius_one n) h₁ ((mem_Ici.mp h₁).trans h₂) h₂

def tailEnvelope (k t : ℝ) :=
  seriesCap (fun a d => envelope k hDamp a (first a) d t)
    (Real.exp (-rate k hDamp (Xwave k t)*36))

theorem tailEnvelope_sum (k : ℝ) (hk : k = HDamp ∨ k = hDamp)
    {t : ℝ} (ht : |t| ≤ 5/6) (s : Finset TailCoord) :
    (∑ i ∈ s, envelope k hDamp (i.1.val.val%36) (radius i.1.val) i.2 t) ≤
      tailEnvelope k t := by
  refine period_sum_le _ (fun a d => envelope_nonneg _ _ _ a.property _ d _)
    (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by nlinarith [rate_pos hk ht])) _ ?_ s
  intro i
  have he : radius i.1.val = (first (tailAddress i).1.1:ℝ) + 36 * ((tailAddress i).2:ℝ) := by
    unfold radius
    exact_mod_cast tailAddress_eq i
  unfold envelope psi
  rw [he, ← Real.exp_nat_mul, mul_add, Real.exp_add]
  change _ ≤ _ * Real.exp _
  simp only [tailAddress]
  exact le_of_eq (by ring_nf)

def finiteEnvelope (t : ℝ) :=
  ∑ j : Fin 21, if j = 0 then 0 else
    envelope hDamp HDamp ((fNode (fSlot j)).val%36) (radius (fNode (fSlot j))) (fKind j) t

def fRows (k : ℝ) (hk : 0 < k) (j : Fin 21) : Waves :=
  if j = 0 then 0 else rowWave k HDamp hk (fNode (fSlot j)) (fKind j)

theorem finiteEnvelope_sum (t : Spectrum) {u : ℝ} (hu : u ≤ 5/6) (ht : |t.val| ≤ u) :
    (∑ j : Fin 21, ‖fRows hDamp hDamp_pos j t‖) ≤ finiteEnvelope u := by
  apply Finset.sum_le_sum
  intro j _
  unfold fRows
  split
  · simp
  · exact rowWave_band _ (Or.inl rfl) _ _ t hu ht


/-! ## Discrete frequency bounds for the Paley-Wiener integrals -/
def band (j : ℕ) : ℝ := j / 18
def cut (l : Fin 31) (j : ℕ) := min |freq l| (band j)
def mass (l : Fin 31) (d : Fin 2) (j : ℕ) :=
  if d = 0 then Real.pi^2 * ((|freq l| - cut l j)^2 - (|freq l| - cut l (j+1))^2) / 2
  else Real.pi * (cut l (j+1) - cut l j)
def bandCap (d : Fin 2) (M : ℝ → ℝ) :=
  ∑ l : Fin 31, coeffAbs l * ∑ j ∈ Finset.range 15, mass l d j * M (band (j+1))
def atomCap (a : Fin 31 → ℂ) (M : ℝ → ℝ) := ∑ l, ‖a l‖ * M |freq l|

def Dominates (f : Waves) (M : ℝ → ℝ) :=
  ∀ (t : Spectrum) (u : ℝ), u ≤ 5/6 → |t.val| ≤ u → ‖f t‖ ≤ M u

lemma cut_start (l : Fin 31) : cut l 0 = 0 := by
  simp [cut, band]

lemma cut_end (l : Fin 31) : cut l 15 = |freq l| := by
  apply min_eq_left
  have := freq_mem l
  norm_num [band, abs_le]
  exact this

lemma cut_mono (l : Fin 31) (j : ℕ) : cut l j ≤ cut l (j+1) := by
  unfold cut band
  gcongr
  omega

lemma integral_band (l : Fin 31) (d : Fin 2) (f : ℝ → ℂ) (hf : Continuous f)
    (M : ℝ → ℝ)
    (h : ∀ t ∈ Icc 0 |freq l|, ∀ u : ℝ, u ≤ 5/6 → t ≤ u →
      ‖f t‖ ≤ (if d = 0 then Real.pi^2*(|freq l|-t) else Real.pi) * M u) :
    ‖∫ t in (0:ℝ)..|freq l|, f t‖ ≤
      ∑ j ∈ Finset.range 15, mass l d j * M (band (j+1)) := by
  have he := intervalIntegral.sum_integral_adjacent_intervals (n := 15) (a := cut l)
    (fun j _ => hf.intervalIntegrable (μ := volume) (cut l j) (cut l (j+1)))
  rw [cut_start, cut_end] at he
  rw [← he]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hj' : (j:ℝ)+1 ≤ 15 := by exact_mod_cast Finset.mem_range.mp hj
  have ht : band (j+1) ≤ 5/6 := by unfold band; push_cast; linarith
  let b := band (j+1)
  calc
    _ ≤ ∫ t in cut l j..cut l (j+1),
        (if d = 0 then Real.pi^2*(|freq l|-t) else Real.pi)*M b := by
      apply intervalIntegral.norm_integral_le_of_norm_le (cut_mono l j)
      · refine ae_of_all _ fun t ht' => h t ⟨?_, ht'.2.trans (min_le_left _ _)⟩ b ht
          (ht'.2.trans (min_le_right _ _))
        exact le_trans (by unfold cut band; positivity) ht'.1.le
      · exact (show Continuous (fun t : ℝ =>
          (if d = 0 then Real.pi^2*(|freq l|-t) else Real.pi)*M b) by
          split <;> fun_prop).intervalIntegrable _ _
    _ = _ := by
      rw [intervalIntegral.integral_mul_const, mass]
      split
      · rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub (f := fun _ : ℝ => |freq l|) (g := fun x : ℝ => x) intervalIntegrable_const
            (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
        simp only [smul_eq_mul, b]
        ring
      · rw [intervalIntegral.integral_const]
        simp only [smul_eq_mul, b]
        ring

lemma integral_band_signed (l : Fin 31) (d : Fin 2) (f : ℝ → ℂ) (hf : Continuous f)
    (M : ℝ → ℝ)
    (h : ∀ t ∈ uIcc 0 (freq l), ∀ u : ℝ, u ≤ 5/6 → |t| ≤ u →
      ‖f t‖ ≤ (if d = 0 then Real.pi^2*|freq l-t| else Real.pi) * M u) :
    ‖∫ t in (0:ℝ)..freq l, f t‖ ≤
      ∑ j ∈ Finset.range 15, mass l d j * M (band (j+1)) := by
  rcases le_total 0 (freq l) with h0|h0
  · rw [← abs_of_nonneg h0] -- only the endpoint
    refine integral_band l d f hf M ?_
    intro t ht u hu htu
    rw [abs_of_nonneg h0] at ht
    simpa only [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr ht.2)] using
      h t (by rwa [uIcc_of_le h0]) u hu (by rwa [abs_of_nonneg ht.1])
  · have he : (∫ t in (0:ℝ)..|freq l|, f (-t)) = -(∫ t in (0:ℝ)..freq l, f t) := by
      rw [intervalIntegral.integral_comp_neg, abs_of_nonpos h0, neg_neg, neg_zero,
        intervalIntegral.integral_symm]
    rw [← norm_neg, ← he]
    refine integral_band l d _ (hf.comp continuous_neg) M ?_
    intro t ht u hu htu
    rw [abs_of_nonpos h0] at ht
    have he' : freq l ≤ -t := by linarith [ht.2]
    have he'' : |freq l - -t| = |freq l| - t := by
      rw [abs_of_nonpos (sub_nonpos.mpr he'), abs_of_nonpos h0]; ring
    simpa only [he'', Function.comp_apply] using h (-t) (by rw [uIcc_of_ge h0]; exact ⟨he',neg_nonpos.mpr ht.1⟩)
      u hu (by rwa [abs_neg, abs_of_nonneg ht.1])

theorem tColumn_bound (i : TailCoord) (f : Waves) (M : ℝ → ℝ) (h : Dominates f M) :
    ‖tColumn i f‖ ≤ bandCap i.2 M := by
  have h' (l : Fin 31) (t : ℝ) (ht : t ∈ uIcc 0 (freq l)) (u : ℝ) (hu : u ≤ 5/6)
      (htu : |t| ≤ u) : ‖LJMod36Spectral.extend f t‖ ≤ M u := by
    rw [extend_on _ _ (interval_frequency_subset l ht)]
    exact h _ _ hu htu
  unfold tColumn bandCap
  split
  next hd =>
    rw [spectralCCLM_apply, spectralC]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [norm_mul, norm_mul, norm_exp_phase, mul_one, ← intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left
      (integral_band_signed l i.2 _ (by have := continuous_extend f; fun_prop) M ?_)
      (norm_nonneg _)
    intro t ht u hu htu
    rw [ite_eq_left hd, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, norm_mul, norm_mul, norm_exp_neg_phase, mul_one, ← ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (h' l t ht u hu htu) (by positivity)
  next hd =>
    rw [spectralDCLM_apply, spectralD]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [norm_mul, norm_mul, norm_exp_phase, mul_one, ← intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left
      (integral_band_signed l i.2 _ (by have := continuous_extend f; fun_prop) M ?_)
      (norm_nonneg _)
    intro t ht u hu htu
    rw [ite_eq_right hd, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_mul, norm_exp_neg_phase, one_mul]
    exact mul_le_mul_of_nonneg_left (h' l t ht u hu htu) Real.pi_pos.le

theorem atom_bound (a : Fin 31 → ℂ) (f : Waves) (M : ℝ → ℝ)
    (h : ∀ t : Spectrum, ‖f t‖ ≤ M |t.val|) :
    ‖atomSpectral a f‖ ≤ atomCap a M := by
  rw [atomSpectral_apply, atomCap]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h ⟨_, freq_mem l⟩) (norm_nonneg _)

theorem spectralP_eq_atom : spectralPCLM = atomSpectral fourierCoeff := by
  ext f
  rw [spectralPCLM_apply, spectralP, atomSpectral_apply]

def finiteCap (M : ℝ → ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 21 => atomCap (fWaves j) M)

def tailCap (M : ℝ → ℝ) := max (bandCap 0 M) (bandCap 1 M)

theorem fSpec_bound (u : FiniteSpace) (f : Waves) (M : ℝ → ℝ)
    (h : ∀ t : Spectrum, ‖f t‖ ≤ M |t.val|) : ‖fSpec u f‖ ≤ finiteCap M * ‖u‖ := by
  rw [fSpec_apply, sum_apply, finiteSpace_norm, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right ((atom_bound (fWaves j) f M h).trans
    (Finset.le_sup' (fun j => atomCap (fWaves j) M) (Finset.mem_univ j))) (abs_nonneg _)

theorem tSpec_bound (w : TailSpace) (f : Waves) (M : ℝ → ℝ) (h : Dominates f M) :
    ‖tSpec w f‖ ≤ tailCap M * ‖w‖ := by
  have hs : Summable (fun i => (w i:ℂ) * tColumn i f) :=
    (tSpec_sum w).mapL (ContinuousLinearMap.apply ℂ ℂ f)
  have he : tSpec w f = ∑' i, (w i:ℂ) * tColumn i f :=
    (ContinuousLinearMap.apply ℂ ℂ f).map_tsum (tSpec_sum w)
  rw [he, tailSpace_norm, ← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm hs.norm).trans
    (hs.norm.tsum_le_tsum (fun i => ?_) ((tailSpace_summable w).mul_left (tailCap M)))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  refine mul_le_mul_of_nonneg_right ((tColumn_bound i f M h).trans ?_) (abs_nonneg _)
  rcases (show i.2 = 0 ∨ i.2 = 1 by omega) with h₀|h₀
  · rw [h₀]; exact le_max_left _ _
  · rw [h₀]; exact le_max_right _ _

theorem signed_sum {ι : Type} (s : Finset ι) (f : ι → Waves) (S : SpectralMap) :
    ∃ g : Waves, (∀ t : Spectrum, ‖g t‖ ≤ ∑ i ∈ s, ‖f i t‖) ∧
      (∑ i ∈ s, |-(S (f i)).re|) ≤ ‖S g‖ := by
  let z (i : ι) : ℂ := if 0 ≤ (S (f i)).re then 1 else -1
  refine ⟨∑ i ∈ s, z i • f i, ?_, ?_⟩
  · intro t
    rw [ContinuousMap.sum_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simp only [ContinuousMap.smul_apply, norm_smul, z]
    split <;> simp
  · refine le_trans ?_ (Complex.re_le_norm _)
    rw [map_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [map_smul, smul_eq_mul, abs_neg]
    unfold z
    split
    next h => simp [abs_of_nonneg h]
    next h => simp [abs_of_neg (lt_of_not_ge h)]

def C_cap := finiteCap (tailEnvelope HDamp)
def D_cap := tailCap (tailEnvelope hDamp)
def B_cap := tailCap finiteEnvelope
def K_cap := atomCap fourierCoeff (tailEnvelope hDamp)

def tRows (k : ℝ) (hk : 0 < k) (i : TailCoord) := rowWave k hDamp hk i.1.val i.2

theorem fRows_bound (w : TailSpace) :
    (∑ j, |-(tSpec w (fRows hDamp hDamp_pos j)).re|) ≤ B_cap * ‖w‖ := by
  obtain ⟨g,hg,h⟩ := signed_sum Finset.univ (fRows hDamp hDamp_pos) (tSpec w)
  exact h.trans (tSpec_bound w g _ fun t _ hu ht => (hg t).trans (finiteEnvelope_sum t hu ht))

theorem tRows_bound {k : ℝ} (hk : 0 < k) (h : k = HDamp ∨ k = hDamp)
    (s : Finset TailCoord) (t : Spectrum) :
    ∑ i ∈ s, ‖tRows k hk i t‖ ≤ tailEnvelope k |t.val| := by
  have ht : |t.val| ≤ 5/6 := abs_le.mpr t.property
  have he : Xwave k t.val = Xwave k |t.val| := by simp [Xwave,waveDen]
  refine le_trans (Finset.sum_le_sum fun i _ => rowWave_bound k hDamp hk i.1.val i.2 t) ?_
  simpa only [envelope, ← he] using tailEnvelope_sum k h (t := |t.val|) (by rwa [abs_abs]) s

theorem C_bound (u : FiniteSpace) (s : Finset TailCoord) :
    ∑ i ∈ s, |-(fSpec u (tRows HDamp HDamp_pos i)).re| ≤ C_cap * ‖u‖ := by
  obtain ⟨g,hg,h⟩ := signed_sum s (tRows HDamp HDamp_pos) (fSpec u)
  exact h.trans (fSpec_bound u g _ fun t =>
    (hg t).trans (tRows_bound HDamp_pos (Or.inl rfl) s t))

theorem D_bound (w : TailSpace) (s : Finset TailCoord) :
    ∑ i ∈ s, |-(tSpec w (tRows hDamp hDamp_pos i)).re| ≤ D_cap * ‖w‖ := by
  obtain ⟨g,hg,h⟩ := signed_sum s (tRows hDamp hDamp_pos) (tSpec w)
  refine h.trans (tSpec_bound w g _ fun t u hu ht => (hg t).trans ?_)
  refine le_trans (Finset.sum_le_sum fun i _ =>
    rowWave_band _ (Or.inr rfl) i.1.val i.2 t hu ht) ?_
  exact tailEnvelope_sum _ (Or.inr rfl) (by rwa [abs_of_nonneg ((abs_nonneg _).trans ht)]) s

theorem K_bound (s : Finset TailCoord) :
    ∑ i ∈ s, |-(spectralPCLM (tRows hDamp hDamp_pos i)).re| ≤ K_cap := by
  obtain ⟨g,hg,h⟩ := signed_sum s (tRows hDamp hDamp_pos) spectralPCLM
  rw [spectralP_eq_atom] at h ⊢
  exact h.trans (atom_bound _ g _ fun t =>
    (hg t).trans (tRows_bound hDamp_pos (Or.inr rfl) s t))

def K_TV : TailSpace :=
  asTail (fun i => -(spectralPCLM (tRows hDamp hDamp_pos i)).re) K_bound

theorem K_TV_norm : ‖K_TV‖ ≤ K_cap := asTail_norm _ K_bound


/-! ## Block maps -/
def evalRow (g : Waves) : SpectralMap →L[ℝ] ℝ :=
  (-Complex.reCLM).comp ((ContinuousLinearMap.apply ℂ ℂ g).restrictScalars ℝ)

def finiteMap (k : ℝ) (hk : 0 < k) : SpectralMap →L[ℝ] FiniteSpace :=
  (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin 21 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j => evalRow (fRows k hk j)))

theorem finiteMap_zero (k : ℝ) (hk : 0 < k) (S : SpectralMap) : finiteMap k hk S 0 = 0 := by
  change -(S (fRows k hk 0)).re = 0
  simp [fRows]

theorem finiteMap_row (k : ℝ) (hk : 0 < k) (S : SpectralMap) (i : Fin 10) (d : Fin 2) :
    finiteMap k hk S (fIndex i d) = transfer S k HDamp hk (fNode i) d := by
  change -(S (fRows k hk (fIndex i d))).re = _
  obtain ⟨h₁,h₂,h₃,_⟩ := index_data i d
  rw [fRows, ite_eq_right h₁, h₂, h₃, transfer_eq]

def origin (c : ℝ) : FiniteSpace := WithLp.toLp 1 (fun j => if j = 0 then c else 0)

def removeOrigin : FiniteSpace →L[ℝ] FiniteSpace :=
  1 - (PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin 21 => ℝ) 0).smulRight (origin 1)

theorem removeOrigin_apply (u : FiniteSpace) : removeOrigin u = u - origin (u 0) := by
  change u - u 0 • origin 1 = _
  congr 1
  ext j
  simp [origin]

theorem removeOrigin_origin (c : ℝ) : removeOrigin (origin c) = 0 := by
  rw [removeOrigin_apply, show origin c 0 = c by rfl, sub_self]

def R_op := (finiteMap HDamp HDamp_pos).comp (fSpec.comp removeOrigin)
def B_op := (finiteMap hDamp hDamp_pos).comp tSpec
def R0 (c : ℝ) := finiteMap HDamp HDamp_pos (fSpec (origin C0Val)) +
  c • finiteMap hDamp hDamp_pos spectralPCLM

theorem R_op_origin (c : ℝ) : R_op (origin c) = 0 := by
  simp [R_op, removeOrigin_origin]

theorem R_op_zero (u : FiniteSpace) : R_op u 0 = 0 := finiteMap_zero _ _ _
theorem B_op_zero (w : TailSpace) : B_op w 0 = 0 := finiteMap_zero _ _ _

theorem B_op_norm : ‖B_op‖ ≤ B_cap := by
  have h : 0 ≤ B_cap := by
    let i : TailCoord := (⟨⟨25, by decide, by decide⟩, by decide⟩,0)
    have hi : Dominates 0 finiteEnvelope := by
      intro t u hu ht
      exact (show ‖(0:Waves) t‖ ≤ ∑ j, ‖fRows hDamp hDamp_pos j t‖ by
        simp; positivity).trans (finiteEnvelope_sum t hu ht)
    exact (norm_nonneg _).trans ((tColumn_bound i _ _ hi).trans (le_max_left _ _))
  refine ContinuousLinearMap.opNorm_le_bound _ h fun w => ?_
  rw [finiteSpace_norm]
  exact fRows_bound w

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def tailMap (L : TailCoord → E →L[ℝ] ℝ) {M : ℝ}
    (h : ∀ (u : E) (s : Finset TailCoord), (∑ i ∈ s, |L i u|) ≤ M * ‖u‖) :
    E →L[ℝ] TailSpace :=
  LinearMap.mkContinuous
    { toFun := fun u => asTail (fun i => L i u) (h u)
      map_add' := by
        intro u v
        apply lp.ext
        funext i
        exact map_add (L i) u v
      map_smul' := by
        intro r u
        apply lp.ext
        funext i
        exact map_smul (L i) r u }
    M (fun u => asTail_norm _ (h u))

theorem tailMap_norm [Nontrivial E] (L : TailCoord → E →L[ℝ] ℝ) {M : ℝ}
    (h : ∀ (u : E) (s : Finset TailCoord), (∑ i ∈ s, |L i u|) ≤ M * ‖u‖) :
    ‖tailMap L h‖ ≤ M := by
  obtain ⟨u,hu⟩ := exists_ne (0:E)
  have he := (norm_nonneg _).trans (asTail_norm _ (h u))
  exact ContinuousLinearMap.opNorm_le_bound _ (nonneg_of_mul_nonneg_left he
    (norm_pos_iff.mpr hu)) fun v => asTail_norm _ (h v)
end

def C_op : FiniteSpace →L[ℝ] TailSpace :=
  tailMap (fun i => (evalRow (tRows HDamp HDamp_pos i)).comp fSpec) C_bound

def D_op : TailSpace →L[ℝ] TailSpace :=
  tailMap (fun i => (evalRow (tRows hDamp hDamp_pos i)).comp tSpec) D_bound

theorem C_op_norm : ‖C_op‖ ≤ C_cap := tailMap_norm (fun i => (evalRow (tRows HDamp HDamp_pos i)).comp fSpec) C_bound

theorem D_op_norm : ‖D_op‖ ≤ D_cap := by
  let i : TailCoord := (⟨⟨25, by decide, by decide⟩, by decide⟩,0)
  have : Nonempty TailCoord := ⟨i⟩
  have : Nontrivial TailSpace := by
    have h : (lp.single (E := fun _ : TailCoord => ℝ) 1 i 1 : TailSpace) ≠ 0 := by
      intro he
      have hh := congrArg (fun w : TailSpace => w i) he
      simp at hh
    exact ⟨_, _, h⟩
  exact tailMap_norm _ D_bound

theorem C_op_apply (u : FiniteSpace) (i : TailCoord) :
    C_op u i = transfer (fSpec u) HDamp hDamp HDamp_pos i.1.val i.2 :=
  (transfer_eq (fSpec u) HDamp hDamp HDamp_pos i.1.val i.2).symm

theorem D_op_apply (w : TailSpace) (i : TailCoord) :
    D_op w i = transfer (tSpec w) hDamp hDamp hDamp_pos i.1.val i.2 :=
  (transfer_eq (tSpec w) hDamp hDamp hDamp_pos i.1.val i.2).symm

theorem K_TV_apply (i : TailCoord) :
    K_TV i = transfer spectralPCLM hDamp hDamp hDamp_pos i.1.val i.2 :=
  (transfer_eq spectralPCLM hDamp hDamp hDamp_pos i.1.val i.2).symm


/-! ## A single positive density for both physical targets -/
def decay := cScale - Real.pi*hDamp
theorem decay_pos : 0 < decay := by
  have hb : bGeom < 1 := by nlinarith [bGeom_sq, bGeom_pos]
  rw [decay, sub_pos, cScale, lt_div_iff₀ bGeom_pos]
  nlinarith [mul_lt_mul_of_pos_left hb (mul_pos Real.pi_pos hDamp_pos),
    mul_lt_mul_of_pos_left (show hDamp < 1 by norm_num [hDamp]) Real.pi_pos]

def physicalCap (p q s : ℝ) := (|p| + |q|) * weightedMoment hDamp 7 s

end LJMod36Operators
end
