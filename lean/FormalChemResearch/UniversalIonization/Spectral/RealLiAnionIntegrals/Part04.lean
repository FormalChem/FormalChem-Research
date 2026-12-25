module

public import FormalChemResearch.UniversalIonization.Spectral.RealLiAnionIntegrals.Part03

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Set Filter Universal
open scoped InnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 1000000
namespace RealLiAnionIntegrals
open RealLiAnionCert
open SecondPeriod.SlaterTrials (triangular)
open HydrogenAngular (Sphere surface)
open scoped ENNReal Pointwise
private theorem angular_orthog (l : Fin 3) (v u : Space) (hu : ‖u‖ = 1) :
    ∑ a, angularD l v u a * u a = 0 := by
  simp only [angularD, mul_assoc, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
    inner_sum,real_inner_self_eq_norm_sq,hu,one_pow,mul_one,sub_self,mul_zero]

private theorem angular_inner (l m : Fin 3) (v w u : Space) (hu : ‖u‖ = 1) :
    ∑ a, angularD l v u a * angularD m w u a = tangentPair l m v w u := by
  have aux (a : Fin 3) : angularD l v u a * angularD m w u a =
      polyDeriv l ⟪v,u⟫_ℝ * polyDeriv m ⟪w,u⟫_ℝ * ((v a*w a - ⟪v,u⟫_ℝ * (u a*w a)) -
        ⟪w,u⟫_ℝ * (v a*u a) + ⟪v,u⟫_ℝ * ⟪w,u⟫_ℝ * (u a*u a)) := by
    unfold angularD
    ring
  simp_rw [aux]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,inner_sum,inner_sum,inner_sum,inner_sum,
    real_inner_self_eq_norm_sq,hu]
  unfold tangentPair
  rw [real_inner_comm u w]
  ring

private theorem grad_product_ray (l m : Fin 3) (i : Index l) (j : Index m)
    {v w u : Space} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 < r) :
    r^2 * (∑ a, (factorOrbital l i v).df a (r • u) * (factorOrbital m j w).df a (r • u)) =
      radialPrimitive (code l i%11 + code m j%11) (zeta (code l i)+zeta (code m j)) r *
        (tangentPair l m v w u +
          radialD (code l i%11) (zeta (code l i)) r * radialD (code m j%11) (zeta (code m j)) r *
            (legendre l.val ⟪v,u⟫_ℝ * legendre m.val ⟪w,u⟫_ℝ)) := by
  let A := legendre l.val ⟪v,u⟫_ℝ * radialD (code l i%11) (zeta (code l i)) r
  let B := legendre m.val ⟪w,u⟫_ℝ * radialD (code m j%11) (zeta (code m j)) r
  have aux (a : Fin 3) :
      (angularD l v u a + A * u a)*(angularD m w u a + B * u a) =
        angularD l v u a * angularD m w u a + A * (angularD m w u a * u a) +
          B * (angularD l v u a * u a) + A * B * (u a * u a) := by ring
  unfold A B at aux
  simp_rw [factor_deriv_ray l i hv hu _ hr, factor_deriv_ray m j hw hu _ hr,
    mul_mul_mul_comm (_ / r) (_ + _) (_ / r) (_ + _),aux]
  rw [← Finset.mul_sum, Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,angular_inner _ _ _ _ _ hu,
    angular_orthog _ _ _ hu,angular_orthog _ _ _ hu,inner_sum,real_inner_self_eq_norm_sq,hu,
    ← radialPrimitive_mul]
  field_simp
  ring

private theorem sphere_integrable {f : Space → ℝ} (hf : Continuous f) :
    Integrable f sphereLaw := by
  simpa [hpsSphere] using hpsSphere_integrable hf 0 1

def degree (l : Fin 3) := (l.val:ℝ)*(l.val+1)
def angularGram (l m : Fin 3) (v w : Space) :=
  if l = m then 1 / (2*(l.val:ℝ)+1) * legendre l.val ⟪v,w⟫_ℝ else 0

def kineticPair (l m : Fin 3) (i : Index l) (j : Index m) (v w x : Space) :=
  ∑ a, (factorOrbital l i v).df a x * (factorOrbital m j w).df a x

private theorem kineticPair_integrable (l m : Fin 3) (i : Index l) (j : Index m)
    {v w : Space} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    Integrable (kineticPair l m i j v w) := by
  have h (a : Fin 3) {r : Fin 3} (p : Index r) {z : Space} (hz : ‖z‖ = 1) :
      MemLp ((factorOrbital r p z).df a) 2 := by
    simpa [Function.comp_def] using! Complex.reCLM.comp_memLp' ((factor_regular r p hz).2.1 a)
  exact integrable_finsetSum _ fun a _ => (h a i hv).integrable_mul (h a j hw)

theorem kineticPair_ray (l m : Fin 3) (i : Index l) (j : Index m)
    {v w : Space} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) {r : ℝ} (hr : 0 < r) :
    r^2 • (∫ u : Sphere, kineticPair l m i j v w (r • u.val) ∂surface) =
      4 * Real.pi * angularGram l m v w *
        (radialPrimitive (code l i%11 + code m j%11) (zeta (code l i)+zeta (code m j)) r *
          (degree l + radialD (code l i%11) (zeta (code l i)) r *
            radialD (code m j%11) (zeta (code m j)) r)) := by
  let P (x : Space) := legendre l.val ⟪v,x⟫_ℝ * legendre m.val ⟪w,x⟫_ℝ
  let c := radialD (code l i%11) (zeta (code l i)) r * radialD (code m j%11) (zeta (code m j)) r
  let R := radialPrimitive (code l i%11 + code m j%11) (zeta (code l i)+zeta (code m j)) r
  have hp : Continuous P :=
    ((legendrePoly _).continuous.comp (continuous_const.inner continuous_id)).mul
      ((legendrePoly _).continuous.comp (continuous_const.inner continuous_id))
  have hpoly (n : ℕ) : Continuous (polyDeriv n) := by
    match n with
    | 0 | 1 | _+3 => exact continuous_const
    | 2 => exact continuous_const.mul continuous_id
  have ht : Continuous (tangentPair l m v w) :=
    ((continuous_const.sub ((continuous_const.inner continuous_id).mul
      (continuous_const.inner continuous_id))).mul
      ((hpoly l.val).comp (continuous_const.inner continuous_id))).mul
        ((hpoly m.val).comp (continuous_const.inner continuous_id))
  have e (s : Sphere) : r^2 * kineticPair l m i j v w (r • s.val) =
      R * (tangentPair l m v w s.val + c * P s.val) :=
    grad_product_ray l m i j hv hw (HydrogenAngular.unit s) hr
  rw [smul_eq_mul, ← integral_const_mul]
  simp_rw [e]
  rw [surface_integral (f := fun x => R * (tangentPair l m v w x + c * P x))
    (by fun_prop), integral_const_mul, integral_add (sphere_integrable ht)
      ((sphere_integrable hp).const_mul _),integral_const_mul,angular_kinetic l m hv hw]
  have hP : (∫ x, P x ∂sphereLaw) = angularGram l m v w := by
    simpa only [angularGram,Fin.ext_iff,P] using unit_prod hv hw l.val m.val
  rw [hP]
  unfold R c degree angularGram
  split <;> ring

private theorem integrate_poly (n : ℕ) {ζ : ℝ} (hζ : 0 < ζ) (A B C : ℝ) :
    (∫ r in Ioi (0:ℝ), radialPrimitive n ζ r * (A + B*r + C*r^2)) =
      A*(n.factorial/ζ^(n+1)) + B*((n+1).factorial/ζ^(n+2)) + C*((n+2).factorial/ζ^(n+3)) := by
  have h₀ := (integrable_radial_moment n hζ).const_mul A
  have h₁ := (integrable_radial_moment (n+1) hζ).const_mul B
  have h₂ := (integrable_radial_moment (n+2) hζ).const_mul C
  have e (r : ℝ) : radialPrimitive n ζ r * (A+B*r+C*r^2) =
      A*(r^n * Real.exp (-ζ*r)) + B*(r^(n+1) * Real.exp (-ζ*r)) +
        C*(r^(n+2) * Real.exp (-ζ*r)) := by
    unfold radialPrimitive
    ring
  simp_rw [e]
  rw [integral_add (h₀.fun_add h₁) h₂,integral_add h₀ h₁]
  simp only [integral_const_mul, radial_moment _ hζ]

theorem kineticPair_integral (l m : Fin 3) (i : Index l) (j : Index m)
    {v w : Space} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    let u := code l i
    let t := code m j
    let n := (↑(u%11) : ℝ)
    let p := (↑(t%11) : ℝ)
    (∫ x, kineticPair l m i j v w x) = 4 * Real.pi * angularGram l m v w *
      ((n*p + degree l)*pairMoment u t 0 - (n*zeta t+p*zeta u)*pairMoment u t 1 +
        zeta u*zeta t*pairMoment u t 2) := by
  dsimp only
  rw [HydrogenAngular.polar_integral (kineticPair_integrable l m i j hv hw)]
  let u := code l i
  let t := code m j
  have h := integrate_poly (u%11+t%11) (add_pos (zeta_pos u) (zeta_pos t))
    ((↑(u%11):ℝ)*↑(t%11) + degree l) (-((↑(u%11):ℝ)*zeta t + ↑(t%11)*zeta u))
    (zeta u*zeta t)
  rw [neg_mul,← sub_eq_add_neg] at h
  refine Eq.trans ?_ (congrArg (fun q => 4 * Real.pi * angularGram l m v w * q) h)
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  rw [kineticPair_ray _ _ _ _ hv hw hr]
  unfold radialD u t
  ring

theorem nuclearPair_integral (l m : Fin 3) (i : Index l) (j : Index m)
    {v w : Space} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    (∫ y, factor l i v y * factor m j w y / ‖y‖) =
      4 * Real.pi * angularGram l m v w * pairMoment (code l i) (code m j) 1 := by
  let n := code l i%11 + code m j%11
  let ζ := zeta (code l i) + zeta (code m j)
  have hζ := add_pos (zeta_pos (code l i)) (zeta_pos (code m j))
  have hi : Integrable (fun y : Space => radialPrimitive n ζ ‖y‖ / ‖y‖) :=
    Integrable.of_integral_ne_zero ((space_moment_div_norm n hζ).trans_ne (by positivity))
  have hm : Measurable (fun y => zonal l v y * zonal m w y) :=
    (zonal_meas _ _).mul (zonal_meas _ _)
  have he (y : Space) : factor l i v y * factor m j w y / ‖y‖ =
      zonal l v y * zonal m w y * (radialPrimitive n ζ ‖y‖ / ‖y‖) := by
    unfold factor radial n ζ
    rw [← radialPrimitive_mul]
    ring
  have h := hi.bdd_mul (c := 1) hm.aestronglyMeasurable (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (zonal_bound l hv y) (zonal_bound m hw y) (abs_nonneg _) zero_le_one).trans
      (by norm_num))
  simp_rw [he]
  rw [HydrogenAngular.polar_integral h]
  change _ = 4 * Real.pi * angularGram l m v w * (↑(n+1).factorial / ζ^(n+2))
  rw [← radial_moment (n+1) hζ, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  have hn (s : Sphere) : ‖r • s.val‖ = r := by simp [norm_smul,abs_of_pos hr]
  simp only [hn,zonal,hpsUnit_ray _ hr,smul_eq_mul]
  rw [integral_mul_const, surface_integral (f := fun x => legendre l ⟪v,x⟫_ℝ *
    legendre m ⟪w,x⟫_ℝ) (by unfold legendre; fun_prop), unit_prod hv hw]
  unfold radialPrimitive angularGram
  simp only [Fin.ext_iff, ζ, pow_succ r n]
  field_simp

theorem one_body_integral (l : Fin 3) (i j : Index l) {v w : Space}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    (∫ x, kineticPair l l i j v w x) / 2 - 3*(∫ y, factor l i v y * factor l j w y / ‖y‖) =
      4 * Real.pi * angularGram l l v w * ((entry H l i j : ℝ) / D) := by
  rw [kineticPair_integral l l i j hv hw,nuclearPair_integral l l i j hv hw,kinetic_matrix]
  unfold degree
  ring

def wCell (a b : Fin 3) (u v : ℕ) : ℤ :=
  match a.val, b.val with
  | 0, 0 => 35 * (kernel 0 u v : ℤ)
  | 0, 1 | 1, 0 => 35 * (kernel 1 u v : ℤ)
  | 0, 2 | 2, 0 => 35 * (kernel 2 u v : ℤ)
  | 1, 1 => 105 * (kernel 0 u v : ℤ) + 42 * (kernel 2 u v : ℤ)
  | 1, 2 | 2, 1 => 70 * (kernel 1 u v : ℤ) + 45 * (kernel 3 u v : ℤ)
  | 2, 2 => 175 * (kernel 0 u v : ℤ) + 50 * (kernel 2 u v : ℤ) + 50 * (kernel 4 u v : ℤ)
  | _, _ => 0

def evalBlock (A B : Blocks) (a b : Fin 3) : ℤ :=
  ∑ i : Index a, ∑ j : Index a, entry A a i j * (∑ k : Index b, ∑ t : Index b,
    entry B b k t * wCell a b (code a i + code b k) (code a j + code b t))

private theorem wCell_eq (a b : Fin 3) (u v : ℕ) : weightW a b u v = wCell a b u v := by
  fin_cases a <;> fin_cases b <;> norm_num [weightW,wCell,gaunt35,Fin.sum_univ_succ]
  ring

def evalDirectBlock (A B : Blocks) (a b : Fin 3) : ℤ :=
  ∑ i : Index a, ∑ j : Index a,
    (2*(a.val:ℤ)+1) * entry A a i j * (∑ k : Index b, ∑ t : Index b,
      (2*(b.val:ℤ)+1) * entry B b k t * (kernel 0 (code a i + code a j) (code b k + code b t) : ℤ))

private theorem blocks_perm {n : ℕ} (f : Fin n → Fin n → Fin 3 → ℤ) :
    (∑ i, ∑ j, ∑ b, f i j b) = ∑ b, ∑ i, ∑ j, f i j b := by
  simp_rw [show ∀ i, ∑ j, ∑ b, f i j b = ∑ b, ∑ j, f i j b from fun i => Finset.sum_comm]
  exact Finset.sum_comm

theorem evalW_blocks (A B : Blocks) : evalW A B =
    ∑ a : Fin 3, ∑ b : Fin 3, evalBlock A B a b := by
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [evalBlock, wCell_eq, Finset.mul_sum]
  exact blocks_perm _

theorem evalJ_blocks (A B : Blocks) : evalJ A B =
    ∑ a : Fin 3, ∑ b : Fin 3, evalDirectBlock A B a b := by
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [evalDirectBlock, Finset.mul_sum]
  exact blocks_perm _

def JExact (A B : Blocks) : Prop := evalJ A B * (D : ℤ) = (scale : ℤ) * J A B

theorem within_scaled {A B : Blocks} (h : WExact A B) :
    withinIntegral A B = (4*Real.pi)^2 / D * (W A B : ℝ) := by
  unfold WExact at h
  have he := congrArg (fun n : ℤ => (n : ℝ)) h
  push_cast at he
  have hd := D_pos
  have hs := scale_pos
  rw [within_integral]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (by positivity) hd.ne']
  linear_combination ((4*Real.pi)^2) * he

theorem between_scaled {A B : Blocks} (h : JExact A B) :
    betweenIntegral A B = (4*Real.pi)^2 / D * (J A B : ℝ) := by
  unfold JExact at h
  have he := congrArg (fun n : ℤ => (n : ℝ)) h
  push_cast at he
  have hd := D_pos
  have hs := scale_pos
  rw [between_integral]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (by positivity) hd.ne']
  linear_combination ((4*Real.pi)^2) * he

def PieceChecks (A B C E : Blocks) : Prop :=
  WExact A C ∧ WExact A (sand (sand C B) E) ∧ WExact (sand A E) (sand C B) ∧
    JExact (sand A C) (sand B E) ∧
    Merge (sand C B) E (sand (sand C B) E) ∧
    traceSum (sand A C) H = tr (sand A C) H ∧
    traceSum (sand (sand A E) (sand B C)) H = tr (sand (sand A E) (sand B C)) H

def SymmetricPairs (A : Blocks) : Prop := ∀ (l : Fin 3) (i j : Index l), entry A l i j = entry A l j i

theorem symmetric_X : SymmetricPairs X := by unfold SymmetricPairs; decide +kernel
theorem symmetric_Y : SymmetricPairs Y := by unfold SymmetricPairs; decide +kernel

theorem pairFn_symm {A : Blocks} (ha : SymmetricPairs A) (x y : Space) :
    pairFn A x y = pairFn A y x := by
  unfold pairFn geminal
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [ha l i j, basisPair_eq, basisPair_eq]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [real_inner_comm (hpsUnit x) (hpsUnit y)]
  ring

theorem Spatial.reindex {f : Configuration 4 → ℝ} (hf : Spatial f) (p : Perm) :
    Spatial (fun x => f (x ∘ p)) := by
  obtain ⟨T,hT,e⟩ := hf
  exact ⟨reindexForm p.symm T,hT.reindex _, by simp only [reindexForm,Equiv.symm_symm,e,
    implies_true]⟩

theorem Spatial.pair_int {f g : Configuration 4 → ℝ} (hf : Spatial f) (hg : Spatial g)
    {i j : Fin 4} (hij : i ≠ j) :
    Integrable (fun x => f x * g x / ‖x i-x j‖) := by
  have h {u : Configuration 4 → ℝ} (hu : Spatial u) :
      Integrable (fun x => u x ^ 2 / ‖x i-x j‖) := by
    obtain ⟨F,hF,he⟩ := hu
    simpa only [he,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hF.pair_integrable spins i j hij
  refine ((((h (hf.add hg)).sub (h hf)).sub (h hg)).div_const 2).congr
    (Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply]
  ring

theorem term_spatial (A B : Blocks) : Spatial (productTerm A B) :=
  (geminal_spatial A).tensor (geminal_spatial B)

private theorem integrate_charges (A B : Blocks) :
    (∫ p : Configuration 2, pairFn A (p 0) (p 1) * pairFn B (p 0) (p 1) / ‖p 0-p 1‖) =
      withinIntegral A B :=
  (volume_preserving_finTwoArrow Space).integral_comp' (fun p =>
    pairFn A p.1 p.2 * pairFn B p.1 p.2 / ‖p.1-p.2‖)

private theorem fee_direct {A B C E Q : Blocks} (hq : Merge B E Q) :
    (∫ x, productTerm A B x * productTerm C E x / ‖x 0-x 1‖) =
    withinIntegral A C * ((4 * Real.pi / D)^2 * (traceSum Q S : ℝ)) := by
  rw [← (configurationJoin_preserving 2 2).integral_comp
      (configurationJoin 2 2).toHomeomorph.measurableEmbedding]
  have h (p : Configuration 2) : ![p 0,p 1] = p := by funext i; fin_cases i <;> rfl
  have he (p : Configuration 2 × Configuration 2) :
      productTerm A B (configurationJoin 2 2 p) * productTerm C E (configurationJoin 2 2 p) /
        ‖configurationJoin 2 2 p 0 - configurationJoin 2 2 p 1‖ =
        (pairFn A (p.1 0) (p.1 1) * pairFn C (p.1 0) (p.1 1) / ‖p.1 0-p.1 1‖) *
          (geminal B p.2 * geminal E p.2) := by
    change (pairFn A (p.1 0) (p.1 1) * geminal B ![p.2 0,p.2 1]) *
      (pairFn C (p.1 0) (p.1 1) * geminal E ![p.2 0,p.2 1]) / ‖p.1 0-p.1 1‖ = _
    rw [h]; ring
  simp_rw [he]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun p : Configuration 2 =>
    pairFn A (p 0) (p 1) * pairFn C (p 0) (p 1) / ‖p 0-p 1‖)
    (fun x => geminal B x * geminal E x), integrate_charges, pair_product_integral hq]

theorem ae_two_ne :
    ∀ᵐ p : Configuration 2, p 0 ≠ 0 ∧ p 1 ≠ 0 := by
  have e : ∀ᵐ p : Space × Space, p.1 ≠ 0 ∧ p.2 ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact (Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume 0)).and
      (Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume 0))
  exact (volume_preserving_finTwoArrow Space).quasiMeasurePreserving.ae e

private theorem direct_across {A B C E P Q : Blocks}
    (hp : Merge A C P) (hq : Merge B E Q) :
    (∫ x, productTerm A B x * productTerm C E x / ‖x 0-x 2‖) =
      (4*Real.pi/D)^2 * betweenIntegral P Q := by
  rw [split_four ((term_spatial A B).pair_int (term_spatial C E)
    (by decide : (0:Fin 4) ≠ 2))]
  have he : betweenIntegral P Q =
      ∫ p : Configuration 2, pairFn P (p 0) (p 0) * pairFn Q (p 1) (p 1) / ‖p 0-p 1‖ :=
    ((volume_preserving_finTwoArrow Space).integral_comp' (fun p =>
      pairFn P p.1 p.1 * pairFn Q p.2 p.2 / ‖p.1-p.2‖)).symm
  rw [he,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_two_ne] with p h
  have e : (fun q : Configuration 2 => productTerm A B ![p 0,q 0,p 1,q 1] *
      productTerm C E ![p 0,q 0,p 1,q 1] / ‖(![p 0,q 0,p 1,q 1] : Configuration 4) 0 -
        (![p 0,q 0,p 1,q 1] : Configuration 4) 2‖) =
      fun q => ((pairFn A (p 0) (q 0) * pairFn C (p 0) (q 0)) *
        (pairFn B (p 1) (q 1) * pairFn E (p 1) (q 1))) / ‖p 0-p 1‖ := by
    funext q
    simp [productTerm]
    ring
  rw [e, integral_div, separate (fun y => pairFn A (p 0) y * pairFn C (p 0) y)
    (fun y => pairFn B (p 1) y * pairFn E (p 1) y),
    contract_pair hp h.1 h.1, contract_pair hq h.2 h.2]
  ring

private theorem exchange_across {A B C E P Q : Blocks}
    (hp : Merge A E P) (hq : Merge C B Q) :
    (∫ x, productTerm A B x * productTerm C E (x ∘ downSwap) / ‖x 0-x 2‖) =
      (4*Real.pi/D)^2 * withinIntegral P Q := by
  rw [split_four ((term_spatial A B).pair_int ((term_spatial C E).reindex downSwap)
    (by decide : (0:Fin 4) ≠ 2)), ← integrate_charges,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_two_ne] with p h
  have e : (fun q : Configuration 2 => productTerm A B ![p 0,q 0,p 1,q 1] *
      productTerm C E (![p 0,q 0,p 1,q 1] ∘ downSwap) /
        ‖(![p 0,q 0,p 1,q 1] : Configuration 4) 0 - (![p 0,q 0,p 1,q 1] : Configuration 4) 2‖) =
      fun q => ((pairFn A (p 0) (q 0) * pairFn E (p 1) (q 0)) *
        (pairFn C (p 0) (q 1) * pairFn B (p 1) (q 1))) / ‖p 0-p 1‖ := by
    funext q
    simp [productTerm,downSwap,Equiv.swap_apply_def]
    ring
  rw [e, integral_div, separate (fun y => pairFn A (p 0) y * pairFn E (p 1) y)
    (fun y => pairFn C (p 0) y * pairFn B (p 1) y),
    contract_pair hp h.1 h.2, contract_pair hq h.1 h.2]
  ring

private theorem adjacent_split {f : Configuration 4 → ℝ} (h : Integrable f) :
    (∫ x, f x) = ∫ p : Configuration 2, ∫ q : Configuration 2, f ![p 0,p 1,q 0,q 1] := by
  have hp := configurationJoin_preserving 2 2
  have hi := (hp.integrable_comp_emb (configurationJoin 2 2).toHomeomorph.measurableEmbedding).mpr h
  rw [← hp.integral_comp (configurationJoin 2 2).toHomeomorph.measurableEmbedding f]
  rw [Measure.volume_eq_prod] at hi ⊢
  refine (integral_prod _ hi).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  exact congrArg f (show configurationJoin 2 2 (p,q) =
    ![p 0,p 1,q 0,q 1] by funext i; fin_cases i <;> rfl)

private theorem exchange_inside {A B C E P R : Blocks}
    (hs : SymmetricPairs E) (hp : Merge C B P) (hr : Merge P E R) :
    (∫ x, productTerm A B x * productTerm C E (x ∘ downSwap) / ‖x 0-x 1‖) =
      (4*Real.pi/D)^2 * withinIntegral A R := by
  have hi := (term_spatial A B).pair_int ((term_spatial C E).reindex downSwap)
    (by decide : (0:Fin 4) ≠ 1)
  have hi' := ((configurationJoin_preserving 2 2).integrable_comp_emb
    (configurationJoin 2 2).toHomeomorph.measurableEmbedding).mpr hi
  rw [Measure.volume_eq_prod] at hi'
  rw [adjacent_split hi, ← integrate_charges, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_two_ne, hi'.prod_right_ae] with p h hint
  have ee (q : Configuration 2) : configurationJoin 2 2 (p,q) = ![p 0,p 1,q 0,q 1] := by
    funext i; fin_cases i <;> rfl
  simp only [Function.comp_apply,ee] at hint
  rw [split_two hint]
  simp only [productTerm,downSwap,Function.comp_apply,Equiv.swap_apply_def]
  have he (z w : Space) :
      pairFn A (p 0) (p 1) * pairFn B z w * (pairFn C (p 0) w * pairFn E z (p 1)) / ‖p 0-p 1‖ =
        pairFn A (p 0) (p 1) / ‖p 0-p 1‖ *
        ((pairFn C (p 0) w * pairFn B z w) * pairFn E (p 1) z) := by
    rw [pairFn_symm hs z (p 1)]
    ring
  change (∫ z : Space, ∫ w : Space, pairFn A (p 0) (p 1) * pairFn B z w *
      (pairFn C (p 0) w * pairFn E z (p 1)) / ‖p 0-p 1‖) = _
  simp_rw [he,integral_const_mul,integral_mul_const]
  have he' : (∫ z, (∫ w, pairFn C (p 0) w * pairFn B z w) * pairFn E (p 1) z) =
      (4*Real.pi/D) * ∫ z, pairFn P (p 0) z * pairFn E (p 1) z := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Measure.ae_ne (volume : Measure Space) 0] with z hz
    rw [contract_pair hp h.1 hz, mul_assoc]
  rw [he',contract_pair hr h.1 h.2]
  ring

abbrev T := pairProduct X Y
def Tx (x : Configuration 4) := T (x ∘ downSwap)
def exchangePairs : Perm := upSwap * downSwap
def reversePairs : Perm := Equiv.swap 0 1 * Equiv.swap 2 3

theorem T_exchange (x : Configuration 4) : T (x ∘ exchangePairs) = T x := by
  simp [T,pairProduct,exchangePairs,upSwap,downSwap,Equiv.swap_apply_def]
  ring

private theorem T_first (x : Configuration 4) : T (x ∘ Equiv.swap 0 1) = T x := by
  have h (A : Blocks) (ha : SymmetricPairs A) :
      geminal A ![x 1,x 0] = geminal A ![x 0,x 1] := pairFn_symm ha _ _
  simp [T,pairProduct,Equiv.swap_apply_def,h _ symmetric_X,h _ symmetric_Y]

private theorem T_second (x : Configuration 4) : T (x ∘ Equiv.swap 2 3) = T x := by
  have h (A : Blocks) (ha : SymmetricPairs A) :
      geminal A ![x 3,x 2] = geminal A ![x 2,x 3] := pairFn_symm ha _ _
  simp [T,pairProduct,Equiv.swap_apply_def,h _ symmetric_X,h _ symmetric_Y]

theorem T_reverse (x : Configuration 4) : T (x ∘ reversePairs) = T x :=
  (T_second (x ∘ Equiv.swap 0 1)).trans (T_first x)

theorem Tx_exchange (x : Configuration 4) : Tx (x ∘ exchangePairs) = Tx x := by
  have e : (x ∘ exchangePairs) ∘ downSwap = (x ∘ downSwap) ∘ exchangePairs := by
    funext i; fin_cases i <;> rfl
  rw [Tx,e,T_exchange]
  rfl

theorem Tx_reverse (x : Configuration 4) : Tx (x ∘ reversePairs) = Tx x := by
  have e : (x ∘ reversePairs) ∘ downSwap = ((x ∘ downSwap) ∘ exchangePairs) ∘ reversePairs := by
    funext i; fin_cases i <;> rfl
  rw [Tx,e,T_reverse,T_exchange]
  rfl

def charge (f : Configuration 4 → ℝ) (i j : Fin 4) :=
  ∫ x, f x / ‖x i-x j‖

private theorem charge_move (f : Configuration 4 → ℝ) (p : Perm)
    (h : ∀ x, f (x ∘ p) = f x) (i j : Fin 4) : charge f i j = charge f (p i) (p j) := by
  rw [charge, ← integral_reindex p.symm]
  simp only [Equiv.symm_symm, h, Function.comp_apply, charge]

private theorem charge_flip (f : Configuration 4 → ℝ) (i j : Fin 4) :
    charge f i j = charge f j i := by
  exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [norm_sub_rev (x i) (x j)])

def density (x : Configuration 4) := T x * T x
def cyclicDensity (x : Configuration 4) := T x * Tx x

def price (f : Configuration 4 → ℝ) :=
  ∑ i : Fin 4, ∑ j : Fin 4, if i < j then charge f i j else 0

private theorem price_six (f : Configuration 4 → ℝ) :
    price f = charge f 0 1 + charge f 0 2 + charge f 0 3 + charge f 1 2 +
      charge f 1 3 + charge f 2 3 := by
  norm_num [price,Fin.sum_univ_succ]
  ring

private theorem price_direct : price density = 2 * charge density 0 1 + 4 * charge density 0 2 := by
  have h₁ := charge_move density exchangePairs (by simp [density,T_exchange]) 0 1
  have h₂ := charge_move density (Equiv.swap 2 3) (by simp [density,T_second]) 0 2
  have h₃ := charge_move density (Equiv.swap 0 1) (by simp [density,T_first]) 0 2
  have h₄ := charge_move density reversePairs (by simp [density,T_reverse]) 0 2
  change charge density 0 1 = charge density 2 3 at h₁
  change charge density 0 2 = charge density 0 3 at h₂
  change charge density 0 2 = charge density 1 2 at h₃
  change charge density 0 2 = charge density 1 3 at h₄
  rw [price_six,← h₁,← h₂,← h₃,← h₄]
  ring

private theorem price_cycle :
    price cyclicDensity = 4 * charge cyclicDensity 0 1 + 2 * charge cyclicDensity 0 2 := by
  have hd (x : Configuration 4) : cyclicDensity (x ∘ downSwap) = cyclicDensity x := by
    have e : (x ∘ downSwap) ∘ downSwap = x := by funext i; simp [downSwap]
    simp only [cyclicDensity,Tx,e,mul_comm]
  have h₁ := charge_move cyclicDensity exchangePairs
    (by simp [cyclicDensity,T_exchange,Tx_exchange]) 0 1
  have h₂ := charge_move cyclicDensity downSwap hd 0 1
  have h₃ := charge_move cyclicDensity downSwap hd 2 3
  have h₄ := charge_move cyclicDensity reversePairs
    (by simp [cyclicDensity,T_reverse,Tx_reverse]) 0 2
  change charge cyclicDensity 0 1 = charge cyclicDensity 2 3 at h₁
  change charge cyclicDensity 0 1 = charge cyclicDensity 0 3 at h₂
  change charge cyclicDensity 2 3 = charge cyclicDensity 2 1 at h₃
  change charge cyclicDensity 0 2 = charge cyclicDensity 1 3 at h₄
  rw [price_six,charge_flip cyclicDensity 1 2,← h₃,← h₁,← h₂,← h₄]
  ring

theorem spatial_T : Spatial T := pairProduct_spatial X Y
private theorem spatial_Tx : Spatial Tx := spatial_T.reindex downSwap

def repulsionSector :=
  ∑ i : Fin 4, ∑ j : Fin 4, if i < j then
    ∫ x, ⟪(unexchanged X Y).value spins x,liAnion.value spins x⟫_ℝ / ‖x i - x j‖ else 0

private theorem amplitudes_inner (x : Configuration 4) :
    ⟪(unexchanged X Y).value spins x,liAnion.value spins x⟫_ℝ = T x * (T x - Tx x) := by
  have e (z : ℝ) : (z : ℂ) = z • (1 : ℂ) := by simp
  rw [unexchanged_value, liAnion, trial_value, e, e (amplitude X Y x), real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, norm_one, one_pow, mul_one]
  rfl

private theorem repulsion_price : repulsionSector = price density - price cyclicDensity := by
  simp only [repulsionSector,price,← Finset.sum_sub_distrib,amplitudes_inner]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split
  · rename_i h
    simp only [charge,density,cyclicDensity,mul_sub,sub_div]
    exact integral_sub (spatial_T.pair_int spatial_T h.ne)
      (spatial_T.pair_int spatial_Tx h.ne)
  · simp

def termCharge (A B C E : Blocks) (p : Perm) (i j : Fin 4) :=
  charge (fun x => productTerm A B x * productTerm C E (x ∘ p)) i j

private theorem charge_expand (p : Perm) (i j : Fin 4) (hne : i ≠ j) :
    charge (fun x => T x * T (x ∘ p)) i j =
      termCharge X Y X Y p i j + termCharge X Y Y X p i j +
      termCharge Y X X Y p i j + termCharge Y X Y X p i j := by
  have hi (A B C E : Blocks) := (term_spatial A B).pair_int ((term_spatial C E).reindex p) hne
  have he (x : Configuration 4) : T x = productTerm X Y x + productTerm Y X x := rfl
  unfold termCharge charge
  simp_rw [he]
  rw [← integral_add (hi X Y X Y) (hi X Y Y X),
    ← integral_add ((hi X Y X Y).fun_add (hi X Y Y X)) (hi Y X X Y),
    ← integral_add (((hi X Y X Y).fun_add (hi X Y Y X)).fun_add (hi Y X X Y)) (hi Y X Y X)]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

def pieceRepulsion (A B C E : Blocks) :=
  2 * termCharge A B C E 1 0 1 + 4 * termCharge A B C E 1 0 2 -
    4 * termCharge A B C E downSwap 0 1 - 2 * termCharge A B C E downSwap 0 2

private theorem repulsion_expand :
    repulsionSector = pieceRepulsion X Y X Y + pieceRepulsion X Y Y X +
      pieceRepulsion Y X X Y + pieceRepulsion Y X Y X := by
  have h (i j : Fin 4) (hne : i ≠ j) :
      charge density i j = termCharge X Y X Y 1 i j + termCharge X Y Y X 1 i j +
        termCharge Y X X Y 1 i j + termCharge Y X Y X 1 i j := charge_expand 1 i j hne
  rw [repulsion_price,price_direct,price_cycle,h 0 1 (by decide),h 0 2 (by decide)]
  unfold cyclicDensity Tx
  rw [charge_expand downSwap 0 1 (by decide),charge_expand downSwap 0 2 (by decide)]
  unfold pieceRepulsion
  ring

def small (A : Blocks) := A = X ∨ A = Y

theorem small.symm {A : Blocks} (ha : small A) : SymmetricPairs A := by
  rcases ha with rfl|rfl
  · exact symmetric_X
  · exact symmetric_Y

private theorem repulsion_piece {A B C E : Blocks} (ha : small A) (hb : small B)
    (hc : small C) (he : small E) (h : PieceChecks A B C E) :
    pieceRepulsion A B C E =
      (4 * Real.pi / D)^4 * (((piece A B C E).within : ℝ) + ((piece A B C E).between : ℝ)) := by
  have h₁ := fee_direct (A := A) (C := C) (mergeBase B E hb he).1
  have h₂ := direct_across (mergeBase A C ha hc).1 (mergeBase B E hb he).1
  have h₃ := exchange_inside (A := A) he.symm (mergeBase C B hc hb).1 h.2.2.2.2.1
  have h₄ := exchange_across (mergeBase A E ha he).1 (mergeBase C B hc hb).1
  unfold pieceRepulsion termCharge charge
  simp only [Equiv.Perm.coe_one, Function.comp_id]
  rw [h₁,h₂,h₃,h₄, (mergeBase B E hb he).2,within_scaled h.1,
    within_scaled h.2.1,within_scaled h.2.2.1,between_scaled h.2.2.2.1]
  simp only [piece,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
  have := D_pos
  field_simp
  ring

theorem total_expand (f : Parts → ℤ) :
    total f = f (piece X Y X Y) + f (piece X Y Y X) + f (piece Y X X Y) + f (piece Y X Y X) := by
  have he (a b c d : Parts) : ([a,b,c,d].map f).foldl Int.add 0 =
      f a + f b + f c + f d := by
    change 0 + f a + f b + f c + f d = _
    rw [zero_add]
  exact he _ _ _ _

theorem repulsion_eval
    (h : PieceChecks X Y X Y ∧ PieceChecks X Y Y X ∧ PieceChecks Y X X Y ∧ PieceChecks Y X Y X) :
    repulsionSector = (4 * Real.pi / D)^4 * ((within : ℝ) + (between : ℝ)) := by
  have hx : small X := Or.inl rfl
  have hy : small Y := Or.inr rfl
  rw [repulsion_expand, repulsion_piece hx hy hx hy h.1,repulsion_piece hx hy hy hx h.2.1,
    repulsion_piece hy hx hx hy h.2.2.1,repulsion_piece hy hx hy hx h.2.2.2,
    within,between,total_expand,total_expand]
  simp only [Int.cast_add]
  ring

def localEnergy {n : ℕ} (F G : FormVector n) (s : Spins n) (i : Fin n) :=
  (1/2:ℝ) * (∑ a : Fin 3, ∫ x, ⟪F.gradient s i a x,G.gradient s i a x⟫_ℝ) -
    3 * (∫ x, ⟪F.value s x,G.value s x⟫_ℝ / ‖x i‖)

theorem real_inner_cast (x y : ℝ) : ⟪(x:ℂ),(y:ℂ)⟫_ℝ = x*y := by
  have e (z : ℝ) : (z : ℂ) = z • (1 : ℂ) := by simp
  rw [e, e y,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
    norm_one,one_pow,mul_one]

theorem grad_int {n : ℕ} {F G : FormVector n} (hf : SobolevVector F)
    (hg : SobolevVector G) (s : Spins n) (i : Fin n) (a : Fin 3) :
    Integrable (fun x => ⟪F.gradient s i a x,G.gradient s i a x⟫_ℝ) := by
  have hf' := hf.2.1 s i a
  have hg' := hg.2.1 s i a
  exact (hf'.norm.integrable_mul hg'.norm).mono'
    (hf'.aestronglyMeasurable.inner hg'.aestronglyMeasurable)
    (Eventually.of_forall fun x => norm_inner_le_norm _ _)

theorem nuc_int {n : ℕ} {F G : FormVector n} (hf : SobolevVector F)
    (hg : SobolevVector G) (s : Spins n) (i : Fin n) :
    Integrable (fun x => ⟪F.value s x,G.value s x⟫_ℝ / ‖x i‖) := by
  have h := (hf.nuclear_integrable s i).add (hg.nuclear_integrable s i)
  have hm : AEStronglyMeasurable (fun x => ⟪F.value s x,G.value s x⟫_ℝ / ‖x i‖) volume :=
    (((hf.1 s).aestronglyMeasurable.inner
      (hg.1 s).aestronglyMeasurable).aemeasurable.div
      ((measurable_pi_apply i).norm.aemeasurable)).aestronglyMeasurable
  refine h.mono' hm (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply,norm_div,norm_norm,← add_div]
  exact div_le_div_of_nonneg_right ((norm_inner_le_norm _ _).trans
    (by nlinarith [sq_nonneg (‖F.value s x‖ - ‖G.value s x‖)])) (norm_nonneg _)

theorem local_flip {n : ℕ} (F G : FormVector n) (s : Spins n) (i : Fin n) :
    localEnergy F G s i = localEnergy G F s i := by
  simp only [localEnergy,real_inner_comm]

theorem local_sum {n : ℕ} {ι : Type} [Fintype ι]
    {F : ι → FormVector n} {G : FormVector n} (hf : ∀ k, SobolevVector (F k))
    (hg : SobolevVector G) (s : Spins n) (i : Fin n) :
    localEnergy (sumForm F) G s i = ∑ k, localEnergy (F k) G s i := by
  have he (a : Fin 3) := integral_finsetSum Finset.univ (fun k _ => grad_int (hf k) hg s i a)
  simp only [localEnergy, sumForm, sum_inner, Finset.sum_div, he,
    integral_finsetSum Finset.univ (fun k _ => nuc_int (hf k) hg s i), Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  rw [Finset.sum_comm]

theorem local_scale {n : ℕ} (F G : FormVector n) (c : ℝ) (s : Spins n) (i : Fin n) :
    localEnergy (scaleForm c F) G s i = c * localEnergy F G s i := by
  simp only [localEnergy,scaleForm,← Complex.real_smul,real_inner_smul_left,
    mul_div_assoc,integral_const_mul,← Finset.mul_sum]
  ring

theorem local_congr {n : ℕ} {F G : FormVector n} (hf : SobolevVector F)
    (hg : SobolevVector G) {s t : Spins n} (e : ∀ x, F.value s x = G.value t x)
    {F' G' : FormVector n} (hf' : SobolevVector F') (hg' : SobolevVector G')
    (e' : ∀ x, F'.value s x = G'.value t x) (i : Fin n) :
    localEnergy F F' s i = localEnergy G G' t i := by
  simp only [localEnergy,e,e']
  congr 2
  refine Finset.sum_congr rfl fun a _ => integral_congr_ae ?_
  have h := ((hf.2.2 s i a).congr_ae (Eventually.of_forall e) EventuallyEq.rfl).unique
    (hg.2.2 t i a) (hf.2.1 s i a) (hg.2.1 t i a)
  have h' := ((hf'.2.2 s i a).congr_ae (Eventually.of_forall e') EventuallyEq.rfl).unique
    (hg'.2.2 t i a) (hf'.2.1 s i a) (hg'.2.1 t i a)
  filter_upwards [h,h'] with x hx hx'
  rw [hx,hx']

private theorem local_move (F G : FormVector 4) (p : Perm) (s : Spins 4) (i : Fin 4) :
    localEnergy (reindexForm p F) (reindexForm p G) s i = localEnergy F G (s ∘ p.symm) (p i) := by
  have h (a : Fin 3) := integral_reindex p (fun x =>
    ⟪F.gradient (s ∘ p.symm) (p i) a x,G.gradient (s ∘ p.symm) (p i) a x⟫_ℝ)
  have hn := integral_reindex p (fun x =>
    ⟪F.value (s ∘ p.symm) x,G.value (s ∘ p.symm) x⟫_ℝ / ‖x (p i)‖)
  simp only [Function.comp_apply,Equiv.symm_apply_apply] at hn
  simp only [localEnergy,reindexForm,h,hn]

theorem local_invariant (p : Perm) (ht : ∀ x, T (x ∘ p.symm) = T x)
    (ha : ∀ x, Tx (x ∘ p.symm) = Tx x) :
    localEnergy (unexchanged X Y) liAnion spins 0 =
      localEnergy (unexchanged X Y) liAnion spins (p 0) := by
  have hf : SobolevVector (unexchanged X Y) := spatial_T.choose_spec.1
  have hg := trial_vector X Y
  have hs : (spins ∘ p) ∘ p.symm = spins := by funext i; simp
  have h := local_congr (hf.reindex p) hf (s := spins ∘ p) (t := spins)
    (fun x => by simp only [reindexForm,unexchanged_value]; exact congrArg Complex.ofReal (ht x))
    (hg.reindex p) hg (fun x => by
      simp only [reindexForm,hs,trial_value,amplitude]
      change ((T (x ∘ p.symm) - Tx (x ∘ p.symm) : ℝ) : ℂ) = _
      rw [ht,ha]; rfl) 0
  rw [local_move,hs] at h
  exact h.symm

end RealLiAnionIntegrals
end
end AtomicIonization.Unconditional
