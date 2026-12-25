module

public import FormalChemResearch.UniversalIonization.Spectral.RealLiAnionIntegrals.Part02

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
private theorem direct_mass {A B C E P Q : Blocks} (hp : Merge A C P) (hq : Merge B E Q) :
    Eval (fun x => productTerm A B x * productTerm C E x)
      ((4 * Real.pi / D)^4 * (traceSum P S : ℝ) * (traceSum Q S : ℝ)) := by
  have hi : Integrable (fun x => productTerm A B x * productTerm C E x) :=
    (term_mem A B).integrable_mul (term_mem C E)
  refine ⟨hi,?_⟩
  rw [← (configurationJoin_preserving 2 2).integral_comp
      (configurationJoin 2 2).toHomeomorph.measurableEmbedding]
  have h (p : Configuration 2) : ![p 0,p 1] = p := by funext i; fin_cases i <;> rfl
  have he (p : Configuration 2 × Configuration 2) :
      productTerm A B (configurationJoin 2 2 p) * productTerm C E (configurationJoin 2 2 p) =
        (geminal A p.1 * geminal C p.1) * (geminal B p.2 * geminal E p.2) := by
    change (geminal A ![p.1 0,p.1 1] * geminal B ![p.2 0,p.2 1]) *
      (geminal C ![p.1 0,p.1 1] * geminal E ![p.2 0,p.2 1]) = _
    rw [h,h]; ring
  simp_rw [he]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun x => geminal A x * geminal C x)
    (fun x => geminal B x * geminal E x), pair_product_integral hp, pair_product_integral hq]
  ring

private theorem exchange_mass {A B C E P Q R : Blocks}
    (hp : Merge A E P) (hq : Merge C B Q) (hr : Merge P Q R) :
    Eval (fun x => productTerm A B x * productTerm C E (x ∘ downSwap))
      ((4 * Real.pi / D)^4 * (traceSum R S : ℝ)) := by
  have hswap : MemLp (fun x => productTerm C E (x ∘ downSwap)) 2 := by
    simpa only [Function.comp_def, configurationReindex_apply, Equiv.symm_symm] using
      (term_mem C E).comp_measurePreserving (configurationReindex_preserving downSwap.symm)
  have hi : Integrable (fun x => productTerm A B x * productTerm C E (x ∘ downSwap)) :=
    (term_mem A B).integrable_mul hswap
  refine ⟨hi,?_⟩
  rw [split_four hi, show (4 * Real.pi / D)^4 = (4 * Real.pi / D)^2 *
    (4 * Real.pi / D)^2 by ring, mul_assoc, ← pair_product_integral hr, ← integral_const_mul]
  apply integral_congr_ae
  have ha : ∀ᵐ p : Configuration 2, p 0 ≠ 0 ∧ p 1 ≠ 0 := by
    have e : ∀ᵐ p : Space × Space, p.1 ≠ 0 ∧ p.2 ≠ 0 := by
      rw [Measure.volume_eq_prod]
      exact (Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume 0)).and
        (Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume 0))
    exact (volume_preserving_finTwoArrow Space).quasiMeasurePreserving.ae e
  filter_upwards [ha] with p h
  have e : (fun q : Configuration 2 => productTerm A B ![p 0,q 0,p 1,q 1] *
      productTerm C E (![p 0,q 0,p 1,q 1] ∘ downSwap)) =
      fun q => (pairFn A (p 0) (q 0) * pairFn E (p 1) (q 0)) *
        (pairFn C (p 0) (q 1) * pairFn B (p 1) (q 1)) := by
    funext q
    simp [productTerm,downSwap,Equiv.swap_apply_def]
    ring
  rw [e, separate (fun y => pairFn A (p 0) y * pairFn E (p 1) y)
    (fun y => pairFn C (p 0) y * pairFn B (p 1) y),
    contract_pair hp h.1 h.2, contract_pair hq h.1 h.2]
  unfold pairFn
  rw [show ![p 0,p 1] = p by funext i; fin_cases i <;> rfl]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
theorem mergeBase (A B : Blocks) (ha : A = X ∨ A = Y) (hb : B = X ∨ B = Y) :
    Merge A B (sand A B) ∧ traceSum (sand A B) S = tr (sand A B) S := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> unfold Merge <;> decide +kernel

def Cycle (A B C E : Blocks) : Prop :=
  Merge (sand A E) (sand C B) (sand (sand A E) (sand B C)) ∧
    traceSum (sand (sand A E) (sand B C)) S = tr (sand (sand A E) (sand B C)) S

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
private theorem mergeCycles :
    Cycle X Y X Y ∧ Cycle X Y Y X ∧ Cycle Y X X Y ∧ Cycle Y X Y X := by
  refine ⟨?_,?_,?_,?_⟩ <;> unfold Cycle Merge <;> decide +kernel

theorem Eval.add {α : Type} [MeasureSpace α] {f g : α → ℝ} {r t : ℝ}
    (h : Eval f r) (h' : Eval g t) : Eval (fun x => f x + g x) (r+t) :=
  ⟨h.1.fun_add h'.1, by rw [integral_add h.1 h'.1,h.2,h'.2]⟩

theorem Eval.sub {α : Type} [MeasureSpace α] {f g : α → ℝ} {r t : ℝ}
    (h : Eval f r) (h' : Eval g t) : Eval (fun x => f x - g x) (r-t) :=
  ⟨h.1.sub h'.1, by rw [integral_sub h.1 h'.1,h.2,h'.2]⟩

def BaseChecks : Prop := ∀ (A B : Blocks), (A = X ∨ A = Y) → (B = X ∨ B = Y) →
    Merge A B (sand A B) ∧ traceSum (sand A B) S = tr (sand A B) S

private theorem mass_piece (hb : BaseChecks) {A B C E : Blocks}
    (ha : A = X ∨ A = Y) (hd : B = X ∨ B = Y) (hc : C = X ∨ C = Y)
    (he : E = X ∨ E = Y) (h : Cycle A B C E) :
    Eval (fun x => productTerm A B x * (productTerm C E x - productTerm C E (x ∘ downSwap)))
      ((4 * Real.pi / D)^4 * ((piece A B C E).mass : ℝ)) := by
  have h₁ := direct_mass (hb A C ha hc).1 (hb B E hd he).1
  have h₂ := exchange_mass (hb A E ha he).1 (hb C B hc hd).1 h.1
  refine (h₁.sub h₂).eq (fun x => (mul_sub _ _ _).symm) ?_
  rw [(hb A C ha hc).2, (hb B E hd he).2, h.2]
  simp only [piece,Int.cast_sub,Int.cast_mul]
  ring

private theorem mass_expand :
    mass = (piece X Y X Y).mass + (piece X Y Y X).mass +
      (piece Y X X Y).mass + (piece Y X Y X).mass := by
  have he (a b c d : Parts) : ([a,b,c,d].map Parts.mass).foldl Int.add 0 =
      a.mass + b.mass + c.mass + d.mass := by
    change 0 + a.mass + b.mass + c.mass + d.mass = _
    rw [zero_add]
  exact he _ _ _ _

private theorem mass_of_checks (hb : BaseChecks)
    (hc : Cycle X Y X Y ∧ Cycle X Y Y X ∧ Cycle Y X X Y ∧ Cycle Y X Y X) :
    (∫ x, pairProduct X Y x * amplitude X Y x) =
      (4 * Real.pi / D)^4 * (mass : ℝ) := by
  have hx : X = X ∨ X = Y := Or.inl rfl
  have hy : Y = X ∨ Y = Y := Or.inr rfl
  have e := (((mass_piece hb hx hy hx hy hc.1).add (mass_piece hb hx hy hy hx hc.2.1)).add
    (mass_piece hb hy hx hx hy hc.2.2.1)).add (mass_piece hb hy hx hy hx hc.2.2.2)
  refine (e.eq (g := fun x => pairProduct X Y x * amplitude X Y x) (fun x => ?_) ?_).2
  · simp only [amplitude, pairProduct, productTerm, pairFn]
    ring
  · rw [mass_expand]
    simp only [Int.cast_add, mul_add]

theorem li_anion_mass :
    formMass liAnion = 12 * (4 * Real.pi)^4 * (mass : ℝ) / (D : ℝ)^4 := by
  rw [liAnion, trial_mass_reduction, mass_of_checks mergeBase mergeCycles, div_pow]
  ring

theorem li_anion_mass_pos : 0 < formMass liAnion := by
  have hm : 0 < (mass : ℝ) := by exact_mod_cast liCert.2.2.2.2.2.2.1
  have := D_pos
  rw [li_anion_mass]
  positivity

def angProd (a b : ℕ) (x y : Space) : ℝ :=
  35 * (2*(a:ℝ)+1) * (2*(b:ℝ)+1) * zonal a (hpsUnit x) y * zonal b (hpsUnit x) y

private theorem angProd_meas (a b : ℕ) :
    Measurable (Function.uncurry (angProd a b)) := by
  unfold Function.uncurry angProd zonal hpsUnit legendre
  fun_prop

private theorem angProd_bound (a b : ℕ) {x : Space} (hx : x ≠ 0) (y : Space) :
    ‖angProd a b x y‖ ≤ 35 * (2*(a:ℝ)+1) * (2*(b:ℝ)+1) := by
  unfold angProd
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ 35 * (2*(a:ℝ)+1) * (2*(b:ℝ)+1))]
  exact (mul_le_of_le_one_right (by positivity) (zonal_bound b (hpsUnit_norm hx) y)).trans
    (mul_le_of_le_one_right (by positivity) (zonal_bound a (hpsUnit_norm hx) y))

def multipole (l : ℕ) (s r : ℝ) := min s r ^ l / max s r ^ (l+1)

private theorem radial_outer {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (l n m : ℕ) :
    Integrable (fun p : ℝ × ℝ =>
      radialPrimitive (n+2) α p.1 * radialPrimitive (m+2) β p.2 * multipole l p.1 p.2) (dr.prod dr) := by
  let F (p : ℝ × ℝ) :=
    radialPrimitive (n+2) α p.1 * radialPrimitive (m+2) β p.2 * multipole l p.1 p.2
  have h : Integrable F (dr.prod dr) := by
    refine ((integrable_radial_moment (n+1) hα).mul_prod
      (integrable_radial_moment (m+2) hβ)).mono_nonneg
      (by unfold F radialPrimitive multipole; fun_prop) ?_ ?_
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with p hp hq
      have hs : 0 < p.1 := hp
      have hr : 0 < p.2 := hq
      unfold F radialPrimitive multipole
      have := lt_min hs hr
      have := hs.trans_le (le_max_left _ p.2)
      positivity
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with p hp hq
    have hs : 0 < p.1 := hp
    have hr : 0 < p.2 := hq
    have hmax := hs.trans_le (le_max_left _ p.2)
    have hle : p.1 * multipole l p.1 p.2 ≤ 1 := by
      rw [multipole, ← mul_div_assoc, div_le_one (by positivity), pow_succ, mul_comm p.1]
      exact mul_le_mul (pow_le_pow_left₀ (le_min hs.le hr.le) min_le_max l)
        (le_max_left _ _) hs.le (by positivity)
    unfold F radialPrimitive
    rw [pow_succ p.1 (n+1)]
    convert mul_le_of_le_one_right (by positivity :
      0 ≤ p.1^(n+1) * Real.exp (-α*p.1) * (p.2^(m+2) * Real.exp (-β*p.2))) hle using 1
    ring
  exact h

private theorem gaunt_potential (a b : ℕ) (ha : a ≤ 2) (hb : b ≤ 2)
    (m : ℕ) {β : ℝ} (hβ : 0 < β) {x : Space} (hx : x ≠ 0) :
    (∫ y, angProd a b x y * (radialPrimitive m β ‖y‖ / ‖x-y‖)) =
      4 * Real.pi * ∫ r in Ioi (0 : ℝ), radialPrimitive (m+2) β r *
        ∑ L : Fin 5, (gaunt35 a b L : ℝ) * multipole L.val ‖x‖ r := by
  have hn := newton_potential (radialPrimitive m β) (by unfold radialPrimitive; fun_prop)
    (radialPrimitive_weight _ _ hβ) x hx
  have hm : Measurable (angProd a b x) := by
    unfold angProd
    exact (measurable_const.mul (zonal_meas _ _)).mul (zonal_meas _ _)
  have hi := hn.1.bdd_mul hm.aestronglyMeasurable (Eventually.of_forall (angProd_bound a b hx))
  rw [HydrogenAngular.polar_integral hi, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  let v := hpsUnit x
  have hv := hpsUnit_norm hx
  have hs := norm_pos_iff.mpr hx
  have eg := gaunt_coulomb hv hr hs a b ha hb
  rw [show ‖x‖ • hpsUnit x = x from smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x] at eg
  let f (y : Space) := 35 * (2*(a:ℝ)+1) * (2*(b:ℝ)+1) * legendre a ⟪v,y⟫_ℝ *
      legendre b ⟪v,y⟫_ℝ * (1 / ‖r • y - x‖)
  have hsurf := surface_integral (f := f) (by unfold f legendre; fun_prop)
  have e (s : Sphere) :
      angProd a b x (r • s.val) * (radialPrimitive m β ‖r • s.val‖ / ‖x - r • s.val‖) =
        radialPrimitive m β r * f s.val := by
    unfold angProd zonal f v
    rw [hpsUnit_ray s hr, norm_smul, HydrogenAngular.unit, mul_one, Real.norm_of_nonneg hr.le,
        norm_sub_rev x]
    ring
  change (∫ y, f y ∂sphereLaw) = _ at eg
  simp_rw [e]
  rw [integral_const_mul, hsurf, eg, smul_eq_mul]
  simp only [multipole,min_comm ‖x‖ r,max_comm ‖x‖ r,radialPrimitive,pow_add]
  ring

theorem angular_radial_integral (a b : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) (n m : ℕ)
    {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) :
    (∫ x : Space, ∫ y : Space, angProd a b x y *
      (radialPrimitive n α ‖x‖ * radialPrimitive m β ‖y‖ / ‖x-y‖)) =
      (4 * Real.pi)^2 * ∑ L : Fin 5, (gaunt35 a b L : ℝ) * radialKernel L.val n m α β := by
  have hα' : 0 < (α:ℝ) := by exact_mod_cast hα
  have hβ' : 0 < (β:ℝ) := by exact_mod_cast hβ
  have hi (L : Fin 5) := (radial_outer hα' hβ' L.val n m).const_mul (gaunt35 a b L : ℝ)
  let g (s : ℝ) := radialPrimitive n α s * (4 * Real.pi *
    ∫ r in Ioi (0 : ℝ), radialPrimitive (m+2) β r *
      ∑ L : Fin 5, (gaunt35 a b L : ℝ) * multipole L.val s r)
  have e : (∫ x : Space, ∫ y : Space, angProd a b x y *
      (radialPrimitive n α ‖x‖ * radialPrimitive m β ‖y‖ / ‖x-y‖)) = ∫ x : Space, g ‖x‖ := by
    apply integral_congr_ae
    filter_upwards [Measure.ae_ne (volume : Measure Space) 0] with x hx
    unfold g
    rw [← gaunt_potential a b ha hb m hβ' hx, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  rw [e, integral_radial g, sq, mul_assoc (4 * Real.pi)]
  congr 1
  unfold radialKernel
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum]
  case hf => exact fun L _ => (hi L).integral_prod_left
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun L => (hi L).prod_right_ae)] with s hs
  rw [← integral_finsetSum]
  case hf => exact fun L _ => hs L
  unfold g
  simp only [← integral_const_mul, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun L _ => ?_
  unfold radialPrimitive multipole
  rw [pow_add s n]
  ring

theorem code_sum (l m : Fin 3) (i : Index l) (j : Index m) :
    (code l i + code m j) % 11 = code l i % 11 + code m j % 11 ∧
    code l i + code m j < 33 := by
  have hu : ∀ (l : Fin 3) (i : Index l), code l i % 11 ≤ 5 := by decide +kernel
  have hi := hu l i
  have hj := hu m j
  have hi' := (basis_bounds l i).1
  have hj' := (basis_bounds m j).1
  omega

theorem radial_pair (l m : Fin 3) (i : Index l) (j : Index m) (x : Space) :
    radial (code l i) x * radial (code m j) x =
      radialPrimitive ((code l i + code m j)%11) (rate (code l i + code m j)) ‖x‖ := by
  rw [(code_sum l m i j).1, rate_add, radial, radial, radialPrimitive_mul]

theorem gaunt_support (a b : Fin 3) (L : Fin 5) (h : gaunt35 a.val b.val L ≠ 0) :
    L.val ≤ a.val + b.val := by
  exact (show ∀ (a b : Fin 3) (L : Fin 5), gaunt35 a.val b.val L ≠ 0 →
    L.val ≤ a.val + b.val by decide +kernel) _ _ _ h

theorem pair_supported (a b : Fin 3) (i j : Index a) (k t : Index b) (L : Fin 5)
    (h : gaunt35 a.val b.val L ≠ 0) :
    supported L.val (code a i + code b k) (code a j + code b t) = true := by
  have hl := gaunt_support a b L h
  simp only [supported, Bool.and_eq_true, decide_eq_true_eq, (code_sum a b i k).1,
    (code_sum a b j t).1]
  have hi := (basis_bounds a i).2
  have hj := (basis_bounds a j).2
  have hk := (basis_bounds b k).2
  have ht := (basis_bounds b t).2
  omega

def coulombBasis (a b : Fin 3) (i j : Index a) (k t : Index b) (x y : Space) :=
  35 * (2*(a.val:ℝ)+1) * (2*(b.val:ℝ)+1) * basisPair a i j ![x,y] *
    basisPair b k t ![x,y] / ‖x-y‖

private theorem coulombBasis_fun (a b : Fin 3) (i j : Index a) (k t : Index b)
    (x y : Space) : coulombBasis a b i j k t x y =
      angProd a b x y *
      (radialPrimitive ((code a i + code b k)%11) (rate (code a i + code b k)) ‖x‖ *
       radialPrimitive ((code a j + code b t)%11) (rate (code a j + code b t)) ‖y‖ / ‖x-y‖) := by
  rw [← radial_pair, ← radial_pair, coulombBasis, basisPair_factor, basisPair_factor]
  unfold factor angProd
  ring

private theorem coulombBasis_int (a b : Fin 3) (i j : Index a) (k t : Index b) :
    Integrable (Function.uncurry (coulombBasis a b i j k t)) (volume.prod volume) := by
  have ha : 0 < (rate (code a i + code b k) : ℝ) := by exact_mod_cast rate_pos _
  have hb : 0 < (rate (code a j + code b t) : ℝ) := by exact_mod_cast rate_pos _
  have h := integrable_space_repulsion ((code a i+code b k)%11) ((code a j+code b t)%11) ha hb
  rw [Measure.volume_eq_prod] at h
  change Integrable (fun p : Space × Space => coulombBasis a b i j k t p.1 p.2) _
  simp only [coulombBasis_fun]
  exact h.bdd_mul (angProd_meas a b).aestronglyMeasurable
    ((Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne (volume : Measure Space) 0)).mono
      fun p hp => angProd_bound a b hp p.2)

theorem coulombBasis_eq (a b : Fin 3) (i j : Index a) (k t : Index b) :
    (∫ x, ∫ y, coulombBasis a b i j k t x y) =
      (4*Real.pi)^2 * ∑ L : Fin 5, (gaunt35 a b L : ℝ) *
        radialKernelReal L.val (code a i + code b k) (code a j + code b t) := by
  refine Eq.trans ?_ ((angular_radial_integral a b (by omega) (by omega)
    ((code a i + code b k)%11) ((code a j + code b t)%11) (rate_pos (code a i+code b k)) (rate_pos (code a j+code b t))).trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    exact coulombBasis_fun a b i j k t x y
  · congr 1
    refine Finset.sum_congr rfl fun L _ => ?_
    by_cases he : gaunt35 a b L = 0
    · simp [he]
    · rw [radialKernelReal, ite_eq_left (pair_supported a b i j k t L he)]

def weightW (a b : Fin 3) (u v : ℕ) : ℤ :=
  ∑ L : Fin 5, if gaunt35 a b L = 0 then 0 else
    (gaunt35 a b L : ℤ) * (kernel L u v : ℤ)

def evalW (A B : Blocks) : ℤ :=
  ∑ a : Fin 3, ∑ i : Index a, ∑ j : Index a,
    entry A a i j * (∑ b : Fin 3, ∑ k : Index b, ∑ t : Index b,
      entry B b k t * weightW a b (code a i + code b k) (code a j + code b t))

def WExact (A B : Blocks) : Prop :=
  evalW A B * (D : ℤ) = 35 * (scale : ℤ) * W A B

private theorem coulombBasis_eval (a b : Fin 3) (i j : Index a) (k t : Index b) :
    Eval (Function.uncurry (coulombBasis a b i j k t))
      ((4*Real.pi)^2 / scale * (weightW a b (code a i + code b k) (code a j + code b t) : ℝ)) := by
  have hi := coulombBasis_int a b i j k t
  refine ⟨by rw [Measure.volume_eq_prod]; exact hi, ?_⟩
  rw [Measure.volume_eq_prod,integral_prod _ hi]
  change (∫ x, ∫ y, coulombBasis a b i j k t x y) = _
  rw [coulombBasis_eq, weightW, Int.cast_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [radial_kernel_eq_cert _ _ _ (by omega) (code_sum a b i k).2 (code_sum a b j t).2]
  split
  · rename_i he
    simp [he]
  · rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
    ring

def withinIntegral (A B : Blocks) :=
  ∫ p : Space × Space, pairFn A p.1 p.2 * pairFn B p.1 p.2 / ‖p.1-p.2‖

private theorem within_half (A B : Blocks) (a : Fin 3) (i j : Index a) :
    Eval (fun p : Space × Space => ((2*(a.val:ℝ)+1) * (entry A a i j : ℝ) *
        basisPair a i j ![p.1,p.2]) * pairFn B p.1 p.2 / ‖p.1-p.2‖)
      ((4*Real.pi)^2 / (35 * scale) * ((entry A a i j : ℝ) *
        ↑(∑ b : Fin 3, ∑ k : Index b, ∑ t : Index b,
         entry B b k t * weightW a b (code a i + code b k) (code a j + code b t)))) := by
  have e := Eval.sum fun b => Eval.sum fun k => Eval.sum fun t =>
      (coulombBasis_eval a b i j k t).const_mul
        ((entry A a i j : ℝ) * entry B b k t / 35)
  refine e.eq (fun p => ?_) ?_
  · simp only [pairFn,geminal,Function.uncurry,coulombBasis,Finset.mul_sum,Finset.sum_div]
    iterate 3 refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  · simp only [Int.cast_sum, Int.cast_mul,Finset.mul_sum]
    iterate 3 refine Finset.sum_congr rfl fun _ _ => ?_
    ring

theorem within_integral (A B : Blocks) :
    withinIntegral A B = (4*Real.pi)^2 / (35 * scale) * (evalW A B : ℝ) := by
  have e := Eval.sum fun a => Eval.sum fun i => Eval.sum fun j => within_half A B a i j
  suffices Eval (fun p : Space × Space => pairFn A p.1 p.2 * pairFn B p.1 p.2 / ‖p.1-p.2‖)
      ((4*Real.pi)^2 / (35 * scale) * (evalW A B : ℝ)) from this.2
  refine e.eq (fun p => ?_) ?_
  · simp only [pairFn,geminal,Finset.sum_mul,Finset.sum_div]
  · simp only [evalW, Int.cast_sum, Int.cast_mul,Finset.mul_sum]

def evalJ (A B : Blocks) : ℤ :=
  ∑ a : Fin 3, ∑ i : Index a, ∑ j : Index a,
    (2*(a.val:ℤ)+1) * entry A a i j * (∑ b : Fin 3, ∑ k : Index b, ∑ t : Index b,
      (2*(b.val:ℤ)+1) * entry B b k t * (kernel 0 (code a i + code a j) (code b k + code b t) : ℤ))

def betweenIntegral (A B : Blocks) :=
  ∫ p : Space × Space, pairFn A p.1 p.1 * pairFn B p.2 p.2 / ‖p.1-p.2‖

private theorem diagonal_basis (a : Fin 3) (i j : Index a) (x : Space) (hx : x ≠ 0) :
    basisPair a i j ![x,x] = radialPrimitive ((code a i + code a j)%11)
      (rate (code a i + code a j)) ‖x‖ := by
  rw [← radial_pair, basisPair_factor, factor, zonal, real_inner_self_eq_norm_sq,
    hpsUnit_norm hx, one_pow, legendre_eval_one, one_mul]

private theorem directBasis_eval (a b : Fin 3) (i j : Index a) (k t : Index b) :
    Eval (fun p : Space × Space => basisPair a i j ![p.1,p.1] *
      basisPair b k t ![p.2,p.2] / ‖p.1-p.2‖)
      ((4*Real.pi)^2 / scale * (kernel 0 (code a i + code a j) (code b k + code b t) : ℝ)) := by
  let u := code a i + code a j
  let v := code b k + code b t
  have ha := rate_pos u
  have hb := rate_pos v
  have hi := integrable_space_repulsion (u%11) (v%11) (by exact_mod_cast ha : (0:ℝ) < rate u)
    (by exact_mod_cast hb : (0:ℝ) < rate v)
  have he : (fun p : Space × Space => basisPair a i j ![p.1,p.1] *
      basisPair b k t ![p.2,p.2] / ‖p.1-p.2‖) =ᵐ[volume]
      fun p => radialPrimitive (u%11) (rate u) ‖p.1‖ * radialPrimitive (v%11) (rate v) ‖p.2‖ /
        ‖p.1-p.2‖ := by
    rw [Measure.volume_eq_prod]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0:Space)),
      Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume (0:Space))] with p hp hq
    rw [diagonal_basis _ _ _ _ hp,diagonal_basis _ _ _ _ hq]
  refine ⟨hi.congr he.symm, (integral_congr_ae he).trans ?_⟩
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  change (∫ x : Space, ∫ y : Space, radialPrimitive (u%11) (rate u) ‖x‖ *
    radialPrimitive (v%11) (rate v) ‖y‖ / ‖x-y‖) = _
  have hk := radial_kernel_eq_cert 0 u v (by decide) (code_sum a a i j).2 (code_sum b b k t).2
  rw [radialKernelReal, ite_eq_left (by simp [supported]),
    radialKernel_triangles _ _ _ (by omega) (by omega) ha hb] at hk
  simp only [Nat.sub_zero,add_zero] at hk
  rw [space_repulsion _ _ ha hb, hk]
  change _ = (4*Real.pi)^2 / scale * (kernel 0 u v : ℝ)
  ring

theorem between_integral (A B : Blocks) :
    betweenIntegral A B = (4*Real.pi)^2 / scale * (evalJ A B : ℝ) := by
  have e := Eval.sum fun a => Eval.sum fun i => Eval.sum fun j =>
    Eval.sum fun b => Eval.sum fun k => Eval.sum fun t =>
      (directBasis_eval a b i j k t).const_mul
        ((2*(a.val:ℝ)+1) * entry A a i j * ((2*(b.val:ℝ)+1) * entry B b k t))
  suffices Eval (fun p : Space × Space => pairFn A p.1 p.1 * pairFn B p.2 p.2 / ‖p.1-p.2‖)
      ((4*Real.pi)^2 / scale * (evalJ A B : ℝ)) from this.2
  refine e.eq (fun p => ?_) ?_
  · simp only [pairFn,geminal,Finset.sum_mul]
    simp only [Finset.mul_sum,Finset.sum_div]
    iterate 6 refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  · simp only [evalJ,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Int.cast_add,Int.cast_ofNat,
      Int.cast_one,Finset.mul_sum]
    iterate 6 refine Finset.sum_congr rfl fun _ _ => ?_
    ring

theorem pairMoment_succ (u v k : ℕ) :
    (zeta u + zeta v)*pairMoment u v (k+1) =
      (↑(u%11 + v%11 + k + 1) : ℝ)*pairMoment u v k := by
  have hu := zeta_pos u
  have hv := zeta_pos v
  unfold pairMoment
  rw [← Nat.add_assoc (u%11 + v%11) k 1, Nat.factorial_succ,
    pow_succ (zeta u + zeta v) (u%11 + v%11 + k + 1),Nat.cast_mul]
  field_simp

theorem kinetic_matrix (l : Fin 3) (i j : Index l) :
    let u := code l i
    let v := code l j
    let n := (↑(u%11) : ℝ)
    let m := (↑(v%11) : ℝ)
    (entry H l i j : ℝ) / D =
      ((n*m + (l.val:ℝ)*(l.val+1))*pairMoment u v 0 -
        (n*zeta v + m*zeta u + 6)*pairMoment u v 1 +
        zeta u*zeta v*pairMoment u v 2)/2 := by
  dsimp only
  rw [one_exact]
  have h₀ := pairMoment_succ (code l i) (code l j) 0
  have h₁ := pairMoment_succ (code l i) (code l j) 1
  norm_num at h₀ h₁
  linear_combination ((↑(code l j%11):ℝ) / 2) * h₀ - (zeta (code l j)/2) * h₁

def polyDeriv (l : ℕ) (x : ℝ) : ℝ :=
  match l with
  | 1 => 1
  | 2 => 3*x
  | _ => 0

theorem legendre_deriv (l : ℕ) (hl : l ≤ 2) (x : ℝ) :
    HasDerivAt (legendre l) (polyDeriv l x) x := by
  interval_cases l
  · simp only [show legendre 0 = fun _ => 1 from funext legendre_zero,polyDeriv]
    exact hasDerivAt_const x 1
  · simp only [show legendre 1 = id from funext legendre_one,polyDeriv]
    exact hasDerivAt_id x
  · rw [show legendre 2 = fun y => (3*y^2-1)/2 from funext legendre_two]
    convert ((((hasDerivAt_id' x).pow 2).const_mul 3).sub_const 1).div_const 2 using 1
    simp [polyDeriv]
    ring

def dcoef (l : Fin 3) : Fin 3 → ℝ :=
  match l.val with
  | 1 => ![1,0,0]
  | 2 => ![0,3,0]
  | _ => 0

def tcoef (l : Fin 3) : Fin 3 → ℝ :=
  match l.val with
  | 1 => ![0,1,0]
  | 2 => ![1,0,2]
  | _ => 0

def linearP (c : Fin 3 → ℝ) (t : ℝ) := ∑ i : Fin 3, c i * legendre i.val t

private theorem dcoef_eq (l : Fin 3) (t : ℝ) : linearP (dcoef l) t = polyDeriv l t := by
  fin_cases l <;> norm_num [linearP,dcoef,Fin.sum_univ_three,legendre_zero,legendre_one,polyDeriv]

private theorem tcoef_eq (l : Fin 3) (t : ℝ) :
    linearP (tcoef l) t = t * polyDeriv l t := by
  fin_cases l <;>
    norm_num [linearP,tcoef,Fin.sum_univ_three,legendre_zero,legendre_one,legendre_two,polyDeriv]
  ring

def pGram (c d : Fin 3 → ℝ) (t : ℝ) :=
  ∑ i, c i * d i * (1 / (2 * (i.val:ℝ) + 1) * legendre i.val t)

private theorem linearP_integral (c d : Fin 3 → ℝ) {v w : Space}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    Integrable (fun x => linearP c ⟪v,x⟫_ℝ * linearP d ⟪w,x⟫_ℝ) sphereLaw ∧
    (∫ x, linearP c ⟪v,x⟫_ℝ * linearP d ⟪w,x⟫_ℝ ∂sphereLaw) = pGram c d ⟪v,w⟫_ℝ := by
  have hi (i j : Fin 3) : Integrable (fun x =>
      c i * legendre i.val ⟪v,x⟫_ℝ * (d j * legendre j.val ⟪w,x⟫_ℝ)) sphereLaw := by
    refine (integrable_const (|c i| * |d j|)).mono' (by unfold legendre; fun_prop) ?_
    filter_upwards [sphereLaw_unit] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have h (n : ℕ) (y : Space) (hy : ‖y‖ = 1) : |legendre n ⟪y,x⟫_ℝ| ≤ 1 :=
      abs_legendre_le_one _ (by simpa [hy,hx] using abs_real_inner_le_norm y x)
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (h _ v hv))
      (mul_le_of_le_one_right (abs_nonneg _) (h _ w hw)) (by positivity) (abs_nonneg _)
  simp only [linearP,Finset.sum_mul]
  simp only [Finset.mul_sum]
  have hi' (i : Fin 3) := integrable_finsetSum Finset.univ fun j _ => hi i j
  refine ⟨integrable_finsetSum _ (fun i _ => hi' i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi' i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp_rw [mul_mul_mul_comm (c i) (legendre _ _) (d _) (legendre _ _),
    integral_const_mul,unit_prod hv hw]
  simp [← Fin.ext_iff]

def tangentPair (a b : Fin 3) (v w x : Space) :=
  (⟪v,w⟫_ℝ - ⟪v,x⟫_ℝ * ⟪w,x⟫_ℝ) * polyDeriv a ⟪v,x⟫_ℝ * polyDeriv b ⟪w,x⟫_ℝ

theorem angular_kinetic (a b : Fin 3) {v w : Space} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    (∫ x, tangentPair a b v w x ∂sphereLaw) =
      if a = b then (a.val:ℝ)*(a.val+1) * (1 / (2*(a.val:ℝ)+1) * legendre a.val ⟪v,w⟫_ℝ)
      else 0 := by
  have h := linearP_integral (dcoef a) (dcoef b) hv hw
  have h' := linearP_integral (tcoef a) (tcoef b) hv hw
  have he (x : Space) : tangentPair a b v w x =
      ⟪v,w⟫_ℝ * (linearP (dcoef a) ⟪v,x⟫_ℝ * linearP (dcoef b) ⟪w,x⟫_ℝ) -
        linearP (tcoef a) ⟪v,x⟫_ℝ * linearP (tcoef b) ⟪w,x⟫_ℝ := by
    simp only [tangentPair,dcoef_eq,tcoef_eq]
    ring
  simp_rw [he]
  rw [integral_sub (h.1.const_mul _) h'.1, integral_const_mul,h.2,h'.2]
  fin_cases a <;> fin_cases b <;>
    norm_num [pGram,tcoef,dcoef,Fin.sum_univ_three,legendre_zero,legendre_one,legendre_two] <;>
    ring

theorem solid_smooth (l : Fin 3) (v : Space) : ContDiff ℝ ∞ (Q l v) := by
  fin_cases l
  · exact contDiff_const
  · exact contDiff_const.inner ℝ contDiff_id
  · change ContDiff ℝ ∞ (fun x : Space => 3/2 * ⟪v,x⟫_ℝ^2 - 1/2 * ‖v‖^2 * ‖x‖^2)
    simp_rw [← real_inner_self_eq_norm_sq]
    exact (contDiff_const.mul ((contDiff_const.inner ℝ contDiff_id).pow 2)).sub
      (contDiff_const.mul (contDiff_id.inner ℝ contDiff_id))

def solidGrad (l : ℕ) (v x : Space) (a : Fin 3) : ℝ :=
  match l with
  | 1 => v a
  | 2 => 3 * ⟪v,x⟫_ℝ * v a - ‖v‖^2 * x a
  | _ => 0

private theorem solid_derivative (l : Fin 3) (v x : Space) (a : Fin 3) :
    fderiv ℝ (Q l v) x (spaceDirections a) = solidGrad l v x a := by
  let d := spaceDirections a
  have h : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x
  have hu : HasDerivAt (fun t : ℝ => ⟪v,x+t • d⟫_ℝ) (v a) 0 := by
    simpa [d,spaceDirections,EuclideanSpace.inner_single_right] using
      (hasDerivAt_const (0:ℝ) v).inner ℝ h
  have hn : HasDerivAt (fun t : ℝ => ‖x+t • d‖^2) (2*x a) 0 := by
    simpa [d,spaceDirections,EuclideanSpace.inner_single_right] using h.norm_sq
  rw [← ((solid_smooth l v).differentiable (by simp) x).lineDeriv_eq_fderiv]
  apply HasLineDerivAt.lineDeriv
  fin_cases l
  · exact hasDerivAt_const _ _
  · exact hu
  · change HasDerivAt (fun t : ℝ => 3/2 * ⟪v,x+t • d⟫_ℝ^2 - 1/2 * ‖v‖^2 * ‖x+t • d‖^2)
      (3 * ⟪v,x⟫_ℝ * v a - ‖v‖^2 * x a) 0
    convert ((hu.pow 2).const_mul (3/2)).sub (hn.const_mul (1/2 * ‖v‖^2)) using 1
    simp
    ring

private theorem solid_regular (l : Fin 3) {v : Space} (hv : ‖v‖ = 1)
    (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Slater.Regular (stoOrbital (Q l v) n a) := by
  refine sto_regular _ (solid_smooth l v) ⟨4,2,by norm_num,by norm_num,?_,?_⟩ n ha
  · intro x
    have hx : ‖hpsUnit x‖ ≤ 1 := by
      by_cases h : x = 0
      · simp [h,hpsUnit]
      · exact (hpsUnit_norm h).le
    have hu : hpsUnit v = v := by simp [hpsUnit,hv]
    rw [Q_homogeneous _ _ _ (by omega),hv,one_mul,hu,abs_mul, abs_of_nonneg
      (show 0 ≤ ‖x‖^l.val by positivity),Real.rpow_two]
    have he := abs_legendre_le_one l.val (show |⟪v,hpsUnit x⟫_ℝ| ≤ 1 by
      exact (abs_real_inner_le_norm v (hpsUnit x)).trans (by simpa [hv] using hx))
    refine (mul_le_of_le_one_right (by positivity) he).trans ?_
    fin_cases l <;> norm_num <;> nlinarith [norm_nonneg x,sq_nonneg ‖x‖]
  · intro i x
    have hx : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
    have hv' : |v i| ≤ 1 := (show |v i| ≤ ‖v‖ from PiLp.norm_apply_le v i).trans_eq hv
    have hi : |⟪v,x⟫_ℝ| ≤ ‖x‖ := by simpa [hv] using abs_real_inner_le_norm v x
    rw [solid_derivative, Real.rpow_two]
    fin_cases l <;> norm_num [solidGrad,hv]
    · positivity
    · nlinarith [norm_nonneg x,sq_nonneg ‖x‖]
    · refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
      have h := mul_le_of_le_one_right (show 0 ≤ 3 * |⟪v,x⟫_ℝ| by positivity) hv'
      nlinarith [norm_nonneg x,sq_nonneg ‖x‖]

def factorOrbital (l : Fin 3) (i : Index l) (v : Space) : Slater.Orbital :=
  stoOrbital (Q l v) (code l i % 11 - l.val) (zeta (code l i))

theorem factor_regular (l : Fin 3) (i : Index l) {v : Space} (hv : ‖v‖ = 1) :
    Slater.Regular (factorOrbital l i v) :=
  solid_regular l hv _ (zeta_pos _)

theorem factor_value (l : Fin 3) (i : Index l) {v : Space} (hv : ‖v‖ = 1) (x : Space) :
    (factorOrbital l i v).f x = factor l i v x := by
  have e : hpsUnit v = v := by simp [hpsUnit,hv]
  simp only [factorOrbital,stoOrbital,factor,zonal,radial,radialPrimitive]
  rw [Q_homogeneous _ _ _ (by omega), hv, one_mul, e,
    show ‖x‖^(code l i % 11) = ‖x‖^l.val * ‖x‖^(code l i % 11-l.val) by
      rw [← pow_add,Nat.add_sub_of_le (basis_bounds l i).2]]
  ring

def angularD (l : Fin 3) (v u : Space) (a : Fin 3) :=
  polyDeriv l ⟪v,u⟫_ℝ * (v a - ⟪v,u⟫_ℝ * u a)

def radialD (n : ℕ) (ζ r : ℝ) := (n:ℝ) - ζ*r

theorem factor_deriv_ray (l : Fin 3) (i : Index l) {v u : Space}
    (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (a : Fin 3) {r : ℝ} (hr : 0 < r) :
    (factorOrbital l i v).df a (r • u) =
      radialPrimitive (code l i%11) (zeta (code l i)) r / r *
        (angularD l v u a + legendre l ⟪v,u⟫_ℝ * radialD (code l i%11) (zeta (code l i)) r * u a) := by
  let x := r • u
  let d := spaceDirections a
  let f := fun t : ℝ => x + t • d
  let n := code l i%11
  let ζ := zeta (code l i)
  have hx : ‖x‖ = r := by simp [x,norm_smul,hu,abs_of_pos hr]
  have h₀ : f 0 = x := by simp [f]
  have h : HasDerivAt f d 0 := by
    simpa [f] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add x
  have hn : HasDerivAt (fun t => ‖f t‖) (u a) 0 := by
    have h' := h.norm_sq.sqrt (by rw [h₀,hx]; positivity)
    simp only [Real.sqrt_sq,norm_nonneg,h₀,hx,d,spaceDirections,
      EuclideanSpace.inner_single_right] at h'
    convert h' using 1
    simp [x,Real.sqrt_sq hr.le]
    field_simp
  have hv' : HasDerivAt (fun t => ⟪v, f t⟫_ℝ) (v a) 0 := by
    simpa [d,spaceDirections,EuclideanSpace.inner_single_right] using
      (hasDerivAt_const (0:ℝ) v).inner ℝ h
  have hz : HasDerivAt (fun t => ⟪v,hpsUnit (f t)⟫_ℝ)
      ((v a-⟪v,u⟫_ℝ * u a)/r) 0 := by
    simp only [hpsUnit,real_inner_smul_right,← div_eq_inv_mul]
    convert hv'.div hn (by rw [h₀,hx]; exact hr.ne') using 1
    rw [h₀,hx,show ⟪v,x⟫_ℝ = r * ⟪v,u⟫_ℝ by simp [x,real_inner_smul_right]]
    field_simp
  have e : hpsUnit x = u := by rw [hpsUnit,hx]; exact inv_smul_smul₀ hr.ne' _
  have hline := ((legendre_deriv l.val (by omega) _).comp 0 hz).mul
    ((radialPrimitive_deriv n ζ _).comp 0 hn)
  have hL : HasLineDerivAt ℝ (factor l i v)
      (radialPrimitive n ζ r / r *
        (angularD l v u a + legendre l ⟪v,u⟫_ℝ * radialD n ζ r * u a)) x d := by
    unfold HasLineDerivAt
    convert hline using 1 <;> try rfl
    simp only [Function.comp_apply,h₀,hx,e]
    have es : radialSlope n ζ r = radialPrimitive n ζ r / r * radialD n ζ r := by
      unfold radialSlope radialPrimitive radialD
      cases n with
      | zero => simp; field_simp
      | succ n =>
        rw [Nat.succ_sub_one,pow_succ]
        field_simp
    rw [es]
    unfold angularD
    ring
  have hQ := solid_smooth l v
  have hR : DifferentiableAt ℝ (fun y : Space => radialPrimitive (n-l.val) ζ ‖y‖) x :=
    (radialPrimitive_deriv (n-l.val) ζ _).differentiableAt.comp x
      (differentiableAt_id.norm ℝ (norm_pos_iff.mp (hx.symm ▸ hr : 0 < ‖x‖)))
  have hP := hQ.differentiable (by simp) x
  rw [← show (factorOrbital l i v).f = factor l i v from funext (factor_value l i hv)] at hL
  have hf := (hP.mul hR).lineDeriv_eq_fderiv (v := d)
  have eq := hL.lineDeriv.symm.trans hf
  rw [fderiv_mul hP hR, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ← hR.lineDeriv_eq_fderiv, show d = EuclideanSpace.single a 1 by rfl, slater_lineDeriv _ _ a x (norm_pos_iff.mp (hx.symm ▸ hr :
      0 < ‖x‖)), mul_comm (radialPrimitive _ _ _)] at eq
  exact eq.symm

theorem inner_sum (u v : Space) : ∑ a, u a * v a = ⟪u,v⟫_ℝ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]

end RealLiAnionIntegrals
end
end AtomicIonization.Unconditional
