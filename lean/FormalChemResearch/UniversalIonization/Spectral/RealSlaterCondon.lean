module

public import FormalChemResearch.UniversalIonization.Spectral.RealSlaterCondon.Part02

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian SecondPeriod.SlaterTrials
noncomputable section
set_option maxHeartbeats 1200000
namespace Slater
variable {N : ℕ}
open Shell
open scoped Topology InnerProductSpace
private theorem kin_v {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    kinetic (projected a b) = area * ↑(kin (valence a b) 0) := by
  let c : ℝ := projection a b
  let v (x : Space) := R 0 b x - (b : ℝ) * R 1 b x + c * (a : ℝ) * R 0 a x
  rw [kinetic_rad (reg_proj ha hb) v (by
    intro d x
    simp [projected, difference, radialOrb, scaled, slope, v, c, radialSlope, R]
    ring)]
  have h₀ := massR 0 (add_pos hb hb)
  have h₁ := (massR 1 (add_pos hb hb)).scale (-2 * (b : ℝ))
  have h₂ := (massR 2 (add_pos hb hb)).scale ((b : ℝ)^2)
  have h₃ := (massR 0 (add_pos ha hb)).scale (2 * c * (a : ℝ))
  have h₄ := (massR 1 (add_pos ha hb)).scale (-2 * b * c * (a : ℝ))
  have h₅ := (massR 0 (add_pos ha ha)).scale ((c * (a : ℝ))^2)
  have ht : kin (valence a b) 0 = moment 2 (b+b) - 2*b*moment 3 (b+b) + b^2*moment 4 (b+b) +
      2*projection a b*a*moment 2 (a+b) - 2*b*projection a b*a*moment 3 (a+b) +
      (projection a b*a)^2*moment 2 (a+a) := by
    norm_num [kin, valence, derivative, overlap, add_comm b a, moment, Nat.factorial]
    field_simp
    ring
  rw [ht]
  have e := ((((h₀.add h₁).add h₂).add h₃).add h₄).add h₅
  refine Eq.trans ?_ (e.2.trans ?_)
  · apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp only [v]
    rw [← prodR 0 0 b b, ← prodR 0 1 b b, ← prodR 1 1 b b,
      ← prodR 0 0 a b, ← prodR 0 1 a b, ← prodR 0 0 a a]
    ring
  · unfold c
    push_cast
    ring

private theorem coord_avg (g : Space → ℝ) (hg : Iso g)
    (hi : ∀ i : Fin 3, Integrable fun x : Space => (x i)^2 * g x) (i : Fin 3) :
    (∫ x : Space, (x i)^2 * g x) = (∫ x : Space, ‖x‖^2 * g x) / 3 := by
  have h (j : Fin 3) : (∫ x : Space, (x j)^2 * g x) = ∫ x : Space, (x i)^2 * g x := by
    let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap j i)
    have he (x : Space) : e x j = x i := by
      change x ((Equiv.swap j i).symm j) = x i
      simp
    rw [← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding]
    simp_rw [he, hg e]
  have he := integral_finsetSum Finset.univ (fun j _ => hi j)
  simp only [← Finset.sum_mul, sq_norm, h, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at he
  linarith only [he]

private theorem coord_integral (g : Space → ℝ) (hg : Iso g)
    (hn : ∀ x, 0 ≤ g x) (hm : Measurable g) {z : ℝ}
    (hi : Eval (fun x => ‖x‖^2 * g x) z) (i : Fin 3) :
    Eval (fun x : Space => (x i)^2 * g x) (z/3) := by
  have h (j : Fin 3) : Integrable fun x : Space => (x j)^2 * g x := by
    refine hi.1.mono_nonneg (by apply Measurable.aestronglyMeasurable; fun_prop)
      (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (hn _))
      (Eventually.of_forall fun x => mul_le_mul_of_nonneg_right ?_ (hn _))
    exact (sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le x j))
  exact ⟨h i,(coord_avg g hg h i).trans (by rw [hi.2])⟩

private theorem coord_p {d : ℚ} (hd : 0 < d) (i : Fin 3) :
    Eval (fun x : Space => x i ^ 2 * R 0 (d+d) x)
      (area * ↑(moment 4 (d+d)) / 3) := by
  refine coord_integral _ (Iso.R _ _) (by intro x; unfold R radialPrimitive; positivity)
    (decay_R _ (add_pos hd hd)).1 ?_ i
  exact (massR 2 (add_pos hd hd)).eq (fun x => by simp [R,radialPrimitive]) rfl

private theorem coord_p_div {d : ℚ} (hd : 0 < d) (i : Fin 3) :
    Eval (fun x : Space => x i ^ 2 * (R 0 (d+d) x / ‖x‖))
      (area * ↑(moment 3 (d+d)) / 3) := by
  refine coord_integral (fun x => R 0 (d+d) x / ‖x‖)
    (by intro e x; simp [R]) (by intro x; unfold R radialPrimitive; positivity)
    (by unfold R radialPrimitive; fun_prop) ?_ i
  exact (nuclearR 2 (add_pos hd hd)).eq (fun x => by simp [R,radialPrimitive,mul_div_assoc]) rfl

private theorem mass_p {d : ℚ} (hd : 0 < d) (i : Fin 3) :
    orbitalMass (cartesian d i) = area/3 * ↑(overlap (angular d) (angular d) 2) := by
  unfold orbitalMass
  refine Eq.trans ?_ ((coord_p hd i).2.trans ?_)
  · apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [cartesian, X, ← prodR 0 0 d d]
      ring
  norm_num [overlap,angular]
  ring

private theorem nuc_p {d : ℚ} (hd : 0 < d) (i : Fin 3) :
    nuclear (cartesian d i) = area/3 * ↑(overlap (angular d) (angular d) 1) := by
  unfold nuclear
  refine Eq.trans ?_ ((coord_p_div hd i).2.trans ?_)
  · apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [cartesian, X, ← prodR 0 0 d d]
      ring
  norm_num [overlap,angular]
  ring

private theorem kin_p {d : ℚ} (hd : 0 < d) (i : Fin 3) :
    kinetic (cartesian d i) = area/3 * ↑(kin (angular d) 1) := by
  have hi (j : Fin 3) : Integrable fun x => (cartesian d i).df j x ^ 2 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      ((regular_p hd i).2.1 j).norm.integrable_sq
  rw [kinetic, ← integral_finsetSum _ (fun j _ => hi j)]
  have he := ((massR 0 (add_pos hd hd)).add
    ((coord_p_div hd i).scale (-2 * (d:ℝ)))).add ((coord_p hd i).scale ((d:ℝ)^2))
  refine Eq.trans ?_ (he.2.trans ?_)
  · apply integral_congr_ae
    filter_upwards [Measure.ae_ne (volume : Measure Space) 0] with x hx
    have h (j : Fin 3) : (cartesian d i).df j x ^ 2 =
        (if i = j then R 0 (d+d) x else 0) +
        (if i = j then -2 * (d:ℝ) * (x i^2 * (R 0 (d+d) x / ‖x‖)) else 0) +
        (d:ℝ)^2 * (x i^2 * R 0 (d+d) x) * (x j^2 / ‖x‖^2) := by
      rw [← prodR 0 0 d d]
      by_cases hji : i = j
      · subst j
        simp [cartesian,dX,slope,radialSlope,X,U,R]
        ring
      simp [cartesian,dX,slope,radialSlope,X,U,R,hji]
      ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, ← Finset.mul_sum, ← Finset.sum_div, sq_norm,
      div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hx)), mul_one]
  · norm_num [kin,angular,derivative,overlap,moment,Nat.factorial]
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    field_simp
    ring

def normalized (u : Orbital) := scaled (Real.sqrt (orbitalMass u))⁻¹ u

private theorem mass_pos {u : Orbital} (hu : Regular u)
    (hc : Continuous u.f) {x : Space} (hx : u.f x ≠ 0) : 0 < orbitalMass u := by
  apply integral_pos_of_integrable_nonneg_ne_zero (hc.pow 2) _
    (fun y => sq_nonneg (u.f y)) (pow_ne_zero 2 hx)
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using! hu.1.norm.integrable_sq

private theorem ms_pos {a : ℚ} (ha : 0 < a) : 0 < orbitalMass (radialOrb 0 a) := by
  apply mass_pos (regular_radial 0 ha) _ (x := 0)
  · simp [radialOrb, R, radialPrimitive]
  · unfold radialOrb R radialPrimitive
    fun_prop

private theorem mv_pos {a b : ℚ} (ha : 0 < a) (hb : 0 < b) : 0 < orbitalMass (projected a b) := by
  have hp : (projection a b : ℝ) ≠ 0 := by
    exact_mod_cast (show (projection a b : ℚ) ≠ 0 by unfold projection; positivity)
  apply mass_pos (reg_proj ha hb) _ (x := 0)
  · simp [projected, difference, scaled, radialOrb, R, radialPrimitive, hp]
  · simp only [projected, difference, scaled, radialOrb, R, radialPrimitive]
    fun_prop

private theorem mp_pos {d : ℚ} (hd : 0 < d) (i : Fin 3) : 0 < orbitalMass (cartesian d i) := by
  rw [mass_p hd]
  norm_num [overlap, angular, area, moment, Nat.factorial]
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  positivity

private theorem energy_normalized {u : Orbital} (hu : 0 < orbitalMass u)
    (l : List Primitive) (ell Z : ℕ) (A : ℝ)
    (hm : orbitalMass u = A * ↑(overlap l l 2))
    (hn : nuclear u = A * ↑(overlap l l 1))
    (hk : kinetic u = A * ↑(kin l ell)) :
    oneEnergy Z (normalized u) = ↑(oneBody Z ell l) := by
  have e : oneEnergy Z (normalized u) =
      (kinetic u / 2 - Z * nuclear u) / orbitalMass u := by
    simp only [oneEnergy, normalized, scaled, kinetic, nuclear, mul_pow, inv_pow,
      Real.sq_sqrt hu.le, mul_div_assoc, integral_const_mul, ← Finset.mul_sum]
    ring
  rw [e, hk, hn, hm]
  have ha : A ≠ 0 := left_ne_zero_of_mul (hm.symm.trans_ne hu.ne')
  unfold kin oneBody
  push_cast
  ring_nf
  field_simp

private theorem direct_normalized {u v : Orbital} (hu : 0 < orbitalMass u) (hv : 0 < orbitalMass v) :
    direct (normalized u) (normalized v) = direct u v / (orbitalMass u * orbitalMass v) := by
  unfold normalized direct scaled
  dsimp only
  have h (w : Orbital) (hw : 0 < orbitalMass w) (x : Space) :
      (Real.sqrt (orbitalMass w))⁻¹ * w.f x * ((Real.sqrt (orbitalMass w))⁻¹ * w.f x) =
        (orbitalMass w)⁻¹ * (w.f x * w.f x) := by
    rw [mul_mul_mul_comm, ← sq, inv_pow, Real.sq_sqrt hw.le]
  simp_rw [h u hu, h v hv]
  rw [Cscale, CscaleR]
  simp [div_eq_mul_inv, mul_assoc, mul_comm]

private theorem exchange_normalized {u v : Orbital} (hu : 0 < orbitalMass u) (hv : 0 < orbitalMass v) :
    exchange (normalized u) (normalized v) = exchange u v / (orbitalMass u * orbitalMass v) := by
  let c (w : Orbital) := (Real.sqrt (orbitalMass w))⁻¹
  change coulomb (fun x => c u * u.f x * (c v * v.f x))
    (fun x => c v * v.f x * (c u * u.f x)) = _
  simp_rw [mul_mul_mul_comm (c u) (u.f _) (c v), mul_mul_mul_comm (c v) (v.f _) (c u)]
  rw [Cscale, CscaleR, ← mul_assoc, mul_comm (c v) (c u), ← sq, mul_pow]
  simp only [c, inv_pow, Real.sq_sqrt hu.le, Real.sq_sqrt hv.le]
  simp [exchange, div_eq_mul_inv, mul_assoc, mul_comm]

def raw (l r : List Primitive) (k : ℕ) (ex : Bool) : ℚ :=
  let L := if ex then product l r else product l l
  let R := if ex then product l r else product r r
  (L.flatMap fun (c,i,a) => R.map fun (e,j,b) =>
    c*e*(triangular (i-k-1) (j+k) a b + triangular (j-k-1) (i+k) b a)).sum

private theorem fraction {a b x : ℝ} {c d : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (q : ℚ)
    (h : x = a*b*↑q) :
    x / (a*↑c * (b*↑d)) = ↑(q/(c*d)) := by
  rw [h, mul_mul_mul_comm a (c:ℝ), mul_div_mul_left _ _ (mul_ne_zero ha hb)]
  push_cast
  rfl

private theorem area_ne : area ≠ 0 := by unfold area; positivity
private theorem third_ne : area/3 ≠ 0 := div_ne_zero area_ne (by norm_num)

private theorem core_density (a : ℚ) :
    (fun x => (radialOrb 0 a).f x * (radialOrb 0 a).f x) = R 0 (a+a) := by
  funext x
  exact prodR 0 0 a a x

def valD (a b : ℚ) (x : Space) :=
  R 2 (b+b) x + (-2 * (projection a b : ℝ)) * R 1 (a+b) x +
      (projection a b : ℝ)^2 * R 0 (a+a) x

private theorem val_density (a b : ℚ) :
    (fun x => (projected a b).f x * (projected a b).f x) = valD a b := by
  funext x
  rw [← sq]
  exact s_sq a b x

private theorem val_decay {a b : ℚ} (ha : 0 < a) (hb : 0 < b) : Decays (valD a b) :=
  ((decay_R 2 (add_pos hb hb)).add ((decay_R 1 (add_pos ha hb)).scale _)).add
    ((decay_R 0 (add_pos ha ha)).scale _)

private theorem val_iso (a b : ℚ) : Iso (valD a b) := by
  intro e x
  simp [valD,R]

private theorem val_C {a b : ℚ} (ha : 0 < a) (hb : 0 < b)
    {g : Space → ℝ} (hg : Decays g) :
    coulomb (valD a b) g =
      coulomb (R 2 (b+b)) g + (-2 * (projection a b : ℝ)) * coulomb (R 1 (a+b)) g +
      (projection a b : ℝ)^2 * coulomb (R 0 (a+a)) g := by
  unfold valD
  rw [Cadd ((decay_R 2 (add_pos hb hb)).add ((decay_R 1 (add_pos ha hb)).scale _))
    ((decay_R 0 (add_pos ha ha)).scale _) hg,
    Cadd (decay_R 2 (add_pos hb hb)) ((decay_R 1 (add_pos ha hb)).scale _) hg,
    Cscale, Cscale]

private theorem C_val {a b : ℚ} (ha : 0 < a) (hb : 0 < b)
    {g : Space → ℝ} (hg : Decays g) :
    coulomb g (valD a b) =
      coulomb g (R 2 (b+b)) + (-2 * (projection a b : ℝ)) * coulomb g (R 1 (a+b)) +
      (projection a b : ℝ)^2 * coulomb g (R 0 (a+a)) := by
  rw [coulomb_flip, val_C ha hb hg, coulomb_flip _ g, coulomb_flip (R 1 _) g,
    coulomb_flip (R 0 _) g]

private theorem j11_eval {a : ℚ} (ha : 0 < a) :
    direct (normalized (radialOrb 0 a)) (normalized (radialOrb 0 a)) =
      ↑(repulsion (core a) (core a) 0 false) := by
  rw [direct_normalized (ms_pos ha) (ms_pos ha), mass_s ha]
  refine fraction area_ne area_ne (raw (core a) (core a) 0 false) ?_
  rw [direct,core_density,Crad _ _ (add_pos ha ha) (add_pos ha ha)]
  norm_num [raw,core,product,shell,sq]

private theorem j12_eval {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    direct (normalized (radialOrb 0 a)) (normalized (projected a b)) =
      ↑(repulsion (core a) (valence a b) 0 false) := by
  have aa := add_pos ha ha
  have ab := add_pos ha hb
  have bb := add_pos hb hb
  rw [direct_normalized (ms_pos ha) (mv_pos ha hb), mass_s ha, mass_v ha hb]
  refine fraction area_ne area_ne (raw (core a) (valence a b) 0 false) ?_
  rw [direct,core_density,val_density,C_val ha hb (decay_R _ aa)]
  simp only [Crad _ _ aa bb, Crad _ _ aa ab, Crad _ _ aa aa]
  norm_num [raw,core,valence,product,shell,add_comm b a]
  ring

private theorem j22_eval {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    direct (normalized (projected a b)) (normalized (projected a b)) =
      ↑(repulsion (valence a b) (valence a b) 0 false) := by
  have aa := add_pos ha ha
  have ab := add_pos ha hb
  have bb := add_pos hb hb
  rw [direct_normalized (mv_pos ha hb) (mv_pos ha hb), mass_v ha hb]
  refine fraction area_ne area_ne (raw (valence a b) (valence a b) 0 false) ?_
  rw [direct,val_density,val_C ha hb (val_decay ha hb),
    C_val ha hb (decay_R _ bb),C_val ha hb (decay_R _ ab),C_val ha hb (decay_R _ aa)]
  simp only [Crad _ _ aa bb, Crad _ _ aa ab, Crad _ _ aa aa, Crad _ _ ab aa, Crad _ _ ab ab,
    Crad _ _ ab bb, Crad _ _ bb aa, Crad _ _ bb ab, Crad _ _ bb bb]
  norm_num [raw,valence,product,shell,add_comm b a]
  ring

private theorem mixed_sq {f g : Space → ℝ} (hf : Decays f) (hg : Decays g)
    (c : ℝ) : coulomb (fun x => f x + c * g x) (fun x => f x + c * g x) =
      coulomb f f + c * coulomb f g + c * (coulomb g f + c * coulomb g g) := by
  rw [Cadd hf (hg.scale _) (hf.add (hg.scale _)), Cscale,
    CaddR hf (hg.scale _) hf, CaddR hf (hg.scale _) hg, CscaleR, CscaleR]

private theorem exchange_as_sq (u v : Orbital) :
    exchange u v = coulomb (fun x => u.f x * v.f x) (fun x => u.f x * v.f x) := by
  unfold exchange
  simp_rw [mul_comm (v.f _) (u.f _)]

private theorem k12_eval {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    exchange (normalized (radialOrb 0 a)) (normalized (projected a b)) =
      ↑(repulsion (core a) (valence a b) 0 true) := by
  have aa := add_pos ha ha
  have ab := add_pos ha hb
  rw [exchange_normalized (ms_pos ha) (mv_pos ha hb), mass_s ha, mass_v ha hb]
  refine fraction area_ne area_ne (raw (core a) (valence a b) 0 true) ?_
  have he : (fun x => (radialOrb 0 a).f x * (projected a b).f x) =
      fun x => R 1 (a+b) x + -(projection a b : ℝ) * R 0 (a+a) x := by
    funext x
    rw [← prodR 0 1 a b, ← prodR 0 0 a a]
    simp only [radialOrb, projected, difference, scaled]
    ring
  rw [exchange_as_sq, he, mixed_sq (decay_R _ ab) (decay_R _ aa)]
  simp only [Crad _ _ ab ab, Crad _ _ ab aa, Crad _ _ aa ab, Crad _ _ aa aa]
  norm_num [raw, core, valence, product, shell]
  ring

private theorem j_p {u : Orbital} {d : ℚ} (hd : 0 < d) (i : Fin 3)
    (h : Decays (fun x => u.f x * u.f x)) (hi : Iso (fun x => u.f x * u.f x)) :
    direct u (cartesian d i) = coulomb (fun x => u.f x * u.f x) (R 2 (d+d)) / 3 := by
  have he : (fun x => (cartesian d i).f x * (cartesian d i).f x) =
      X i (X i (R 0 (d+d))) := by
    funext x
    simp only [X,cartesian,← prodR 0 0 d d]
    ring
  have hr : (fun x => ‖x‖ ^ 2 * R 0 (d+d) x) = R 2 (d+d) := by
    funext x
    simp [R,radialPrimitive]
  rw [direct, he, s_p h (decay_R _ (add_pos hd hd)) hi (Iso.R _ _) i, hr]

private theorem j1p_eval {a d : ℚ} (ha : 0 < a) (hd : 0 < d) (i : Fin 3) :
    direct (normalized (radialOrb 0 a)) (normalized (cartesian d i)) =
      ↑(repulsion (core a) (angular d) 0 false) := by
  rw [direct_normalized (ms_pos ha) (mp_pos hd i), mass_s ha, mass_p hd]
  refine fraction area_ne third_ne (raw (core a) (angular d) 0 false) ?_
  rw [j_p (u := radialOrb 0 a) hd i (by rw [core_density]; exact decay_R _ (add_pos ha ha))
    (by rw [core_density]; exact Iso.R _ _), core_density,
    Crad _ _ (add_pos ha ha) (add_pos hd hd)]
  norm_num [raw,core,angular,product,shell]
  ring

private theorem j2p_eval {a b d : ℚ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (i : Fin 3) :
    direct (normalized (projected a b)) (normalized (cartesian d i)) =
      ↑(repulsion (valence a b) (angular d) 0 false) := by
  have dd := add_pos hd hd
  rw [direct_normalized (mv_pos ha hb) (mp_pos hd i), mass_v ha hb, mass_p hd]
  refine fraction area_ne third_ne (raw (valence a b) (angular d) 0 false) ?_
  rw [j_p (u := projected a b) hd i (by rw [val_density]; exact val_decay ha hb)
    (by rw [val_density]; exact val_iso a b), val_density,
    val_C ha hb (decay_R _ dd), Crad _ _ (add_pos hb hb) dd,
    Crad _ _ (add_pos ha hb) dd, Crad _ _ (add_pos ha ha) dd]
  norm_num [raw,valence,angular,product,shell,add_comm b a]
  ring

private theorem k1p_eval {a d : ℚ} (ha : 0 < a) (hd : 0 < d) (i : Fin 3) :
    exchange (normalized (radialOrb 0 a)) (normalized (cartesian d i)) =
      (repulsion (core a) (angular d) 1 true : ℝ) / 3 := by
  have ad := add_pos ha hd
  rw [exchange_normalized (ms_pos ha) (mp_pos hd i), mass_s ha, mass_p hd,
    show (3:ℝ) = ↑(3:ℚ) by norm_num, ← Rat.cast_div]
  refine (fraction (c := overlap (core a) (core a) 2) (d := overlap (angular d) (angular d) 2)
    area_ne third_ne (raw (core a) (angular d) 1 true/3) ?_).trans ?_
  · have he : (fun x => (radialOrb 0 a).f x * (cartesian d i).f x) = X i (R 0 (a+d)) := by
      funext x
      simp only [X, cartesian, radialOrb, ← prodR 0 0 a d]
      ring
    rw [exchange_as_sq, he, Cdip 0 0 (by decide) (by decide) ad ad]
    norm_num [raw,core,angular,product,dip]
    ring
  · unfold repulsion raw
    congr 1
    ring

private theorem k2p_eval {a b d : ℚ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (i : Fin 3) :
    exchange (normalized (projected a b)) (normalized (cartesian d i)) =
      (repulsion (valence a b) (angular d) 1 true : ℝ) / 3 := by
  have ad := add_pos ha hd
  have bd := add_pos hb hd
  rw [exchange_normalized (mv_pos ha hb) (mp_pos hd i), mass_v ha hb, mass_p hd,
    show (3:ℝ) = ↑(3:ℚ) by norm_num, ← Rat.cast_div]
  refine (fraction (c := overlap (valence a b) (valence a b) 2) (d := overlap (angular d) (angular d) 2)
    area_ne third_ne (raw (valence a b) (angular d) 1 true/3) ?_).trans ?_
  · have he : (fun x => (projected a b).f x * (cartesian d i).f x) =
        fun x => X i (R 1 (b+d)) x + -(projection a b : ℝ) * X i (R 0 (a+d)) x := by
      funext x
      simp only [X, cartesian, projected, difference, scaled, radialOrb,
        ← prodR 0 0 a d, ← prodR 1 0 b d]
      ring
    rw [exchange_as_sq, he, mixed_sq ((decay_R 1 bd).coord i) ((decay_R 0 ad).coord i),
      Cdip 1 1 (by decide) (by decide) bd bd, Cdip 1 0 (by decide) (by decide) bd ad,
      Cdip 0 1 (by decide) (by decide) ad bd, Cdip 0 0 (by decide) (by decide) ad ad]
    norm_num [raw,valence,angular,product,dip]
    ring
  · unfold repulsion raw
    congr 1
    ring

private theorem cpp {d : ℚ} (hd : 0 < d) (i j : Fin 3) :
    direct (cartesian d i) (cartesian d j) = area^2 *
      (↑(shell 2 2 (d+d) (d+d))/9 + (if i = j then 4 else -2)*↑(quad (d+d))/225) := by
  have h (k : Fin 3) :
      (fun x => (cartesian d k).f x * (cartesian d k).f x) = X k (X k (R 0 (d+d))) := by
    funext x
    simp only [X,cartesian,← prodR 0 0 d d]
    ring
  rw [direct, h, h]
  by_cases he : i = j
  · subst i
    obtain ⟨k,hk⟩ := exists_ne j
    rw [ite_eq_left rfl]
    exact (Cpp_ne (add_pos hd hd) hk).2.2
  rw [ite_eq_right he, (Cpp_ne (add_pos hd hd) he).1]
  ring

private theorem ckk {d : ℚ} (hd : 0 < d) {i j : Fin 3} (h : i ≠ j) :
    exchange (cartesian d i) (cartesian d j) = area^2 * ↑(quad (d+d)) / 75 := by
  have he : (fun x => (cartesian d i).f x * (cartesian d j).f x) =
      X i (X j (R 0 (d+d))) := by
    funext x
    simp only [X,cartesian,← prodR 0 0 d d]
    ring
  rw [exchange_as_sq, he]
  exact (Cpp_ne (add_pos hd hd) h).2.1

private theorem jpp_eval {d : ℚ} (hd : 0 < d) (i j : Fin 3) :
    direct (normalized (cartesian d i)) (normalized (cartesian d j)) =
      (repulsion (angular d) (angular d) 0 false : ℝ) +
        (if i = j then 4 else -2) / 25 * ↑(repulsion (angular d) (angular d) 2 true) := by
  rw [direct_normalized (mp_pos hd i) (mp_pos hd j), mass_p hd, mass_p hd, cpp hd]
  have h := area_ne
  have hm := mp_pos hd i
  rw [mass_p hd] at hm
  have h' := right_ne_zero_of_mul hm.ne'
  norm_num [repulsion, angular, product, shell, quad, overlap] at h' ⊢
  field_simp
  split_ifs <;> ring

private theorem kpp_eval {d : ℚ} (hd : 0 < d) {i j : Fin 3} (h : i ≠ j) :
    exchange (normalized (cartesian d i)) (normalized (cartesian d j)) =
      3 / 25 * (repulsion (angular d) (angular d) 2 true : ℝ) := by
  rw [exchange_normalized (mp_pos hd i) (mp_pos hd j), mass_p hd, mass_p hd, ckk hd h]
  have hA := area_ne
  have hm := mp_pos hd i
  rw [mass_p hd] at hm
  have h' := right_ne_zero_of_mul hm.ne'
  norm_num [repulsion, angular, product, quad, overlap] at h' ⊢
  field_simp
  ring

private theorem odd_zero (f : Space → ℝ) (hf : Iso f) (i : Fin 3) :
    (∫ x, X i f x) = 0 := by
  let e := LinearIsometryEquiv.neg ℝ (E := Space)
  have he := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding (X i f)
  have hx (x : Space) : X i f (e x) = -X i f x := by
    rw [X, hf e, X]
    change (-x) i * f x = _
    simp
  simp_rw [hx, integral_neg] at he
  linarith only [he]

private theorem orth_p (f : Space → ℝ) (hf : Iso f) (d : ℚ) (i : Fin 3) :
    (∫ x, f x * (cartesian d i).f x) = 0 := by
  convert odd_zero (fun x => f x * R 0 d x) (by intro e x; simp [hf e,R]) i using 1
  exact integral_congr_ae (Eventually.of_forall fun x => by simp [X,cartesian,mul_left_comm])

private theorem orth_pp (d : ℚ) (i j : Fin 3) (h : i ≠ j) :
    (∫ x, (cartesian d i).f x * (cartesian d j).f x) = 0 := by
  let e := (ℝ ∙ axis i)ᗮ.reflection
  have hx (x : Space) : e x i = -x i ∧ e x j = x j := by
    simp [e, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
      axis, EuclideanSpace.inner_single_left, h.symm]
    ring
  let g (x : Space) := (cartesian d i).f x * (cartesian d j).f x
  have he := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding g
  have hd (x : Space) : g (e x) = -g x := by
    simp [g,cartesian,X,R,(hx x).1,(hx x).2]
  simp_rw [hd, integral_neg] at he
  change (∫ x, g x) = 0
  linarith only [he]

private theorem orth_s {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x, (radialOrb 0 a).f x * (projected a b).f x) = 0 := by
  let f (r : ℝ) := Real.exp (-((a:ℝ)*r)) *
    (r * Real.exp (-((b:ℝ)*r)) - (projection a b:ℝ) * Real.exp (-((a:ℝ)*r)))
  have he (x : Space) : (radialOrb 0 a).f x * (projected a b).f x = f ‖x‖ := by
    simp [projected, difference, scaled, radialOrb, R, radialPrimitive, f, neg_mul]
  simp_rw [he]
  have h : (∫ r in Set.Ioi (0 : ℝ), f r * r ^ 2) = 0 := by
    refine Eq.trans ?_ (orthogonality_1s_2s a b ha hb)
    exact integral_congr_ae (Eventually.of_forall fun r => by unfold f; ring)
  rw [integral_radial f, h, mul_zero]

def basis (a b d : ℚ) : Shell → Orbital
  | Shell.inner => radialOrb 0 a
  | outer => projected a b
  | p i => cartesian d i

def orbitals (a b d : ℚ) (k : Shell) : Orbital := normalized (basis a b d k)

private theorem basis_pos {a b d : ℚ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    ∀ i, 0 < orbitalMass (basis a b d i)
  | Shell.inner => ms_pos ha
  | outer => mv_pos ha hb
  | p i => mp_pos hd i

private theorem basis_orth {a b d : ℚ} (ha : 0 < a) (hb : 0 < b)
    {i j : Shell} (h : i ≠ j) :
    (∫ x, (basis a b d i).f x * (basis a b d j).f x) = 0 := by
  have hs (k : Fin 3) := orth_p (radialOrb 0 a).f (Iso.R _ _) d k
  have hv (k : Fin 3) := orth_p (projected a b).f
    (by intro e x; simp [projected,difference,scaled,radialOrb,R]) d k
  cases i <;> cases j
  · exact (h rfl).elim
  · exact orth_s ha hb
  · exact hs _
  · simp_rw [mul_comm ((basis a b d outer).f _)]
    exact orth_s ha hb
  · exact (h rfl).elim
  · exact hv _
  · simp_rw [mul_comm ((basis a b d (p _)).f _)]
    exact hs _
  · simp_rw [mul_comm ((basis a b d (p _)).f _)]
    exact hv _
  · exact orth_pp _ _ _ (fun e => h (congrArg p e))

private theorem orthonormal {a b d : ℚ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    SpatialON (orbitals a b d) := by
  intro i j
  let u := basis a b d
  let c (k : Shell) := (Real.sqrt (orbitalMass (u k)))⁻¹
  have e (x : Space) : (orbitals a b d i).f x * (orbitals a b d j).f x =
      (c i * c j) * ((u i).f x * (u j).f x) := mul_mul_mul_comm _ _ _ _
  simp_rw [e, integral_const_mul]
  split
  next hij =>
    subst j
    have hm : 0 < orbitalMass (u i) := basis_pos ha hb hd i
    rw [← sq, show c i ^ 2 = (orbitalMass (u i))⁻¹ by
      unfold c; rw [inv_pow,Real.sq_sqrt hm.le]]
    simp_rw [← sq]
    exact inv_mul_cancel₀ hm.ne'
  next hij =>
    rw [basis_orth (d := d) ha hb hij, mul_zero]

theorem orbital_integrals (Z : ℕ) {a b d : ℚ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    Integrals (orbitals a b d) Z a b d where
  regular := by
    intro i
    apply Regular.scaled
    cases i with
    | inner => exact regular_radial 0 ha
    | outer => exact reg_proj ha hb
    | p i => exact regular_p hd i
  orthogonal := orthonormal ha hb hd
  h1 := energy_normalized (ms_pos ha) (core a) 0 Z area (mass_s ha) (nuc_s ha) (kin_s ha)
  h2 := energy_normalized (mv_pos ha hb) (valence a b) 0 Z area (mass_v ha hb)
    (nuc_v ha hb) (kin_v ha hb)
  hp i := energy_normalized (mp_pos hd i) (angular d) 1 Z (area/3) (mass_p hd i)
    (nuc_p hd i) (kin_p hd i)
  j11 := j11_eval ha
  j22 := j22_eval ha hb
  j12 := j12_eval ha hb
  k12 := k12_eval ha hb
  j1p := j1p_eval ha hd
  j2p := j2p_eval ha hb hd
  k1p := k1p_eval ha hd
  k2p := k2p_eval ha hb hd
  jpp := jpp_eval hd
  kpp _ _ h := kpp_eval hd h

end Slater

/-- Variational upper bound for positive rational Slater exponents from B through Ne. -/
theorem real_secondPeriod_trial_exact (Z : ℕ) (trial : SecondPeriod.SlaterTrials.Trial)
    (hZ : 4 ≤ Z) (hZ' : Z ≤ 10) (ha : 0 < trial.s1) (hb : 0 < trial.s2) (hd : 0 < trial.p) :
    AtomicIonization.RealHamiltonian.E Z Z ≤ (trial.energy Z : ℝ) :=
  (Slater.orbital_integrals Z ha hb hd).upper hZ hZ'

theorem real_boron_trial_upper :
    AtomicIonization.RealHamiltonian.E 5 5 ≤ (AtomicIonization.SecondPeriod.boronUpper : ℝ) :=
  (real_secondPeriod_trial_exact 5 boronTrial (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by exact_mod_cast boron_trial_upper)

theorem real_carbon_trial_upper :
    AtomicIonization.RealHamiltonian.E 6 6 ≤ (AtomicIonization.SecondPeriod.carbonUpper : ℝ) :=
  (real_secondPeriod_trial_exact 6 carbonTrial (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by exact_mod_cast carbon_trial_upper)

theorem real_nitrogen_trial_upper :
    AtomicIonization.RealHamiltonian.E 7 7 ≤ (AtomicIonization.SecondPeriod.nitrogenUpper : ℝ) :=
  (real_secondPeriod_trial_exact 7 nitrogenTrial (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by exact_mod_cast nitrogen_trial_upper)

theorem real_oxygen_trial_upper :
    AtomicIonization.RealHamiltonian.E 8 8 ≤ (AtomicIonization.SecondPeriod.oxygenUpper : ℝ) :=
  (real_secondPeriod_trial_exact 8 oxygenTrial (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by exact_mod_cast oxygen_trial_upper)

theorem real_fluorine_trial_upper :
    AtomicIonization.RealHamiltonian.E 9 9 ≤ (AtomicIonization.SecondPeriod.fluorineUpper : ℝ) :=
  (real_secondPeriod_trial_exact 9 fluorineTrial (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by exact_mod_cast fluorine_trial_upper)

theorem real_neon_trial_upper :
    AtomicIonization.RealHamiltonian.E 10 10 ≤ (AtomicIonization.SecondPeriod.neonUpper : ℝ) :=
  (real_secondPeriod_trial_exact 10 neonTrial (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (by exact_mod_cast neon_trial_upper)

end
end AtomicIonization.Unconditional
