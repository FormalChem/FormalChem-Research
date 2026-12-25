module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7ExchangeForm
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7TriSectors
public import FormalChemResearch.UniversalIonization.Operator.Variational.BindingWeightContinuous

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 900000



def tailQ (Z : ℕ) (v : TriL) := v - projL (hyd1s Z) 2 v

theorem tailQ_sub (Z : ℕ) (v w : TriL) : tailQ Z (v-w) = tailQ Z v - tailQ Z w := by
  rw [tailQ,tailQ,tailQ,map_sub]
  abel

theorem tailQ_smul (Z : ℕ) (z : ℂ) (v : TriL) : tailQ Z (z • v) = z • tailQ Z v := by
  rw [tailQ,tailQ,map_smul,smul_sub]

theorem tailQ_val (Z : ℕ) (v : TriH) : tailQ Z (v3 v) = v3 (Q₃ Z 2 v) := by
  rw [tailQ,Q₃_apply,v3_sub,P₃_val]

theorem tailQ_swap (Z : ℕ) (v : TriL) : tailQ Z (swapTri v) = swapTri (tailQ Z v) := by
  change tailQ Z (turn 1 v) = turn 1 (tailQ Z v)
  rw [tailQ,tailQ,map_sub]
  congr 1
  apply triKet_ext
  intro f g h
  rw [← projL_inner,← turn_inner,← turn_inner,← projL_inner,projL_ket_two,
    turn_one_ket,map_smul,turn_one_ket,projL_ket_two]

theorem tailQ_Lχ (Z : ℕ) {φ : Wave} (hm : MemLp (waveFn φ) 2) (f : Orb) :
    tailQ Z (Lχ φ f) = Lχ (residualZ Z φ) f := by
  let e := hyd1s Z
  let v := Lχ φ f
  let k := (putOrb e).adjoint (turn 2 v)
  have ht : ∀ᵐ x, turn 2 v x = f (x 2) * φ (x 1) (x 0) := by
    filter_upwards [turn_ae 2 v,(permuteConfiguration_preserving (flip3 2)).quasiMeasurePreserving.ae
      (Lχ_ae hm f)] with x hx hy
    rw [permuteConfiguration_apply] at hy
    exact hx.trans hy
  have hp : ∀ᵐ p : X, ∀ᵐ x : Space,
      turn 2 v (triJoin (x,p)) = f (p 1) * φ (p 0) x := by
    apply Measure.ae_ae_of_ae_prod (p := fun q : X × Space =>
      turn 2 v (triFlip q) = f (q.1 1) * φ (q.1 0) q.2)
    filter_upwards [triFlip_mp.quasiMeasurePreserving.ae ht] with q hq
    rw [hq,show triFlip q 2 = q.1 1 from triJoin_succ q.2 q.1 1,
      show triFlip q 1 = q.1 0 from triJoin_succ q.2 q.1 0,
      show triFlip q 0 = q.2 from triJoin_zero q.2 q.1]
  have hk : ∀ᵐ p, k p = f (p 1) * columnZ Z φ (p 0) := by
    filter_upwards [putOrb_adj_ae e (turn 2 v),hp] with p hp' hs
    refine hp'.trans ?_
    rw [columnZ,OAI.Coulomb.fiberContract,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hs] with x hx
    rw [hx,mul_left_comm]
  have ha : ∀ᵐ p : Space × X, k p.2 = f (p.2 1) * columnZ Z φ (p.2 0) :=
    Measure.quasiMeasurePreserving_snd.ae hk
  have hd : ∀ᵐ x, putOrb e k x = e (x 0) * (f (x 2) * columnZ Z φ (x 1)) := by
    rw [putOrb_eq]
    filter_upwards [directL_ae k e,triSplit_mp.quasiMeasurePreserving.ae ha] with x hx hy
    rw [hx,triProduct,hy,triSplit_eq]
    rfl
  have he : ∀ᵐ x, projL e 2 v x = e (x 2) * (f (x 0) * columnZ Z φ (x 1)) := by
    filter_upwards [turn_ae 2 (putOrb e k),
      (permuteConfiguration_preserving (flip3 2)).quasiMeasurePreserving.ae hd] with x hx hy
    rw [permuteConfiguration_apply] at hy
    exact hx.trans hy
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub v (projL e 2 v),Lχ_ae hm f,Lχ_ae (residualZ_mem Z hm) f,he]
    with x hx hy hz ht'
  refine hx.trans (Eq.trans ?_ hz.symm)
  change v x - projL e 2 v x = _
  rw [ht',show v x = _ from hy,residualZ]
  unfold e
  ring

theorem tailQ_Jχ (Z : ℕ) {φ : Wave} (hm : MemLp (waveFn φ) 2) (f : Orb) :
    tailQ Z (Jχ φ f) = Jχ (residualZ Z φ) f := by
  rw [Jχ_apply,Jχ_apply,tailQ_smul,tailQ_sub,tailQ_swap,tailQ_Lχ Z hm]

theorem tailQ_mult (Z : ℕ) (v w : TriL) (a : ℝ → ℂ)
    (h : ∀ᵐ x, w x = a (dxy x) * v x) :
    ∀ᵐ x, tailQ Z w x = a (dxy x) * tailQ Z v x := by
  let b (p : X) := a ‖p 1 - p 0‖
  have hj : ∀ᵐ y, turn 2 w y = a ‖y 2 - y 1‖ * turn 2 v y := by
    filter_upwards [turn_ae 2 w,turn_ae 2 v,
      (permuteConfiguration_preserving (flip3 2)).quasiMeasurePreserving.ae h] with y hw hv hy
    rw [permuteConfiguration_apply] at hy
    rw [hw,hv,hy]
    rfl
  have hh := projL_mult (hyd1s Z) (turn 2 v) (turn 2 w) b (by
    filter_upwards [triJoin_mp.quasiMeasurePreserving.ae hj] with p hp
    rw [hp,show triJoin p 2 = p.2 1 from triJoin_succ p.1 p.2 1,
      show triJoin p 1 = p.2 0 from triJoin_succ p.1 p.2 0])
  have ht (l : TriL) : projL (hyd1s Z) 2 l = turn 2 (projL (hyd1s Z) 0 (turn 2 l)) := by
    rw [projL_zero]; rfl
  have hp : ∀ᵐ x, projL (hyd1s Z) 2 w x = a (dxy x) * projL (hyd1s Z) 2 v x := by
    rw [ht,ht]
    filter_upwards [turn_ae 2 (projL (hyd1s Z) 0 (turn 2 v)),
      turn_ae 2 (projL (hyd1s Z) 0 (turn 2 w)),
      (permuteConfiguration_preserving (flip3 2)).quasiMeasurePreserving.ae hh] with x hx hy hz
    rw [permuteConfiguration_apply] at hz
    rw [hx,hy,hz,triSplit_eq]
    rfl
  filter_upwards [h,hp,Lp.coeFn_sub w (projL (hyd1s Z) 2 w),
    Lp.coeFn_sub v (projL (hyd1s Z) 2 v)] with x hx hy hz ht'
  simp only [tailQ,hz,ht',Pi.sub_apply,hx,hy,mul_sub]


def rootUp (v w : TriL) : Prop := ∀ᵐ x, w x = (Real.sqrt (dxy x) : ℂ) * v x
def rootDown (v w : TriL) : Prop := ∀ᵐ x, w x = v x / (Real.sqrt (dxy x) : ℂ)

theorem rootUp.tail {v w : TriL} (h : rootUp v w) (Z : ℕ) :
    rootUp (tailQ Z v) (tailQ Z w) := tailQ_mult Z v w (fun d => (Real.sqrt d:ℂ)) h

theorem rootDown.tail {v w : TriL} (h : rootDown v w) (Z : ℕ) :
    rootDown (tailQ Z v) (tailQ Z w) := by
  unfold rootDown at *
  simp only [div_eq_inv_mul] at h ⊢
  exact tailQ_mult Z v w (fun d => (Real.sqrt d:ℂ)⁻¹) h

theorem rootDown.tri (u : TriH) : rootDown (v3 u) (triPair 0 1 u) := triPair_ae 0 1 u

theorem rootDown.inner {v w f g : TriL} (h : rootDown v w) (k : rootUp f g) :
    ⟪w,g⟫_ℂ = ⟪v,f⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h,k,configuration_pair_ne (N := 3) 0 1 (by decide)] with x hx hy hz
  have ht : (Real.sqrt (dxy x):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hz))).ne'
  rw [hx,hy,RCLike.inner_apply,RCLike.inner_apply,map_div₀,Complex.conj_ofReal]
  field_simp

theorem rootUp.exists_pair {φ : Wave} (hm : MemLp (waveFn φ) 2) (hp : wtPair φ)
    {g : Orb} (hg : wt g) :
    ∃ l j, rootUp (Lχ φ g) l ∧ rootUp (Jχ φ g) j := by
  have hi := channel_integrable hm hp hg 1 (by decide)
  simp only [pow_one] at hi
  have hd : Continuous dxy := by unfold dxy; fun_prop
  have aux (v : TriL) (hv : ∀ x, ‖v x‖^2 ≤ ‖Lχ φ g x‖^2 + ‖Jχ φ g x‖^2) :
      ∃ w, rootUp v w := by
    let w := fun x => (Real.sqrt (dxy x):ℂ) * v x
    have hwm : AEStronglyMeasurable w volume :=
      (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hd)).aestronglyMeasurable.mul
        (Lp.memLp v).aestronglyMeasurable
    have hw : MemLp w 2 := by
      apply (memLp_two_iff_integrable_sq_norm hwm).mpr
      refine hi.mono_nonneg (hwm.norm.pow 2) (ae_of_all _ fun _ => sq_nonneg _) ?_
      filter_upwards with x
      simp only [w,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
        Real.sq_sqrt (show 0 ≤ dxy x from norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hv x) (norm_nonneg _)
    exact ⟨hw.toLp _,hw.coeFn_toLp⟩
  obtain ⟨l,hl⟩ := aux (Lχ φ g) (fun _ => le_add_of_nonneg_right (sq_nonneg _))
  obtain ⟨j,hj⟩ := aux (Jχ φ g) (fun _ => le_add_of_nonneg_left (sq_nonneg _))
  exact ⟨l,j,hl,hj⟩

theorem pair_difference_cost {φ : Wave} (hm : MemLp (waveFn φ) 2)
    {f g : Orb} {l j b c : TriL} (hl : rootDown (Lχ φ f) l) (hj : rootDown (Jχ φ f) j)
    (hb : rootUp (Lχ φ g) b) (hc : rootUp (Jχ φ g) c) :
    ‖l-b‖^2 + ‖j-c‖^2 = Vcost φ f + channelMom 1 φ g -
      4 * (⟪g,f⟫_ℂ).re * waveMass φ + 2 * (⟪Rφ φ g,Rφ φ f⟫_ℂ).re := by
  have hd : ‖l‖^2 + ‖j‖^2 = Vcost φ f := by
    rw [lp_norm_sq,lp_norm_sq,← integral_add (Lp.memLp l).norm.integrable_sq
      (Lp.memLp j).norm.integrable_sq]
    apply integral_congr_ae
    filter_upwards [hl,hj] with x hx hy
    simp only [hx,hy,norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt (show 0 ≤ dxy x from norm_nonneg _),add_div]
  have hu : ‖b‖^2 + ‖c‖^2 = channelMom 1 φ g := by
    rw [lp_norm_sq,lp_norm_sq,← integral_add (Lp.memLp b).norm.integrable_sq
      (Lp.memLp c).norm.integrable_sq]
    apply integral_congr_ae
    filter_upwards [hb,hc] with x hx hy
    simp only [hx,hy,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt (show 0 ≤ dxy x from norm_nonneg _),pow_one,mul_add]
  have hs (v w : Orb) : (⟪v,w⟫_ℂ).re = (⟪w,v⟫_ℂ).re :=
    inner_re_symm (𝕜 := ℂ) v w
  rw [norm_sub_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ),hl.inner hb,hj.inner hc,
    Lχ_inner,Jχ_inner hm,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow,waveL_mass hm]
  simp only [RCLike.re_to_complex,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,hs f g,hs (Rφ φ f) (Rφ φ g)]
  linarith only [hd,hu]

theorem tail_square (Z : ℕ) (hZ : 1 ≤ Z) (x a : TriL) :
    -(‖a‖^2 + ‖tailQ Z a‖^2 / 2) ≤
      ‖x‖^2 - ‖tailQ Z x‖^2 / 3 + 2 * (⟪x,a⟫_ℂ).re := by
  let P := projL (hyd1s Z) 2
  have hp (v w) : ⟪P v,P w⟫_ℂ = ⟪v,P w⟫_ℂ := by
    unfold P
    rw [projL_inner,projL_idem (hyd1s_norm_sq (by exact_mod_cast hZ))]
  have ho (v w) : ⟪tailQ Z v,tailQ Z w⟫_ℂ = ⟪v,w⟫_ℂ - ⟪P v,P w⟫_ℂ := by
    change ⟪v-P v,w-P w⟫_ℂ = _
    rw [inner_sub_left,inner_sub_right,inner_sub_right,show ⟪P v,w⟫_ℂ = ⟪v,P w⟫_ℂ
      from projL_inner _ _ _ _,hp]
    ring
  have hm (v) : ‖tailQ Z v‖^2 = ‖v‖^2 - ‖P v‖^2 := by
    simp only [norm_sq_eq_re_inner (𝕜 := ℂ),ho,map_sub]
  have h1 := sq_nonneg ‖P x + P a‖
  have h2 := sq_nonneg ‖(2:ℂ) • tailQ Z x + (3:ℂ) • tailQ Z a‖
  rw [norm_add_sq (𝕜 := ℂ),RCLike.re_to_complex] at h1
  rw [norm_add_sq (𝕜 := ℂ),norm_smul,norm_smul,inner_smul_left,inner_smul_right,ho,
    RCLike.re_to_complex] at h2
  norm_num [Complex.sub_re,mul_pow,hm] at h2
  rw [hm,hm]
  linarith only [h1,h2]


theorem swapYZ_ket (f g h : Orb) : swapYZ (triKet f g h) = triKet f h g := by
  apply Lp.ext
  filter_upwards [swapYZ_ae (triKet f g h),triKet_ae f h g,
    (permuteConfiguration_preserving flipYZ).quasiMeasurePreserving.ae (triKet_ae f g h)]
    with x hx hy hz
  rw [permuteConfiguration_apply] at hz
  rw [hx,hy,hz]
  change f (x 0) * (g (x 2) * h (x 1)) = _
  rw [mul_comm (g (x 2))]

theorem swapYZ_P₃ (Z : ℕ) (v : TriH) :
    triPerm flipYZ (P₃ Z 1 v) = P₃ Z 2 (triPerm flipYZ v) := by
  have hs (f g h : Orb) (w : TriL) :
      ⟪triKet f g h,swapYZ w⟫_ℂ = ⟪triKet f h g,w⟫_ℂ :=
    (congrArg (fun t => ⟪t,swapYZ w⟫_ℂ) (swapYZ_ket f h g).symm).trans
      (swapYZ.inner_map_map _ _)
  apply v3_injective
  change swapYZ (v3 (P₃ Z 1 v)) = _
  rw [P₃_val,P₃_val]
  change _ = projL (hyd1s Z) 2 (swapYZ (v3 v))
  apply triKet_ext
  intro f g h
  simp only [hs,← projL_inner,projL_ket_one,projL_ket_two,inner_smul_left]

theorem tailQ_pair (Z : ℕ) (v : TriH) :
    tailQ Z (triPair 0 1 v) = triPair 0 1 (Q₃ Z 2 v) := by
  have hh := (rootDown.tri v).tail Z
  rw [tailQ_val] at hh
  exact Lp.ext (EventuallyEq.trans hh (EventuallyEq.symm (rootDown.tri _)))

theorem pairW_swap (v : TriH) :
    pairW 0 v = pairW 1 (triPerm (flip3 1) v) := by
  rw [pairW_zero,pairW_one,turn_pair,LinearIsometry.norm_map]
  rfl

def directRemoved (η : TriH) := (Real.sqrt 2:ℂ) • swapYZ (triPair 0 2 η)

theorem swapYZ_Q₃ (Z : ℕ) (η : TriH) :
    Q₃ Z 2 (triPerm flipYZ η) = triPerm flipYZ (Q₃ Z 1 η) := by
  change triPerm flipYZ η - P₃ Z 2 (triPerm flipYZ η) = triPerm flipYZ (η - P₃ Z 1 η)
  exact (congrArg (triPerm flipYZ η - ·) (swapYZ_P₃ Z η).symm).trans
    (map_sub (triPerm flipYZ) η (P₃ Z 1 η)).symm

theorem tailQ_swapYZ_pair (Z : ℕ) (η : TriH) :
    tailQ Z (swapYZ (triPair 0 2 η)) = swapYZ (triPair 0 2 (Q₃ Z 1 η)) :=
  (congrArg (tailQ Z) (swapYZ_pair η)).trans ((tailQ_pair Z _).trans
    ((congrArg (triPair 0 1) (swapYZ_Q₃ Z η)).trans (swapYZ_pair _).symm))

attribute [local irreducible] triPair pairW triPerm swapYZ Q₃ P₃ tailQ in
theorem reserve_split (Z : ℕ) (hZ : 1 ≤ Z) {η : TriH} (hη : alt η) :
    reserve Z η = (‖directRemoved η‖^2 - ‖tailQ Z (directRemoved η)‖^2 / 3) +
      (‖triPair 0 1 η‖^2 - ‖tailQ Z (triPair 0 1 η)‖^2 / 3) := by
  have h0 : pairW 0 η = pairW 1 η := by
    rw [pairW_swap,tri_alt_eq hη,pairW_one,pairW_one,map_neg,norm_neg]
  have hq : pairW 0 (Q₃ Z 0 η) = pairW 1 (Q₃ Z 1 η) := by
    rw [pairW_swap,Q₃_apply,map_sub,P₃_swap,show flip3 1 0 = 1 by decide,tri_alt_eq hη,map_neg,
      neg_sub_neg,← neg_sub, pairW_one,pairW_one,Q₃_apply,map_neg,norm_neg]
  have hw (i) : pairW i (P₃ Z i η) + 2/3 * pairW i (Q₃ Z i η) =
      pairW i η - pairW i (Q₃ Z i η) / 3 := by
    linarith only [pairW_split Z hZ i η]
  simp only [reserve,hw]
  rw [Fin.sum_univ_three,h0,hq]
  simp only [pairW_one,pairW_two,directRemoved,
    tailQ_smul,tailQ_swapYZ_pair,tailQ_pair,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),LinearIsometry.norm_map]
  ring

theorem cross_split (Z : ℕ) (hZ : 1 ≤ Z) {φ : Wave} {u : H1} (h : CoreBound Z u φ)
    {η : TriH} {f : OrbH} (hr : remOrth Z u η) (hf : perpZ Z (v1 f)) :
    q3Z Z η (addUp u f) =
      ⟪directRemoved η,triPair 0 1 (directH u f)⟫_ℂ +
      ⟪triPair 0 1 η,triPair 0 1 (addUp u f)⟫_ℂ := by
  have he : ⟪directRemoved η,triPair 0 1 (directH u f)⟫_ℂ =
      (Real.sqrt 2:ℂ) * rep3 0 2 η (directH u f) := by
    have hs : swapYZ (triPair 0 2 (directH u f)) = triPair 0 1 (directH u f) := by
      rw [swapYZ_pair,triPerm_YZ_direct u h.2.1]
    rw [directRemoved,inner_smul_left,Complex.conj_ofReal,← hs,swapYZ.inner_map_map]
    rfl
  have hj : ⟪triPair 0 1 η,triPair 0 1 (addUp u f)⟫_ℂ =
      (Real.sqrt 2:ℂ) * rep3 0 1 η (directH u f) := by
    have hs : rep3 0 1 η (triPerm (flip3 1) (directH u f)) = -rep3 0 1 η (directH u f) := by
      rw [← rep3_swap,turn_tri_sq,tri_alt_eq hr.1,rep3,map_neg,inner_neg_left]
      rfl
    change ⟪triPair 0 1 η,triPair 0 1 (HeSpatial.c •
      (directH u f - triPerm (flip3 1) (directH u f)))⟫_ℂ = _
    rw [map_smul,map_sub,inner_smul_right,inner_sub_right,← c_twice]
    unfold rep3 at hs ⊢
    rw [hs]
    ring
  rw [tri_cross_pairs Z hZ h hr hf,he,hj,mul_add,add_comm]

theorem cross_subtract (Z : ℕ) (hZ : 1 ≤ Z) {φ : Wave} {u : H1} (h : CoreBound Z u φ)
    {η : TriH} {f : OrbH} (hr : remOrth Z u η) (hf : perpZ Z (v1 f))
    {g : Orb} (hg : perpZ Z g) {b c : TriL} (hb : rootUp (Lχ φ g) b) (hc : rootUp (Jχ φ g) c) :
    q3Z Z η (addUp u f) =
      ⟪directRemoved η,triPair 0 1 (directH u f)-b⟫_ℂ +
      ⟪triPair 0 1 η,triPair 0 1 (addUp u f)-c⟫_ℂ := by
  have h1 : ⟪directRemoved η,b⟫_ℂ = 0 := by
    rw [directRemoved,inner_smul_left,swapYZ_pair,(rootDown.tri _).inner hb]
    change _ * ⟪swapYZ (v3 η),Lχ φ g⟫_ℂ = _
    have he : swapYZ (Lχ φ g) = Lχ φ g := by
      rw [Lχ,waveL_rep h.2.2.2,swapYZ_direct _ h.2.1]
    rw [← he,swapYZ.inner_map_map,Lχ,waveL_rep h.2.2.2,← inner_conj_symm,hr.direct hg,
      map_zero,mul_zero]
  have h2 : ⟪triPair 0 1 η,c⟫_ℂ = 0 := by
    rw [(rootDown.tri _).inner hc,← createL_rep h.2.2.2,← inner_conj_symm,hr.inner hg,map_zero]
  rw [cross_split Z hZ h hr hf,inner_sub_right,inner_sub_right,h1,h2,sub_zero,sub_zero]


theorem channel_loss (Z : ℕ) (hZ : 1 ≤ Z) {φ : Wave} {u : H1} (h : CoreBound Z u φ)
    {f g : Orb} {l j b c : TriL} (hl : rootDown (Lχ φ f) l) (hj : rootDown (Jχ φ f) j)
    (hb : rootUp (Lχ φ g) b) (hc : rootUp (Jχ φ g) c) :
    ‖l-b‖^2 + ‖tailQ Z (l-b)‖^2 / 2 + (‖j-c‖^2 + ‖tailQ Z (j-c)‖^2 / 2) =
      loss Z φ f g := by
  have hm := rep_mem h.2.2.2
  have ha := pair_difference_cost hm hl hj hb hc
  have hl' := hl.tail Z
  have hj' := hj.tail Z
  have hb' := hb.tail Z
  have hc' := hc.tail Z
  rw [tailQ_Lχ Z hm] at hl' hb'
  rw [tailQ_Jχ Z hm] at hj' hc'
  have hd := pair_difference_cost (residualZ_mem Z hm) hl' hj' hb' hc'
  rw [residualZ_kernel (by exact_mod_cast hZ) hm,residualZ_kernel (by exact_mod_cast hZ) hm] at hd
  rw [h.mass] at ha
  rw [tailQ_sub,tailQ_sub,loss,Tφ,Cpair,Ucost,pow_one,Complex.add_re,Complex.div_ofNat_re]
  linarith only [ha,hd]

theorem remove_cross (Z : ℕ) (hZ : 1 ≤ Z) {φ : Wave} {u : H1} (h : CoreBound Z u φ)
    (hp : wtPair φ) {η : TriH} {f : OrbH} {g : Orb}
    (hr : remOrth Z u η) (hf : perpZ Z (v1 f)) (hg : perpZ Z g) (hw : wt g) :
    -loss Z φ (v1 f) g ≤ reserve Z η + 2 * (q3Z Z η (addUp u f)).re := by
  obtain ⟨b,c,hb,hc⟩ := rootUp.exists_pair (rep_mem h.2.2.2) hp hw
  have hl : rootDown (Lχ φ (v1 f)) (triPair 0 1 (directH u f)) := by
    have he := rootDown.tri (directH u f)
    rw [directH_val,← waveL_rep h.2.2.2] at he
    exact he
  have hj : rootDown (Jχ φ (v1 f)) (triPair 0 1 (addUp u f)) := by
    have he := rootDown.tri (addUp u f)
    rw [addUp_val,createL_rep h.2.2.2] at he
    exact he
  rw [← channel_loss Z hZ h hl hj hb hc,reserve_split Z hZ hr.1,
    cross_subtract Z hZ h hr hf hg hb hc,Complex.add_re]
  linarith only [tail_square Z hZ (directRemoved η) (triPair 0 1 (directH u f)-b),
    tail_square Z hZ (triPair 0 1 η) (triPair 0 1 (addUp u f)-c)]

theorem remove_cross_two {φ : Wave} {u : H1} (h : CoreBound 2 u φ)
    (hs : IsHeGroundSpatialSinglet φ) {η : TriH} {f : OrbH} {g : Orb}
    (hr : remOrth 2 u η) (hf : perpZ 2 (v1 f)) (hg : perpZ 2 g) (hw : wt g) :
    -loss 2 φ (v1 f) g ≤ reserve 2 η + 2 * (q3Z 2 η (addUp u f)).re :=
  remove_cross 2 (by decide) h hs.radius_integrable hr
    (by simpa only [Nat.cast_ofNat] using hf) (by simpa only [Nat.cast_ofNat] using hg) hw

end
end AtomicIonization.Unconditional
