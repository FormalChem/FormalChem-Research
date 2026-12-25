module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Create
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7KernelBound

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 750000

open HeSpatial

def W2 (f : PairL) : ℝ := ∫ X, ‖f X‖ ^ 2 / sep X
def distMom (j : ℕ) (f : PairL) : ℝ := ∫ X, sep X ^ j * ‖f X‖ ^ 2
def distPair (f g : PairL) : ℂ := ∫ X, (sep X : ℂ) * star (f X) * g X

def dxy (x : Configuration 3) := ‖x 0 - x 1‖
def Dcost (φ : Wave) (f : Orb) : ℝ := ∫ x, ‖Lχ φ f x‖^2 / dxy x
def Vcost (φ : Wave) (f : Orb) : ℝ :=
  ∫ x, (‖Lχ φ f x‖^2 + ‖Jχ φ f x‖^2) / dxy x

def channelMom (j : ℕ) (φ : Wave) (f : Orb) : ℝ :=
  ∫ x, dxy x ^ j * (‖Lχ φ f x‖^2 + ‖Jχ φ f x‖^2)

def Tφ (Z : ℕ) (φ : Wave) : ℝ := 1 + waveMass (residualZ Z φ) / 2

def Cnorm (Z : ℕ) (φ : Wave) (f : Orb) : ℝ :=
  ‖Rφ φ f‖^2 + ‖Q₀Z Z (Rφ φ f)‖^2 / 2

def Cpair (Z : ℕ) (φ : Wave) (f g : Orb) : ℂ :=
  ⟪Rφ φ f,Rφ φ g⟫_ℂ + ⟪Q₀Z Z (Rφ φ f),Q₀Z Z (Rφ φ g)⟫_ℂ / 2

def Cγ (Z : ℕ) (φ : Wave) : Orb →L[ℂ] Orb :=
  γ φ + (2⁻¹ : ℂ) • ((Rφ φ).adjoint.comp ((Q₀Z Z).comp (Rφ φ)))

def Ucost (j : ℕ) (Z : ℕ) (φ : Wave) (f : Orb) : ℝ :=
  channelMom j φ f + channelMom j (residualZ Z φ) f / 2 + (10/9)^j * Cnorm Z φ f

abbrev A₀ (Z : ℕ) (φ : Wave) := Ucost 0 Z φ

def U (Z : ℕ) (φ : Wave) :
    Orb →L[ℂ] ((TriL × TriL) × (TriL × TriL)) × (Orb × Orb) :=
  ((Lχ φ |>.prod (Jχ φ)).prod
    (HeSpatial.c • ((Lχ (residualZ Z φ)).prod (Jχ (residualZ Z φ))))).prod
      ((Rφ φ).prod (HeSpatial.c • ((Q₀Z Z).comp (Rφ φ))))

def loss (Z : ℕ) (φ : Wave) (f g : Orb) : ℝ :=
  Vcost φ f + Vcost (residualZ Z φ) f / 2 - 4*Tφ Z φ * (⟪g,f⟫_ℂ).re +
    2 * (Cpair Z φ g f).re + Ucost 1 Z φ g - 10/9 * Cnorm Z φ g

def m₀ (φ : Wave) := heOneElectronR2 φ - heCrossProjectedR2 φ
def Mθ (φ : Wave) := heOneElectronR2 φ + heCrossProjectedR2 φ / 2
def centerTerm (Z : ℕ) (φ : Wave) (f : Orb) : ℝ :=
  Mθ φ - 2 * (∫ x, ((‖x‖^2 : ℝ) : ℂ) * star (f x) * Cγ Z φ f x).re +
    (10/9)^2 * Cnorm Z φ f

theorem Lχ_norm {φ : Wave} (hφ : MemLp (waveFn φ) 2) (f : Orb) :
    ‖Lχ φ f‖^2 = ‖f‖^2 * waveMass φ := by
  rw [← waveL_mass hφ,norm_sq_eq_re_inner (𝕜 := ℂ),Lχ_inner]
  simp only [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow,← Complex.ofReal_mul]
  rfl

theorem channelMom_zero {φ : Wave} (hφ : MemLp (waveFn φ) 2) (f : Orb) :
    channelMom 0 φ f = 2 * ‖f‖^2 * waveMass φ - ‖Rφ φ f‖^2 := by
  simp only [channelMom,pow_zero,one_mul]
  rw [integral_add (Lp.memLp (Lχ φ f)).norm.integrable_sq
    (Lp.memLp (Jχ φ f)).norm.integrable_sq, ← lp_norm_sq, ← lp_norm_sq,
    Lχ_norm hφ,Jχ_norm hφ]
  ring

theorem channel_norm (Z : ℕ) (hZ : 1 ≤ Z) {φ : Wave} {u : H1} (h : CoreBound Z u φ) (f : Orb) :
    Ucost 0 Z φ f = 2 * Tφ Z φ * ‖f‖^2 := by
  have hm := rep_mem h.2.2.2
  rw [Ucost,channelMom_zero hm,channelMom_zero (residualZ_mem Z hm),
    residualZ_kernel (by exact_mod_cast hZ) hm, Cnorm,Tφ,h.mass,pow_zero]
  ring

theorem channel_norm_two {φ : Wave} {u : H1} (h : CoreBound 2 u φ) (f : Orb) :
    A₀ 2 φ f = 2 * (1 + heProjectedOccupancy φ / 2) * ‖f‖^2 := by
  rw [A₀,channel_norm 2 (by decide) h,Tφ,Nat.cast_ofNat,he_residual_mass h]

theorem Cpair_eq (Z : ℕ) (hZ : 1 ≤ Z) (φ : Wave) (f g : Orb) :
    Cpair Z φ f g = ⟪f,Cγ Z φ g⟫_ℂ := by
  have he : Q₀Z Z (Q₀Z Z (Rφ φ g)) = Q₀Z Z (Rφ φ g) := by
    have h : ⟪hyd1s Z,Q₀Z Z (Rφ φ g)⟫_ℂ = 0 := Q₀Z_perp (by exact_mod_cast hZ) _
    rw [Q₀Z_apply _ (Q₀Z _ _),h,zero_smul,sub_zero]
  rw [Cpair,Q₀Z_selfAdjoint,he,Cγ,add_apply,
    smul_apply,inner_add_right,inner_smul_right,
    γ_inner,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.comp_apply]
  ring

theorem tri_distance_int (u : TriH) :
    Integrable (fun x => ‖v3 u x‖ ^ 2 / dxy x) := by
  unfold dxy
  exact pair_integrable (N := 3) 0 1 (by decide)
    (f := v3 u) (g := fun a => u.val (some (0,a)))
    (Lp.memLp (v3 u)) (fun a => Lp.memLp (u.val (some (0,a))))
    (fun a => (mem_weakGraph _ _).mp u.property (0,a))

theorem Vcost_integrable {φ : Wave} {u : H1} (hr : Represents u φ) (f : OrbH) :
    Integrable (fun x => (‖Lχ φ (v1 f) x‖^2 + ‖Jχ φ (v1 f) x‖^2) / dxy x) := by
  have h := tri_distance_int (directH u f)
  have k := tri_distance_int (addUp u f)
  rw [directH_val,← waveL_rep hr] at h
  rw [addUp_val,createL_rep hr] at k
  simp only [add_div]
  exact h.add k

theorem Vcost_eq {φ : Wave} {u : H1} (hr : Represents u φ) (f : OrbH) :
    Vcost φ (v1 f) = Dcost φ (v1 f) + ‖triPair 0 1 (addUp u f)‖ ^ 2 := by
  have h := tri_distance_int (directH u f)
  have k := tri_distance_int (addUp u f)
  rw [directH_val,← waveL_rep hr] at h
  rw [addUp_val,createL_rep hr] at k
  rw [triPair_sq,addUp_val,createL_rep hr]
  simp only [Vcost, Dcost,add_div]
  exact integral_add h k

def wtPair (φ : Wave) : Prop :=
  Integrable (fun p : P => ‖p.1‖^2 * ‖φ p.1 p.2‖^2)

theorem dxy_swap (x : Configuration 3) :
    dxy (x ∘ Equiv.swap 0 1) = dxy x := by
  simp [dxy,norm_sub_rev]

private theorem direct_moment_two {φ : Wave} {f : Orb} (hφ : MemLp (waveFn φ) 2)
    (hw : wtPair φ) (hf : wt f) :
    Integrable (fun x => dxy x ^ 2 * ‖Lχ φ f x‖ ^ 2) := by
  have h1 : Integrable (fun x => ‖x‖^2 * ‖f x‖^2) := by
    unfold wt at hf
    simpa only [norm_smul,mul_pow,Real.norm_of_nonneg (norm_nonneg _)] using hf.norm.integrable_sq
  have h2 : Integrable (fun p : Space × X => 2 *
      ((‖p.1‖^2 * ‖f p.1‖^2) * ‖amp φ p.2‖^2 +
        ‖f p.1‖^2 * (‖p.2 0‖^2 * ‖amp φ p.2‖^2))) := by
    have hm : MemLp (amp φ) 2 := hφ.comp_measurePreserving (volume_preserving_finTwoArrow Space)
    have ht : Integrable (fun p : X => ‖p 0‖^2 * ‖amp φ p‖^2) :=
      (volume_preserving_finTwoArrow Space).integrable_comp_of_integrable hw
    exact ((h1.mul_prod hm.norm.integrable_sq).add
      ((Lp.memLp f).norm.integrable_sq.mul_prod ht)).const_mul 2
  apply (triJoin_mp.integrable_comp_emb triJoin.toHomeomorph.measurableEmbedding).mp
  have hd : Continuous dxy := by unfold dxy; fun_prop
  have hm := (Lp.memLp (Lχ φ f)).comp_measurePreserving triJoin_mp
  refine h2.mono_nonneg (((hd.comp triJoin.continuous).pow 2).aestronglyMeasurable.mul
    hm.norm.integrable_sq.aestronglyMeasurable) (Eventually.of_forall fun _ => by
      simp only [Function.comp_apply]; positivity) ?_
  filter_upwards [triJoin_mp.quasiMeasurePreserving.ae (Lχ_ae hφ f)] with p hp
  obtain ⟨x,y⟩ := p
  simp only [Function.comp_apply,hp,dxy,triJoin_zero,
    show triJoin (x,y) 1 = y 0 from triJoin_succ x y 0,
    show triJoin (x,y) 2 = y 1 from triJoin_succ x y 1,amp,norm_mul,mul_pow]
  have h : ‖x-y 0‖^2 ≤ 2 * (‖x‖^2 + ‖y 0‖^2) := by
    nlinarith [sq_nonneg (‖x‖ - ‖y 0‖),norm_sub_le x (y 0),norm_nonneg (x-y 0)]
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring)

theorem channel_integrable {φ : Wave} {f : Orb} (hφ : MemLp (waveFn φ) 2)
    (hw : wtPair φ) (hf : wt f) (j : ℕ) (hj : j ≤ 2) :
    Integrable (fun x => dxy x ^ j * (‖Lχ φ f x‖^2 + ‖Jχ φ f x‖^2)) := by
  have hd : Continuous dxy := by unfold dxy; fun_prop
  have hl : Integrable (fun x => dxy x ^ j * ‖Lχ φ f x‖^2) := by
    have h0 := (Lp.memLp (Lχ φ f)).norm.integrable_sq
    have h2 := direct_moment_two hφ hw hf
    interval_cases j
    · simpa using h0
    · simp only [pow_one]
      refine (h0.add h2).mono_nonneg
        (hd.aestronglyMeasurable.mul h0.aestronglyMeasurable)
        (Eventually.of_forall fun x => mul_nonneg (norm_nonneg _) (sq_nonneg _)) ?_
      filter_upwards with x
      have h : dxy x ≤ 1 + dxy x^2 := by nlinarith [sq_nonneg (dxy x - 1)]
      simpa only [Pi.add_apply,add_mul,one_mul] using
        mul_le_mul_of_nonneg_right h (sq_nonneg ‖Lχ φ f x‖)
    · exact h2
  have ht := permuteConfiguration_preserving (Equiv.swap (0:Fin 3) 1)
  have hs : Integrable (fun x => dxy x ^ j * ‖swapTri (Lχ φ f) x‖^2) := by
    refine (ht.integrable_comp_of_integrable hl).congr ?_
    filter_upwards [swapTri_ae (Lχ φ f)] with x hx
    simp only [Function.comp_apply,permuteConfiguration_apply,dxy_swap,hx]
  simp only [mul_add]
  apply hl.add
  refine (hl.add hs).mono_nonneg ((hd.pow j).aestronglyMeasurable.mul
    (Lp.memLp (Jχ φ f)).norm.integrable_sq.aestronglyMeasurable)
    (Eventually.of_forall fun x => mul_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _)) ?_
  filter_upwards [Lp.coeFn_sub (Lχ φ f) (swapTri (Lχ φ f)),
    Lp.coeFn_smul HeSpatial.c (Lχ φ f - swapTri (Lχ φ f))] with x hx hy
  have hc : ‖HeSpatial.c‖^2 = 1/2 := by
    rw [HeSpatial.c,norm_div,norm_one,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_pow,one_pow,Real.sq_sqrt (by norm_num)]
  simp only [Pi.add_apply,← mul_add,Jχ_apply,hy,Pi.smul_apply,hx,Pi.sub_apply,norm_smul,mul_pow,hc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (norm_nonneg _) _)
  nlinarith only [parallelogram_law_with_norm ℂ (Lχ φ f x) (swapTri (Lχ φ f) x),
    sq_nonneg ‖Lχ φ f x + swapTri (Lχ φ f) x‖]

theorem coord_mul_mem {f : Orb} (hf : wt f) (i : Fin 3) :
    MemLp (fun x : Space => x i • f x) 2 := by
  have hi : Continuous (fun x : Space => x i) := PiLp.continuous_apply _ _ _
  refine MemLp.of_le hf (hi.aestronglyMeasurable.smul (Lp.memLp f).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x i) (norm_nonneg _)

open Classical in
def coordMul (i : Fin 3) (f : Orb) : Orb :=
  if h : wt f then (coord_mul_mem h i).toLp _ else 0

theorem coordMul_ae {f : Orb} (hf : wt f) (i : Fin 3) :
    ∀ᵐ x, coordMul i f x = x i • f x := by
  rw [coordMul,dite_eq_left hf]
  exact (coord_mul_mem hf i).coeFn_toLp

def dipC (Z : ℕ) (φ : Wave) (v : Orb) := ∑ i, Cnorm Z φ (coordMul i v)

theorem channel_output_sq (Z : ℕ) (φ : Wave) (f : Orb) :
    let w := U Z φ f
    ‖w.1.1.1‖^2 + ‖w.1.1.2‖^2 + (‖w.1.2.1‖^2 + ‖w.1.2.2‖^2) +
      (‖w.2.1‖^2 + ‖w.2.2‖^2) = A₀ Z φ f := by
  have hm (ψ : Wave) : channelMom 0 ψ f = ‖Lχ ψ f‖^2 + ‖Jχ ψ f‖^2 := by
    simp only [channelMom,pow_zero,one_mul]
    rw [integral_add (Lp.memLp (Lχ ψ f)).norm.integrable_sq
      (Lp.memLp (Jχ ψ f)).norm.integrable_sq, ← lp_norm_sq, ← lp_norm_sq]
  have hc : ‖HeSpatial.c‖^2 = 1/2 := by
    rw [HeSpatial.c,norm_div,norm_one,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_pow,one_pow,Real.sq_sqrt (by norm_num)]
  change ‖Lχ φ f‖^2 + ‖Jχ φ f‖^2 + (‖HeSpatial.c • Lχ (residualZ Z φ) f‖^2 +
    ‖HeSpatial.c • Jχ (residualZ Z φ) f‖^2) + (‖Rφ φ f‖^2 + ‖HeSpatial.c • Q₀Z Z (Rφ φ f)‖^2) = _
  simp only [A₀,Ucost,Cnorm,hm,norm_smul,mul_pow,hc,pow_zero]
  ring

end
end AtomicIonization.Unconditional
