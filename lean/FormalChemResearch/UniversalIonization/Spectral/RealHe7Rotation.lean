module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7KernelBound

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 900000

namespace HeRotation

variable (O : Space ≃ₗᵢ[ℝ] Space)

def act : X ≃L[ℝ] X :=
  pairJoin.symm.trans ((O.toContinuousLinearEquiv.prodCongr O.toContinuousLinearEquiv).trans pairJoin)

theorem mp : MeasurePreserving (act O) :=
  (pairJoin_mp.comp (O.measurePreserving.prod O.measurePreserving)).comp
    (volume_preserving_finTwoArrow Space)

theorem at_i (x : X) (i : Fin 2) : act O x i = O (x i) := by fin_cases i <;> rfl

def rotated (u : H1) (k : Fin 2 × Fin 3) (x : X) :=
  ∑ b, ((O (spaceDirections k.2) b : ℝ) : ℂ) * grad u k.1 b (act O x)

theorem rotated_mem (u : H1) (k : Fin 2 × Fin 3) : MemLp (rotated O u k) 2 :=
  memLp_finsetSum _ fun b _ =>
    ((Lp.memLp (grad u k.1 b)).comp_measurePreserving (mp O)).const_mul _

theorem image (i : Fin 2) (a : Fin 3) :
    act O (direction i a) = ∑ b, O (spaceDirections a) b • direction i b := by
  funext j
  rw [at_i,Finset.sum_apply]
  by_cases h : j = i
  · subst j
    simp only [direction,Pi.single_eq_same,Pi.smul_apply]
    ext b
    simp [spaceDirections,Pi.single_apply]
  simp [direction,h]

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem test_linear (f : A → ℝ) (hf : ContDiff ℝ ∞ f) (x : A) (v : Fin 3 → A)
    (d : Fin 3 → ℝ) :
    lineDeriv ℝ f x (∑ b, d b • v b) = ∑ b, d b * lineDeriv ℝ f x (v b) := by
  have h (w : A) : lineDeriv ℝ f x w = fderiv ℝ f x w :=
    (hf.differentiable (by simp) x).lineDeriv_eq_fderiv
  simp only [h,map_sum,map_smul,smul_eq_mul]

variable [FiniteDimensional ℝ A] [MeasureSpace A] [BorelSpace A] [IsLocallyFiniteMeasure (volume : Measure A)]

theorem weak_combination (u : A → ℂ) (g : Fin 3 → A → ℂ) (v : Fin 3 → A) (d : Fin 3 → ℝ)
    (hu : MemLp u 2) (hg : ∀ b, MemLp (g b) 2)
    (hd : ∀ b, IsWeakDerivative (v b) u (g b)) :
    IsWeakDerivative (∑ b, d b • v b) u (fun x => ∑ b, (d b : ℂ) * g b x) := by
  intro f hf hc
  let L (b : Fin 3) (x : A) := (d b : ℂ) * (u x * Complex.ofReal (lineDeriv ℝ f x (v b)))
  let R (b : Fin 3) (x : A) := (d b : ℂ) * (g b x * (f x : ℂ))
  have hi (b : Fin 3) : Integrable (L b) :=
    (hu.integrable_mul (test_deriv_memLp hf hc (v b))).const_mul (d b : ℂ)
  have hj (b : Fin 3) : Integrable (R b) :=
    ((hg b).integrable_mul (test_memLp hf hc)).const_mul (d b : ℂ)
  have he (b : Fin 3) : (∫ x, L b x) = -(∫ x, R b x) := by
    unfold L R
    rw [integral_const_mul,integral_const_mul,hd b f hf hc,mul_neg]
  have hl : (∫ x, u x * Complex.ofReal (lineDeriv ℝ f x (∑ b, d b • v b))) = ∑ b, ∫ x, L b x := by
    refine Eq.trans ?_ (integral_finsetSum Finset.univ (fun b _ => hi b))
    apply integral_congr_ae
    filter_upwards with x
    rw [test_linear f hf x v d,Complex.ofReal_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [Complex.ofReal_mul,mul_left_comm]
  have hr : (∫ x, (∑ b, (d b : ℂ) * g b x) * (f x : ℂ)) = ∑ b, ∫ x, R b x := by
    refine Eq.trans ?_ (integral_finsetSum Finset.univ (fun b _ => hj b))
    apply integral_congr_ae
    filter_upwards with x
    simp only [R,Finset.sum_mul,mul_assoc]
  rw [hl,hr]
  simp only [he,Finset.sum_neg_distrib]
end

theorem weak_sum (u : H1) (i : Fin 2) (d : Fin 3 → ℝ) :
    IsWeakDerivative (∑ b, d b • direction i b) (val u)
      (fun x => ∑ b, (d b : ℂ) * grad u i b x) :=
  weak_combination (val u) (fun b => grad u i b) (direction i) d (Lp.memLp _)
    (fun _ => Lp.memLp _) (fun b => (mem_weakGraph _ _).mp u.property (i,b))

theorem weak (u : H1) (k : Fin 2 × Fin 3) :
    IsWeakDerivative (sectorDirections 2 k) (val u ∘ act O) (rotated O u k) := by
  obtain ⟨i,a⟩ := k
  exact (weak_sum u i (fun b => O (spaceDirections a) b)).pullback
    (act O) (mp O) (w := direction i a) (image O i a)

theorem real_rotate (g : Fin 3 → ℝ) :
    ∑ a, (∑ b, O (spaceDirections a) b * g b)^2 = ∑ b, g b ^ 2 := by
  let v : Space := WithLp.toLp 2 g
  have he (a : Fin 3) : (∑ b, O (spaceDirections a) b * g b) = O.symm v a := by
    calc
      _ = ⟪O (spaceDirections a),v⟫_ℝ := by
        simp [PiLp.inner_apply, v, mul_comm]
      _ = ⟪spaceDirections a,O.symm v⟫_ℝ := by rw [← O.inner_map_map (spaceDirections a) (O.symm v), O.apply_symm_apply]
      _ = _ := by rw [spaceDirections,EuclideanSpace.inner_single_left,map_one,one_mul]
  simp_rw [he]
  rw [← EuclideanSpace.real_norm_sq_eq,O.symm.norm_map,EuclideanSpace.real_norm_sq_eq]

theorem sum_sq (u : H1) (i : Fin 2) (x : X) :
    ∑ a, ‖rotated O u (i,a) x‖^2 = ∑ b, ‖grad u i b (act O x)‖^2 := by
  simp only [rotated,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.re_sum,
    Complex.im_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,add_zero,← sq,Finset.sum_add_distrib]
  rw [real_rotate O (fun b => (grad u i b (act O x)).re),
    real_rotate O (fun b => (grad u i b (act O x)).im)]

theorem invariant {u : H1} (h : Ground u) : ∀ᵐ x, val u (act O x) = val u x := by
  have mf := (Lp.memLp (val u)).comp_measurePreserving (mp O)
  let v := graphOf (sectorDirections 2) mf (rotated_mem O u) (weak O u)
  have hv : ∀ᵐ x, val v x = val u (act O x) := mf.coeFn_toLp
  have hm : ‖val v‖^2 = 1 := by
    rw [← h.1,l2_norm_sq,l2_norm_sq,← (mp O).integral_comp (act O).toHomeomorph.measurableEmbedding
      (fun x => ‖val u x‖^2)]
    exact integral_congr_ae (hv.mono fun _ hx => by simp only [hx])
  have hp (w : X → ℝ) (hw : ∀ x, w (act O x) = w x) : pot w v v = pot w u u := by
    unfold pot
    rw [← (mp O).integral_comp (act O).toHomeomorph.measurableEmbedding (fun x =>
      ⟪val u x / (Real.sqrt (w x) : ℂ), val u x / (Real.sqrt (w x) : ℂ)⟫_ℂ)]
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    rw [hx,hw]
  have hk (i : Fin 2) : (∑ a, ⟪grad v i a,grad v i a⟫_ℂ) =
      ∑ a, ⟪grad u i a,grad u i a⟫_ℂ := by
    simp only [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,← RCLike.ofReal_sum]
    congr 1
    simp only [l2_norm_sq]
    rw [← integral_finsetSum _ (fun a _ => (Lp.memLp (grad v i a)).norm.integrable_sq),
      ← integral_finsetSum _ (fun a _ => (Lp.memLp (grad u i a)).norm.integrable_sq),
      ← (mp O).integral_comp (act O).toHomeomorph.measurableEmbedding
        (fun x => ∑ a, ‖grad u i a x‖^2)]
    apply integral_congr_ae
    have hg (a) : ∀ᵐ x, grad v i a x = rotated O u (i,a) x :=
      (rotated_mem O u (i,a)).coeFn_toLp
    filter_upwards [ae_all_iff.mpr hg] with x hx
    simp only [hx,sum_sq]
  have hq : energyOf v = energyOf u := by
    have hn (i) := hp (nuc i) (by intro x; rw [nuc,at_i,O.norm_map]; rfl)
    have hs := hp sep (by intro x; simp only [sep,at_i,← map_sub,O.norm_map])
    simp only [energyOf,form,hk,hn,hs]
  obtain ⟨z,_,hz⟩ := h.phase (v := v) (.of_energy hm (hq.trans h.energy))
  have he : ∀ᵐ x, val u (act O x) = z * val u x := by
    have hh : ∀ᵐ x, val v x = z * val u x := by
      rw [hz]
      exact Lp.coeFn_smul z (val u)
    filter_upwards [hv,hh] with x hx hy
    exact hx.symm.trans hy
  have hi : (∫ x, star (he1sPair x) * val u x) = z * (∫ x, star (he1sPair x) * val u x) := by
    conv_lhs => rw [← (mp O).integral_comp (act O).toHomeomorph.measurableEmbedding]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    simp only [he1sPair,he1sOrbital,at_i,O.norm_map,hx,mul_left_comm]
  have hz1 : z = 1 := mul_right_cancel₀ h.overlap_ne (hi.symm.trans (one_mul _).symm)
  simpa only [hz1,one_mul] using he
end HeRotation

def RotationInvariant (φ : Wave) : Prop :=
  ∀ O : Space ≃ₗᵢ[ℝ] Space, ∀ᵐ p : P, φ (O p.1) (O p.2) = φ p.1 p.2

theorem ground_rotation (φ : Wave) (h : IsHeGroundSpatialSinglet φ) : RotationInvariant φ := by
  obtain ⟨u,hr,hg⟩ := h.spatial
  intro O
  have he : ∀ᵐ x : X, φ (O (x 0)) (O (x 1)) = φ (x 0) (x 1) := by
    filter_upwards [hr, (HeRotation.mp O).quasiMeasurePreserving.ae hr,
      HeRotation.invariant O hg] with x hx hy hz
    simp only [hx,hy,amp,HeRotation.at_i] at hz
    exact hz
  exact pairJoin_mp.quasiMeasurePreserving.ae he

theorem RotationInvariant.column {φ : Wave} (h : RotationInvariant φ)
    (O : Space ≃ₗᵢ[ℝ] Space) : ∀ᵐ x, columnZ 2 φ (O x) = columnZ 2 φ x := by
  filter_upwards [Measure.ae_ae_of_ae_prod (h O)] with x hx
  unfold columnZ OAI.Coulomb.fiberContract
  conv_lhs => rw [← O.measurePreserving.integral_comp O.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  have he := hyd1s_ae (by norm_num : (0:ℝ) < 2)
  filter_upwards [hx,he,O.measurePreserving.quasiMeasurePreserving.ae he] with y hy h1 h2
  change φ (O x) (O y) = φ x y at hy
  simp only [waveFn,hy,h1,h2,hydFn,O.norm_map]

theorem RotationInvariant.residual {φ : Wave} (h : RotationInvariant φ) :
    RotationInvariant (residualZ 2 φ) := by
  intro O
  have he := hyd1s_ae (by norm_num : (0:ℝ) < 2)
  have hx : ∀ᵐ p : P, columnZ 2 φ (O p.1) = columnZ 2 φ p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (h.column O)
  have hy : ∀ᵐ p : P, hyd1s 2 (O p.2) = hyd1s 2 p.2 := by
    refine Measure.quasiMeasurePreserving_snd.ae (show ∀ᵐ y, hyd1s 2 (O y) = hyd1s 2 y from ?_)
    filter_upwards [he,O.measurePreserving.quasiMeasurePreserving.ae he] with y h1 h2
    simp only [h1,h2,hydFn,O.norm_map]
  filter_upwards [h O,hx,hy] with p hp h1 h2
  rw [residualZ,residualZ,hp,h1,h2]

def density (φ : Wave) (x : Space) := ∫ z, ‖φ x z‖ ^ 2

theorem RotationInvariant.density_eq {φ : Wave} (h : RotationInvariant φ)
    (O : Space ≃ₗᵢ[ℝ] Space) : ∀ᵐ x, density φ (O x) = density φ x := by
  filter_upwards [Measure.ae_ae_of_ae_prod (h O)] with x hx
  unfold density
  conv_lhs => rw [← O.measurePreserving.integral_comp O.toHomeomorph.measurableEmbedding]
  exact integral_congr_ae (hx.mono fun _ hy => congrArg (fun z : ℂ => ‖z‖^2) hy)

end
end AtomicIonization.Unconditional
