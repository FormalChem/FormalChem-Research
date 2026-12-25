module

public import FormalChemResearch.UniversalIonization.Spectral.RealLi7Temple

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 1200000


open HeSpatial LiBare

namespace LiCore
def form3 (u v : H1) : ℂ :=
  1/2 * (∑ i, ∑ a, ⟪grad u i a, grad v i a⟫_ℂ) -
    3 * (∑ i, pot (nuc i) u v) + pot sep u v

def energy3 (u : H1) : ℝ := (form3 u u).re

theorem exchange_form (u v : H1) : form3 (exchange u) (exchange v) = form3 u v := by
  have hn (i) := exchange_pot (nuc i) (nuc (heSpinSwap.symm i))
    (by intro x; simp [nuc]) u v
  have hp := exchange_pot sep sep
    (by intro x; simp [sep, heSpinSwap, norm_sub_rev]) u v
  unfold form3
  simp only [exchange_grad, hn, hp, Equiv.sum_comp heSpinSwap.symm (fun i =>
    ∑ a, ⟪grad u i a, grad v i a⟫_ℂ), Equiv.sum_comp heSpinSwap.symm (fun i => pot (nuc i) u v)]

theorem form_smul (z : ℂ) (u v : H1) :
    form3 (z • u) (z • v) = conj z * z * form3 u v := by
  have hg (i a) : grad (z • u) i a = z • grad u i a := rfl
  have hg' (i a) : grad (z • v) i a = z • grad v i a := rfl
  simp only [form3, pot_smul, hg, hg', inner_smul_left, inner_smul_right, ← Finset.mul_sum]
  ring

theorem form_zero : form3 0 0 = 0 := by simpa using form_smul 0 0 0

theorem graph_form (F G : fermionGraph 2) :
    ⟪F, coulombFormOperator 3 2 G⟫_ℂ = ∑ s, form3 (F.val s) (G.val s) := by
  have hn (s i) : ⟪graphNuclear s i F, graphNuclear s i G⟫_ℂ =
      pot (nuc i) (F.val s) (G.val s) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [graphNuclear_ae s i F, graphNuclear_ae s i G] with x hf hg
    rw [hf,hg]
    rfl
  have hp (s) (h : (0 : Fin 2) ≠ 1) :
      ⟪graphPair s 0 1 h F, graphPair s 0 1 h G⟫_ℂ =
        pot sep (F.val s) (G.val s) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [graphPair_ae s 0 1 h F, graphPair_ae s 0 1 h G] with x hf hg
    rw [hf,hg]
    rfl
  unfold coulombFormOperator form3
  simp only [add_apply, sub_apply, smul_apply, sum_apply, inner_add_right, inner_sub_right,
    inner_smul_right, inner_sum, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    hn, Complex.ofReal_ofNat, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  simp only [Fin.sum_univ_two, lt_self_iff_false, ↓reduceDIte,
    show (0 : Fin 2) < 1 by decide, show ¬(1 : Fin 2) < 0 by decide,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, hp,
    zero_apply, inner_zero_right, add_zero, zero_add]

theorem lift_form (u v : H1) :
    ⟪lift u, coulombFormOperator 3 2 (lift v)⟫_ℂ = form3 u v := by
  rw [graph_form, heSpin_sum]
  simp [-neg_smul, lift_slot, slot, form_smul, form_zero, exchange_form, c_sq]
  ring

theorem lift_energy (u : H1) :
    formEnergy 3 (graphFormVector (lift u)) = energy3 u := by
  rw [← coulombFormOperator_inner, lift_form, energy3]

def State (u : H1) : Prop :=
  ‖val u‖ ^ 2 = 1 ∧ WeakEigen 3 (E 3 2) (lift u)

theorem State.weak {u : H1} (h : State u) (v : H1) :
    form3 u v = (E 3 2 : ℂ) * ⟪val u, val v⟫_ℂ := by
  rw [← lift_form, li_weak_left h.2, lift_inner]

theorem State.weak_right {u : H1} (h : State u) (v : H1) :
    form3 v u = (E 3 2 : ℂ) * ⟪val v, val u⟫_ℂ := by
  rw [← lift_form, h.2, lift_inner]

theorem State.energy {u : H1} (h : State u) : energy3 u = E 3 2 := by
  rw [← lift_energy, li_weak_energy h.2, lift_mass, h.1, mul_one]

theorem State.of_energy {u : H1} (hm : ‖val u‖ ^ 2 = 1) (hq : energy3 u = E 3 2) :
    State u := by
  have ev : E 3 2 = OAI.CoulombAtom.energy 3 2 := by simpa only [Nat.cast_ofNat] using E_eq_variational 3 2
  refine ⟨hm, ?_⟩
  rw [ev]
  exact quantum_ground_form_equation (by norm_num) (lift u) ((lift_mass u).trans hm)
    ((lift_energy u).trans (hq.trans ev))

theorem State.floor {u : H1} (h : State u) (v : H1) (ho : ⟪val u, val v⟫_ℂ = 0) :
    -(45/8 : ℝ) * ‖val v‖ ^ 2 ≤ energy3 v := by
  rw [← lift_mass, ← lift_energy]
  exact li_ground_floor ((lift_mass u).trans h.1) h.2 _ ((lift_inner _ _).trans ho)

theorem State.phase {u v : H1} (h : State u) (hv : State v) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ v = z • u := by
  obtain ⟨z,hz,e⟩ := li_ground_unique_phase ((lift_mass u).trans h.1) h.2
    ((lift_mass v).trans hv.1) hv.2
  exact ⟨z,hz,lift_injective (e.trans (map_smul lift z u).symm)⟩

theorem State.overlap_ne {u : H1} (h : State u) :
    (∫ x, star (ggFn x) * val u x) ≠ 0 := by
  let s := heSpin 0 1
  have ht := coeff_eq (fermionGraphValue 2 (lift u)) s
  rw [coeff_integral] at ht
  have e : (fermionGraphValue 2 (lift u)).val s = c • val u := by
    change val (slot u (heSpin 0 1)) = _
    simp only [slot,spin0,spin1,and_self,↓reduceIte]
    rfl
  rw [e] at ht
  have hspin : heSingletSpin s = c := by
    simp only [s, heSingletSpin, spin0, spin1, and_self, ↓reduceIte, c]
  rw [hspin] at ht
  intro hzero
  apply mul_ne_zero c_ne (he_ground_overlap_ne ((lift_mass _).trans h.1) h.2)
  rw [← ht]
  refine Eq.trans (b := c * (∫ x, star (ggFn x) * val u x)) ?_ (by rw [hzero,mul_zero])
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c (val u)] with x hx
  rw [hx]
  exact mul_left_comm _ _ _


theorem of_core {u : H1} {φ : Wave} (h : CoreBound 3 u φ) : State u :=
  ⟨h.1, by simpa only [Nat.cast_ofNat] using h.2.2.1⟩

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

theorem invariant {u : H1} (h : State u) : ∀ᵐ x, val u (act O x) = val u x := by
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
  have hq : energy3 v = energy3 u := by
    have hn (i) := hp (nuc i) (by intro x; rw [nuc,at_i,O.norm_map]; rfl)
    have hs := hp sep (by intro x; simp only [sep,at_i,← map_sub,O.norm_map])
    simp only [energy3,form3,hk,hn,hs]
  obtain ⟨z,_,hz⟩ := h.phase (v := v) (.of_energy hm (hq.trans h.energy))
  have he : ∀ᵐ x, val u (act O x) = z * val u x := by
    have hh : ∀ᵐ x, val v x = z * val u x := by
      rw [hz]
      exact Lp.coeFn_smul z (val u)
    filter_upwards [hv,hh] with x hx hy
    exact hx.symm.trans hy
  have hi : (∫ x, star (ggFn x) * val u x) = z * (∫ x, star (ggFn x) * val u x) := by
    conv_lhs => rw [← (mp O).integral_comp (act O).toHomeomorph.measurableEmbedding]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    simp only [ggFn,LiBare.g,hydFn,at_i,O.norm_map,hx,mul_left_comm]
  have hz1 : z = 1 := mul_right_cancel₀ h.overlap_ne (hi.symm.trans (one_mul _).symm)
  simpa only [hz1,one_mul] using he

theorem State.even {u : H1} (h : State u) : ∀ᵐ x, val u (-x) = val u x := by
  let O := LinearIsometryEquiv.neg ℝ (E := Space)
  have e (x : X) : act O x = -x := by funext i; rw [at_i]; rfl
  simpa only [e] using invariant O h

end LiCore

theorem li_core_rotation (u : H1) (φ : Wave) (h : CoreBound 3 u φ) :
    ∀ O : Space ≃ₗᵢ[ℝ] Space, ∀ᵐ p : HeSpatial.P, φ (O p.1) (O p.2) = φ p.1 p.2 := by
  have hr := h.2.2.2
  have hg := LiCore.of_core h
  intro O
  have he : ∀ᵐ x : X, φ (O (x 0)) (O (x 1)) = φ (x 0) (x 1) := by
    filter_upwards [hr, (LiCore.mp O).quasiMeasurePreserving.ae hr,
      LiCore.invariant O hg] with x hx hy hz
    simp only [hx,hy,amp,LiCore.at_i] at hz
    exact hz
  exact pairJoin_mp.quasiMeasurePreserving.ae he


def liMarginal (φ : Wave) (x : Space) := ∫ z, ‖φ x z‖ ^ 2

theorem li_marginal_rotation {u : H1} {φ : Wave} (h : CoreBound 3 u φ)
    (O : Space ≃ₗᵢ[ℝ] Space) : ∀ᵐ x, liMarginal φ (O x) = liMarginal φ x := by
  filter_upwards [Measure.ae_ae_of_ae_prod (li_core_rotation u φ h O)] with x hx
  unfold liMarginal
  conv_lhs => rw [← O.measurePreserving.integral_comp O.toHomeomorph.measurableEmbedding]
  exact integral_congr_ae (hx.mono fun _ hy => congrArg (fun z : ℂ => ‖z‖^2) hy)

end
end AtomicIonization.Unconditional
