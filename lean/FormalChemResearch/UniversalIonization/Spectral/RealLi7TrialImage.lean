module

public import FormalChemResearch.UniversalIonization.Spectral.RealLi7TrialMoments

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Li7
open OAI.CoulombAtom MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

namespace Trial

def Mono.toHe (m : Mono) : Hylleraas.Mono := ⟨m.i,m.j,m.k,m.c⟩

private theorem convert_image (a : ℕ) (w : Mono) :
    (heImage a w).map Mono.toHe = (w.term a).image := by
  have e (l : List Mono) :
      (l.filter (fun m => m.c != 0)).map Mono.toHe =
      (l.map Mono.toHe).filter (fun m => m.c != 0) := by rw [List.filter_map]; rfl
  unfold heImage
  dsimp only
  rw [e]
  rfl

private theorem he_image_value (a : ℕ) (w : Mono) (p : Hylleraas.Triple) :
    ((heImage a w).map fun m => m.value a p).sum =
      Hylleraas.polynomial (w.term a).image (w.term a).a p := by
  rw [Hylleraas.polynomial,← convert_image,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m _
  simp only [Function.comp_apply,Mono.value,Mono.poly,Mono.toHe,Mono.term,Hylleraas.Mono.value]
  push_cast
  rw [show -((50:ℝ)*a)/100 = -(a:ℝ)/2 by ring]
  ring

private theorem correction (a : ℕ) (w : Mono) (x : Hylleraas.X) (hx : Hylleraas.Regular x) :
    ((image a w).map fun m => m.value a (Hylleraas.stu (Hylleraas.pt x))).sum =
      (w.term a).rhs x - (w.term a).field.val x * (1/‖x 0‖ + 1/‖x 1‖) := by
  rw [image,List.map_cons,List.sum_cons,he_image_value,Hylleraas.Term.rhs,Hylleraas.field_value]
  have h : Hylleraas.weight (Hylleraas.stu (Hylleraas.pt x)).1
      (Hylleraas.stu (Hylleraas.pt x)).2.1 (Hylleraas.stu (Hylleraas.pt x)).2.2 =
      4*‖x 0‖*‖x 1‖*‖x 0-x 1‖ := Hylleraas.weight_eq x
  have h0 := norm_pos_iff.mpr hx.1
  have h1 := norm_pos_iff.mpr hx.2.1
  have h2 := norm_pos_iff.mpr hx.2.2
  rw [Mono.value,h]
  simp only [Mono.poly,Mono.term,Hylleraas.Term.value,Hylleraas.stu,Hylleraas.pt,pow_succ]
  push_cast
  rw [show -((50:ℝ)*a)/100 = -(a:ℝ)/2 by ring]
  field_simp
  ring

def output (x : Hylleraas.X) := wave images (Hylleraas.pt x)
def nuclear (i : Fin 2) (x : Hylleraas.X) := Hylleraas.valueSum terms x / ‖x i‖

private theorem sum_diff {α : Type} (xs : List α) (f g : α → ℝ) :
    (xs.map fun x => f x - g x).sum = (xs.map f).sum - (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,
      List.sum_cons,List.sum_cons,ih]; ring

theorem output_eq : ∀ᵐ x, output x =
    Hylleraas.imageSum terms x - (nuclear 0 x + nuclear 1 x) := by
  filter_upwards [Hylleraas.regular_ae] with x hx
  have h := sum_data image (fun w => w.rhs x - w.field.val x * (1/‖x 0‖ + 1/‖x 1‖))
    (Hylleraas.pt x) (fun a w => correction a w x hx)
  rw [sum_diff,List.sum_map_mul_right] at h
  unfold output images nuclear Hylleraas.imageSum Hylleraas.valueSum
  rw [h]
  ring

theorem output_symmetry : Hylleraas.Symm output := by
  intro x
  unfold output wave
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  unfold block
  apply congrArg List.sum
  apply List.map_congr_left
  intro m _
  simp only [Mono.value,Mono.poly,Hylleraas.weight,Hylleraas.pt,Hylleraas.stu,Function.comp_apply,
    heSpinSwap,Equiv.swap_apply_left,Equiv.swap_apply_right,add_comm ‖x 1‖,norm_sub_rev (x 1),pow_mul]
  rw [← neg_sub (‖x 0‖),neg_sq]

theorem nuclear_mem (i : Fin 2) : MemLp (nuclear i) 2 :=
  solution.divMem (electronProjection i) i (by intro a; simp [electronProjection,direction])

theorem output_mem : MemLp output 2 :=
  (solution.out.sub ((nuclear_mem 0).add (nuclear_mem 1))).ae_eq
    (by filter_upwards [output_eq] with x hx; exact hx.symm)

def rawY : fermionSpace 2 := Hylleraas.singlet output_mem output_symmetry

private theorem change_charge (F G : fermionGraph 2) :
    ⟪F,coulombFormOperator 3 2 G⟫_ℂ = ⟪F,coulombFormOperator 2 2 G⟫_ℂ -
      ∑ i, ∑ j, ⟪graphNuclear i j F,graphNuclear i j G⟫_ℂ := by
  unfold coulombFormOperator
  simp only [add_apply,sub_apply,smul_apply,sum_apply,inner_add_right,inner_sub_right,
    inner_smul_right,inner_sum,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    Complex.ofReal_ofNat]
  ring

attribute [local irreducible] graphComponent graphNuclear fermionGraphValue
  coulombFormOperator graphFormVector formEnergy

def nucSlot (i : Spins 2) (j : Fin 2) : Hylleraas.L :=
  heSingletSpin i • Hylleraas.asLp (nuclear_mem j)

private theorem nuclear_slot (F : fermionGraph 2) (i : Spins 2) (j : Fin 2) :
    ⟪graphNuclear i j F,graphNuclear i j graph⟫_ℂ =
      ⟪(fermionGraphValue 2 F).val i,nucSlot i j⟫_ℂ := by
  have hv : (graphComponent i none graph : Hylleraas.X → ℂ) =ᵐ[volume]
      fun x => heSingletSpin i * (Hylleraas.valueSum terms x : ℂ) := by
    rw [graphComponent_apply,← fermionGraphValue_apply,graph_val]
    exact Hylleraas.singlet_ae solution.mem value_symm i
  rw [fermionGraphValue_apply,← graphComponent_apply,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [graphNuclear_ae i j F,graphNuclear_ae i j graph,hv,
    Hylleraas.component_ae (nuclear_mem j) (heSingletSpin i)] with x hf hg hv' he
  simp only [RCLike.inner_apply,hf,hg,hv',nucSlot,he,map_div₀,Complex.conj_ofReal,
    div_mul_div_comm,← sq,← Complex.ofReal_pow,Real.sq_sqrt (norm_nonneg (x j)),nuclear,
    Complex.ofReal_div]
  ring

private theorem output_slot (i : Spins 2) :
    rawY.val i = (Hylleraas.singlet solution.out output_symm).val i -
      (nucSlot i 0 + nucSlot i 1) := by
  apply Lp.ext
  filter_upwards [Hylleraas.singlet_ae output_mem output_symmetry i,
    Hylleraas.singlet_ae solution.out output_symm i,
    Lp.coeFn_sub ((Hylleraas.singlet solution.out output_symm).val i) (nucSlot i 0 + nucSlot i 1),
    Lp.coeFn_add (nucSlot i 0) (nucSlot i 1),
    Hylleraas.component_ae (nuclear_mem 0) (heSingletSpin i),
    Hylleraas.component_ae (nuclear_mem 1) (heSingletSpin i),output_eq] with x h1 h2 h3 h4 h5 h6 h7
  rw [rawY,h1,h3,Pi.sub_apply,h2,h4,Pi.add_apply,nucSlot,nucSlot,h5,h6,h7]
  push_cast
  ring

private theorem slot_sum (x y u v w : Hylleraas.L) (g : Fin 2 → ℂ)
    (hy : y = u - (v+w)) (h₀ : g 0 = ⟪x,v⟫_ℂ) (h₁ : g 1 = ⟪x,w⟫_ℂ) :
    ⟪x,u⟫_ℂ - ∑ j, g j = ⟪x,y⟫_ℂ := by
  rw [Fin.sum_univ_two,h₀,h₁,hy,inner_sub_right,inner_add_right]

theorem raw_weak (F : fermionGraph 2) :
    ⟪F,coulombFormOperator 3 2 graph⟫_ℂ = ⟪fermionGraphValue 2 F,rawY⟫_ℂ := by
  have hw := solution.weakImage value_symm output_symm F
  rw [change_charge,show ⟪F,coulombFormOperator 2 2 graph⟫_ℂ = _ from hw]
  change ⟪(fermionGraphValue 2 F).val,(Hylleraas.singlet solution.out output_symm).val⟫_ℂ - _ =
    ⟪(fermionGraphValue 2 F).val,rawY.val⟫_ℂ
  rw [PiLp.inner_apply,PiLp.inner_apply,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    slot_sum ((fermionGraphValue 2 F).val i) (rawY.val i)
      ((Hylleraas.singlet solution.out output_symm).val i) (nucSlot i 0) (nucSlot i 1)
      (fun j => ⟪graphNuclear i j F,graphNuclear i j graph⟫_ℂ)
      (output_slot i) (nuclear_slot F i 0) (nuclear_slot F i 1)

theorem raw_energy : ⟪fermionGraphValue 2 graph,rawY⟫_ℂ = ↑(normal * energySum.c) := by
  rw [graph_val,rawY,Hylleraas.singlet_inner,← raw_pair]
  apply congrArg Complex.ofReal
  refine Eq.trans ?_ ((volume_preserving_finTwoArrow Space).integral_comp'
    (fun p => wave states p * wave images p))
  exact integral_congr_ae (value_ae.mono fun x hx => congrArg (· * output x) hx)

theorem raw_image_sq : ‖rawY‖^2 = normal * imageSum.val := by
  rw [rawY,norm_sq_eq_re_inner (𝕜 := ℂ),Hylleraas.singlet_inner,← raw_square.2]
  exact (volume_preserving_finTwoArrow Space).integral_comp' (fun p => wave images p * wave images p)

end Trial

open Trial

/-- The normalized image and the residual are kept separate for the form identity. -/
def trialImage : fermionSpace 2 := (scale:ℂ) • rawY
def E_trial : ℝ := energySum.c / (massSum.c:ℝ)
def trialY : fermionSpace 2 := trialImage - (E_trial:ℂ) • fermionGraphValue 2 trialG
def trialVariance : ℝ := imageSum.val / massSum.c - E_trial^2

attribute [local irreducible] fermionGraph fermionGraphValue graphFormVector
  coulombFormOperator formEnergy trialG trialImage

theorem trial_weakImage (F : fermionGraph 2) :
    ⟪F,coulombFormOperator 3 2 trialG⟫_ℂ = ⟪fermionGraphValue 2 F,trialImage⟫_ℂ := by
  simp only [trialG,trialImage,map_smul,inner_smul_right F _ (scale:ℂ),
    inner_smul_right (fermionGraphValue 2 F) rawY (scale:ℂ),raw_weak F]

theorem trial_shifted (F : fermionGraph 2) :
    ⟪F,coulombFormOperator 3 2 trialG⟫_ℂ -
      (E_trial:ℂ) * ⟪fermionGraphValue 2 F,fermionGraphValue 2 trialG⟫_ℂ =
      ⟪fermionGraphValue 2 F,trialY⟫_ℂ := by
  rw [trial_weakImage,trialY,inner_sub_right,
    inner_smul_right (fermionGraphValue 2 F) (fermionGraphValue 2 trialG) (E_trial:ℂ)]

theorem trial_pair : ⟪fermionGraphValue 2 trialG,trialImage⟫_ℂ = (E_trial:ℂ) := by
  rw [trialG,trialImage,map_smul,
    inner_smul_left (fermionGraphValue 2 graph) ((scale:ℂ) • rawY) (scale:ℂ),
    inner_smul_right (fermionGraphValue 2 graph) rawY (scale:ℂ),raw_energy,
    Complex.conj_ofReal,← mul_assoc,← sq,← Complex.ofReal_pow,scale_sq,← Complex.ofReal_mul,
    den,← div_eq_inv_mul,mul_div_mul_left _ _ normal_pos.ne',E_trial]

theorem trial_energy : formEnergy 3 (graphFormVector trialG) = E_trial := by
  rw [← coulombFormOperator_inner,trial_weakImage,trial_pair,Complex.ofReal_re]

theorem trial_orthogonal : ⟪fermionGraphValue 2 trialG,trialY⟫_ℂ = 0 := by
  rw [trialY,inner_sub_right,
    inner_smul_right (fermionGraphValue 2 trialG) (fermionGraphValue 2 trialG) (E_trial:ℂ),
    he_inner_one trial_norm,trial_pair,mul_one,sub_self]

theorem trial_image_sq : ‖trialImage‖^2 = imageSum.val / (massSum.c:ℝ) := by
  rw [trialImage,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,scale_sq,raw_image_sq,
    den,← div_eq_inv_mul,mul_div_mul_left _ _ normal_pos.ne']

theorem trial_component (i : Spins 2) : ∀ᵐ x : Hylleraas.X,
    (fermionGraphValue 2 trialG).val i x = heSingletSpin i * trialPhi (x 0) (x 1) := by
  rw [trialG,map_smul,graph_val]
  filter_upwards [Lp.coeFn_smul (scale:ℂ) ((Hylleraas.singlet solution.mem value_symm).val i),
    Hylleraas.singlet_ae solution.mem value_symm i] with x hx hy
  change ((scale:ℂ) • (Hylleraas.singlet solution.mem value_symm).val i) x = _
  rw [hx,Pi.smul_apply,smul_eq_mul,hy,value_eq,trialPhi,Complex.ofReal_mul,Hylleraas.pt]
  ring

theorem trialY_component (i : Spins 2) : ∀ᵐ x : Hylleraas.X,
    trialY.val i x = heSingletSpin i * ↑(scale * (output x - E_trial * amplitude (Hylleraas.pt x))) := by
  let V := fermionGraphValue 2 trialG
  filter_upwards [Lp.coeFn_sub ((scale:ℂ) • rawY.val i) ((E_trial:ℂ) • V.val i),
    Lp.coeFn_smul (scale:ℂ) (rawY.val i), Lp.coeFn_smul (E_trial:ℂ) (V.val i),
    Hylleraas.singlet_ae output_mem output_symmetry i,trial_component i] with x h1 h2 h3 h4 h5
  change rawY.val i x = _ at h4
  change V.val i x = _ at h5
  rw [trialY,trialImage]
  change ((scale:ℂ) • rawY.val i - (E_trial:ℂ) • V.val i) x = _
  rw [h1,Pi.sub_apply,h2,h3,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,h4,h5]
  simp only [trialPhi,Hylleraas.pt,Complex.ofReal_mul,Complex.ofReal_sub]
  ring

theorem trial_residual : ‖trialY‖^2 = trialVariance := by
  rw [trialY,norm_sub_sq (𝕜 := ℂ),inner_re_symm,
    inner_smul_left (fermionGraphValue 2 trialG) trialImage (E_trial:ℂ),trial_pair,
    Complex.conj_ofReal,← Complex.ofReal_mul,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,trial_norm,trial_image_sq]
  change _ - 2 * (E_trial * E_trial) + _ = _
  unfold trialVariance
  ring

theorem trial_energy_interval :
    -(72799131288/10^10:ℝ) ≤ E_trial ∧ E_trial ≤ -(72799131287/10^10:ℝ) := by
  have h : -72799131288 * (massSum.c:ℝ) ≤ 10^10 * (energySum.c:ℝ) ∧
      10^10 * (energySum.c:ℝ) ≤ -72799131287 * (massSum.c:ℝ) := by
    exact_mod_cast (show -72799131288 * massSum.c ≤ 10^10 * energySum.c ∧
      10^10 * energySum.c ≤ -72799131287 * massSum.c by decide +kernel)
  rw [E_trial,le_div_iff₀ mass_pos,div_le_iff₀ mass_pos]
  constructor <;> linarith only [h.1,h.2]

theorem trial_rayleigh :
    -(727991313/100000000 : ℝ) ≤ E_trial ∧ E_trial ≤ -(7279913/1000000 : ℝ) := by
  constructor <;> linarith only [trial_energy_interval.1,trial_energy_interval.2]

theorem trial_separator : E_trial < -(45/8:ℝ) := by linarith [trial_rayleigh.2]

private theorem log_error : |10^16 * Real.log 2 - 6931471805599453| ≤ 1000 := by
  have h := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num) 13
  norm_num [Finset.sum_range_succ] at h
  rw [abs_le]
  constructor
  · linarith only [h]
  · linarith only [Hylleraas.log_two_bounds.2]

private theorem pi_error : |10^16 * Real.pi^2 - 98696044010893586| ≤ 2 := by
  rw [abs_le]
  constructor
  · linarith only [pow_le_pow_left₀ (by norm_num) Real.pi_gt_d20.le 2]
  · linarith only [pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 2]

private theorem upper : 10^16 * imageSum.val ≤ (imageUpper:ℝ) := by
  have aux (x : ℤ) {a b : ℝ} (h : |a| ≤ b) : x*a ≤ b*|(x:ℝ)| := by
    rw [mul_comm b]
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left h (abs_nonneg _)))
  unfold Coeff.val imageUpper
  simp only [Int.ofNat_eq_natCast,Int.natCast_natAbs,Int.cast_add,Int.cast_mul,Int.cast_pow,
    Int.cast_ofNat,Int.cast_abs]
  linarith only [aux imageSum.l log_error,aux imageSum.p pi_error]

private theorem variance_bound :
    trialVariance ≤ (116654/10000000000:ℝ) := by
  have h : imageSum.val / (massSum.c:ℝ) ≤ (imageUpper:ℝ) / (10^16 * massSum.c) := by
    have hm := mass_pos
    rw [div_le_div_iff₀ hm (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right upper hm.le]
  unfold trialVariance
  refine (sub_le_sub h (le_refl (E_trial^2))).trans ?_
  have hm := mass_pos
  have hc : (10:ℝ)^10 * (imageUpper * (massSum.c:ℝ) - 10^16 * (energySum.c:ℝ) * energySum.c) ≤
      116654*10^16 * (massSum.c:ℝ) * massSum.c := by
    exact_mod_cast (show (10:ℤ)^10 * (imageUpper * massSum.c - 10^16 * energySum.c * energySum.c) ≤
      116654*10^16 * massSum.c * massSum.c by decide +kernel)
  unfold E_trial
  field_simp
  linarith only [hc]

theorem trial_variance :
    ‖trialY‖^2 / ‖fermionGraphValue 2 trialG‖^2 ≤ (116654/10000000000:ℝ) := by
  rw [trial_norm,div_one,trial_residual]
  exact variance_bound

theorem trial_temple_sharp :
    -(727992018/100000000:ℝ) ≤ E_trial - trialVariance / (-(45/8)-E_trial) := by
  rw [le_sub_comm,div_le_iff₀ (sub_pos.mpr trial_separator)]
  refine variance_bound.trans (le_trans ?_ (mul_le_mul
    (sub_le_sub trial_energy_interval.1 (le_refl _))
    (sub_le_sub (le_refl _) trial_energy_interval.2) (by norm_num) ?_))
  · norm_num
  · linarith only [trial_energy_interval.1]

theorem trial_temple :
    -(7279921/1000000:ℝ) ≤ E_trial - trialVariance / (-(45/8)-E_trial) :=
  le_trans (by norm_num) trial_temple_sharp

def trialInfidelity : ℝ :=
  (E_trial + 727992018/100000000) / (-(45/8) + 727992018/100000000)

theorem trial_phase_distance :
    trialInfidelity < 1 ∧ 2*trialInfidelity / (2-trialInfidelity) ≤ (2065/1000000:ℝ)^2 := by
  have h : trialInfidelity ≤ 4262/10^9 := by
    unfold trialInfidelity
    rw [div_le_iff₀ (by norm_num)]
    linarith only [trial_energy_interval.2]
  refine ⟨by linarith only [h],(div_le_iff₀ (by linarith only [h])).mpr ?_⟩
  linarith only [h]

theorem li_trial_image :
    ‖fermionGraphValue 2 trialG‖^2 = 1 ∧
    (∀ F : fermionGraph 2, ⟪F,coulombFormOperator 3 2 trialG⟫_ℂ =
      ⟪fermionGraphValue 2 F,trialImage⟫_ℂ) ∧
    formEnergy 3 (graphFormVector trialG) ≤ -(7279913/1000000 : ℝ) :=
  ⟨trial_norm,trial_weakImage,trial_energy.trans_le trial_rayleigh.2⟩

end
end AtomicIonization.Unconditional.Li7
