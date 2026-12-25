module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7ContractCost

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 900000

namespace Parity

def sign (i : Bool) : ℂ := if i then -1 else 1
def part (i : Bool) (f : Orb) : Orb :=
  (2⁻¹:ℂ) • (f + sign i • (Lp.compMeasurePreservingₗᵢ ℂ _ (Measure.measurePreserving_neg volume)) f)

theorem part_ae (i : Bool) (f : Orb) :
    ∀ᵐ x, part i f x = (f x + sign i * f (-x))/2 := by
  have hp : MeasurePreserving (fun x : Space => -x) := Measure.measurePreserving_neg _
  let g := Lp.compMeasurePreserving _ hp f
  filter_upwards [Lp.coeFn_smul (2⁻¹:ℂ) (f+sign i • g), Lp.coeFn_add f (sign i • g),
    Lp.coeFn_smul (sign i) g,Lp.coeFn_compMeasurePreserving f hp] with x hx hy hz hu
  refine hx.trans ?_
  change g x = _ at hu
  simp only [Pi.smul_apply,smul_eq_mul,hy,Pi.add_apply,hz,hu,Function.comp_apply,div_eq_mul_inv,mul_comm]

theorem neg_ae (i : Bool) (f : Orb) : ∀ᵐ x, part i f (-x) = sign i * part i f x := by
  filter_upwards [part_ae i f,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
    (part_ae i f)] with x hx hy
  simp only [hx,hy,neg_neg]
  cases i <;> norm_num [sign] <;> ring

theorem add (f : Orb) : part false f + part true f = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (part false f) (part true f),part_ae false f,part_ae true f]
    with x hx hy hz
  rw [hx,Pi.add_apply,hy,hz]
  norm_num [sign]
  ring

theorem sub (i : Bool) (f g : Orb) : part i (f-g) = part i f - part i g := by
  unfold part
  rw [map_sub]
  module

theorem inner_split (f g : Orb) :
    ⟪f,g⟫_ℂ = ⟪part false f,part false g⟫_ℂ + ⟪part true f,part true g⟫_ℂ := by
  have orth (a b : Orb) : ⟪part false a,part true b⟫_ℂ = 0 := by
    rw [orb_inner]
    have h : (∫ x, star (part false a x) * part true b x) =
        -(∫ x, star (part false a x) * part true b x) := by
      conv_lhs => rw [← integral_neg_eq_self]
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [neg_ae false a,neg_ae true b] with x hx hy
      simp [hx,hy,sign]
    linear_combination (norm := ring) h / 2
  conv_lhs => rw [← add f,← add g]
  rw [inner_add_left,inner_add_right,inner_add_right,orth,← inner_conj_symm (part true f) (part false g),
    orth,map_zero,zero_add,add_zero]

theorem mass (f : Orb) : ‖f‖^2 = ‖part false f‖^2 + ‖part true f‖^2 := by
  simp only [norm_sq_eq_re_inner (𝕜 := ℂ)]
  rw [inner_split f f]
  rfl

theorem moment {f : Orb} (hf : wt f) : Integrable (fun x => ‖x‖^2 * ‖f x‖^2) := by
  unfold wt at hf
  simpa only [norm_smul,mul_pow,Real.norm_of_nonneg (norm_nonneg _)] using hf.norm.integrable_sq

theorem wt_of_int (f : Orb) (hi : Integrable (fun x => ‖x‖^2 * ‖f x‖^2)) : wt f := by
  apply (memLp_two_iff_integrable_sq_norm
    (continuous_norm.aestronglyMeasurable.smul (Lp.memLp f).aestronglyMeasurable)).mpr
  change Integrable (fun x => ‖‖x‖ • f x‖ ^ 2)
  simpa only [norm_smul,mul_pow,Real.norm_of_nonneg (norm_nonneg _)] using hi

theorem part_wt (i : Bool) {f : Orb} (hf : wt f) : wt (part i f) := by
  unfold wt at hf
  have hn := hf.comp_measurePreserving (Measure.measurePreserving_neg volume)
  refine (memLp_congr_ae ?_).mp ((hf.add (hn.const_smul (sign i))).const_smul (2⁻¹:ℂ))
  filter_upwards [part_ae i f] with x hx
  simp only [hx,Pi.smul_apply,Pi.add_apply,Function.comp_apply,norm_neg,Complex.real_smul,
    smul_eq_mul]
  ring

theorem wt_sub {f g : Orb} (hf : wt f) (hg : wt g) : wt (f-g) := by
  unfold wt at *
  refine (memLp_congr_ae ?_).mp (hf.sub hg)
  filter_upwards [Lp.coeFn_sub f g] with x hx
  rw [hx,Pi.sub_apply,Pi.sub_apply,smul_sub]

theorem radial_mass (w : Space → ℝ) (hw : ∀ x, w (-x) = w x)
    (f : Orb) (hi : Integrable (fun x => w x * ‖f x‖^2))
    (hp : ∀ i, Integrable (fun x => w x * ‖part i f x‖^2)) :
    (∫ x, w x * ‖f x‖^2) = (∫ x, w x * ‖part false f x‖^2) +
      (∫ x, w x * ‖part true f x‖^2) := by
  rw [← integral_add (hp false) (hp true)]
  let g := fun x => w x * ‖f x‖^2
  have hh : (∫ x, g x) = ∫ x, (g x + g (-x))/2 := by
    have hn := (Measure.measurePreserving_neg (volume : Measure Space)).integrable_comp_of_integrable (show Integrable g from hi)
    have ha : (∫ x, g x + g (-x)) = (∫ x, g x) + ∫ x, g (-x) :=
      integral_add (show Integrable g from hi) hn
    rw [integral_div,ha,integral_neg_eq_self g]
    ring
  refine hh.trans (integral_congr_ae ?_)
  filter_upwards [part_ae false f, part_ae true f] with x he ho
  simp only [g,hw,he,ho,sign,Bool.false_eq_true,↓reduceIte,one_mul,neg_mul,← sub_eq_add_neg,
    norm_div,Complex.norm_ofNat,div_pow]
  linear_combination (norm := ring) -w x / 4 * parallelogram_law_with_norm ℂ (f x) (f (-x))

def root (i : Bool) (x : Space) : ℝ := Real.sqrt (‖x‖^2 + if i then 21/10 else 2)

theorem root_sq (i : Bool) (x : Space) :
    root i x ^ 2 = ‖x‖^2 + if i then 21/10 else 2 :=
  Real.sq_sqrt (by cases i <;> norm_num <;> positivity)

theorem root_ge (i : Bool) (x : Space) : 1 ≤ root i x :=
  Real.one_le_sqrt.mpr (by cases i <;> norm_num <;> linarith [sq_nonneg ‖x‖])

theorem root_pos (i : Bool) (x : Space) : 0 < root i x := zero_lt_one.trans_le (root_ge i x)
theorem root_cont (i : Bool) : Continuous (root i) := by unfold root; fun_prop
theorem root_neg (i : Bool) (x : Space) : root i (-x) = root i x := by simp [root]

def raw (a : Bool → Space → ℝ) (f : Orb) (x : Space) : ℂ :=
  (a false x : ℂ) * part false f x + (a true x : ℂ) * part true f x

open Classical in
def diag (a : Bool → Space → ℝ) (f : Orb) : Orb :=
  if h : MemLp (raw a f) 2 then h.toLp _ else 0

def Valid (a : Bool → Space → ℝ) (f : Orb) : Prop :=
  (∀ i x, a i (-x) = a i x) ∧ ∀ i, MemLp (fun x => (a i x : ℂ) * part i f x) 2

theorem Valid.eval {a f} (h : Valid a f) :
    ∀ᵐ x, diag a f x = raw a f x := by
  have hm : MemLp (raw a f) 2 := (h.2 false).add (h.2 true)
  rw [diag,dite_eq_left hm]
  exact hm.coeFn_toLp

theorem Valid.component {a f} (h : Valid a f) (i : Bool) :
    ∀ᵐ x, part i (diag a f) x = (a i x : ℂ) * part i f x := by
  filter_upwards [part_ae i (diag a f),h.eval,
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h.eval,
    neg_ae false f,neg_ae true f] with x hx he hn he' ho'
  rw [hx,he,hn]
  simp only [raw,h.1,he',ho']
  cases i <;> norm_num [sign] <;> ring

theorem Valid.integrable {a f} (h : Valid a f) (i : Bool) :
    Integrable (fun x => a i x * ‖part i f x‖^2) := by
  refine ((h.2 i).norm.integrable_mul (Lp.memLp (part i f)).norm).mono'
    ?_ ?_
  · exact ((h.2 i).integrable_mul (Lp.memLp (part i f)).star).aestronglyMeasurable.re.congr
      (Eventually.of_forall fun x => by
        simp only [Pi.mul_apply,Pi.star_apply,Complex.star_def,mul_assoc,
          Complex.mul_conj',← Complex.ofReal_pow,← Complex.ofReal_mul]
        rfl)
  filter_upwards with x
  simp [norm_mul,sq,mul_assoc]

theorem Valid.form {a f} (h : Valid a f) :
    (⟪f,diag a f⟫_ℂ).re = (∫ x, a false x * ‖part false f x‖^2) +
      (∫ x, a true x * ‖part true f x‖^2) := by
  have he (i) : (⟪part i f,part i (diag a f)⟫_ℂ).re = ∫ x, a i x * ‖part i f x‖^2 := by
    rw [orb_inner]
    refine (integral_re (OAI.Coulomb.integrable_star_mul (Lp.memLp (part i f))
      (Lp.memLp (part i (diag a f))))).symm.trans ?_
    apply integral_congr_ae
    filter_upwards [h.component i] with x hx
    rw [hx,mul_left_comm,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,
      ← Complex.ofReal_mul]
    rfl
  rw [inner_split,Complex.add_re,he,he]

theorem valid_bounded (a : Bool → Space → ℝ) (hc : ∀ i, Measurable (a i))
    (hn : ∀ i x, a i (-x) = a i x) (hb : ∀ i x, |a i x| ≤ 1) (f : Orb) :
    Valid a f := by
  refine ⟨hn,fun i => MemLp.of_le (Lp.memLp (part i f))
    ((Complex.measurable_ofReal.comp (hc i)).aestronglyMeasurable.mul
      (Lp.memLp _).aestronglyMeasurable) ?_⟩
  filter_upwards with x
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb i x)

theorem valid_root {f : Orb} (hf : wt f) : Valid root f := by
  refine ⟨root_neg, fun i => ?_⟩
  apply (memLp_two_iff_integrable_sq_norm
    ((Complex.continuous_ofReal.comp (root_cont i)).aestronglyMeasurable.mul
      (Lp.memLp (part i f)).aestronglyMeasurable)).mpr
  simp only [Function.comp_apply,Pi.mul_apply,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,root_sq,add_mul]
  exact (moment (part_wt i hf)).add ((Lp.memLp _).norm.integrable_sq.const_mul _)

def inv (i : Bool) (x : Space) := (root i x)⁻¹

theorem valid_inv (f : Orb) : Valid inv f :=
  valid_bounded inv (fun i => (root_cont i).measurable.inv)
    (by simp [inv,root_neg]) (fun i x => by
      rw [inv,abs_of_pos (inv_pos.mpr (root_pos _ _))]
      exact inv_le_one_of_one_le₀ (root_ge i x)) f

end Parity

open Parity

def oddSq (f : Orb) := ∫ x, ‖(f x - f (-x))/2‖ ^ 2
def B2 (f : Orb) := rSq f + 2 * ‖f‖^2 + oddSq f / 10
def rootB (f : Orb) := diag root f
def invB (f : Orb) := diag Parity.inv f

theorem oddSq_eq (f : Orb) : oddSq f = ‖part true f‖^2 := by
  rw [lp_norm_sq]
  apply integral_congr_ae
  filter_upwards [part_ae true f] with x hx
  simp [hx,sign,sub_eq_add_neg]

theorem invB_selfAdjoint (f g : Orb) : ⟪invB f,g⟫_ℂ = ⟪f,invB g⟫_ℂ := by
  have he (i) : ⟪part i (invB f),part i g⟫_ℂ = ⟪part i f,part i (invB g)⟫_ℂ := by
    rw [orb_inner,orb_inner]
    apply integral_congr_ae
    filter_upwards [(valid_inv f).component i,(valid_inv g).component i] with x hx hy
    simp only [invB,hx,hy,Complex.star_def,map_mul,Complex.conj_ofReal]
    ring
  rw [inner_split,inner_split f,he,he]

theorem invB_le (f : Orb) : ‖invB f‖ ≤ ‖f‖ := by
  have hb (i) : ‖part i (invB f)‖^2 ≤ ‖part i f‖^2 := by
    rw [lp_norm_sq,lp_norm_sq]
    refine integral_mono_ae (Lp.memLp _).norm.integrable_sq (Lp.memLp _).norm.integrable_sq ?_
    filter_upwards [(valid_inv f).component i] with x hx
    rw [invB,hx,norm_mul,Complex.norm_real,Parity.inv,Real.norm_of_nonneg (inv_nonneg.mpr
      (root_pos _ _).le)]
    exact pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr (root_pos i x).le) (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (root_ge i x))) 2
  exact le_of_sq_le_sq (by rw [mass,mass f]; exact add_le_add (hb false) (hb true)) (norm_nonneg _)

theorem parity_multipliers (f : Orb) :
    wt (invB f) ∧ rootB (invB f) = f ∧
    (⟪invB f,f⟫_ℂ).re = (⟪invB f,rootB (invB f)⟫_ℂ).re := by
  have hw (i) : wt (part i (invB f)) := by
    apply wt_of_int
    refine (Lp.memLp (part i f)).norm.integrable_sq.mono_nonneg
      ((continuous_norm.pow 2).aestronglyMeasurable.mul
        (Lp.memLp (part i (invB f))).norm.integrable_sq.aestronglyMeasurable)
      (ae_of_all _ fun _ => by positivity) ?_
    filter_upwards [(valid_inv f).component i] with x hx
    rw [invB,hx,norm_mul,mul_pow,← mul_assoc,Complex.norm_real,Real.norm_eq_abs,sq_abs,Parity.inv,
      inv_pow,← div_eq_mul_inv]
    apply mul_le_of_le_one_left (sq_nonneg _)
    rw [div_le_iff₀ (pow_pos (root_pos i x) 2),one_mul,root_sq]
    exact le_add_of_nonneg_right (by cases i <;> norm_num)
  have hf : wt (invB f) := by
    have ha := hw false
    have hb := hw true
    unfold wt at *
    refine (memLp_congr_ae ?_).mp (ha.add hb)
    have hh := Lp.coeFn_add (part false (invB f)) (part true (invB f))
    rw [Parity.add] at hh
    filter_upwards [hh] with x hx
    rw [hx,Pi.add_apply,Pi.add_apply,smul_add]
  have he : rootB (invB f) = f := by
    have hp (i) : part i (rootB (invB f)) = part i f := by
      apply Lp.ext
      filter_upwards [(valid_root hf).component i,(valid_inv f).component i] with x hx hy
      rw [rootB,hx,invB,hy,Parity.inv,Complex.ofReal_inv,mul_inv_cancel_left₀
        (Complex.ofReal_ne_zero.mpr (root_pos i x).ne')]
    exact (Parity.add _).symm.trans (by rw [hp,hp,Parity.add])
  exact ⟨hf,he,by rw [he]⟩

theorem parity_decomposition (w : Orb) :
    w = ⟪hyd1s 2,w⟫_ℂ • hyd1s 2 + part false (Q₀Z 2 w) + part true (Q₀Z 2 w) ∧
    perpZ 2 (part false (Q₀Z 2 w)) ∧ part true (Q₀Z 2 w) = part true w := by
  have he : part true (hyd1s 2) = 0 := by
    apply Lp.ext
    have ha := hyd1s_ae (by norm_num : (0:ℝ) < 2)
    filter_upwards [part_ae true (hyd1s 2),ha,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae ha] with x hx hy hz
    simp [hx,hy,hz,hydFn,sign]
  have ho (g : Orb) : ⟪hyd1s 2,part true g⟫_ℂ = 0 := by
    have h := inner_split (hyd1s 2) g
    have ha := Parity.add (hyd1s 2)
    rw [he,add_zero] at ha
    rw [ha,he,inner_zero_left,add_zero] at h
    exact add_left_cancel (a := ⟪hyd1s 2, part false g⟫_ℂ) (by
      rw [← inner_add_right,Parity.add,h,add_zero])
  refine ⟨by rw [add_assoc,Parity.add,Q₀Z_apply,add_sub_cancel],?_,?_⟩
  · have h := Q₀Z_perp (by norm_num : (0:ℝ) < 2) w
    unfold perpZ at *
    rwa [← Parity.add (Q₀Z 2 w),inner_add_right,ho,add_zero] at h
  rw [Q₀Z_apply,Parity.sub]
  have hs (a : ℂ) : part true (a • hyd1s 2) = a • part true (hyd1s 2) := by
    unfold part
    rw [map_smul]
    module
  rw [hs,he,smul_zero,sub_zero]

def interpWeight (s d : ℝ) := d^2 / (s^2 + d^2)
def splitWeight (s : ℝ) (i : Bool) (x : Space) := s^2 / (s^2 + root i x ^ 2)
def splitB (s : ℝ) (w : Orb) := diag (splitWeight s) w

def interpIn (s : ℝ) (f : Orb) : ℝ :=
  (∫ x, interpWeight s (root false x) * ‖part false f x‖^2) +
  (∫ x, interpWeight s (root true x) * ‖part true f x‖^2)

def channelDensity (φ : Wave) (v : Orb) (x : Configuration 3) :=
  ‖Lχ φ v x‖^2 + ‖Jχ φ v x‖^2
def interpChannel (s : ℝ) (φ : Wave) (v : Orb) :=
  ∫ x, interpWeight s (dxy x) * channelDensity φ v x

def interp (s : ℝ) (φ : Wave) (v : Orb) :=
  interpChannel s φ v + interpChannel s (residualZ 2 φ) v / 2 +
    interpWeight s (10/9) * Cnorm 2 φ v

theorem interpWeight_bounds (s d : ℝ) : interpWeight s d ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by unfold interpWeight; positivity,
    div_le_one_of_le₀ (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)⟩

theorem B2_integrable {f : Orb} (hf : wt f) (i : Bool) :
    Integrable (fun x => root i x ^ 2 * ‖part i f x‖^2) := by
  simp only [root_sq,add_mul]
  exact (moment (part_wt i hf)).add ((Lp.memLp _).norm.integrable_sq.const_mul _)

theorem B2_integral {f : Orb} (hf : wt f) :
    B2 f = (∫ x, root false x ^ 2 * ‖part false f x‖^2) +
      (∫ x, root true x ^ 2 * ‖part true f x‖^2) := by
  have he := radial_mass (fun x => ‖x‖^2) (by simp) f (moment hf) (fun i => moment (part_wt i hf))
  simp only [B2,rSq,oddSq_eq,he,root_sq,Bool.false_eq_true,↓reduceIte,add_mul]
  rw [integral_add (moment (part_wt false hf))
        ((Lp.memLp _).norm.integrable_sq.const_mul _),
      integral_add (moment (part_wt true hf))
        ((Lp.memLp _).norm.integrable_sq.const_mul _),
      integral_const_mul,integral_const_mul,← lp_norm_sq,← lp_norm_sq,mass f]
  ring

theorem rootB_sq {f : Orb} (hf : wt f) : ‖rootB f‖^2 = B2 f := by
  rw [Parity.mass,B2_integral hf]
  have hh (i) : ‖part i (rootB f)‖^2 = ∫ x, root i x ^ 2 * ‖part i f x‖^2 := by
    rw [lp_norm_sq]
    apply integral_congr_ae
    filter_upwards [(valid_root hf).component i] with x hx
    rw [rootB,hx,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [hh,hh]

end
end AtomicIonization.Unconditional
