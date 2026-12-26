module

public import FormalChemResearch.LowerEndotacticPersistence.Continuation

/-! A weighted shrinking box gives nonlinear stability without requiring a complete
flow for the polynomial vector field, which has finite-time escape elsewhere. -/
@[expose] public section
noncomputable section
namespace LowerEndotacticPersistence
open Set Filter Topology Metric Chemlib.Dynamics FormalChem.Dynamics.KamkeComparison
open LowerEndotacticPersistence.Affine

def width (δ t : ℝ) := δ * Real.exp (-(t/10))
def weight3 : Vec 3 := ![1,1,3/2]
def wall (s δ t : ℝ) : Vec 3 := fun i => s + width δ t * weight3 i
def speed (δ t : ℝ) : Vec 3 := fun i => -(width δ t / 10) * weight3 i

variable {δ T : ℝ} {p : Vec 3} {x : ℝ → Vec 3}

theorem width_bounds (hd : 0 < δ) {t : ℝ} (ht : 0 ≤ t) :
    0 < width δ t ∧ width δ t ≤ δ :=
  ⟨mul_pos hd (Real.exp_pos _),mul_le_of_le_one_right hd.le
    (Real.exp_le_one_iff.mpr (by linarith))⟩

theorem wall_deriv (s δ t : ℝ) : HasDerivAt (wall s δ) (speed δ t) t := by
  have dw : HasDerivAt (width δ) (-(width δ t/10)) t := by
    convert (((hasDerivAt_id' t).div_const 10).neg.exp.const_mul δ) using 1 <;> try rfl
    simp only [width,Pi.neg_apply]
    ring
  exact hasDerivAt_pi.mpr fun i => (dw.mul_const (weight3 i)).const_add s

theorem wall_strict (hd : 0 < δ) (hs : δ ≤ 1/10) {t : ℝ} (ht : 0 ≤ t) :
    StrictlyBelow (field3D (wall 1 δ t)) (speed δ t) ∧
    StrictlyBelow (-field3D (-wall (-1) δ t)) (speed δ t) := by
  obtain ⟨hp,hl⟩ := width_bounds hd ht
  have h2 := mul_le_mul_of_nonneg_left (hl.trans hs) hp.le
  have h3 := mul_le_mul_of_nonneg_left (hl.trans hs) (sq_nonneg (width δ t))
  have h4 := pow_pos hp 3
  constructor <;> intro i <;> fin_cases i <;>
    norm_num [field3D,wall,speed,weight3] <;> nlinarith

theorem shrinking_box (hd : 0 < δ) (hs : δ ≤ 1/10) (hp : dist p 1 < δ)
    (hx : Sol p x T) (t : ℝ) (ht : t ∈ Icc 0 T) : dist (x t) 1 < 2 * width δ t := by
  have hi (i : Fin 3) : 1 - δ < x 0 i ∧ x 0 i < 1 + δ := by
    have h := (dist_pi_lt_iff hd).mp hp i
    rw [Real.dist_eq,Pi.one_apply,abs_lt] at h
    rw [hx.1]
    constructor <;> linarith
  have wt (i) : 1 ≤ weight3 i ∧ weight3 i < 2 := by fin_cases i <;> norm_num [weight3]
  have base (i) : δ ≤ width δ 0 * weight3 i := by
    simpa [width] using le_mul_of_one_le_right hd.le (wt i).1
  have above := strict_comparison (T := T) (x := x) (y := wall 1 δ)
    (dx := fun t => field3D (x t)) (dy := speed δ) cooperative hx.2
    (fun s _ => (wall_deriv _ _ s).hasDerivWithinAt) (fun _ _ => le_rfl)
    (fun _ h => (wall_strict hd hs h.1).1)
    (fun i => (hi i).2.trans_le (add_le_add_right (base i) _)) t ht
  let f (y : Vec 3) := -field3D (-y)
  have q : Quasimonotone f := fun y z i h he =>
    neg_le_neg (cooperative (-z) (-y) i (neg_le_neg h) (congrArg Neg.neg he.symm))
  have below := strict_comparison (T := T) (x := fun s => -x s) (y := wall (-1) δ)
    (dx := fun s => -field3D (x s)) (dy := speed δ) q (fun s h => (hx.2 s h).neg)
    (fun s _ => (wall_deriv _ _ s).hasDerivWithinAt) (fun _ _ => by simp [f])
    (fun _ h => (wall_strict hd hs h.1).2)
    (fun i => by simp only [Pi.neg_apply,wall]; linarith [(hi i).1,base i]) t ht
  have hpos := (width_bounds hd ht.1).1
  apply (dist_pi_lt_iff (mul_pos (by norm_num) hpos)).mpr
  intro i
  rw [Real.dist_eq,Pi.one_apply,abs_lt]
  have lo := below i
  have up := above i
  simp only [Pi.neg_apply,wall] at lo up
  constructor <;> nlinarith [(wt i).2]

theorem nearby_continuation (hp : dist p 1 < 1/10) : HasForwardContinuation field3D p := by
  apply continue_unbounded
  intro bd
  have hm := finite_maximal bd
  let K := LaSalle.sublevel (fun y : Vec 3 => dist y 1) 1
  have cp : IsCompact K := isCompact_closedBall (1 : Vec 3) 1
  have ev : ∀ᶠ t in 𝓝[<] (sSup (times p)), orbit p t ∈ K := by
    filter_upwards [Ioo_mem_nhdsLT hm.pos] with t ht
    have sol : Sol p (orbit p) t :=
      ⟨hm.init,fun s hs => (hm.seg ht.2 s hs).mono Icc_subset_Ici_self⟩
    have hd : (0:ℝ) < 1/10 := by norm_num
    have bound := shrinking_box hd le_rfl hp sol t (right_mem_Icc.mpr ht.1.le)
    change dist (orbit p t) 1 ≤ 1
    linarith [(width_bounds hd ht.1.le).2]
  obtain ⟨q,_,hq⟩ := cp.exists_mapClusterPt_of_frequently ev.frequently
  exact hm.no_cluster q hq

theorem blowup3D_local_stability : LocallyAsymptoticallyStableWithin univ field3D 1 := by
  refine ⟨mem_univ _,blowup3D_equilibrium,?_,1/10,by norm_num,?_⟩
  · intro ε he
    let δ := min (ε/2) (1/10)
    have hd : 0 < δ := lt_min (half_pos he) (by norm_num)
    refine ⟨δ,hd,fun z _ hz T _ u hu t ht => ⟨mem_univ _,?_⟩⟩
    have cmp := shrinking_box hd (min_le_right ..) hz hu t ht
    linarith [(width_bounds hd ht.1).2,show δ ≤ ε/2 from min_le_left ..]
  intro z _ hz
  refine ⟨nearby_continuation hz,?_⟩
  intro u hu
  rw [tendsto_iff_dist_tendsto_zero]
  have lim : Tendsto (fun t => 2 * width (1/10) t) atTop (𝓝 0) := by
    have e := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const (show (0:ℝ) < 10 by norm_num))
    simpa [width,Function.comp_def] using (e.const_mul (1/10 : ℝ)).const_mul 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ => dist_nonneg)
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (shrinking_box (by norm_num) le_rfl hz
    ⟨hu.1.1,fun s hs => (hu.1.2 s hs.1).mono Icc_subset_Ici_self⟩ t (right_mem_Icc.mpr ht)).le

end LowerEndotacticPersistence
