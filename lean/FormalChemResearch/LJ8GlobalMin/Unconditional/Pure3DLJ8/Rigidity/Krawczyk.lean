module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Rigidity.Stationary

@[expose] public section
set_option warningAsError false

open Filter Topology
open LJ8SoundnessKernel LJ8RigidityUniqueness Finset
namespace Pure3DLJ8.Rigidity
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000


/- A second Krawczyk enclosure at a 160-bit dyadic refinement of the
archive centre. The preconditioner is 10⁻¹⁸ times the identity on the chart.
Both the displacement and the Jacobian evaluation point are independently
quantified. The norm here is Frobenius, including in the defect estimate. -/

def dyadic : Point := ![
  ![0, 0, 0],
  ![(732479038920287305153458351256442282681716026695/730750818665451459101842416358141509827966271488), 0, 0],
  ![(1916703340677693548132566244956595178648224389157/1461501637330902918203684832716283019655932542976), (1389470535882271350473317088284303030075230942583/1461501637330902918203684832716283019655932542976), 0],
  ![(732479038920287305153458351256442282681716026695/1461501637330902918203684832716283019655932542976), (563236847655373721416359594910319288998378418921/365375409332725729550921208179070754913983135744), (-11946412118760932573956657415061873068825737041/1461501637330902918203684832716283019655932542976)],
  ![(-451745262837118937825649542443710613284792335767/1461501637330902918203684832716283019655932542976), (1389470535882271350473317088284303030075230942583/1461501637330902918203684832716283019655932542976), 0],
  ![(732479038920287305153458351256442282681716026695/1461501637330902918203684832716283019655932542976), (127028639086330081968926963942543013505875009421/182687704666362864775460604089535377456991567872), (371824377081013629543960153681636213749263665253/730750818665451459101842416358141509827966271488)],
  ![(732479038920287305153458351256442282681716026695/1461501637330902918203684832716283019655932542976), (501143339501260797343479113193613186903790438153/730750818665451459101842416358141509827966271488), (-746968222956971524651834439656302616981064900247/1461501637330902918203684832716283019655932542976)],
  ![(732479038920287305153458351256442282681716026695/1461501637330902918203684832716283019655932542976), (-356768941844929545725225702977866311757332171605/1461501637330902918203684832716283019655932542976), (603416790871711353767799224477281191106894785439/730750818665451459101842416358141509827966271488)]]

theorem dyadic_gauge : Gauge dyadic := by norm_num [Gauge,dyadic]

theorem rounding : frobSq (dyadic-seed : Point) ≤ 1/10^95 := by
  norm_num [frobSq,Fin.sum_univ_succ,dyadic,seed]

def radiusSq : ℝ := 1/2^224
def local160 (X : Point) : Prop := Gauge X ∧ frobSq (X-dyadic : Point) ≤ radiusSq

theorem tiny_local {X : Point} (h : Tiny X) : local160 X := by
  have b := sub_bound (X-seed) (dyadic-seed)
  rw [sub_sub_sub_cancel_right] at b
  exact ⟨h.1,by unfold radiusSq; linarith only [b,h.2,rounding]⟩

theorem local_small {X : Point} (hx : local160 X) :
    frobSq (X-seed : Point) < 1/10^14 := by
  have b := sub_bound (X-dyadic) (seed-dyadic)
  rw [sub_sub_sub_cancel_right,length_rev seed dyadic] at b
  have h := hx.2
  unfold radiusSq at h
  linarith only [b,h,rounding]

theorem local_wide {X : Point} (hx : local160 X) : Wide X := ⟨hx.1,(local_small hx).le⟩

theorem grad_differentiable {X : Point} (hx : Wide X) :
    DifferentiableAt ℝ reduced X := by
  apply differentiableAt_pi.mpr
  intro i
  apply differentiableAt_pi.mpr
  intro k
  simp only [reduced]
  split_ifs
  · unfold grad
    apply DifferentiableAt.fun_sum
    intro j _
    by_cases hij : i = j
    · subst j; simp
    have hn : sqDist X i j ≠ 0 := (near_free hx.near i j hij).ne'
    have hq : DifferentiableAt ℝ (fun A : Point => sqDist A i j) X := by unfold sqDist; fun_prop
    have hv := hq.inv hn
    unfold Pure3DSubclusters.slope
    fun_prop
  · exact differentiableAt_const _

theorem grad_at_dyadic : frobSq (reduced dyadic) ≤ 1/10^77 := by
  have hn : Wide dyadic := ⟨dyadic_gauge,rounding.trans (by norm_num)⟩
  have e := sub_bound (reduced dyadic-reduced seed) (-reduced seed)
  rw [sub_neg_eq_add,sub_add_cancel] at e
  have h : frobSq (-reduced seed : Point) = frobSq (reduced seed) := by simp [frobSq]
  linarith only [e,h,gradient_bound hn.near seed_near,rounding,reduced_seed]

theorem jacobian_defect {X : Point} (hx : local160 X) {D : Point} (hd : Gauge D) :
    frobSq (D-stepSize • fderiv ℝ reduced X D : Point) ≤ (1-1/10^19)*frobSq D := by
  let line := fun t : ℝ => X+t • D
  have hl : HasDerivAt line D 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const D).const_add X
  have ht : HasDerivAt (fun t => newton (line t)) (D-stepSize • fderiv ℝ reduced X D) 0 := by
    have h0 : line 0 = X := by simp [line]
    have hg := (grad_differentiable (local_wide hx)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h0.symm
    exact hl.sub (hg.const_smul stepSize)
  have hlim := ht.tendsto_slope_zero
  simp only [zero_add,show line 0 = X by simp [line]] at hlim
  have hc : Continuous (fun A : Point => frobSq A) := by unfold frobSq; fun_prop
  refine le_of_tendsto (hc.continuousAt.tendsto.comp hlim) ?_
  have hsmall : ∀ᶠ t in 𝓝 (0:ℝ), frobSq (line t-seed : Point) < 1/10^14 := by
    have h : ContinuousAt (fun t => frobSq (line t-seed : Point)) 0 :=
      hc.continuousAt.comp (hl.continuousAt.fun_sub continuousAt_const)
    exact h.eventually_lt continuousAt_const (by simpa [line] using local_small hx)
  have escale (t : ℝ) (A : Point) : frobSq (t • A : Point) = t^2*frobSq A := by
    simp only [frobSq,Pi.smul_apply,smul_eq_mul,mul_pow,mul_sum]
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hsmall,self_mem_nhdsWithin] with t ht' hn
  have ht0 : t ≠ 0 := hn
  have hw : Wide (line t) := by
    refine ⟨(gauge_iff _).mpr ?_,ht'.le⟩
    intro i k hik
    simp [line,(gauge_iff X).mp hx.1 i k hik,(gauge_iff D).mp hd i k hik]
  have b := contraction hw (local_wide hx)
  rw [show line t-X = t • D by simp [line],escale] at b
  simp only [Function.comp_apply,escale]
  exact (mul_le_mul_of_nonneg_left b (sq_nonneg t⁻¹)).trans (by field_simp; linarith)

/-- Krawczyk image, written relative to the centre. -/
def image160 (X D : Point) : Point :=
  (D-stepSize • fderiv ℝ reduced X D) - stepSize • reduced dyadic

theorem krawczyk160 {X D : Point} (hx : local160 X) (hd : Gauge D)
    (hb : frobSq D ≤ radiusSq) : frobSq (image160 X D) < radiusSq := by
  let A : Point := D-stepSize • fderiv ℝ reduced X D
  let B : Point := stepSize • reduced dyadic
  have b : frobSq B = stepSize^2*frobSq (reduced dyadic) := by
    simp only [B,frobSq,Pi.smul_apply,smul_eq_mul,mul_pow,mul_sum]
  have h : frobSq (image160 X D) ≤ (1+1/10^20)*frobSq A + (1+10^20)*frobSq B := by
    change frobSq (A-B : Point) ≤ _
    simp only [frobSq,mul_sum,← sum_add_distrib,Pi.sub_apply]
    exact sum_le_sum fun i _ => sum_le_sum fun k _ => by
      linarith only [sq_nonneg (A i k+10^20*B i k)]
  rw [b,stepSize] at h
  have ha : frobSq A ≤ (1-1/10^19)*frobSq D := jacobian_defect hx hd
  unfold radiusSq at hb ⊢
  linarith only [h,ha,hb,grad_at_dyadic]

theorem krawczyk_inclusion {X D : Point} (hx : local160 X) (hd : Gauge D)
    (hb : frobSq D ≤ radiusSq) :
    Gauge (dyadic + image160 X D) ∧
      frobSq (dyadic + image160 X D - dyadic : Point) < radiusSq := by
  refine ⟨(gauge_iff _).mpr ?_,by rw [add_sub_cancel_left]; exact krawczyk160 hx hd hb⟩
  intro i k hi
  have hl : HasDerivAt (fun t : ℝ => X+t • D) D 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const D).const_add X
  have hg := (grad_differentiable (local_wide hx)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hl (by simp)
  have he := hasDerivAt_pi.mp (hasDerivAt_pi.mp hg i) k
  have hz : fderiv ℝ reduced X D i k = 0 := by
    apply he.unique
    simp only [Function.comp_apply,reduced,not_lt.mpr hi,ite_false]
    exact hasDerivAt_const _ _
  simp [image160,hz,(gauge_iff _).mp hd i k hi,(gauge_iff _).mp dyadic_gauge i k hi,
    show reduced dyadic i k = 0 by simp [reduced,not_lt.mpr hi]]

theorem krawczyk_stationary :
    ∃ X : Point, local160 X ∧ archivedBox X ∧ criticalLower ≤ X ∧ X ≤ criticalUpper ∧
      CollisionFree X ∧ Stationary X ∧ exactEnergyLower ≤ ljEnergy X ∧
      ljEnergy X ≤ exactEnergyUpper ∧ ∀ Z : Point, archivedBox Z → Stationary Z → Z = X := by
  obtain ⟨X,hx,h⟩ := exists_fixed
  have hs := stationary_of_fixed hx h
  have he := stationary_energy hx hs
  exact ⟨X,tiny_local hx,tiny_archived hx,(tiny_critical hx).1,(tiny_critical hx).2,
    near_free hx.wide.near,hs,he.1,he.2,fun Z hz hsZ =>
      unique (archived_wide hz) hx.wide (fixed_of_stationary hz hsZ) h⟩

end
end Pure3DLJ8.Rigidity
