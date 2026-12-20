"""Proposed imports and specialized goal types. Lean stdin only, no generated modules."""
from graphlib import TopologicalSorter
import re
import sys
from compress_kernel import BASE,check_stdin
sys.path.insert(0,str(BASE/'probes/stage7_he3_coercivity_probe'))
from blueprint import ROWS as HE_ROWS

PREFIX='W4Ionization.Unconditional.'
# The referenced RealHe7 modules are proposals in the sibling blueprint.
# These are their Z=3 specializations, not theorems already in the checkout.
SHARED={
    'One':'unchanged', 'Contract':'unchanged', 'Pauli':'unchanged',
    'OneGap':'Z²/8 and 3Z²/8', 'OneGround':'normalized g_Z and -Z²/2',
    'TriForm':'Z and core energy', 'Spin':'Z and core energy',
    'TriProject':'g_Z', 'TriSectors':'g_Z', 'Kernel':'normalized symmetric H1 kernel',
    'KernelBound':'1 - squared gg overlap', 'Create':'normalized symmetric H1 kernel',
    'Decompose':'contraction constant strictly below one',
    'Overlap':'retain 1 - squared gg overlap before the helium-only 2t relaxation',
    'Remove':'deleted pair W and projections only', 'FreeSectors':'Z² and g_Z',
    'Cross':'pair weak equation and g_Z eigenvector',
    'ExchangeForm':'Z and core weak equation; extract Vcost from Channels'
}

SCOPE="""open W4Ionization OAI.CoulombAtom MeasureTheory Filter
open W4Ionization.RealHamiltonian W4Ionization.Unconditional W4Ionization.Unconditional.HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
namespace W4Ionization.Unconditional.ProbeLi
abbrev Orb := Lp ℂ 2 (volume : Measure Space)
abbrev OrbH := weakGraph spaceDirections
abbrev TriH := weakGraph (sectorDirections 3)
abbrev TriL := Lp ℂ 2 (volume : Measure (Configuration 3))
abbrev v1 (u : OrbH) : Orb := u.val none
abbrev v3 (u : TriH) : TriL := u.val none
def alt (u : TriH) := ∀ᵐ x, v3 u (x ∘ Equiv.swap 0 1) = -v3 u x
def h1 (u : OrbH) := (∑ i, ‖u.val (some i)‖^2)/2 - 3 * ∫ x, ‖v1 u x‖^2 / ‖x‖
def coreOK (u : H1) := ‖HeSpatial.val u‖^2 = 1 ∧ exchange u = u ∧ WeakEigen 3 (E 3 2) (lift u)
def bound (u : H1) (φ : Wave) := coreOK u ∧ Represents u φ
abbrev Profile := ℝ → ℂ
abbrev Rad := Lp ℂ 2 (volume.restrict (Set.Ioi (0:ℝ)))
abbrev Nodes := Fin 152 → ℝ
abbrev Higher := Fin 54 → ℝ
variable (e0 : Orb) (gg : HeSpatial.L) (ggSpin : fermionSpace 2)
variable (perp : Orb → Prop) (pairMass : Wave → ℝ) (hPair : OrbH → OrbH → ℂ)
variable (q : TriH → ℝ) (q₃ : TriH → TriH → ℂ) (ordered : Spins 3 → TriH → TriH)
variable (Q₀ : Orb →L[ℂ] Orb) (P₃ Q₃ : Fin 3 → TriH →ₗ[ℂ] TriH) (occ : ℕ → TriH → TriH)
variable (Rφ γ : Wave → Orb →L[ℂ] Orb) (createL : H1 → Orb →L[ℂ] TriL)
variable (addUp : H1 → OrbH → TriH) (takeCore : H1 → TriL →L[ℂ] Orb)
variable (remOrth : H1 → TriH → Prop) (pairW : Fin 3 → TriH → ℝ)
variable (Vcost : Wave → Orb → ℝ) (trialG : fermionGraph 2) (trialY : fermionSpace 2)
variable (trialCheck : Bool) (radCheck angCheck : Bool)
variable (p : Orb) (alpha : ℝ) (trialPhi : Wave) (trialU : H1)
variable (residualHS : Wave → ℝ) (modelError : Wave → Orb → ℝ)
variable (dual : Wave → OrbH → Orb → Orb → ℝ)
variable (pExchange : Orb → ℝ) (radialOrb : Orb → Prop) (weight : Orb → ℝ)
variable (stepFunction : Rad → Prop) (cutCore : Rad →L[ℂ] Rad) (Xcost : Rad → ℝ) (K : Rad →L[ℂ] Rad)
variable (mode : Bool → Profile → Rad → Rad → ℝ) (allowed : Bool → Profile → Prop)
variable (meshForm : Nodes → ℝ → ℝ → ℝ → ℝ) (highForm : Higher → ℝ)
variable (restricted : Nodes → ℝ → ℝ → ℝ → ℝ) (restrictedHigh : Higher → ℝ)
variable (lowPart : Orb → Orb) (highPart : Orb → Orb)
"""
# Local symbols represent future definitions, not assumptions on the final theorem.
SYMBOLS={
'e0 gg ggSpin':'hydrogenic charge-three 1s, tensor square, normalized singlet',
'perp pairMass':'orthogonality to e0 and squared gg overlap of the spatial core',
'hPair q q₃':'hydrogenic polarization and triple form shifted by E 3 2, diagonal and polarization',
'ordered Q₀ P₃ Q₃ occ':'ordered spin components, one-body complement, coordinate projections and occupations',
'Rφ γ createL addUp takeCore remOrth pairW Vcost':'same contractions and wedge conventions as ReconHe, e0 at charge three',
'trialG trialY trialPhi trialU':'normalized singlet graph, weak image, spatial representative and graph',
'trialCheck radCheck angCheck':'three arithmetic validators from compress_trial.py and compress_radial.py',
'p alpha residualHS modelError weight':'normalized exponential orbital, positive trial overlap, residual HS norm, exchange error and weighted integral from core()',
'dual':'last mixed expression of proof.py step 3, with Delta=21557/100000',
'pExchange radialOrb lowPart highPart':'normalized p-kernel form with squared overlap factor, spherical average invariance, spherical average and complement',
'stepFunction cutCore K Xcost':'constant on each core cell, restriction to (0,6), compressed radial exchange and exact p-kernel quadratic form on dr',
'mode allowed':'scalar dual forms on dr (true for radial), compact smooth reduced profiles vanishing at 0, with g-orthogonality in the radial case',
'meshForm highForm restricted restrictedHigh':'rounded integer matrices divided by scale, and pre-rounding continuous cell Schur form'
}

def shared():
    # With the exception of the three unchanged signatures, plan to factor
    # out charge, orbital and core energy before He-specific estimates.
    mods=[]
    for _,name,deps,loc,th,sig,_ in HE_ROWS:
        if name not in SHARED:continue
        sig=(sig.replace('val u !','HeSpatial.val u !').replace('E 2 2','E 3 2').replace('formEnergy 2','formEnergy 3')
                .replace('-(1/2 : ℝ)','-(9/8 : ℝ)').replace('-(3/2 : ℝ)','-(27/8 : ℝ)')
                .replace(' 3/2 *',' 27/8 *').replace('= -2 *','= -(9/2) *'))
        if name in ('Kernel','KernelBound'):
            sig=sig.replace('∀ φ : Wave, IsHeGroundSpatialSinglet φ →','∀ (φ : Wave) (u : H1), bound u φ →')
            sig=sig.replace('∀ φ : Wave, Good φ →','∀ (φ : Wave) (u : H1), bound u φ →')
            sig=sig.replace('heProjectedOccupancy φ','(1-pairMass φ)').replace('19/400','(1-pairMass φ)')
        sig=(sig.replace('IsHeGroundSpatialSinglet φ → Represents u φ','bound u φ')
                .replace('Good φ → Represents u φ','bound u φ').replace('19/200','(1-pairMass φ)'))
        if name=='Decompose':
            sig=sig.replace('bound u φ →','bound u φ → 0 < pairMass φ →')
        # Vcost and the direct product must live upstream of Cross,ExchangeForm.
        deps=['Create' if x=='Channels' else x for x in deps]
        deps=list(dict.fromkeys(deps))
        mods.append((name,deps,loc,th,sig))
    assert len(mods)==len(SHARED)
    return mods

FORM='∀ F : fermionGraph 3, -(14991/2000 : ℝ) * ‖fermionGraphValue 3 F‖^2 ≤ formEnergy 3 (graphFormVector F)'
LOWER='-(14991/2000 : ℝ) ≤ E 3 3'
MAIN='E 3 4 < E 3 3 ∧ ∀ N : ℕ, 5 ≤ N → E 3 N = E 3 (N-1) ∧ ¬ HasEigenLeThreshold 3 N'
ROWS=[]
def wp(name,deps,loc,th,sig):
    ROWS.append((name,deps.split(),loc,th,sig))

wp('Bare','OneGap Contract RealHeBareSeparator',540,'li_pair_separator',
   '∀ G : fermionGraph 2, -(45/8 : ℝ) * ‖fermionGraphValue 2 G‖^2 - 27/8 * ‖⟪ggSpin,fermionGraphValue 2 G⟫_ℂ‖^2 ≤ formEnergy 3 (graphFormVector G)')
wp('TrialArithmetic','',220,'trial_arithmetic','trialCheck = true')
wp('TrialMoments','TrialArithmetic RealHylleraasMoments RealHeGroundMoments',820,'li_trial_moments',
   'heOneElectronR2 trialPhi ≤ 44628/100000 ∧ heOneElectronR4 trialPhi ≤ 53/100 ∧ 96894/100000 ≤ pairMass trialPhi')
wp('TrialImage','TrialMoments RealHe22Trial',920,'li_trial_image',
   '‖fermionGraphValue 2 trialG‖^2 = 1 ∧ (∀ F : fermionGraph 2, ⟪F,coulombFormOperator 3 2 trialG⟫_ℂ = ⟪fermionGraphValue 2 F,trialY⟫_ℂ) ∧ formEnergy 3 (graphFormVector trialG) ≤ -(7279913/1000000 : ℝ)')
wp('Temple','TrialImage Bare RealHeTempleForm',720,'li_core_temple',
   '-(7279921/1000000 : ℝ) ≤ E 3 2 ∧ E 3 2 ≤ -(7279913/1000000 : ℝ) ∧ ∃ (u : H1) (φ : Wave), bound u φ ∧ ‖HeSpatial.val u - HeSpatial.val trialU‖ ≤ 2065/1000000')
wp('Rotation','Temple RealHeGroundSymmetry',440,'li_core_rotation',
   '∀ (u : H1) (φ : Wave), bound u φ → ∀ O : Space ≃ₗᵢ[ℝ] Space, ∀ᵐ x : Space × Space, φ (O x.1) (O x.2) = φ x.1 x.2')
wp('Moments','Temple Rotation RealHeGroundMoments',670,'li_core_moments',
   '∀ (u : H1) (φ : Wave), bound u φ → 9682/10000 ≤ pairMass φ ∧ heOneElectronR2 φ ≤ 451/1000 ∧ heOneElectronR4 φ ≤ 3/4')
wp('Projection','TrialMoments Kernel RealRadialIntegrals',740,'li_project_trial',
   '‖p‖^2 = 1 ∧ |alpha^2 - (9967237/10000000 : ℝ)| ≤ 1/1000000 ∧ ‖Rφ trialPhi p - (alpha : ℂ) • p‖ ≤ 48/1000000')
wp('Density','Projection Moments',740,'li_hs_error',
   '∀ (u : H1) (φ : Wave), bound u φ → residualHS φ ≤ 51/10000')
wp('Weights','Density',480,'li_exchange_error',
   '∀ (u : H1) (φ : Wave), bound u φ → ∀ v : Orb, |modelError φ v| ≤ 1/40 * ‖v‖^2 ∧ (radialOrb v → |modelError φ v| ≤ weight v)')
wp('Eta','FreeSectors Overlap Moments',390,'li_eta',
   '∀ (u : H1) (φ : Wave), bound u φ → ∀ η : TriH, remOrth u η → (∑ i, pairW i η) + (3/5+19/500 : ℝ)*‖v3 η‖^2 ≤ q η + (E 3 2 + 14991/2000)*‖v3 η‖^2')
wp('Squares','Eta ExchangeForm Cross KernelBound',860,'li_dual_reduction',
   '∀ (u : H1) (φ : Wave), bound u φ → ∀ (η : TriH) (f : OrbH), remOrth u η → perp (v1 f) → ∀ a b : Orb, dual φ f a b ≤ q (addUp u f + η) + (E 3 2 + 14991/2000)*‖v3 (addUp u f + η)‖^2')
wp('Mean','Moments RealHPSSphere',650,'li_screened_distance',
   '∀ r s : ℝ, 0 < s → s ≤ r → let u := (∫ d in (r-s)..(r+s), d^2 / (1+d/5))/(2*r*s) - r/(1+r/5); 0 ≤ u ∧ u ≤ s^2/(3*r*(1+r/5)^3) + s^4/(125*r*(1+r/5)^4)')
wp('Harmonics','Mean Weights RealHydrogenAngular',840,'li_nonradial_kernel',
   '∀ v : Orb, ‖highPart v‖^2 + ‖lowPart v‖^2 = ‖v‖^2 ∧ radialOrb (lowPart v) ∧ |pExchange (highPart v)| ≤ 1/5 * ‖highPart v‖^2')
wp('Column','Mean Projection',790,'li_exchange_column',
   '∀ v a : Rad, stepFunction v → cutCore a = a → ∀ θ : ℝ, Xcost v ≤ (7/10 : ℝ)*‖cutCore v‖^2 + 24/10000*‖v‖^2 - 2*θ*(⟪v,(7/10 : ℂ) • a - K a⟫_ℂ).re + θ^2*(⟪a,(7/10 : ℂ) • a - K a⟫_ℂ).re')
wp('Cell','One RealHeConstrainedRadial',580,'li_cell_poincare',
   '∀ (w : ℝ → ℝ) (l r : ℝ), l < r → ContDiff ℝ 1 w → w l = 0 → w r = 0 → 9 * (∫ x in l..r, (w x)^2) ≤ (r-l)^2 * (∫ x in l..r, (deriv w x)^2)')
wp('Saddle','Cell Column Weights',760,'li_scalar_minimum',
   '∀ a : ℝ, IsLeast (Set.range fun μ : ℝ => μ^2/2 + 2*μ*a) (-2*a^2)')
wp('BandArithmetic','',180,'radial_inertia','radCheck = true')
wp('HighArithmetic','',90,'nonradial_positive','angCheck = true')
wp('Inertia','BandArithmetic HighArithmetic One',1050,'li_inertia',
   '(∀ x : Nodes, ∃ l t : ℝ, ∀ m : ℝ, 0 ≤ meshForm x l t m) ∧ ∀ y : Higher, 0 ≤ highForm y')
wp('Enclosures','Mean Column Saddle Inertia RealRadialIntegrals',1800,'li_mesh_enclosure',
   '(∀ x : Nodes, ∀ l t m : ℝ, meshForm x l t m ≤ restricted x l t m) ∧ ∀ y : Higher, highForm y ≤ restrictedHigh y')
wp('Modes','Enclosures Harmonics',920,'li_mode_duals',
   '∀ (r : Bool) (w : Profile), allowed r w → ∃ a b : Rad, 0 ≤ mode r w a b')
wp('Angular','Modes Squares Rotation',870,'li_duals',
   '∀ (u : H1) (φ : Wave), bound u φ → ∀ f : OrbH, perp (v1 f) → ∀ ε : ℝ, 0 < ε → ∃ a b : Orb, -ε ≤ dual φ f a b')
wp('Form','Angular Decompose Spin',340,'real_li_three_form_lower',FORM)
wp('Lower','Form RealHamiltonian.Atom',110,'real_li_three_lower',LOWER)
wp('Main','Lower RealLiAnionTrial RealLi5Main',70,'real_li_exact_Nc_eq_four',MAIN)

STITCH=f"""attribute [local irreducible] E energy fermionGraph fermionGraphValue graphFormVector formEnergy
set_option maxHeartbeats 800000
theorem transcendental_bounds :
    |(10:ℝ)^16 * Real.log 2 - 6931471805599453| ≤ 110000 ∧
    |(10:ℝ)^16 * Real.pi^2 - 98696044010893586| ≤ 2 := by
  have l := Hylleraas.log_two_bounds
  have hi := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 2
  have lo := pow_le_pow_left₀ (by norm_num) Real.pi_gt_d20.le 2
  constructor
  · rw [abs_le]
    constructor <;> linarith only [l.1, l.2]
  · rw [abs_le]
    constructor <;> linarith only [lo, hi]
#print axioms transcendental_bounds
theorem scalar_minimum (a : ℝ) :
    IsLeast (Set.range fun μ : ℝ => μ^2/2 + 2*μ*a) (-2*a^2) := by
  constructor
  · exact ⟨-2*a, by ring⟩
  · rintro _ ⟨μ,rfl⟩
    nlinarith [sq_nonneg (μ+2*a)]
#print axioms scalar_minimum
theorem lower_of_form (h : {FORM}) : {LOWER} := by
  rw [E_eq_variational, Nat.cast_ofNat]
  by_contra! hlt
  obtain ⟨F, hn, he⟩ := quantum_sector_near_minimizer (3 : ℝ) 3 (sub_pos.mpr hlt)
  rw [add_comm, sub_add_cancel] at he
  have hf := h F
  rw [hn, mul_one] at hf
  exact he.not_ge hf
theorem exact_of_form (h : {FORM}) : {MAIN} := by
  exact ⟨real_li_anion_upper.trans_lt (lt_of_lt_of_le (by norm_num) (lower_of_form h)),
    real_li_ionization_bound_le_four⟩
#print axioms lower_of_form
#print axioms exact_of_form
"""

EXISTING=['hydrogen_projected_gap_scaled','Hylleraas.kernel_integral','Hylleraas.log_two_bounds',
          'Hylleraas.singlet_inner','he_phase_distance_of_infidelity','HeSpatial.lift_mass',
          'HeSpatial.lift_inner','HeSpatial.exchange_twice','HeSpatial.rep_mem',
          'HydrogenAngular.spatial_decomposition','HydrogenAngular.form_lower',
          'quantum_sector_near_minimizer','real_li_anion_upper','real_li_ionization_bound_le_four']


def inspect():
    both=shared()+ROWS
    names={r[0] for r in both}
    assert len(names)==len(both)
    graph={n:[x for x in deps if x in names] for n,deps,*_ in both}
    order=list(TopologicalSorter(graph).static_order())
    baseline={x for _,deps,*_ in both for x in deps if x not in names}
    def full(x):
        if x in SHARED:return PREFIX+'RealHe7'+x
        if x in names:return PREFIX+'RealLi7'+x
        return ('W4Ionization.' if '.' in x else PREFIX)+x
    for x in baseline:
        mod=full(x).split('.')
        assert (BASE/'lean').joinpath(*mod).with_suffix('.lean').is_file()
        assert (BASE/'.build').joinpath(*mod).with_suffix('.olean').is_file()
    src=['import '+full(x) for x in sorted(baseline)]+[SCOPE]
    mods=[]
    for n,deps,loc,th,sig in both:
        src.append('#check (show Prop from ('+sig+'))')
        mods.append(dict(module=full(n),imports=list(map(full,deps)),loc_estimate=loc,
            target='theorem '+th+' : '+sig,track='7A shared' if n in SHARED else 'WP-7B1',
            **(dict(specialization=SHARED[n]) if n in SHARED else {})))
    src+=[STITCH]+['#print axioms '+x for x in EXISTING]+['end W4Ionization.Unconditional.ProbeLi','end']
    out=check_stdin('\n'.join(src)+'\n')
    ax={k:[s.strip() for s in v.split(',')] for k,v in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",out)}
    assert len(ax)==len(EXISTING)+4 and all(set(a)<={'Classical.choice','propext','Quot.sound'} for a in ax.values()),out[-2600:]
    print(len(both),'signatures, transcendental bounds, scalar_minimum, lower_of_form, exact_of_form and baseline axioms checked')
    return dict(modules=mods,scope=SCOPE,symbols=SYMBOLS,conditional_stitch=STITCH,
                baseline_imports=list(map(full,sorted(baseline))),order=list(map(full,order)),
                new_modules=len(ROWS),new_LOC=sum(x[2] for x in ROWS),shared_modules=len(SHARED),
                shared_LOC=sum(x[2] for x in both if x[0] in SHARED),
                signature_count=len(both),axioms=ax,
                status='Combined baseline imports, typed local definitions as placeholders. Bounds on log 2 and pi squared, the scalar minimum and two conditional implications are proved here.')


if __name__=='__main__':
    inspect()
