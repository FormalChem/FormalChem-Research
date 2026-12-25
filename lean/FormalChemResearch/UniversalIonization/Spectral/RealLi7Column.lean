module

public import FormalChemResearch.UniversalIonization.Spectral.RealLi7Mean
public import FormalChemResearch.UniversalIonization.Spectral.RealLi7Projection
public import FormalChemResearch.UniversalIonization.Spectral.RealLi7BandArithmetic

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 1200000


open Set
open scoped BigOperators

namespace LiMesh

abbrev dr := HydrogenAngular.dr
abbrev Cell := Fin 112

def grid (i : ℕ) := 6*(i:ℝ)^2/112^2
def left (i : Cell) := grid i
def right (i : Cell) := grid (i.val+1)
def width (i : Cell) := right i - left i
def cell (i : Cell) := Ioc (left i) (right i)
def core := Ioc (0:ℝ) 6

theorem width_pos (i : Cell) : 0 < width i := by
  unfold width right left grid
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) i.val]

theorem cell_subset (i : Cell) : cell i ⊆ core := by
  refine Ioc_subset_Ioc (by unfold left grid; positivity) ?_
  have h : (i.val:ℝ)+1 ≤ 112 := by exact_mod_cast i.isLt
  unfold right grid
  push_cast
  nlinarith [sq_le_sq₀ (by positivity) (by norm_num : (0:ℝ) ≤ 112) |>.mpr h]

theorem cell_fin (i : Cell) : dr (cell i) ≠ ⊤ := by
  exact ne_of_lt ((Measure.restrict_le_self (s := Ioi (0:ℝ)) (μ := volume) (cell i)).trans_lt
    measure_Ioc_lt_top)

def hat (i : Cell) : Rad :=
  indicatorConstLp 2 measurableSet_Ioc (cell_fin i) ((Real.sqrt (width i) : ℂ)⁻¹)

def restrictCore (v : Rad) : Rad :=
  ((Lp.memLp v).indicator (show MeasurableSet core from measurableSet_Ioc).nullMeasurableSet).toLp _

theorem restrict_ae (v : Rad) : (restrictCore v : ℝ → ℂ) =ᵐ[dr] core.indicator v :=
  ((Lp.memLp v).indicator (show MeasurableSet core from measurableSet_Ioc).nullMeasurableSet).coeFn_toLp

def restriction : Rad →ₗ[ℂ] Rad where
  toFun := restrictCore
  map_add' := by
    intro v w
    apply Lp.ext
    filter_upwards [restrict_ae v,restrict_ae w,restrict_ae (v+w),Lp.coeFn_add v w,
      Lp.coeFn_add (restrictCore v) (restrictCore w)] with x h1 h2 h3 h4 h5
    rw [h3,h5,Pi.add_apply,h1,h2]
    by_cases h : x ∈ core
    · rw [indicator_of_mem h,indicator_of_mem h,indicator_of_mem h,h4,Pi.add_apply]
    simp [h]
  map_smul' := by
    intro c v
    apply Lp.ext
    filter_upwards [restrict_ae v,restrict_ae (c • v),Lp.coeFn_smul c v,
      Lp.coeFn_smul c (restrictCore v)] with x h1 h2 h3 h4
    simp only [RingHom.id_apply,h2,h4,Pi.smul_apply,h1]
    by_cases h : x ∈ core <;> simp [h,h3]

def cutCore : Rad →L[ℂ] Rad := restriction.mkContinuous 1 fun v => by
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [restrict_ae v] with x hx
  change ‖restrictCore v x‖ ≤ _
  rw [hx]
  by_cases h : x ∈ core <;> simp [h]

theorem cut_hat (i : Cell) : cutCore (hat i) = hat i := by
  apply Lp.ext
  have hi : (hat i : ℝ → ℂ) =ᵐ[dr] (cell i).indicator (fun _ => (Real.sqrt (width i) : ℂ)⁻¹) :=
    indicatorConstLp_coeFn
  filter_upwards [restrict_ae (hat i),hi] with x hx hy
  refine hx.trans ?_
  by_cases h : x ∈ core
  · rw [indicator_of_mem h]
  rw [indicator_of_notMem h,show hat i x = _ from hy,indicator_of_notMem
    (show x ∉ cell i from fun e => h (cell_subset i e))]

theorem cut_pair (v a : Rad) : ⟪cutCore v,a⟫_ℂ = ⟪v,cutCore a⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [restrict_ae v,restrict_ae a] with x hv ha
  change ⟪restrictCore v x,a x⟫_ℂ = ⟪v x,restrictCore a x⟫_ℂ
  rw [hv,ha]
  by_cases hx : x ∈ core <;> simp [hx]

def stepFunction (v : Rad) : Prop := cutCore v ∈ Submodule.span ℂ (Set.range hat)

theorem column_length : Li7.Band.column.length = 112 := by
  have h := Li7.radial_inertia
  simp only [Li7.radCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.2

def coefficient (i : Cell) : ℝ :=
  (Li7.Band.column.get ⟨i.val,by rw [column_length]; exact i.isLt⟩ : ℝ)/10^7

def direction : Rad := ∑ i : Cell, (coefficient i : ℂ) • hat i

theorem cut_direction : cutCore direction = direction := by
  simp only [direction,map_sum,map_smul,cut_hat]

def profile (x : ℝ) := x * LiSTO.raw LiSTO.data x / Real.sqrt (LiSTO.moment 0)
def mass (i : Cell) := ∫ x in left i..right i, profile x
def center (i : Cell) := (∫ x in left i..right i, x * profile x)/mass i
def weight (i : Cell) := mass i / Real.sqrt (width i)

def approx (r s : ℝ) :=
  let x := max r s
  let y := min r s
  LiScreen.db x + ∑ j ∈ Finset.Icc 1 6,
    y^(2*j) * (1/5:ℝ)^(2*j-2) / (x*(1+x/5)^(2*j+1)*(2*j+1:ℕ))

def entry (i j : Cell) : ℝ :=
  (9967237/10000000) * (4/11 - approx (center i) (center j)) * weight i * weight j

theorem symm (i j : Cell) : entry i j = entry j i := by
  simp only [entry,approx,max_comm (center i) (center j),min_comm (center i) (center j)]
  ring

def K : Rad →L[ℂ] Rad := ∑ i : Cell, ∑ j : Cell,
  (innerSL ℂ (hat j)).smulRight ((entry i j : ℂ) • hat i)

theorem K_apply (v : Rad) :
    K v = ∑ i : Cell, ∑ j : Cell, ⟪hat j,v⟫_ℂ • ((entry i j : ℂ) • hat i) := by
  simp only [K,sum_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply]

theorem K_inner (v w : Rad) : ⟪v,K w⟫_ℂ = ⟪K v,w⟫_ℂ := by
  rw [K_apply,K_apply]
  simp only [inner_sum,sum_inner,inner_smul_right,inner_smul_left,inner_conj_symm,Complex.conj_ofReal]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [symm i j]
  ring

theorem K_cut (v : Rad) : cutCore (K v) = K v := by
  simp only [K_apply,map_sum,map_smul,cut_hat]

def exactKernel (r s : ℝ) :=
  (9967237/10000000) * (4/11 - LiScreen.shell r s) * profile r * profile s

def Xcost (v : Rad) :=
  ∫ z : ℝ × ℝ, exactKernel z.1 z.2 * (star (v z.1) * v z.2).re ∂dr.prod dr

/-! ### The 112-cell orthonormal basis

The step-function space is spanned by the normalised cell indicators `hat`. The cells are
disjoint half-open intervals inside the core `Ioc 0 6`, and the inner product against
`hat` reads off one coordinate. This identifies the coefficient space `Cell → ℂ` with the
step-function space, so both conditions of `li_exchange_column` become statements about
finitely many coefficients. -/

theorem grid_mono : Monotone grid := by
  intro i j hij
  unfold grid
  have h₁ : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  have h₂ : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have h₃ : (i : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 := by nlinarith
  linarith

theorem cell_pos (i : Cell) : cell i ⊆ Set.Ioi (0 : ℝ) := by
  rintro x ⟨hx, -⟩
  have h : 0 ≤ left i := by unfold left grid; positivity
  exact h.trans_lt hx

theorem left_le_right (i : Cell) : left i ≤ right i := by
  unfold left right
  exact grid_mono (Nat.le_succ i.val)

theorem cell_real (i : Cell) : dr.real (cell i) = width i := by
  have hvol : dr (cell i) = volume (cell i) := by
    change (volume.restrict (Set.Ioi (0 : ℝ))) (Set.Ioc (left i) (right i)) =
      volume (Set.Ioc (left i) (right i))
    rw [Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left (s := Set.Ioc (left i) (right i)) (t := Set.Ioi (0 : ℝ))
        (cell_pos i)]
  rw [Measure.real_def, hvol]
  change (volume (Set.Ioc (left i) (right i))).toReal = right i - left i
  rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [left_le_right i])]

theorem hat_inner (i j : Cell) :
    ⟪hat i, hat j⟫_ℂ = dr.real (cell i ∩ cell j) •
      ⟪((Real.sqrt (width i) : ℂ))⁻¹, ((Real.sqrt (width j) : ℂ))⁻¹⟫_ℂ :=
  L2.inner_indicatorConstLp_indicatorConstLp (μ := dr) (s := cell i) (t := cell j)
    measurableSet_Ioc measurableSet_Ioc (cell_fin i) (cell_fin j) _ _

theorem cell_inter_empty {i j : Cell} (h : i ≠ j) : cell i ∩ cell j = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rcases lt_or_gt_of_ne h with hlt | hgt
  · intro hx hy
    have h₃ : right i ≤ left j := by
      unfold right left
      exact grid_mono (Nat.succ_le_of_lt hlt)
    linarith [hx.2, hy.1]
  · intro hx hy
    have h₃ : right j ≤ left i := by
      unfold right left
      exact grid_mono (Nat.succ_le_of_lt hgt)
    linarith [hx.1, hy.2]

theorem inner_sqrt_inv (i : Cell) :
    ⟪((Real.sqrt (width i) : ℂ))⁻¹, ((Real.sqrt (width i) : ℂ))⁻¹⟫_ℂ =
      (((width i)⁻¹ : ℝ) : ℂ) := by
  have h : 0 < width i := width_pos i
  rw [RCLike.inner_apply, Complex.conj_inv, Complex.conj_ofReal, ← mul_inv,
    ← Complex.ofReal_mul, Real.mul_self_sqrt h.le, Complex.ofReal_inv]

theorem hat_self (i : Cell) : ⟪hat i, hat i⟫_ℂ = 1 := by
  have hw : (width i : ℝ) ≠ 0 := (width_pos i).ne'
  have hmul : ((width i : ℝ) : ℂ) * (((width i)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hw, Complex.ofReal_one]
  rw [hat_inner, Set.inter_self, cell_real, inner_sqrt_inv, Algebra.smul_def]
  simpa using hmul

theorem hat_orthogonal {i j : Cell} (h : i ≠ j) : ⟪hat i, hat j⟫_ℂ = 0 := by
  rw [hat_inner, cell_inter_empty h]
  simp

theorem hat_orthonormal (i j : Cell) : ⟪hat i, hat j⟫_ℂ = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h
    simpa using hat_self i
  · rw [hat_orthogonal h]
    simp [h]

/-- The certified direction is itself a step function, so the column hypothesis of
`li_exchange_column` applies to it and to `v - θ • direction`. -/
theorem step_direction : stepFunction direction := by
  rw [stepFunction, cut_direction]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

attribute [local irreducible] K cutCore direction

/-- Polarization of the compressed operator on the direction supplied by the
integer certificate. The two scalar estimates are kept separate from the
linear-algebra step, so they can be checked cell by cell. -/
theorem tangent (v a : Rad) (ha : cutCore a = a) (θ : ℝ)
    (h : (⟪v-(θ:ℂ) • a,K (v-(θ:ℂ) • a)⟫_ℂ).re ≤ 7/10 * ‖cutCore (v-(θ:ℂ) • a)‖^2) :
    (⟪v,K v⟫_ℂ).re ≤ (7/10 : ℝ)*‖cutCore v‖^2 -
        2*θ*(⟪v,(7/10 : ℂ) • a - K a⟫_ℂ).re +
        θ^2*(⟪a,(7/10 : ℂ) • a - K a⟫_ℂ).re := by
  have he : (⟪a,K v⟫_ℂ).re = (⟪v,K a⟫_ℂ).re := by
    rw [K_inner]
    exact inner_re_symm (𝕜 := ℂ) (K a) v
  have he' : ⟪cutCore v,a⟫_ℂ = ⟪v,a⟫_ℂ := by rw [cut_pair,ha]
  have hn : (⟪a,a⟫_ℂ).re = ‖a‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  have hc : (7/10:ℂ) = ((7/10:ℝ):ℂ) := by norm_num
  rw [map_sub K,map_smul K,map_sub cutCore,map_smul cutCore,ha,norm_sub_sq (𝕜 := ℂ)] at h
  simp only [hc,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Complex.sub_re,Complex.re_ofReal_mul,he,he',hn, norm_smul,mul_pow,
    show ∀ z : ℂ, RCLike.re z = z.re from fun _ => rfl,
    Complex.norm_real,Real.norm_eq_abs,sq_abs] at h ⊢
  linarith only [h]

end LiMesh

open LiMesh in
theorem li_exchange_column (v : Rad) (hv : stepFunction v)
    (hbound : ∀ w : Rad, stepFunction w → (⟪w,K w⟫_ℂ).re ≤ 7/10 * ‖cutCore w‖^2)
    (herr : Xcost v ≤ (⟪v,K v⟫_ℂ).re + 24/10000*‖v‖^2) (θ : ℝ) :
    let a := LiMesh.direction;
    Xcost v ≤ (7/10 : ℝ)*‖cutCore v‖^2 + 24/10000*‖v‖^2 -
        2*θ*(⟪v,(7/10 : ℂ) • a - K a⟫_ℂ).re +
        θ^2*(⟪a,(7/10 : ℂ) • a - K a⟫_ℂ).re := by
  intro a
  have ha : cutCore a = a := cut_direction
  have hs : stepFunction (v-(θ:ℂ) • a) := by
    rw [stepFunction,map_sub cutCore,map_smul cutCore,ha]
    refine Submodule.sub_mem _ hv (Submodule.smul_mem _ _ ?_)
    change LiMesh.direction ∈ _
    rw [LiMesh.direction]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))
  linarith only [herr,LiMesh.tangent v a ha θ (hbound _ hs)]

end
end AtomicIonization.Unconditional
