module

public import FormalChemResearch.PerdewSunFx.SplitGrid

public import FormalChemResearch.PerdewSunFx.GridComputation

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

open Axis Partition
noncomputable section

@[expose] def adjustment (inv : Bool) (r u : ℝ) :=
  let w := if inv then u⁻¹ else u
  (if inv then u else 1)*(1-r)*(1+r)*(payment r w + payment (-r) w)

@[expose] def below (inv : Bool) (b : Box) (g : Table) :=
  ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
    let r := place b.x₀ b.x₁ x
    let u := place b.y₀ b.y₁ y
    r ∈ Set.Ico 0 1 → 0 < u →
    blendGrid 62 61 g x y + scaleGrid * adjustment inv r u ≤
      scaleGrid * (if inv then u else 1) * margin r (if inv then u⁻¹ else u)

theorem below_branch {inv : Bool} {b : Box} {g : Table} (h : below inv b g)
    (axis high : Bool) : below inv (half b axis high) (branchGrid g axis high) := by
  intro x hx y hy
  have h₀ := branch_bound g axis high hx hy
  have hx' : (if axis then x else localHalf high x) ∈ Set.Icc (0:ℝ) 1 := by
    split; exact hx; exact local_unit high hx
  have hy' : (if axis then localHalf high y else y) ∈ Set.Icc (0:ℝ) 1 := by
    split; exact local_unit high hy; exact hy
  have he := h _ hx' _ hy'
  have ex : place (half b axis high).x₀ (half b axis high).x₁ x =
      place b.x₀ b.x₁ (if axis then x else localHalf high x) := by
    cases axis <;> cases high <;> simp [half,place,localHalf] <;> ring
  have ey : place (half b axis high).y₀ (half b axis high).y₁ y =
      place b.y₀ b.y₁ (if axis then localHalf high y else y) := by
    cases axis <;> cases high <;> simp [half,place,localHalf] <;> ring
  dsimp only
  rw [ex,ey]
  intro hr hu
  exact (add_le_add h₀ le_rfl).trans (he hr hu)

theorem upper_eq (p q : Edge) (inv : Bool) (x y : ℝ) :
    gridUpper p q inv x y = blendGrid 60 60 (contractedGrid p q inv) x y / 2^44 + 220/2^44 := by
  simp only [gridUpper,blendGrid,blendRow,← mul_div_assoc,← sum_div]

theorem scale_positive : 0 < scaleGrid := by unfold scaleGrid; positivity

theorem below_root {p q : Edge} (hp : p ∈ radial) (hq : q ∈ angle) (inv : Bool) :
    below inv (root p q) (baseGrid p q inv (gridEntry p q inv)) := by
  intro x hx y hy
  have ha (e : Edge) (s : ℝ) : place (e.1/2^40) (e.2/2^40) s = interpolate e s := by
    unfold place interpolate
    ring
  dsimp only [root]
  rw [ha,ha]
  intro hr hu
  have hw : 0 < (if inv then (interpolate q y)⁻¹ else interpolate q y) := by split <;> positivity
  have hs := score_lower hr hw (grid_upper hp hq hx hy hr hu inv)
  have he : gridEntry p q inv = contractedGrid p q inv := by
    funext i j; exact gridEntry_eq ..
  rw [he,grid_formula]
  have h₀ : 0 < (if inv then interpolate q y else 1) := by split <;> positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (mul_pos scale_positive h₀).le)
  apply le_of_eq
  rw [score,upper_eq,adjustment]
  cases inv <;> simp only [Bool.false_eq_true,↓reduceIte]
  · ring
  · field_simp
    ring

end

end FormalChemResearch.PerdewSunFx.D128
