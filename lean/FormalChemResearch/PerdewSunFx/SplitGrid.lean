module

public import FormalChemResearch.PerdewSunFx.SplitRows

public import FormalChemResearch.PerdewSunFx.ResidualGrid

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

open Axis Partition

@[expose] def branchGrid (g : Table) (axis high : Bool) : Table :=
  if axis then fun i => restrictRow 61 high (g i)
  else fun i j => restrictRow 62 high (fun k => g k j) i

theorem branch_bound (g : Table) (axis high : Bool) {x y : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    blendGrid 62 61 (branchGrid g axis high) x y ≤
      blendGrid 62 61 g (if axis then x else localHalf high x)
        (if axis then localHalf high y else y) := by
  cases axis
  · simp only [Bool.false_eq_true,↓reduceIte,blendGrid,branchGrid]
    rw [blend_swap,blend_swap 62 61 (localHalf high x)]
    exact blend_mono _ hy fun j _ => restrict_bound 62 high (fun i => g i j) hx
  · exact blend_mono _ hx fun i _ => restrict_bound 61 high (g i) hy

theorem positive_grid {g : Table} (ok : ∀ i ≤ 62, ∀ j ≤ 61, 0 ≤ g i j)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    0 ≤ blendGrid 62 61 g x y := by
  refine blend_nonneg _ hx fun i hi => blend_nonneg _ hy fun j hj => ?_
  exact_mod_cast ok i hi j hj

@[expose] noncomputable def place (l h x : ℝ) := (1-x)*l+x*h

theorem place_half (l h x : ℝ) (high : Bool) :
    place (if high then (l+h)/2 else l) (if high then h else (l+h)/2) x =
      place l h (localHalf high x) := by
  cases high <;> simp [place,localHalf] <;> ring

theorem place_exists {l h r : ℝ} (hl : l ≤ r) (hh : r ≤ h) :
    ∃ x ∈ Set.Icc (0:ℝ) 1, place l h x = r := by
  rcases (hl.trans hh).eq_or_lt with he|he
  · exact ⟨0,by simp,by simpa [place] using le_antisymm hl (hh.trans_eq he.symm)⟩
  have hd := sub_pos.mpr he
  refine ⟨(r-l)/(h-l),⟨div_nonneg (sub_nonneg.mpr hl) hd.le,
    (div_le_one hd).mpr (sub_le_sub hh le_rfl)⟩,?_⟩
  unfold place
  field_simp
  ring

theorem local_unit (high : Bool) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    localHalf high x ∈ Set.Icc (0:ℝ) 1 := by
  cases high <;> simp [localHalf] <;> constructor <;> linarith [hx.1,hx.2]

end FormalChemResearch.PerdewSunFx.D128
