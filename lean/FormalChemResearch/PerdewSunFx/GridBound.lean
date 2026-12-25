module

public import FormalChemResearch.PerdewSunFx.AngleGrid

public import FormalChemResearch.PerdewSunFx.AllProfiles

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

open Axis Partition

@[expose] def radialPanel (p : Edge) (j : ℕ) := project (coefficients p j)

@[expose] def contractedGrid (p q : Edge) (inv : Bool) :=
  surface (radialPanel p) (columns inv q)

@[expose] noncomputable def gridUpper (p q : Edge) (inv : Bool) (x y : ℝ) :=
  blendRow 60 x (fun i => blendRow 60 y (fun j => contractedGrid p q inv i j / (2:ℝ)^44)) +
    220/2^44

theorem grid_upper {p q : Edge} (hp : p ∈ radial) (hq : q ∈ angle)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1)
    (hr : interpolate p x ∈ Set.Ico 0 1) (hu : 0 < interpolate q y) (inv : Bool) :
    seriesValue (interpolate p x) (if inv then (interpolate q y)⁻¹ else interpolate q y) ≤
      gridUpper p q inv x y := by
  exact direct_ceiling hr hx hy (radialPanel p) (columns inv q)
    (fun _ hj => radial_panels hp hx hj) (fun _ hk => oriented_panels inv hq hy hu hk)

theorem ancestor {t : Tree} {b c : Box} {k : ℕ} (h : Reached t b k c)
    {r u : ℝ} (hi : inside c r u) : inside b r u := by
  induction h with
  | stop => exact hi
  | @left axis l s b c k _ ih =>
    have hm := ih hi
    cases axis <;> simp [inside,half] at hm ⊢ <;>
      obtain ⟨_,_,_,_⟩ := hm <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith
  | @right axis l s b c k _ ih =>
    have hm := ih hi
    cases axis <;> simp [inside,half] at hm ⊢ <;>
      obtain ⟨_,_,_,_⟩ := hm <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem local_parameter {p : Edge} {r : ℝ} (hl : p.1/2^40 ≤ r) (hh : r ≤ p.2/2^40) :
    ∃ x ∈ Set.Icc (0:ℝ) 1, interpolate p x = r := by
  let l := (p.1:ℝ)/2^40
  let h := (p.2:ℝ)/2^40
  rcases (hl.trans hh).eq_or_lt with e|e
  · refine ⟨0,by simp,?_⟩
    simpa [interpolate] using le_antisymm hl (hh.trans_eq e.symm)
  have hd : 0 < h-l := sub_pos.mpr e
  refine ⟨(r-l)/(h-l),⟨div_nonneg (sub_nonneg.mpr hl) hd.le,
    (div_le_one hd).mpr (sub_le_sub hh le_rfl)⟩,?_⟩
  rw [show ∀ x, interpolate p x = l+x*(h-l) by intro x; unfold interpolate l h; ring,
    div_mul_cancel₀ _ hd.ne']
  ring

/-- Concrete contraction bound on each terminal. The interpolation nodes
are the coordinates of the original root, before any subdivision. -/
theorem leaf_grid {i j : ℕ} {p q : Edge} {t : Tree} {c : Box} {k : ℕ}
    (hp : radial[i]? = some p) (hq : angle[j]? = some q)
    (hc : Reached t (root p q) k c) {r u : ℝ} (hi : inside c r u)
    (hr : r ∈ Set.Ico 0 1) (hu : 0 < u) (inv : Bool) :
    ∃ x ∈ Set.Icc (0:ℝ) 1, ∃ y ∈ Set.Icc (0:ℝ) 1,
      interpolate p x = r ∧ interpolate q y = u ∧
      seriesValue r (if inv then u⁻¹ else u) ≤ gridUpper p q inv x y := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := ancestor hc hi
  obtain ⟨x,hx,rfl⟩ := local_parameter (p:=p) h₀ h₁
  obtain ⟨y,hy,rfl⟩ := local_parameter (p:=q) h₂ h₃
  exact ⟨x,hx,y,hy,rfl,rfl,grid_upper (List.mem_of_getElem? hp) (List.mem_of_getElem? hq)
    hx hy hr hu inv⟩

end FormalChemResearch.PerdewSunFx.D128
