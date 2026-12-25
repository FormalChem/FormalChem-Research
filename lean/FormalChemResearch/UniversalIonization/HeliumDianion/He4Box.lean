module

public import FormalChemResearch.UniversalIonization.HeliumDianion.He4Geometry

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.HeliumDianion

structure He4Box where
  lo : Fin 4 → ℚ
  hi : Fin 4 → ℚ

def He4Box.Mem (box : He4Box) (r : Fin 4 → ℝ) : Prop :=
  ∀ i, (box.lo i : ℝ) ≤ r i ∧ r i ≤ (box.hi i : ℝ)

def He4Box.root : He4Box := ⟨fun _ => 0, fun _ => 400⟩

def He4Box.mid (box : He4Box) (i : Fin 4) : ℚ := (box.lo i + box.hi i) / 2

def He4Box.normalize (box : He4Box) : He4Box :=
  let lo := box.lo
  let hi := box.hi
  ⟨![lo 0, max (lo 0) (lo 1), max (max (lo 0) (lo 1)) (lo 2),
      max (max (max (lo 0) (lo 1)) (lo 2)) (lo 3)],
   ![min (hi 0) (min (hi 1) (min (hi 2) (hi 3))),
     min (hi 1) (min (hi 2) (hi 3)), min (hi 2) (hi 3), hi 3]⟩

def He4Box.child (box : He4Box) (i : Fin 4) (upper : Bool) : He4Box :=
  let m := box.mid i
  (if upper then ⟨Function.update box.lo i m, box.hi⟩
   else ⟨box.lo, Function.update box.hi i m⟩ : He4Box).normalize

private theorem normalize_mem (box : He4Box) (r : Fin 4 → ℝ)
    (hsort : Monotone r) (h : box.Mem r) : box.normalize.Mem r := by
  have lower (i j : Fin 4) (hij : i ≤ j) : (box.lo i : ℝ) ≤ r j :=
    (h i).1.trans (hsort hij)
  have upper (i j : Fin 4) (hij : i ≤ j) : r i ≤ (box.hi j : ℝ) :=
    (hsort hij).trans (h j).2
  intro i
  fin_cases i <;> simp [He4Box.normalize, Rat.cast_max, Rat.cast_min, max_le_iff, le_min_iff]
  · exact ⟨lower 0 0 (by decide), ⟨upper 0 0 (by decide), ⟨upper 0 1 (by decide), ⟨upper 0 2 (by decide), upper 0 3 (by decide)⟩⟩⟩⟩
  · exact ⟨⟨lower 0 1 (by decide), lower 1 1 (by decide)⟩, ⟨upper 1 1 (by decide), ⟨upper 1 2 (by decide), upper 1 3 (by decide)⟩⟩⟩
  · exact ⟨⟨⟨lower 0 2 (by decide), lower 1 2 (by decide)⟩, lower 2 2 (by decide)⟩, ⟨upper 2 2 (by decide), upper 2 3 (by decide)⟩⟩
  · exact ⟨⟨⟨⟨lower 0 3 (by decide), lower 1 3 (by decide)⟩, lower 2 3 (by decide)⟩, lower 3 3 (by decide)⟩, upper 3 3 (by decide)⟩

theorem he4Box_child_cover (box : He4Box) (i : Fin 4) (r : Fin 4 → ℝ)
    (hsort : Monotone r) (h : box.Mem r) :
    (box.child i false).Mem r ∨ (box.child i true).Mem r := by
  rcases le_total (r i) (box.mid i : ℝ) with hm | hm
  · left
    apply normalize_mem _ _ hsort
    intro j
    refine ⟨(h j).1, ?_⟩
    change r j ≤ ((Function.update box.hi i (box.mid i) j : ℚ) : ℝ)
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self] using hm
    · simpa only [Function.update_of_ne hj] using (h j).2
  · right
    apply normalize_mem _ _ hsort
    intro j
    refine ⟨?_, (h j).2⟩
    change ((Function.update box.lo i (box.mid i) j : ℚ) : ℝ) ≤ r j
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self] using hm
    · simpa only [Function.update_of_ne hj] using (h j).1

def he4BoxPoints (lo hi : ℚ) : List ℚ :=
  lo :: hi :: ((he4ScreenKnots.map Prod.fst).filter fun p => decide (lo < p ∧ p ≤ hi))

private theorem points_interpolate (lo hi : ℚ) (r : ℝ) (hlo : (lo : ℝ) ≤ r)
    (hhi : r ≤ (hi : ℝ)) :
    ∃ l ∈ he4BoxPoints lo hi, ∃ u ∈ he4BoxPoints lo hi,
      (l : ℝ) ≤ r ∧ r ≤ (u : ℝ) ∧
      ∀ p ∈ he4ScreenKnots, (p.1 : ℝ) ≤ (l : ℝ) ∨ (u : ℝ) ≤ (p.1 : ℝ) := by
  let points := (he4BoxPoints lo hi).toFinset
  let left := points.filter fun p : ℚ => (p : ℝ) ≤ r
  let right := points.filter fun p : ℚ => r ≤ (p : ℝ)
  have hL : lo ∈ left :=
    Finset.mem_filter.mpr ⟨by simp [points, he4BoxPoints], hlo⟩
  have hU : hi ∈ right :=
    Finset.mem_filter.mpr ⟨by simp [points, he4BoxPoints], hhi⟩
  let l := left.max' ⟨lo,hL⟩
  let u := right.min' ⟨hi,hU⟩
  have hll : l ∈ left := Finset.max'_mem _ _
  have huu : u ∈ right := Finset.min'_mem _ _
  have hli := Finset.mem_filter.mp hll
  have hui := Finset.mem_filter.mp huu
  refine ⟨l, List.mem_toFinset.mp hli.1, u, List.mem_toFinset.mp hui.1, hli.2, hui.2, ?_⟩
  intro p hp
  by_contra! hn
  have hL' : lo ≤ l := Finset.le_max' _ _ hL
  have hU' : u ≤ hi := Finset.min'_le _ _ hU
  have hl' : l < p.1 := by exact_mod_cast hn.1
  have hu' : p.1 < u := by exact_mod_cast hn.2
  have hm' : p.1 ∈ points := by
    change p.1 ∈ (he4BoxPoints lo hi).toFinset
    simp only [List.mem_toFinset, he4BoxPoints, List.mem_cons, List.mem_filter, decide_eq_true_eq]
    exact Or.inr (Or.inr ⟨List.mem_map.mpr ⟨p,hp,rfl⟩, hL'.trans_lt hl', hu'.le.trans hU'⟩)
  rcases le_total (p.1 : ℝ) r with hleft | hright
  · exact (not_le_of_gt hl') (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hm',hleft⟩))
  · exact (not_le_of_gt hu') (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hm',hright⟩))

theorem he4BoxPoints_lower (lo hi : ℚ) (r m q bound : ℝ)
    (hlo : (lo : ℝ) ≤ r) (hhi : r ≤ (hi : ℝ)) (hq : q ≤ 0)
    (h : ∀ p ∈ he4BoxPoints lo hi, bound ≤ m*p + q*(p : ℝ)^2 - he4Screen p) :
    bound ≤ m*r + q*r^2 - he4Screen r := by
  obtain ⟨l,hl,u,hu,hlr,hru,hs⟩ := points_interpolate lo hi r hlo hhi
  rcases eq_or_lt_of_le (hlr.trans hru) with heq | hlt
  · have hr : r = (l : ℝ) := le_antisymm (by rw [heq]; exact hru) hlr
    simpa only [hr] using h l hl
  · let t := (r-(l : ℝ))/((u : ℝ)-(l : ℝ))
    have hgap := sub_pos.mpr hlt
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlr) hgap.le
    have ht' : t ≤ 1 := (div_le_one hgap).2 (sub_le_sub_right hru _)
    have hr : (1-t)*(l : ℝ) + t*(u : ℝ) = r := by
      have hmul : t*((u : ℝ)-(l : ℝ)) = r-(l : ℝ) := div_mul_cancel₀ _ hgap.ne'
      linarith only [hmul]
    have hg := he4Screen_interpolate l u t hlt.le ht ht' hs
    have hsq := mul_nonpos_of_nonpos_of_nonneg hq
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr ht') ht) (sq_nonneg ((u : ℝ)-(l : ℝ))))
    calc
      bound ≤ (1-t)*(m*l+q*(l : ℝ)^2-he4Screen l) +
          t*(m*u+q*(u : ℝ)^2-he4Screen u) := by
        have h1 := mul_le_mul_of_nonneg_left (h l hl) (sub_nonneg.mpr ht')
        have h2 := mul_le_mul_of_nonneg_left (h u hu) ht
        linarith only [h1,h2]
      _ ≤ m*r+q*r^2-he4Screen r := by
        rw [← hr, hg]
        nlinarith only [hsq]

end AtomicIonization.HeliumDianion
