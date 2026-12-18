import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Data

namespace ZZCatacondensedUnimod.Decode
open ZZUnimodalityProof

noncomputable def panels : List Slab :=
  [panel0, panel1, panel2, panel3, panel4, panel5, panel6, panel7, panel8,
   panel9, panel10, panel11, panel12, panel13, panel14, panel15, panel16, panel17]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
theorem counts : panels.length = 18 ∧
    (panels.map (fun sl => sl.cells.length)).sum = 9727 ∧
    ((panels.filter (fun sl => !sl.tail)).map (fun sl => sl.cells.length)).sum = 8737 ∧
    ((panels.filter (fun sl => sl.tail)).map (fun sl => sl.cells.length)).sum = 990 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
theorem positive : ∀ sl ∈ panels, ∀ r ∈ sl.cells, 0 < r.fLo := by
  decide +kernel

private def bounds (sl : Slab) := (sl.tail, sl.lo, sl.hi, sl.a)

private theorem bounds_eq : panels.map bounds =
    [(false, 100000, 180000, 72000),
     (false, 180000, 200000, 60000),
     (false, 200000, 215000, 52000),
     (false, 215000, 230000, 46000),
     (false, 230000, 245000, 48000),
     (false, 245000, 260000, 43750),
     (false, 260000, 278333, 42857),
     (false, 278333, 287500, 42857),
     (false, 287500, 292083, 42857),
     (false, 292083, 296667, 42857),
     (false, 296667, 305833, 42857),
     (false, 305833, 310416, 42857),
     (false, 310416, 315000, 42857),
     (false, 315000, 319583, 42857),
     (false, 319583, 324167, 42857),
     (false, 324167, 328750, 42857),
     (false, 328750, 333334, 42857),
     (true, 333333, 333334, 0)] := by rfl

private theorem variance_panel (l u a : ℤ)
    (mem : (false,l,u,a) ∈ panels.map bounds) {t A : ℝ}
    (lo : ticks l ≤ t) (hi : t ≤ ticks u) (cap : ticks a ≤ A) :
    ∃ sl ∈ panels, sl.tail = false ∧ ticks sl.lo ≤ t ∧ t ≤ ticks sl.hi ∧ ticks sl.a ≤ A := by
  obtain ⟨sl,hs,he⟩ := List.mem_map.mp mem
  simp only [bounds,Prod.mk.injEq] at he
  rcases he with ⟨kind,rfl,rfl,rfl⟩
  exact ⟨sl,hs,kind,lo,hi,cap⟩

theorem coverage {t A : ℝ} (ha : band t A) :
    ∃ sl ∈ panels, sl.tail = false ∧ ticks sl.lo ≤ t ∧ t ≤ ticks sl.hi ∧ ticks sl.a ≤ A := by
  unfold band at ha
  rcases ha with h|h|h|h|h|h|h
  · apply variance_panel 100000 180000 72000 (by rw [bounds_eq]; decide) <;>
      norm_num [ticks] <;> linarith
  · apply variance_panel 180000 200000 60000 (by rw [bounds_eq]; decide) <;>
      norm_num [ticks] <;> linarith
  · apply variance_panel 200000 215000 52000 (by rw [bounds_eq]; decide) <;>
      norm_num [ticks] <;> linarith
  · apply variance_panel 215000 230000 46000 (by rw [bounds_eq]; decide) <;>
      norm_num [ticks] <;> linarith
  · apply variance_panel 230000 245000 48000 (by rw [bounds_eq]; decide) <;>
      norm_num [ticks] <;> linarith
  · apply variance_panel 245000 260000 43750 (by rw [bounds_eq]; decide) <;>
      norm_num [ticks] <;> linarith
  · by_cases h6 : t ≤ 278333/100000
    · apply variance_panel 260000 278333 42857 (by rw [bounds_eq]; decide) <;>
          norm_num [ticks] <;> linarith
    by_cases h7 : t ≤ 287500/100000
    · apply variance_panel 278333 287500 42857 (by rw [bounds_eq]; decide) <;>
          norm_num [ticks] <;> linarith
    by_cases h8 : t ≤ 292083/100000
    · apply variance_panel 287500 292083 42857 (by rw [bounds_eq]; decide) <;>
          norm_num [ticks] <;> linarith
    by_cases h9 : t ≤ 296667/100000
    · apply variance_panel 292083 296667 42857 (by rw [bounds_eq]; decide) <;>
          norm_num [ticks] <;> linarith
    by_cases h10 : t ≤ 305833/100000
    · apply variance_panel 296667 305833 42857 (by rw [bounds_eq]; decide) <;>
          norm_num [ticks] <;> linarith
    by_cases h11 : t ≤ 310416/100000
    · apply variance_panel 305833 310416 42857 (by rw [bounds_eq]; decide) <;>
          norm_num [ticks] <;> linarith
    by_cases h12 : t ≤ 315000/100000
    · apply variance_panel 310416 315000 42857 (by rw [bounds_eq]; decide) <;>
          norm_num [ticks] <;> linarith
    by_cases h13 : t ≤ 319583/100000
    · apply variance_panel 315000 319583 42857 (by rw [bounds_eq]; decide) <;>
          norm_num [ticks] <;> linarith
    by_cases h14 : t ≤ 324167/100000
    · apply variance_panel 319583 324167 42857 (by rw [bounds_eq]; decide) <;>
          norm_num [ticks] <;> linarith
    by_cases h15 : t ≤ 328750/100000
    · apply variance_panel 324167 328750 42857 (by rw [bounds_eq]; decide) <;>
          norm_num [ticks] <;> linarith
    apply variance_panel 328750 333334 42857 (by rw [bounds_eq]; decide) <;>
      norm_num [ticks] <;> linarith

theorem tail_coverage :
    ∃ sl ∈ panels, sl.tail = true ∧ ticks sl.lo ≤ 10/3 ∧ 10/3 ≤ ticks sl.hi := by
  have h : (true,333333,333334,0) ∈ panels.map bounds := by rw [bounds_eq]; decide
  obtain ⟨sl,hs,he⟩ := List.mem_map.mp h
  simp only [bounds,Prod.mk.injEq] at he
  exact ⟨sl,hs,he.1,by rw [he.2.1]; norm_num [ticks],by rw [he.2.2.1]; norm_num [ticks]⟩

end ZZCatacondensedUnimod.Decode
