module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DSubclusters.Bipyramid

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel
namespace Pure3DSubclusters
noncomputable section
open Finset

theorem pair_deriv {x : ℝ} (h : 0 < x) : HasDerivAt ljPair (slope x) x := by
  have hi := hasDerivAt_inv h.ne'
  convert (hi.pow 6).sub ((hi.pow 3).const_mul 2) using 1
  · rfl
  unfold slope
  norm_num
  field_simp
  ring

set_option maxHeartbeats 600000 in
theorem minimum_in_box :
    ∃ b c, Box b c ∧ ∀ r s, Box r s → energy b c ≤ energy r s := by
  let S := Set.Icc ((1,995/1000) : ℝ × ℝ) (1005/1000,1)
  have iff_box (x : ℝ × ℝ) : x ∈ S ↔ Box x.1 x.2 :=
    ⟨fun h => ⟨h.1.1,h.2.1,h.1.2,h.2.2⟩,
      fun h => ⟨⟨h.bmin,h.cmin⟩,⟨h.bmax,h.cmax⟩⟩⟩
  have hne : S.Nonempty := ⟨(baseRef,sideRef),(iff_box _).2 ref_box⟩
  have hf : ContinuousOn (fun x : ℝ × ℝ => energy x.1 x.2) S := by
    intro x hx
    have hb := (iff_box x).mp hx
    have h1 := (pair_deriv (show 0 < x.1 by linarith [hb.bmin])).continuousAt
    have h2 := (pair_deriv (show 0 < x.2 by linarith [hb.cmin])).continuousAt
    have h3 := (pair_deriv (show 0 < axis x.1 x.2 by linarith [(box_axis hb).1])).continuousAt
    have h4 : ContinuousAt (fun x : ℝ × ℝ => axis x.1 x.2) x := by unfold axis; fun_prop
    have hf := h1.comp_of_eq (continuousAt_fst (p := x)) rfl
    have hg := h2.comp_of_eq (continuousAt_snd (p := x)) rfl
    have hc := ((hf.const_mul 3).add (hg.const_mul 6)).add (h3.comp_of_eq h4 rfl)
    exact hc.continuousWithinAt
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn hne hf
  exact ⟨x.1,x.2,(iff_box x).mp hx, fun r s h => @hm (r,s) ((iff_box (r,s)).mpr h)⟩

structure Optimal (b c : ℝ) : Prop where
  box : Box b c
  upper : energy b c ≤ energy baseRef sideRef
  base : slope b = slope (axis b c) * (10/3) * (2/15)
  side : slope c = slope (axis b c) * (10/3) * (-1/5)

theorem optimum : ∃ b c, Optimal b c := by
  obtain ⟨b,c,h,hm⟩ := minimum_in_box
  have he := hm _ _ ref_box
  obtain ⟨h1,h2,h3,h4⟩ := inside h he
  have hd := pair_deriv (show 0 < axis b c by linarith [(box_axis h).1])
  refine ⟨b,c,h,he,?_,?_⟩
  · have hmin : IsMinOn (fun x => energy x c) (Set.Icc 1 (1005/1000)) b :=
      fun x hx => hm x c ⟨hx.1,hx.2,h.cmin,h.cmax⟩
    have ha : HasDerivAt (fun x => axis x c) (-(4*1/3)) b :=
      (((hasDerivAt_id' b).const_mul 4).div_const 3).const_sub (4*c)
    have hb := pair_deriv (show 0 < b by linarith)
    have hf := ((hb.const_mul 3).add_const (6 * ljPair c)).add (hd.comp_of_eq b ha rfl)
    have hh := (hmin.isLocalMin (Icc_mem_nhds h1 h2)).hasDerivAt_eq_zero hf
    linarith
  · have hmin : IsMinOn (fun y => energy b y) (Set.Icc (995/1000) 1) c :=
      fun y hy => hm b y ⟨h.bmin,h.bmax,hy.1,hy.2⟩
    have ha : HasDerivAt (fun y => axis b y) (4*1) c :=
      ((hasDerivAt_id' c).const_mul 4).sub_const (4*b/3)
    have hc := pair_deriv (show 0 < c by linarith)
    have hf := ((hc.const_mul 6).const_add (3 * ljPair b)).add (hd.comp_of_eq c ha rfl)
    have hh := (hmin.isLocalMin (Icc_mem_nhds h3 h4)).hasDerivAt_eq_zero hf
    linarith

theorem optimal_support {b c : ℝ} (h : Optimal b c) {X : Config 5} (hr : Region X) :
    energy b c + variance X b c ≤ ljEnergy X := by
  simpa using support (ε := 0) hr h.box (by rw [h.base]; norm_num) (by rw [h.side]; norm_num)

theorem optimal_minimizer {b c : ℝ} (h : Optimal b c) : Minimizer (bipyramid b c) := by
  have hs := bipyramid_shape h.box
  refine ⟨region_free (shape_region h.box hs), ?_⟩
  intro X hx
  rw [shape_energy hs]
  obtain ⟨Y,hy,he,hm,_⟩ := sorted X hx
  rw [← he]
  by_cases hl : ljEnergy Y ≤ -9103852/1000000
  · have hr := region_of_low hy hm hl
    linarith [optimal_support h hr, (variance_bounds hr h.box).1]
  · linarith [ref_energy.2,h.upper]

theorem lj3d_n5_global_minimizer_exists :
    ∃ X : Config 5, Minimizer X ∧ ljEnergy X < -9103852/1000000 := by
  obtain ⟨b,c,h⟩ := optimum
  exact ⟨bipyramid b c, optimal_minimizer h, by
    rw [shape_energy (bipyramid_shape h.box)]; exact h.upper.trans_lt ref_energy.2⟩

end
end Pure3DSubclusters
