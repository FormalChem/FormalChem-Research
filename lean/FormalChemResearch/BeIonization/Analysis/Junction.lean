module

public import FormalChemResearch.BeIonization.Analysis.LocalRiccati

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace BeIonization.RadialRiccati

open Filter Topology

noncomputable section

variable {s : RiccatiCert} {l h : Knot}

theorem ordinary_junction (hs : RiccatiCertValid s) {m : Knot}
    (hp : (l, m) ∈ s.knots.zip s.knots.tail) (hq : Q s m.1 ≠ 0) :
    Tendsto (segmentY s l m) (𝓝[<] (m.1 : ℝ)) (𝓝 (segmentY s m h m.1)) ∧
    Tendsto (segmentY s m h) (𝓝[>] (m.1 : ℝ)) (𝓝 (segmentY s m h m.1)) := by
  obtain ⟨ha, hb⟩ := bounds hs hp
  have hn : (m.1 : ℝ) ≠ 0 := by exact_mod_cast (ha.trans_lt hb).ne'
  have he : segmentY s l m m.1 = segmentY s m h m.1 := by
    unfold segmentY
    rw [affine_right hb]
    simp [affine]
  refine ⟨?_, (segment_deriv s m h _ hn hq).continuousAt.continuousWithinAt⟩
  rw [← he]
  exact (segment_deriv s l m _ hn hq).continuousAt.continuousWithinAt

theorem tail_junction (hs : RiccatiCertValid s)
    (hp : (l, s.knots.getLastD (0, 0)) ∈ s.knots.zip s.knots.tail) :
    let x := (endRadius s : ℝ)
    Q s x ≠ 0 ∧ Tendsto (segmentY s l (s.knots.getLastD (0, 0))) (𝓝[<] x)
      (𝓝 ((s.tailAlpha : ℝ) / x)) ∧
    Tendsto (fun t : ℝ => (s.tailAlpha : ℝ) / t) (𝓝[>] x) (𝓝 ((s.tailAlpha : ℝ) / x)) := by
  obtain ⟨ha, hb⟩ := bounds hs hp
  have hn : (endRadius s : ℝ) ≠ 0 := by
    unfold endRadius
    exact_mod_cast (ha.trans_lt hb).ne'
  have hq : Q s (endRadius s) ≠ 0 :=
    (Q_ne_iff ..).mpr fun c hc => by exact_mod_cast (hs.1.2.2.2.2.1 c hc).2.1.ne'
  refine ⟨hq, ?_, (continuousAt_const.div continuousAt_id hn).continuousWithinAt⟩
  have he : segmentY s l (s.knots.getLastD (0, 0)) (endRadius s) =
      (s.tailAlpha : ℝ) / endRadius s := by
    unfold segmentY Q
    rw [logDerivative _ _ hq,
      show affine l (s.knots.getLastD (0, 0)) (endRadius s) = _ from affine_right hb,
      hs.1.2.2.2.2.2]
    push_cast
    simp only [List.map_map, Function.comp_def, Rat.cast_div, Rat.cast_one, Rat.cast_sub]
    ring
  rw [← he]
  exact (segment_deriv s _ _ _ hn hq).continuousAt.continuousWithinAt

private def others (cs : List ℚ) (c : ℚ) (x : ℝ) : ℝ :=
  (cs.map (fun d : ℚ => if d = c then 0 else 1 / (x - d))).sum

private theorem others_cont (cs : List ℚ) (c : ℚ) :
    ContinuousAt (others cs c) (c : ℝ) := by
  induction cs with
  | nil => exact continuousAt_const
  | cons d ds ih =>
    change ContinuousAt (fun x : ℝ => (if d = c then 0 else 1 / (x - d)) + others ds c x) _
    suffices ht : ContinuousAt (fun x : ℝ => if d = c then 0 else 1 / (x - d)) (c : ℝ) from ht.add ih
    by_cases he : d = c
    · simp only [ite_eq_left he]
      exact continuousAt_const
    · simp only [ite_eq_right he]
      exact continuousAt_const.div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.mpr (by exact_mod_cast (Ne.symm he) : (c : ℝ) ≠ d))

private theorem split_pole (cs : List ℚ) (c : ℚ) (x : ℝ)
    (hn : cs.Nodup) (hc : c ∈ cs) :
    (cs.map (fun d : ℚ => 1 / (x - d))).sum = 1 / (x - c) + others cs c x := by
  induction cs with
  | nil => simp at hc
  | cons d ds ih =>
    obtain ⟨hd, ht⟩ := List.nodup_cons.mp hn
    by_cases he : d = c
    · subst d
      have hm : ds.map (fun d : ℚ => if d = c then (0 : ℝ) else 1 / (x - d)) =
          ds.map (fun d : ℚ => 1 / (x - d)) := by
        apply List.map_congr_left
        intro d h
        exact ite_eq_right (by rintro rfl; contradiction)
      simp only [others, List.map_cons, List.sum_cons, hm, ite_true, zero_add]
    · have ht' := ih ht ((List.mem_cons.mp hc).resolve_left (Ne.symm he))
      unfold others at *
      simp only [List.map_cons, List.sum_cons, ite_eq_right he, ht']
      ring

private theorem cut_limit (hs : RiccatiCertValid s) {c : ℚ} (hc : c ∈ s.cuts)
    (hp : (l, h) ∈ s.knots.zip s.knots.tail)
    (hz : affine l h c = (cutValue s c : ℝ)) (F : Filter ℝ)
    (hf : F ≤ 𝓝 (c : ℝ)) (hi : Set.Ioo (l.1 : ℝ) (h.1 : ℝ) ∈ F) :
    Tendsto (fun x => segmentY s l h x - 1 / (x - c)) F (𝓝 0) := by
  have hn : (c : ℝ) ≠ 0 := by exact_mod_cast (hs.1.2.2.2.2.1 c hc).1.ne'
  let g := fun x : ℝ => ((s.ell : ℝ) + 1) / x + others s.cuts c x + affine l h x
  have hg : ContinuousAt g (c : ℝ) :=
    ((continuousAt_const.div continuousAt_id hn).add (others_cont _ _)).add
      (by unfold affine; fun_prop)
  have he : g c = 0 := by
    dsimp only [g]
    rw [hz]
    unfold cutValue others
    push_cast
    simp only [List.map_map, Function.comp_def, apply_ite Rat.cast, Rat.cast_zero,
      Rat.cast_div, Rat.cast_sub, Rat.cast_one]
    ring
  have ht := hg.tendsto.mono_left hf
  rw [he] at ht
  apply ht.congr'
  filter_upwards [hi] with x hx
  have hq := (interior_regular hs hp hx.1 hx.2).2
  have hd : s.cuts.Nodup := (List.isChain_iff_pairwise.mp hs.1.2.1).nodup
  dsimp only [g, segmentY, Q]
  rw [logDerivative _ _ hq, split_pole _ _ _ hd hc]
  ring

theorem cut_junction (hs : RiccatiCertValid s) {c : ℚ} (hc : c ∈ s.cuts)
    (hl : (l, (c, cutValue s c)) ∈ s.knots.zip s.knots.tail)
    (hr : ((c, cutValue s c), h) ∈ s.knots.zip s.knots.tail) :
    Q s c = 0 ∧
    Tendsto (fun x => segmentY s l (c, cutValue s c) x - 1 / (x - c))
      (𝓝[<] (c : ℝ)) (𝓝 0) ∧
    Tendsto (fun x => segmentY s (c, cutValue s c) h x - 1 / (x - c))
      (𝓝[>] (c : ℝ)) (𝓝 0) := by
  refine ⟨by by_contra hq; exact (Q_ne_iff ..).mp hq c hc rfl, ?_, ?_⟩
  · exact cut_limit hs hc hl (affine_right (bounds hs hl).2) _ nhdsWithin_le_nhds
      (Ioo_mem_nhdsLT (by exact_mod_cast (bounds hs hl).2))
  · exact cut_limit hs hc hr (by simp [affine]) _ nhdsWithin_le_nhds
      (Ioo_mem_nhdsGT (by exact_mod_cast (bounds hs hr).2))

end
end BeIonization.RadialRiccati
