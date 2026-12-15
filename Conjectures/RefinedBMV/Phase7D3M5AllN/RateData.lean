import Ledger

namespace RefinedBMV.Phase7H.Newton
set_option maxHeartbeats 1000000

noncomputable def rateValue (M : ℝ) (r : Rate) := (r.1:ℝ)*M + r.2

theorem spaced_sound (M : ℝ) {xs : List Rate} {d k : ℕ} (h : spaced xs d k = true) :
    ∃ a b, 0 < b ∧ Regular (xs.map (rateValue M)) a b k := by
  simp only [spaced, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq] at h
  refine ⟨rateValue M (xs.headD (0,0)), d, by exact_mod_cast h.1, ?_⟩
  intro j hj
  rw [List.getElem?_map, h.2 j (by omega), Option.map_some]
  simp [rateValue, add_assoc]

theorem Record.valid {r : Record} {n : ℕ} (h : r.check n = true) (M : ℝ) :
    ∀ q ∈ r.moves, donor q = true ∧
      q.Spacing (r.xs.map (rateValue M)) (r.ys.map (rateValue M)) ∧
      q.inside (r.xs.map (rateValue M)) (r.ys.map (rateValue M)) := by
  intro q hq
  have hh := List.all_eq_true.mp h q hq
  simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hh
  obtain ⟨⟨⟨⟨⟨⟨_,hd⟩,hx⟩,hy⟩,hz⟩,hl⟩,he⟩ := hh
  refine ⟨hd, ?_, by simpa only [Donor.inside, List.length_map] using And.intro hx ⟨hy,hz,hl⟩⟩
  unfold Donor.Spacing
  split
  next h0 =>
    simp only [h0, ite_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at he
    exact ⟨spaced_sound M he.1, fun hne => spaced_sound M (he.2.resolve_left hne)⟩
  next hn =>
    simp only [hn, ite_false, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨a,d,hd,hreg⟩ := spaced_sound M he.2
    refine ⟨(r.xs.take q.start).map (rateValue M), _, a, d, ?_, ?_, hd, hreg⟩
    · rw [← List.map_append, List.take_append_drop]
    · rw [List.length_map, List.length_take, min_eq_left he.1]

theorem checkRecords_sound (rs : List Record) (h : checkRecords rs = true)
    {n : ℕ} (hn : 1 ≤ n) (hi : n ≤ 51) : (selectRecord rs n).check n = true := by
  simp only [checkRecords, Bool.and_eq_true] at h
  have hh := List.all_eq_true.mp h.2 (n-1)
    (List.mem_range.mpr (by omega))
  rwa [Nat.sub_add_cancel hn] at hh

end RefinedBMV.Phase7H.Newton
