import DirectProof
namespace RefinedBMV.Phase5R5
set_option maxHeartbeats 1500000

theorem total_column (xs : List Knot) (f : ℕ → List ℤ) (h : ℕ) (hf : ∀ i, mass (f i) ≤ h) :
    total (asColumn xs f) ≤ xs.length * h := by
  unfold asColumn
  rw [← List.length_zipIdx (l := xs) (i := 0)]
  generalize xs.zipIdx = l
  induction l with
  | nil => simp [total]
  | cons x xs ih =>
    rw [List.map_cons, total, List.length_cons, Nat.succ_mul, Nat.add_comm (_ * _)]
    exact Nat.add_le_add (hf x.2) ih

def projected (s : AffineSource) (k : ℕ) :=
  project s.xs ((s.ys.drop k).map (shifted s.width (s.ys.take k)))

theorem direct_sound {s : AffineSource} {k B K d : ℕ}
    (h : directCheck s k B K d = true) :
    checkColumn B K d (projected s k) = true := by
  simp only [directCheck, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hb,hx⟩,hy⟩,hp⟩,hr⟩,hm⟩,hs⟩ := h
  have hpre : ∀ x ∈ s.ys.take k, keyOK B K x.a x.b = true :=
    fun x hx => hy _ (List.mem_of_mem_take hx)
  have hrest : ∀ x ∈ s.ys.drop k, keyOK B K x.a x.b = true :=
    fun x hx => hy _ (List.mem_of_mem_drop hx)
  rw [directWords_eq s K B _ _ hpre hrest (fun x h₁ y h₂ => (hp _ h₁).trans (hr _ h₂))] at hs
  have hl : (projected s k).length = s.xs.length := by simp [projected, project, asColumn]
  simp only [checkColumn, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, decide_eq_true_eq, hl]
  refine ⟨⟨⟨hb,?_⟩,?_⟩,hs⟩
  · intro c hc
    obtain ⟨⟨x,i⟩,hi,rfl⟩ := List.mem_map.mp hc
    have he := hx x (by
      have := List.mem_map_of_mem (f := Prod.fst) hi
      simpa using this)
    simpa only [keyOK, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, Fits] using he
  · have ht := total_column s.xs (combine s.width (s.ys.take k) (s.ys.drop k)) _
      (combine_mass s.width K B _ _ · hpre hrest)
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 2 ht)) 1).trans hm

theorem projection_index (s : AffineSource) (pre ys : List Strip) (he : s.ys = pre ++ ys)
    {c : List Cell} (hc : c ∈ projections s.xs ys.length (ys.map (shifted s.width pre))) :
    ∃ k < s.ys.length, c = projected s k := by
  induction ys generalizing pre with
  | nil => simp [projections] at hc
  | cons y ys ih =>
    rw [List.map_cons, List.length_cons, projections, List.mem_cons] at hc
    rcases hc with rfl | hc
    · refine ⟨pre.length, by simp [he], ?_⟩
      simp [projected, he]
    · apply ih (pre ++ [y]) (by simpa using he)
      rw [List.map_map] at hc
      simpa only [show shifted s.width (pre ++ [y]) =
          Slice.advance (shifted s.width pre y) ∘ shifted s.width pre from
        funext (shifted_snoc s.width pre y)] using hc

theorem certified_of_checks (s : AffineSource)
    (h : ∀ i : Fin s.ys.length, ∃ B K d, directCheck s i.val B K d = true) :
    Certified s := by
  intro c hc
  have he : s.slices = s.ys.map (shifted s.width []) := rfl
  unfold AffineSource.columns at hc
  rw [he] at hc
  obtain ⟨k,hk,rfl⟩ := projection_index s [] s.ys rfl hc
  obtain ⟨B,K,d,hc⟩ := h ⟨k,hk⟩
  exact ⟨B,K,d,direct_sound hc⟩

end RefinedBMV.Phase5R5
