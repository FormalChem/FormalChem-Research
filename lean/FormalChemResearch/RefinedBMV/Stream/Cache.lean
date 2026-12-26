module

public import FormalChemResearch.RefinedBMV.Stream.Suffix

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Stream
open Radix Newton Sweep

def partition (l : Batch) : List Batch :=
  [l.take 6,(l.drop 6).take 5,(l.drop 11).take 4,(l.drop 15).take 3,
    (l.drop 18).take 2,l.drop 20]

def part (xs ys : Axis) (i k : ℕ) (b : Batch) :=
  (List.range ys.length).all fun j =>
    Nat.blt j k || inspect (layout xs ys) ⟨1,0,9,false⟩ (b.map (entry xs ys i j))

def parts (xs ys : Axis) (i k : ℕ) (b : List Batch) := b.all (part xs ys i k)

variable {p : Panel} {u : Tables} {xs ys : Axis} {g : Region} {l : Batch} {i k j : ℕ}

theorem parts.cons {t : List Batch} (h : part xs ys i k l = true)
    (ht : parts xs ys i k t = true) : parts xs ys i k (l::t) = true := by
  unfold parts at *
  simp [h,ht]

noncomputable section

def measured (M : ℝ) (xs ys : Axis) (i j : ℕ) (p : Panel) (b : Batch) (s v w : ℝ) :=
  ((b.map Prod.fst).map fun m => powerAt m (2*coefficient M xs ys i j p m) s v w).sum

theorem inspected {M s v w : ℝ} (hM : 0 ≤ M) (hs : 0 ≤ s) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hj : j < ys.length) (hl : Valid xs ys p i l) {c : Cut}
    (h : inspect (layout xs ys) c (l.map (entry xs ys i j)) = true) :
    0 ≤ measured M xs ys i j p l s v w := by
  rw [inspect,Bool.or_eq_true] at h
  rcases h with h|h
  · exact direct (emit M hj hl) hM h hs hv hw
  · exact box_sound (emit M hj hl) hM h hs hv hw

theorem sum_parts {M s v w : ℝ} (hM : 0 ≤ M) (hs : 0 ≤ s) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hj : j < ys.length) (hk : k ≤ j) {b : List Batch} (hl : Valid xs ys p i b.flatten)
    (hb : parts xs ys i k b = true) :
    0 ≤ measured M xs ys i j p b.flatten s v w := by
  induction b with
  | nil => simp [measured]
  | cons a b ih =>
    simp only [parts,List.all_cons,Bool.and_eq_true] at hb
    have e := List.all_eq_true.mp hb.1 j (List.mem_range.mpr hj)
    rw [Bool.or_eq_true] at e
    have ha : Valid xs ys p i a := fun z hz => hl z (by simp [hz])
    have ht : Valid xs ys p i b.flatten := fun z hz =>
      hl z (by rw [List.flatten_cons]; exact List.mem_append_right _ hz)
    have h := inspected hM hs hv hw hj ha (e.resolve_left (by simp [Nat.blt_eq,hk]))
    simpa only [measured,List.flatten_cons,List.map_append,List.sum_append] using
      add_nonneg h (ih ht hb.2)

theorem Prepared.partitioned (h : Prepared xs ys p u) {plan : ℕ → Cut}
    (e : (materialize xs ys i u == l) = true) (hf : (partition l).flatten = l)
    (lo : initial xs ys i k g plan l = true) (hi : parts xs ys i k (partition l) = true) :
    Done xs ys p g i := by
  have eq := eq_of_beq e
  have hl : Valid xs ys p i l := by
    rw [← eq]
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    have hc := h.hc a ha
    exact project hc.1 h.hx h.hy hc.2 (by simp [validRow])
  have key : l.map Prod.fst = keys := by
    rw [← eq]
    simpa [materialize,List.map_map,Function.comp_def] using h.hk
  intro j hj he hg M s v w hM hs hv hw
  have t : 0 ≤ measured M xs ys i j p l s v w := by
    rcases lt_or_ge j k with b|b
    · have test := List.all_eq_true.mp lo j (List.mem_range.mpr b)
      simp only [Bool.or_eq_true,Nat.ble_eq,hg] at test
      exact inspected hM hs hv hw hj hl (test.resolve_left (by simp; omega))
    · rw [← hf]
      exact sum_parts hM hs hv hw hj b (by rwa [hf]) hi
  rw [measured,key,regroup M xs ys i j p h.hp s v w] at t
  linarith

end
end FormalChemResearch.RefinedBMV.Stream
