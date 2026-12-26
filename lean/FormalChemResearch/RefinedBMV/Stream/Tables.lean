module

public import FormalChemResearch.RefinedBMV.Stream.Checker

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Stream
open Radix Newton Sweep

abbrev Tables := List (ℕ × MatrixData)

def materialize (xs ys : Axis) (i : ℕ) (u : Tables) : Batch :=
  u.map fun z => (z.1,row (base (width xs ys)) (xs.take i) z.2)

def Certified (p : Panel) (u : Tables) :=
  ∀ z ∈ u, matchData p z.1 z.2 = true ∧ safe z.2 = true

variable {p : Panel} {u : Tables} {xs ys : Axis} {g : Region}

theorem Certified.cons {m : ℕ} {s : MatrixData} (h : matchData p m s = true)
    (hs : safe s = true) (ht : Certified p u) : Certified p ((m,s)::u) := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl|hz
  · exact ⟨h,hs⟩
  · exact ht z hz

theorem Certified.nil : Certified p [] := by simp [Certified]

structure Prepared (xs ys : Axis) (p : Panel) (u : Tables) : Prop where
  hx : xs.all small = true
  hy : ys.all small = true
  hp : complete p = true
  hk : u.map Prod.fst = keys
  hc : Certified p u

theorem Prepared.finish (h : Prepared xs ys p u) {i : ℕ} {l : Batch} {plan : ℕ → Cut}
    (e : (materialize xs ys i u == l) = true) (ok : verify xs ys i g plan l = true) :
    Done xs ys p g i := by
  have eq := eq_of_beq e
  subst l
  refine done_of_verify h.hp ?_ ?_ ok
  · simpa [materialize,List.map_map,Function.comp_def] using h.hk
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    have hc := h.hc a ha
    exact project hc.1 h.hx h.hy hc.2 (by simp [validRow])

end FormalChemResearch.RefinedBMV.Stream
