module

public import FormalChemResearch.PerdewSunFx.ProjectBlock

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Blocks
open Axis Lanes

theorem weights_read {i : ℕ} (hi : i < 61) :
    weights[i]? = some (front 384 61 (reverse 61 (fastWeight i))) := by
  have h : i < (List.range 61).length := by simpa
  rw [weights_certified.1,basisData,List.getElem?_map,List.getElem?_eq_getElem h,
    List.getElem_range]
  rfl

theorem valid_bound {xs : List ℤ} (hx : valid xs = true) :
    xs.length = 61 ∧ ∀ i < 61, |Axis.read xs i| ≤ 2^97 := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at hx
  refine ⟨hx.1,fun i hi => ?_⟩
  have hl : i < xs.length := by omega
  have h := List.all_eq_true.mp hx.2 _ (List.getElem_mem hl)
  simp only [decide_eq_true_eq] at h
  rw [Axis.read,List.getElem?_eq_getElem hl,Option.getD_some]
  simpa using (show (xs[i].natAbs:ℤ) ≤ 2^97 by exact_mod_cast h)

theorem extract_eq {i : ℕ} (hi : i < 61) {xs : List ℤ} (hx : valid xs = true) :
    extract (front 384 61 (reverse 61 (fastWeight i))) (vector xs) = project xs i := by
  have hb := smallRow_bound (List.all_eq_true.mp weights_certified.2 i (List.mem_range.mpr hi))
  obtain ⟨hl,ha⟩ := valid_bound hx
  rw [extract,readDot_spec,vector_eq hl,dot_spec (by decide) (by decide) ha hb (by norm_num)]
  simp only [fastWeight_eq,project,dotNum,Axis.read]

theorem packed_front (n : ℕ) (f : ℕ → ℤ) (b : Bool) :
    store b ((List.range n).map f) = front 144 n (if b then reverse n f else f) := by
  cases b
  · rfl
  · simp only [store,front,↓reduceIte]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp [List.getElem_reverse,reverse]

@[expose] def Correct (n : ℕ) (back : Bool) (f : ℕ → ℕ → ℤ) (ws : List ℤ) :=
  ∀ i < 61, (∀ j < n, |f j i| ≤ 2^65) ∧
    ws[i]? = some (front 144 n (if back then reverse n (fun j => f j i) else fun j => f j i))

theorem pass_correct {n : ℕ} {back : Bool} {f : ℕ → List ℤ} {ws : List ℤ}
    (ok : pass back (powerSet n f) ws = true) :
    Correct n back (fun j => project (f j)) ws := by
  simp only [pass,Bool.and_eq_true,beq_iff_eq] at ok
  intro i hi
  let w := front 384 61 (reverse 61 (fastWeight i))
  have hw : weights[i]? = some w := weights_read hi
  have h : projectRow (compress (powerSet n f)) w =
      (List.range n).map fun j => project (f j) i := by
    simp only [projectRow,compress,powerSet,List.map_map]
    refine List.map_congr_left fun j hj => ?_
    exact extract_eq hi (List.all_eq_true.mp ok.1.1 (f j) (List.mem_map_of_mem hj))
  constructor
  · have hfit := List.all_eq_true.mp ok.1.2 w (List.mem_of_getElem? hw)
    rw [h,fit,List.all_map] at hfit
    intro j hj
    have hh := List.all_eq_true.mp hfit j (List.mem_range.mpr hj)
    simp only [Function.comp_apply,decide_eq_true_eq] at hh
    simpa using (show ((project (f j) i).natAbs:ℤ) ≤ 2^65 by exact_mod_cast hh)
  · rw [← ok.2,panelsOf,List.getElem?_map,hw,Option.map_some,h,packed_front]

end Blocks

end FormalChemResearch.PerdewSunFx.D128
