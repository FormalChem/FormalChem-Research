module

public import FormalChemResearch.PerdewSunFx.MatrixFront

public import FormalChemResearch.PerdewSunFx.MiddleWords

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Blocks
open Axis Lanes

private theorem angular_dot {n : ℕ} (a b : ℕ → ℤ) (hn : n = 258)
    (ha : ∀ i < n, |a i| ≤ 2^65) (hb : ∀ i < n, |b i| ≤ 2^65) :
    preValue (front 144 n (reverse n b)) (front 144 n a) = shiftedDot n 66 a b := by
  subst n
  rw [preValue,readDot_spec,dot_spec (by decide) (by decide) ha hb (by norm_num),
    Int.shiftRight_eq_div_pow,shiftedDot,Nat.cast_pow,Nat.cast_ofNat]

private theorem interchange (a b f g : ℕ → ℤ)
    (h : ∀ k < 258, a k * b k = f k * g k) :
    shiftedDot 258 66 a b = shiftedDot 258 66 f g := by
  unfold shiftedDot
  exact congrArg (fun z : ℤ => z / 2^66) (sum_congr rfl fun k hk => h k (mem_range.mp hk))

private theorem aux_middle {n : ℕ} {f : ℕ → ℕ → ℤ} {ms ys ws : List ℤ}
    (n0 : n = 130)
    (spec : ∀ l < 61, ∃ a, ys[l]? = some a ∧
      reduction ms a = (List.range n).map (fun j => f j l))
    (h : middleCheck ms ys ws = true) : Correct n true f ws := by
  subst n
  simp only [middleCheck,Bool.and_eq_true,beq_iff_eq] at h
  intro l hl
  obtain ⟨a,ha,he⟩ := spec l hl
  constructor
  · have ok := List.all_eq_true.mp h.1 _ (List.mem_of_getElem? ha)
    rw [he,fit,List.all_map] at ok
    intro j hj
    have ht := List.all_eq_true.mp ok j (List.mem_range.mpr hj)
    simp only [Function.comp_apply,decide_eq_true_eq] at ht
    simpa using (show ((f j l).natAbs:ℤ) ≤ 2^65 by exact_mod_cast ht)
  · rw [← h.2,midWords,List.getElem?_map,ha,Option.map_some,he,packed_front]

theorem pre_exact {q : Edge} {ys : List ℤ}
    (hy : Correct 258 true (fun k => project (imaginary q k)) ys)
    (inv : Bool) {l : ℕ} (hl : l < 61) {a : ℤ} (ha : ys[l]? = some a) :
    reduction (matrixWords inv) a = (List.range 130).map (fun j => pre (columns inv q) j l) := by
  obtain ⟨hb,hw⟩ := hy l hl
  rw [ha] at hw
  have h₀ := Option.some.inj hw
  rw [h₀,reduction,matrixWords,List.map_map]
  refine List.map_congr_left fun j hj => ?_
  have hj' := List.mem_range.mp hj
  refine (angular_dot (entryAt inv j) (fun k => project (imaginary q k) l) rfl
    (entry_bound inv hj') hb).trans ?_
  apply interchange
  intro k hk
  rw [signed_entry inv hj' hk,columns,sign,mul_assoc]

theorem middle_correct {q : Edge} {ys ms ws : List ℤ}
    (hy : Correct 258 true (fun k => project (imaginary q k)) ys)
    {inv : Bool} (hm : ms = matrixWords inv) (h : middleCheck ms ys ws = true) :
    Correct 130 true (pre (columns inv q)) ws := by
  subst ms
  refine aux_middle rfl ?_ h
  intro l hl
  have ha := (hy l hl).2
  exact ⟨_,ha,pre_exact hy inv hl ha⟩

end Blocks
end FormalChemResearch.PerdewSunFx.D128
