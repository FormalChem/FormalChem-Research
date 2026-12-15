import RateSupport
import SymbolicRow
import SignedDigits
import RateData

namespace RefinedBMV.Phase7H.Newton.Code
open Finset
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option exponentiation.threshold 16000

private theorem pattern_eq (B n x : ℕ) : pattern B n x = pack B n (flag x) := by
  suffices ∀ a : ℕ → ℕ, (List.range n).foldr (fun i t => a i + B*t) 0 = pack B n a from
    this (flag x)
  induction n with
  | zero => intro a; rfl
  | succ n ih =>
    intro a
    rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map, pack]
    exact congrArg (a 0 + B * ·) (ih (fun i => a (i+1)))

private theorem ones (B n : ℕ) (hb : 1 < B) :
    (B^n - 1) / (B - 1) = pack B n (fun _ => 1) := by
  suffices B^n = (B-1) * pack B n (fun _ => 1) + 1 by
    rw [this, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega : 0 < B-1)]
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pow_succ, ih, pack]
    generalize pack B n (fun _ => 1) = a
    have e : B = B-1+1 := by omega
    generalize B-1 = c at *
    rw [e]
    ring

def Axes.active (a : Axes) (i : ℕ) :=
  flag a.x (i%15120%108) * flag a.y (i%15120/108)

theorem Axes.mask_eq (a : Axes) {B : ℕ} (hb : 1 < B) :
    a.mask B = pack B size a.active := by
  rw [mask, pattern_eq, pattern_eq, ones _ _ (one_lt_pow₀ hb (by decide)),
    pack_product B 108 140 (by decide)]
  change pack B 15120 _ * pack (B^15120) 360 _ = _
  rw [pack_product B 15120 360 (by decide)]
  simp only [mul_one]
  rfl

theorem Axes.active_le (a : Axes) (i : ℕ) : a.active i ≤ 1 := by
  have hf (x k : ℕ) : flag x k ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  exact (Nat.mul_le_mul (hf _ _) (hf _ _)).trans le_rfl

def Axes.coefficient (a : Axes) (q : Chart) (k : BoundaryIndex) (i : ℕ) :=
  signed radix bias (a.word ((Symbolic.row q (number k)).run radix)).toNat a.active i

theorem Axes.evaluate {a : Axes} {q : Chart} {k : BoundaryIndex}
    (h : a.check q (number k) = true) (r : Values) (g : ℝ × ℝ → ℝ) :
    observe g (source q k r.n r.s r.v r.w) =
      ∑ i ∈ range size, (a.coefficient q k i : ℝ) * probe r g i ∧
    ∀ i < size, a.active i = 0 → a.coefficient q k i = 0 := by
  let t := Symbolic.row q (number k)
  let u := t.run radix
  have hc : u.ok = true ∧ u.d.small = true ∧ u.mass < bias ∧ 0 ≤ a.word u ∧
      (a.word u).toNat &&& ((2*bias-1)*a.mask radix) = (a.word u).toNat := by
    simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩
  obtain ⟨ho,hd,hb,hn,hm⟩ := hc
  have ht := (t.valid radix r ho).expand hd g
  rw [← Symbolic.eval_row]
  have he : a.mask radix = pack radix size a.active := a.mask_eq (by decide)
  rw [he] at hm
  exact decode ht hb (by decide) a.active a.active_le (x:=(a.word u).toNat)
    (by rw [Int.toNat_of_nonneg hn, Axes.word, he]; rfl) hm

private theorem axis_mem (rs : List Rate) (r : Rate) (hr : r.2 < 1024)
    (h : (axisBits rs).testBit (rateKey r) = true) : r ∈ rs := by
  induction rs with
  | nil => simp [axisBits] at h
  | cons p ps ih =>
    rw [axisBits] at h
    split at h
    next hp =>
      simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with he|he
      · unfold rateKey at he
        exact List.mem_cons.mpr (.inl (Prod.ext (by omega) (by omega)))
      · exact List.mem_cons_of_mem p (ih he)
    next => exact List.mem_cons_of_mem p (ih h)

private theorem contains_mem {stride count x j i : ℕ} {rs : List Rate}
    (h : containsAxis stride count x j rs = true) (hi : i < count) (hf : flag x i ≠ 0) :
    atStage stride j i ∈ rs := by
  have hh := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hh
  exact axis_mem rs _ (hh.resolve_left hf).1 (hh.resolve_left hf).2

def order (j : ℕ) (M : ℝ) := if j = 51 then 51 + M else (j:ℝ)

private theorem rate_eq (j l i : ℕ) (M : ℝ) :
    rateValue M (atStage l j i) = (i/l:ℕ)*order j M + 5*(i%l:ℕ) := by
  by_cases h : j = 51
  · subst j
    simp [atStage, rateValue, order]
    ring
  · simp [atStage, rateValue, order, h]

theorem Axes.mem {a : Axes} {j : ℕ} {r : Record}
    (h : a.includes j r = true) (M : ℝ) (i : ℕ) (hi : a.active i ≠ 0) :
    let b := (Index.read i).point (order j M)
    b.1 ∈ r.xs.map (rateValue M) ∧ b.2 ∈ r.ys.map (rateValue M) := by
  simp only [includes, Bool.and_eq_true] at h
  have hx := contains_mem (i:=i%15120%108) h.1 (by omega)
    (fun he => hi (by rw [active, he, zero_mul]))
  have hy := contains_mem (i:=i%15120/108) h.2 (by omega)
    (fun he => hi (by rw [active, he, mul_zero]))
  constructor
  · refine List.mem_map.mpr ⟨_,hx,?_⟩
    rw [rate_eq]
    simp only [Index.point, Index.read, show i%15120%108/18 = i/18%6 by omega,
      show i%15120%108%18 = i%18 by omega]
  · refine List.mem_map.mpr ⟨_,hy,?_⟩
    rw [rate_eq]
    simp only [Index.point, Index.read, show i%15120/108/14 = i/1512%10 by omega,
      show i%15120/108%14 = i/108%14 by omega]

theorem Axes.covered {a : Axes} {q : Chart} {k : BoundaryIndex} {j : ℕ} {rs : List Record}
    (h : a.check q (number k) = true) (hs : a.checkStages rs = true) (hj : j ∈ stages)
    (M s v w : ℝ) :
    let r := selectRecord rs j
    Covered (r.xs.map (rateValue M)) (r.ys.map (rateValue M))
      (atomList (source q k (order j M) s v w)) := by
  intro r z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  have hp := Finsupp.mem_support_iff.mp (Finset.mem_toList.mp hx)
  change x.1 ∈ r.xs.map _ ∧ x.2 ∈ r.ys.map _
  by_contra hn
  apply hp
  rw [← observe_coeff]
  obtain ⟨he,hz⟩ := Axes.evaluate h ⟨order j M,s,v,w⟩ (fun y => if x = y then 1 else 0)
  rw [he]
  apply sum_eq_zero
  intro i hi
  by_cases e : a.active i = 0
  · rw [hz _ (mem_range.mp hi) e, Int.cast_zero, zero_mul]
  have ne : x ≠ (Index.read i).point (order j M) := by
    rintro rfl
    exact hn (Axes.mem (List.all_eq_true.mp hs j hj) M i e)
  simp [probe, ne]

end RefinedBMV.Phase7H.Newton.Code
