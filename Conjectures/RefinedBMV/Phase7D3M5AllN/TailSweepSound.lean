import TailSweep
import Formula

namespace RefinedBMV.Phase7H.Newton.Sweep
set_option maxHeartbeats 1200000

def product (rs : List ℕ) (x i : ℕ) :=
  ((rs.take i).map fun (a : ℕ) => (x : ℤ) - a).prod

theorem accumulate_at {rs l : List ℕ} {x z i : ℕ}
    (ho : rs.Pairwise (· ≤ ·)) (hx : x ∈ rs) (hi : i < rs.length)
    (hl : l[i]? = some z) (v : ℕ) :
    ∃ u, (accumulate x v rs l)[i]? = some u ∧ (u:ℤ) = z + (v:ℤ) * product rs x i := by
  induction rs generalizing l i v with
  | nil => simp at hx
  | cons r rs ih =>
    cases l with
    | nil => simp at hl
    | cons a l =>
      rw [List.pairwise_cons] at ho
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hl
        subst z
        rw [accumulate]
        split <;> exact ⟨a+v,rfl,by simp [product]⟩
      | succ i =>
        rw [List.getElem?_cons_succ] at hl
        rw [accumulate]
        split
        next h =>
          rw [Nat.beq_eq] at h
          exact ⟨z,hl,by simp [product, h]⟩
        next h =>
          rw [Nat.beq_eq] at h
          have hm := (List.mem_cons.mp hx).resolve_left (Ne.symm h)
          obtain ⟨u,hu,he⟩ := ih ho.2 hm (by simpa using hi) hl (v*(x-r))
          refine ⟨u,hu,?_⟩
          rw [he, Nat.cast_mul, Nat.cast_sub (ho.1 _ hm)]
          simp only [product, List.take_succ_cons, List.map_cons, List.prod_cons, mul_assoc]

def sumAt (rs : List ℕ) (i : ℕ) (l : Stream) : ℤ :=
  (l.map fun p => p.2 * product rs p.1 i).sum

theorem parts_at {rs : List ℕ} {i : ℕ} {l : Stream}
    (ho : ordered rs = true) (hf : fits rs l = true) (hi : i < rs.length) :
    ∃ a b, (parts rs l).1[i]? = some a ∧ (parts rs l).2[i]? = some b ∧
      (a : ℤ) - b = sumAt rs i l := by
  simp only [ordered, decide_eq_true_eq] at ho
  induction l with
  | nil =>
    refine ⟨0,0,?_,?_,by simp [sumAt]⟩ <;>
      simp [parts, totals, hi]
  | cons p l ih =>
    simp only [fits, List.all_cons, Bool.and_eq_true, List.contains_iff_mem] at hf
    obtain ⟨a,b,ha,hb,he⟩ := ih hf.2
    rcases p with ⟨x,v⟩
    simp only [sumAt, List.map_cons, List.sum_cons] at he ⊢
    cases v with
    | ofNat n =>
      obtain ⟨u,hu,hv⟩ := accumulate_at ho hf.1 hi ha n
      refine ⟨u,b,hu,hb,?_⟩
      rw [hv, ← he]
      simp only [Int.ofNat_eq_natCast]
      ring
    | negSucc n =>
      obtain ⟨u,hu,hv⟩ := accumulate_at ho hf.1 hi hb (n+1)
      refine ⟨a,u,ha,hu,?_⟩
      rw [hv, ← he, Int.negSucc_eq]
      push_cast
      ring

theorem project_at {rs : List ℕ} {i : ℕ} {l : Stream}
    (ho : ordered rs = true) (hf : fits rs l = true) (hi : i < rs.length) :
    (project rs l)[i]? = some (sumAt rs i l) := by
  obtain ⟨a,b,ha,hb,he⟩ := parts_at ho hf hi
  simp only [project, List.getElem?_zipWith, ha, hb, he]

theorem direct_at {m a b i skip : ℕ} {l r : List ℕ}
    (h : direct m skip l r = true) (hs : skip / 2^i % 2 ≠ 1) (hl : l[i]? = some a) (hr : r[i]? = some b) :
    b ≤ a ∧ ((a-b) &&& m) = a-b := by
  induction l generalizing i r skip with
  | nil => simp at hl
  | cons x l ih =>
    cases r with
    | nil => simp at hr
    | cons y r =>
      simp only [direct, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq, Nat.beq_eq] at h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hl hr
        subst a b
        exact h.1.resolve_left (by simpa using hs)
      | succ i =>
        rw [pow_succ', ← Nat.div_div_eq_div_mul] at hs
        exact ih h.2 hs hl hr

theorem check_nonneg {f : Format} {skip : ℕ} {rs : List ℕ} {i : ℕ} {l : Stream}
    (ho : ordered rs = true) (hc : check rs (mask f.base f.count) skip l = true) (hs : skip / 2^i % 2 ≠ 1)
    (hi : i < rs.length) {g : ℕ → ℝ} {h : ℕ} {v : ℝ}
    (e : Expansion f.base g f.count h (sumAt rs i l) v)
    (hg : ∀ j, 0 ≤ g j) (hh : 2*h < f.base) : 0 ≤ v := by
  simp only [check, Bool.and_eq_true] at hc
  obtain ⟨a,b,ha,hb,he⟩ := parts_at ho hc.1 hi
  obtain ⟨hle,hm⟩ := direct_at hc.2 hs ha hb
  have eq : f.base = 2^f.width * 2 := by rw [Format.base,pow_succ]
  have hp : 0 < 2^f.width := by positivity
  have hd : f.base / 2 = 2^f.width := by omega
  unfold mask at hm
  rw [hd, ← Format.ones, flat] at hm
  obtain ⟨hx,hu⟩ := mask_sound (f.width+1) (2^f.width-1) f.count (a-b)
    (by change _ < f.base; omega) hm
  refine e.nonneg hg hh (a := digit f.base (a-b)) ?_ ?_
  · rw [← he, ← Nat.cast_sub hle]
    exact congrArg Nat.cast hx
  · intro j hj
    have := hu j hj
    change digit f.base (a-b) j ≤ 2^f.width-1 at this
    omega

end RefinedBMV.Phase7H.Newton.Sweep
