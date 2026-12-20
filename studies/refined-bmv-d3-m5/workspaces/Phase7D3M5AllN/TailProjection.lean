import TailBounds

namespace RefinedBMV.Phase7H.Newton.Sweep
open Code
set_option maxHeartbeats 1200000

theorem fragments_eq (s : Table) : totalRaw (fragments s) = encode s := by
  simp [totalRaw, fragments, encode, block, encSlice, Function.comp_def]

theorem of_fragments {s : Table} {q : Chart} {k : RowId} {p : Stream} {z : ℤ}
    (hf : fragments s = p) (hp : totalRaw p = z)
    (hz : z = (run radix (Symbolic.row q k)).raw)
    (ht : small s = true) (hw : weight s < 2^39)
    (hc : (run radix (Symbolic.row q k)).ok = true)
    (hd : (run radix (Symbolic.row q k)).d.small = true)
    (hm : (run radix (Symbolic.row q k)).mass < 2^39) :
    matchesRow s q k = true := by
  simp only [matchesRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  have hb : radix = 2^40 := rfl
  exact ⟨⟨⟨⟨hc,hd⟩,ht⟩,by omega⟩,by rw [← fragments_eq,hf,hp,hz]⟩

def lineMass (l : Line) := (l.map fun x => (x.2.map Int.natAbs).sum).sum
def sliceMass (s : Slice) := (s.map fun p => lineMass p.2).sum

noncomputable def lineVal (M : ℝ) (rs : List Rate) (i : ℕ) (l : Line) :=
  (l.map fun x => evalPoly (51+M) x.2 *
    factor (rs.map (rateValue M)) (coord (51+M) 18 x.1) i).sum

noncomputable def sliceVal (M : ℝ) (xs ys : List Rate) (i j : ℕ) (s : Slice) :=
  (s.map fun y => lineVal M xs i y.2 *
    factor (ys.map (rateValue M)) (coord (51+M) 14 y.1) j).sum

theorem rate_coord (M : ℝ) (n i : ℕ) :
    rateValue M (toRate n i) = coord (51+M) n i := by
  simp only [rateValue,toRate,coord]
  push_cast
  ring

theorem line_bound (B : ℕ) (M : ℝ) (xs : List Rate) (i : ℕ) (l : Line)
    (hr : xs.all bounded = true)
    (hl : ∀ a ∈ l, a.1 < 108 ∧ a.2.length ≤ 10) :
    Bound B M (10+i) (lineMass l * (52^10 * 1024^i))
      (sumAt (xs.map (rate B)) i (inputX B l)) (lineVal M xs i l) := by
  unfold lineMass sumAt inputX lineVal
  rw [List.map_map]
  induction l with
  | nil => simpa using (Bound.const (B:=B) (M:=M) 0).weaken (Nat.zero_le (10+i)) le_rfl
  | cons p l ih =>
    have hp := hl p List.mem_cons_self
    have hb : bounded (toRate 18 p.1) = true := by
      simp [bounded, toRate]
      constructor <;> apply decide_eq_true <;> omega
    have he := (Bound.of_horner (B:=B) (M:=M) p.2).mul
      (Bound.falling xs (toRate 18 p.1) hb hr i)
    rw [rate_coord, mul_assoc] at he
    simp only [List.map_cons,List.sum_cons,add_mul,Function.comp_apply]
    exact (he.weaken (Nat.add_le_add_right hp.2 i)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hp.2)))).add
        (ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)))

theorem slice_bound (B : ℕ) (M : ℝ) (xs ys : List Rate) (i j : ℕ) (s : Slice)
    (hx : xs.all bounded = true) (hy : ys.all bounded = true)
    (ho : ordered (xs.map (rate B)) = true) (hi : i < xs.length)
    (hf : coverX B (xs.map (rate B)) s = true)
    (hs : ∀ y ∈ s, y.1 < 140 ∧ ∀ x ∈ y.2, x.1 < 108 ∧ x.2.length ≤ 10) :
    Bound B M (10+i+j) (sliceMass s * (52^10 * 1024^i * 1024^j))
      (sumAt (ys.map (rate B)) j (column (bands B (xs.map (rate B)) s) i))
      (sliceVal M xs ys i j s) := by
  simp only [coverX,List.all_eq_true] at hf
  unfold sliceMass sumAt column bands sliceVal
  simp only [List.map_map,Function.comp_def]
  induction s with
  | nil => simpa using (Bound.const (B:=B) (M:=M) 0).weaken (Nat.zero_le (10+i+j)) le_rfl
  | cons p l ih =>
    have hp := hs p List.mem_cons_self
    have hb : bounded (toRate 14 p.1) = true := by
      simp [bounded, toRate]
      constructor <;> apply decide_eq_true <;> omega
    have he := (line_bound B M xs i p.2 hx hp.2).mul
      (Bound.falling ys (toRate 14 p.1) hb hy j)
    rw [rate_coord, mul_assoc (lineMass p.2)] at he
    have hu := project_at ho (hf p List.mem_cons_self) (i:=i) (by simpa using hi)
    simp only [List.map_cons,List.sum_cons,add_mul,hu,Option.getD_some]
    exact he.add (ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))
      (fun a ha => hf a (List.mem_cons_of_mem _ ha)))

theorem direct_nonneg {f : Format} {skip : ℕ} {xs ys : List Rate} {i j : ℕ} {s : Slice}
    (hx : xs.all bounded = true) (hy : ys.all bounded = true)
    (ho : ordered (xs.map (rate f.base)) = true)
    (hp : ordered (ys.map (rate f.base)) = true)
    (hi : i < xs.length) (hj : j < ys.length)
    (hf : coverX f.base (xs.map (rate f.base)) s = true)
    (hs : ∀ y ∈ s, y.1 < 140 ∧ ∀ x ∈ y.2, x.1 < 108 ∧ x.2.length ≤ 10)
    (hd : 10+i+j < f.stride) (ht : 0 < f.height)
    (hh : 2*(sliceMass s * (52^10 * 1024^i * 1024^j)) < f.base)
    (hc : check (ys.map (rate f.base)) (mask f.base f.count) skip
      (column (bands f.base (xs.map (rate f.base)) s) i) = true)
    (hjx : skip / 2^j % 2 ≠ 1) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ sliceVal M xs ys i j s := by
  have hb := slice_bound f.base M xs ys i j s hx hy ho hi hf hs
  exact check_nonneg (f:=f) hp hc hjx (i:=j) (by simpa using hj)
    ((hb f.stride).to_expansion hd ht)
    (fun k => mul_nonneg (pow_nonneg hM _) (pow_nonneg (by exact le_rfl) _)) hh

end RefinedBMV.Phase7H.Newton.Sweep
