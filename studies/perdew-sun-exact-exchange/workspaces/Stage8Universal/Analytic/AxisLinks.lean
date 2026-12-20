import Stage8Universal.Analytic.AxisConversion
import Stage8Universal.Analytic.Decode

namespace Stage8Universal.D128.Basis.AxisCheck
open Stage8Universal.Core Contraction Bernstein
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem column_eq {n : ℕ} {f : Table} {vs : PackedRows} (inv : Bool) (p : ℕ)
    (hl : vs.length = n) (ht : every (taylorOK f vs) n = true) :
    convertColumn inv vs (ws[p]?.getD (0,0)) =
      vec n (fun k => orient inv (project ws f) k p) := by
  simp only [convertColumn,convert_eq,Nat.zero_add]
  apply List.ext_getElem (by simp [vec,hl])
  intro i hi _
  simp only [List.length_mapIdx,hl] at hi
  have hh := every_of_lt ht hi
  simp only [taylorOK,Bool.and_eq_true,beq_iff_eq] at hh
  simp only [List.getElem_mapIdx,vec,List.getElem_map,List.getElem_range]
  rw [List.getElem?_eq_getElem (by omega)] at hh
  rw [Option.some.inj hh.2]
  rfl

def encoded (rev : Bool) (n : ℕ) (a : Table) :=
  (List.range 61).map fun p => if rev then right n p a else left n p a

theorem link_sound {n : ℕ} {f : Table} {vs : PackedRows} {rs : List Row} {rev inv : Bool}
    (h : link n rev inv f vs ws rs = true) :
    rs = encoded rev n (orient inv (project ws f)) ∧
    (∀ k < n, ∀ i < 61, |f k i| ≤ 2^97) ∧
    (∀ k < n, ∀ i < 61, |orient inv (project ws f) k i| ≤ 2^59) := by
  simp only [link,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨hl,hr⟩,ht⟩,hc⟩ := h
  have col (p : ℕ) (hp : p < 61) := every_of_lt hc hp
  simp only [columnOK, Bool.and_eq_true, beq_iff_eq, column_eq inv _ hl ht] at col
  refine ⟨?_,?_,?_⟩
  · apply List.ext_getElem (by simp [encoded,hr])
    intro i hi _
    have hh := (col i (by omega)).2
    rw [List.getElem?_eq_getElem hi] at hh
    simp only [Option.some.inj hh,encoded,List.getElem_map,List.getElem_range]
    cases rev <;> rfl
  · intro k hk i hi
    have hh := every_of_lt ht hk
    rw [taylorOK,Bool.and_eq_true] at hh
    exact_mod_cast bounded_le hh.1 hi
  · intro k hk i hi
    have hm : orient inv (project ws f) k i ∈ vec n (fun k => orient inv (project ws f) k i) :=
      List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩
    have hh := List.all_eq_true.mp (col i hi).1 _ hm
    rw [← Int.natCast_natAbs]
    exact_mod_cast (of_decide_eq_true hh : (orient inv (project ws f) k i).natAbs ≤ 2^59)

theorem intermediate_bound {b : Table} {j : ℕ} (he : yrow j = back 258 b)
    (hb : ∀ k < 258, ∀ i < 61, |b k i| ≤ 2^59)
    (h : intermediateOK (yrow j) = true) :
    ∀ k < 130, ∀ p < 61, |intermediate b k p| ≤ 2^58 := by
  intro k hk p hp
  have hv : positive (yrow j) = true := offset_at offsets_ok.2.2.1 j
  have hm := offsets_ok.1
  rw [packedC_eq] at hm
  rw [he] at hv
  rw [intermediateOK, he, packedC_eq] at h
  have u := List.all_eq_true.mp h (right 258 p b) (List.mem_map.mpr ⟨p,List.mem_range.mpr hp,rfl⟩)
  have v := List.all_eq_true.mp u (source k) (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩)
  have eq := pre_one (b := b) hp hk hb (row_pos (f := source) hm hk)
    (row_pos (f := fun i => right 258 i b) hv hp)
  simp only [decide_eq_true_eq] at v
  dsimp only at eq
  rw [← eq, abs_le]
  omega

end Stage8Universal.D128.Basis.AxisCheck
