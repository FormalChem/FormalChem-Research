import BoxFastSourceData
import BoxFastAxis
import BoxExactTotal

namespace RefinedBMV.AllNCubic.Interior
open Finset
noncomputable section

private theorem sparse_dot_eq (as : List BoxAxisIndex) (f : BoxAxisIndex → ℤ) (q : ℕ → ℤ) :
    boxSparseDot as f q = (as.map fun a => f a * q a.q).sum := by
  rw [← box_grouped_sum_eq as BoxAxisIndex.q f q]
  apply sum_congr rfl; intro j _
  dsimp only
  split <;> simp_all

private theorem qfull (a : BoxQLabel) (b : ℤ) (lb stride d : ℕ) (hd : lb≤d) (hb : b≠0) :
    a.wholeQ lb stride b = a.qJet lb d stride b := by
  apply sum_congr rfl; intro i hi
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  exact congrArg (fun z => z*b^(stride*i)) (box_full_axis_word_eq a.thirds b lb i a.degree a.step d h (h.trans hd) hb)

theorem box_whole_row_sound {s} (S : BoxIndexedSource s) (b : ℤ) (kb lb stride k d : ℕ)
    (hk : k≤kb) (hd : kb≤d) (hl : lb≤d) (hb : b≠0) :
    S.wholeRow b kb lb stride k = boxEvalRaw s b stride kb lb k d := by
  rw [BoxIndexedSource.wholeRow,sparse_dot_eq]
  rw [←box_index_pack_eq s S.terms S.beta S.q S.decodes b stride kb lb k d
    (fun i => (S.beta i).whole kb k b) (fun j => (S.q j).wholeQ lb stride b)
    (fun a _ => box_full_axis_word_eq _ _ _ _ _ _ d hk (hk.trans hd) hb) (fun a _ => qfull _ _ _ _ _ hl hb)]
  rw [boxIndexPack,box_grouped_sum_eq]

private theorem whole_mass (a : BoxQLabel) (ha : 0≤a.thirds) (kb k d : ℕ) (hk : k≤kb) (hd : kb≤d) :
    a.whole kb k (-1) = a.mass kb k d := by
  rw [BoxQLabel.whole,box_full_axis_word_eq _ _ _ _ _ _ d hk (hk.trans hd) (by norm_num)]
  simp only [BoxQLabel.mass,boxAxisMass,boxAxisPack,box_axis_integer_sign a.thirds ha kb k a.degree a.step _ hk]

theorem box_whole_total_sound {s} (S : BoxIndexedSource s) (kb lb d k : ℕ)
    (hk : k≤kb) (hd : kb≤d) (hl : lb≤d) : S.wholeTotal kb lb k = boxTotalRaw s kb lb d k := by
  rw [BoxIndexedSource.wholeTotal,sparse_dot_eq]
  have H (t : List BoxAxisIndex) (hh : ∀ a ∈ t, 0≤(S.beta a.beta).thirds ∧ 0≤(S.q a.q).thirds) :
      (t.map (fun a => (|a.weight| * ∑ i ∈ range (k+1), (S.beta a.beta).whole kb i (-1)) *
          (S.q a.q).wholeNorm lb)).sum =
      ∑ i ∈ range (k+1), boxBoundRaw (t.map (fun a => a.decode S.beta S.q)) kb lb i d := by
    induction t with
    | nil => simp [boxBoundRaw]
    | cons a t ih =>
      have hr := hh a (by simp)
      have hq : (S.q a.q).wholeNorm lb =
          ∑ l ∈ range (lb+1), (S.q a.q).mass lb l d := by
        apply sum_congr rfl; intro l h
        exact whole_mass _ hr.2 _ _ _ (by simpa using h) hl
      simp only [List.map_cons,List.sum_cons,boxBoundRaw,sum_add_distrib] at ih ⊢
      rw [ih (fun v hv => hh v (by simp [hv]))]
      congr 1
      rw [Finset.mul_sum (range (k+1)) _ |a.weight|,sum_mul]
      apply sum_congr rfl; intro i hi
      rw [whole_mass _ hr.1 _ _ _ ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hk) hd,hq]
      rfl
  exact (H S.terms S.rates).trans (by rw [S.decodes]; rfl)

end
end RefinedBMV.AllNCubic.Interior
