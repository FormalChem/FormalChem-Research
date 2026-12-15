import BoxKernelData
import BoxPacked

namespace RefinedBMV.AllNCubic.Interior
open Finset Polynomial
noncomputable section

/-- Place one epsilon polynomial in each q lane. -/
def boxPackQ (stride lmax : ℕ) (row : ℕ → Polynomial ℤ) : Polynomial ℤ :=
  ∑ i ∈ range (lmax+1), row i * X^(stride*i)

theorem box_pack_q_coeff (stride lmax l j : ℕ) (hl : l ≤ lmax) (hj : j < stride)
    (row : ℕ → Polynomial ℤ) (hd : ∀ i ≤ lmax, (row i).natDegree < stride) :
    (boxPackQ stride lmax row).coeff (stride*l+j) = (row l).coeff j := by
  rw [boxPackQ,finsetSum_coeff,sum_eq_single l]
  · simpa [Nat.add_comm] using coeff_mul_X_pow (row l) (stride*l) j
  · intro i hi hil
    rw [coeff_mul_X_pow']
    rcases lt_or_gt_of_ne hil with h | h
    · have h₁ : stride*i+stride ≤ stride*l := by
        simpa [Nat.mul_succ] using Nat.mul_le_mul_left stride (Nat.succ_le_of_lt h)
      have h₂ : stride*i ≤ stride*l+j := by omega
      rw [if_pos h₂]
      apply coeff_eq_zero_of_natDegree_lt
      have := hd i (by simpa using hi)
      omega
    · have h₁ : stride*l+stride ≤ stride*i := by
        simpa [Nat.mul_succ] using Nat.mul_le_mul_left stride (Nat.succ_le_of_lt h)
      simp [show ¬stride*i ≤ stride*l+j by omega]
  · simp [hl]

def boxIntPrefix (d : ℕ) (z : ℕ → ℤ) : Polynomial ℤ :=
  ∑ j ∈ range (d+1), C (z j)*X^j

theorem box_int_prefix_coeff (d : ℕ) (z : ℕ → ℤ) (j : ℕ) :
    (boxIntPrefix d z).coeff j = if j ≤ d then z j else 0 := by
  simp [boxIntPrefix,finsetSum_coeff,coeff_C_mul_X_pow,Finset.sum_ite_eq,Nat.lt_succ_iff]

private theorem prefix_deg (d : ℕ) (z : ℕ → ℤ) : (boxIntPrefix d z).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp [box_int_prefix_coeff,not_le.mpr hj]

def BoxAtom.intPlane (a : BoxAtom) (kb lb k d l : ℕ) : Polynomial ℤ :=
  let b := boxIntPrefix d (boxAxisInt a.betaThirds kb k a.betaDegree a.betaStep)
  let q := boxIntPrefix d (boxAxisInt a.qThirds lb l a.qDegree a.qStep)
  C a.weight * ((b*q) * X^a.epsDegree)

theorem box_int_plane_degree (a : BoxAtom) (kb lb k d l : ℕ) :
    (a.intPlane kb lb k d l).natDegree ≤ 2*d+a.epsDegree := by
  apply (natDegree_C_mul_le ..).trans
  apply (natDegree_mul_le ..).trans
  rw [natDegree_X_pow]
  apply Nat.add_le_add_right
  have hn := Nat.add_le_add (prefix_deg d (boxAxisInt a.betaThirds kb k a.betaDegree a.betaStep))
    (prefix_deg d (boxAxisInt a.qThirds lb l a.qDegree a.qStep))
  exact (natDegree_mul_le ..).trans (by simpa [two_mul] using hn)

theorem box_int_plane_coeff (a : BoxAtom) (kb lb k d l j : ℕ) (hj : j ≤ d) :
    (a.intPlane kb lb k d l).coeff j = a.raw kb lb k l j := by
  simp only [BoxAtom.intPlane,coeff_C_mul,coeff_mul_X_pow',BoxAtom.raw]
  by_cases hw : a.epsDegree ≤ j
  · simp only [hw,ite_true,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    congr 1; apply sum_congr rfl; intro i hi
    have hu := mem_range.mp hi
    simp [box_int_prefix_coeff,show i ≤ d by omega,show j-a.epsDegree-i ≤ d by omega]
  · simp [hw]

theorem box_raw_packed_coeff (s : List BoxAtom) (stride kb lb k d l j : ℕ) (hl : l ≤ lb) (hj : j ≤ d)
    (hr : d < stride) (hd : ∀ a ∈ s, 2*d+a.epsDegree < stride) :
    ((s.map (fun a => boxPackQ stride lb (a.intPlane kb lb k d))).sum).coeff (stride*l+j)
      = boxRaw s kb lb k l j := by
  induction s with
  | nil => simp [boxRaw]
  | cons a t ih =>
    simp only [List.map_cons,List.sum_cons,coeff_add,boxRaw] at ih ⊢
    rw [box_pack_q_coeff stride lb l j hl (hj.trans_lt hr) _ (fun i _ =>
      (box_int_plane_degree a kb lb k d i).trans_lt (hd a (by simp))),box_int_plane_coeff _ _ _ _ _ _ _ hj]
    rw [ih (fun b hb => hd b (by simp [hb]))]

end
end RefinedBMV.AllNCubic.Interior
