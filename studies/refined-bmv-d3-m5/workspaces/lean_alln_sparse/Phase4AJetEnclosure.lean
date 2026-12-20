import Phase4AJetAxisBounds
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip.Jets
open Finset
noncomputable section

def Jet.approx (j : Jet) (x : ℝ) := ∑ i∈range 33, (j.signed i:ℝ)*x^i

private theorem pad_sum (f : Nat→ℝ) {m n : Nat} (h : m ≤ n) :
    ∑ i∈range n, (if i < m then f i else 0) = ∑ i∈range m, f i := by
  refine (sum_subset (range_mono h) (fun i _ hi => ite_eq_right (fun hm => hi (mem_range.mpr hm)))).symm.trans ?_
  exact sum_congr rfl (fun i hi => ite_eq_left (mem_range.mp hi))

private theorem weighted_error (n : Nat) (a b : Nat→ℝ) (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1)
    (le : ∀ i∈range n,b i ≤ a i) :
    |(∑ i∈range n,(-1:ℝ)^i*a i*x^i)-(∑ i∈range n,(-1:ℝ)^i*b i*x^i)| ≤
      (∑ i∈range n,a i)-(∑ i∈range n,b i) := by
  rw [←sum_sub_distrib,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i hi
  rw [show (-1:ℝ)^i*a i*x^i-(-1)^i*b i*x^i=(-1)^i*(a i-b i)*x^i by ring,
      abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (sub_nonneg.mpr (le i hi)),
      abs_of_nonneg (pow_nonneg hx.1 i)]
  exact mul_le_of_le_one_right (sub_nonneg.mpr (le i hi)) (pow_le_one₀ hx.1 hx.2)

theorem axis_encloses (b : Basis) (j : Jet) (k peak : Nat) (basis : b.valid=true)
    (cert : j.check b k peak=true) (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) :
    |normal peak k*gapMoment k b.degree ((b.rate:ℝ)/3) (x/22) b.step-j.approx x| ≤ (j.error:ℝ) := by
  obtain ⟨pair,final⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨bounds,low⟩ := Bool.and_eq_true_iff.mp pair
  obtain ⟨hp,upper⟩ := of_decide_eq_true bounds
  obtain ⟨error,_⟩ := of_decide_eq_true final
  by_cases hd : b.degree ≤ k
  case neg =>
    have zero (i : Nat) (hi : i < 33) : j.get i=0 := by
      have h := List.all_eq_true.mp low i (List.mem_range.mpr hi)
      simpa [Jet.lowOK,show b.degree+i > k by omega] using h
    have za : j.approx x=0 := by
      unfold Jet.approx
      exact sum_eq_zero (fun i hi => by simp [Jet.signed,zero i (mem_range.mp hi)])
    simp [gapMoment,Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : k < b.degree),za]
  let m := k-b.degree+1
  let n := max m 33
  let a (i : Nat) : ℝ := if i < m then amplitude b k peak i else 0
  let q (i : Nat) : ℝ := if i < 33 then (j.get i:ℝ) else 0
  have le (i : Nat) (_ : i∈range n) : q i ≤ a i := by
    by_cases hi : i < 33
    · have lk := List.all_eq_true.mp low i (List.mem_range.mpr hi)
      by_cases hm : i < m
      · have valid : b.degree+i ≤ k := by dsimp [m] at hm; omega
        simpa only [q,a,ite_eq_left hi,ite_eq_left hm] using low_floor b j k peak i basis hp hi lk valid
      · have too : b.degree+i > k := by dsimp [m] at hm; omega
        have zero : j.get i=0 := by simpa [Jet.lowOK,too] using lk
        simp [q,a,hi,hm,zero]
    · simp only [q,ite_eq_right hi]; unfold a
      split
      · exact amplitude_nonneg ..
      · exact le_rfl
  have aSum : ∑ i∈range n,a i=∑ i∈range m,amplitude b k peak i :=
    pad_sum (amplitude b k peak) (le_max_left ..)
  have qSum : ∑ i∈range n,q i=∑ i∈range 33,(j.get i:ℝ) :=
    pad_sum _ (le_max_right ..)
  have H (f : Nat→ℝ) (m : Nat) (hm : m ≤ n) :
      ∑ i∈range n, (-1:ℝ)^i*(if i < m then f i else 0)*x^i =
      ∑ i∈range m, (-1:ℝ)^i*f i*x^i := by
    rw [← pad_sum (fun i => (-1:ℝ)^i*f i*x^i) hm]
    exact sum_congr rfl (fun i _ => by by_cases h:i < m <;> simp [h])
  have ae : ∑ i∈range n,(-1:ℝ)^i*a i*x^i=normal peak k*gapMoment k b.degree ((b.rate:ℝ)/3) (x/22) b.step :=
    (H _ m (le_max_left ..)).trans (normalized_axis b k peak x).symm
  have qe : ∑ i∈range n,(-1:ℝ)^i*q i*x^i=j.approx x := by
    change (∑ i∈range n,(-1:ℝ)^i*(if i < 33 then (j.get i:ℝ) else 0)*x^i)=_
    rw [H _ 33 (le_max_right ..)]
    simp [Jet.approx,Jet.signed]
  have w := weighted_error n a q x hx le
  rw [ae,qe,aSum,qSum] at w
  have er : (j.mass:ℝ)=j.error+∑ i∈range 33,(j.get i:ℝ) := by
    rw [← List.sum_toFinset _ (List.nodup_range (n:=33)),List.toFinset_range] at error
    exact_mod_cast error
  have ma := total_mass b j k peak hp hd upper
  dsimp [m] at w
  linarith

end
end RefinedBMV.AllNCubic.Interior.Phase4AStrip.Jets
