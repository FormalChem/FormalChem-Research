module

public import FormalChemResearch.PerdewSunFx.Surface

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset Real
set_option maxHeartbeats 1800000

/-- Signed shifts of exact dot products. Negative products use Euclidean division. -/
@[expose] def shiftedDot (n s : ℕ) (p q : ℕ → ℤ) : ℤ :=
  (∑ i ∈ range n, p i * q i) / (2:ℤ)^s

theorem shift_bound {a b c s : ℕ} (e : a+b = s+c) (n : ℕ) (p q : ℕ → ℤ) :
    |(∑ i ∈ range n, (p i / (2:ℝ)^a) * (q i / (2:ℝ)^b)) -
      shiftedDot n s p q / (2:ℝ)^c| ≤ 1/2^c := by
  let z := ∑ i ∈ range n, p i*q i
  have h : (∑ i ∈ range n, (p i / (2:ℝ)^a) * (q i / (2:ℝ)^b)) =
      (z:ℝ)/(2^s*2^c) := by
    simp_rw [div_mul_div_comm,← pow_add,e,← sum_div]
    unfold z
    rw [Int.cast_sum]
    simp only [Int.cast_mul]
  have hd : (0:ℤ) < 2^s := by positivity
  have hl := Int.emod_nonneg z hd.ne'
  have hr := Int.emod_lt_of_pos z hd
  rw [Int.emod_def] at hl hr
  have hl' : (0:ℝ) ≤ z - (2:ℝ)^s * (shiftedDot n s p q:ℝ) := by
    unfold shiftedDot
    exact_mod_cast hl
  have hr' : (z:ℝ) - (2:ℝ)^s * (shiftedDot n s p q:ℝ) < 2^s := by
    unfold shiftedDot
    exact_mod_cast hr
  rw [h,div_mul_eq_div_div]
  rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^c)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ (by positivity)]
    linarith only [hl',show (0:ℝ) < 2^s by positivity]
  · rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    linarith only [hr']

@[expose] def pre (b : ℕ → ℕ → ℤ) (j l : ℕ) :=
  shiftedDot 258 66 (rounded j) (fun k => b k l)

@[expose] def surface (a b : ℕ → ℕ → ℤ) (i l : ℕ) :=
  shiftedDot 130 62 (fun j => a j i) (fun j => pre b j l)

@[expose] noncomputable def panelValue (row : ℕ → ℤ) (x : ℝ) :=
  blendRow 60 x (fun i => row i / (2:ℝ)^58)

@[expose] noncomputable def ceilingAt (a b : ℕ → ℕ → ℤ) (x y : ℝ) :=
  blendRow 60 x (fun i => blendRow 60 y (fun l => surface a b i l / (2:ℝ)^44)) + 220/2^44

theorem direct_ceiling {r w x y : ℝ} (hr : r ∈ Set.Ico 0 1)
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1)
    (bounded : ∀ j < 130, ∀ k < 258, |matrix j k| ≤ 10)
    (a b : ℕ → ℕ → ℤ)
    (ha : ∀ (j : ℕ), j < 130 →
      |cos (2*j*arccos r) - panelValue (a j) x| ≤ radialError)
    (hb : ∀ k < 258, |harmonic (k+1) w - panelValue (b k) y| ≤ frequencyError) :
    seriesValue r w ≤ ceilingAt a b x y := by
  apply surface_bound hr hx hy bounded (fun j i => a j i / (2:ℝ)^58)
    (fun k i => b k i / (2:ℝ)^58) (fun j l => pre b j l / (2:ℝ)^48)
    (fun i l => surface a b i l / (2:ℝ)^44) ha hb
  · intro j _ i _
    exact shift_bound (show 56+58 = 66+48 by decide) 258 (rounded j) (fun k => b k i)
  · intro i _ l _
    exact shift_bound (show 58+48 = 62+44 by decide) 130 (fun j => a j i) (fun j => pre b j l)

end FormalChemResearch.PerdewSunFx.D128
