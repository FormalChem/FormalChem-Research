import BoxAtomSeries
import BoxAxisInt

namespace RefinedBMV.AllNCubic.Interior
open Finset Polynomial

def boxAxisScale (cap k : ℕ) : ℚ := (cap.factorial:ℚ)*3^k

theorem box_atom_raw_sound (a : BoxAtom) (kb lb k l j : ℕ) (hk : k ≤ kb) (hl : l ≤ lb) :
    (a.raw kb lb k l j:ℚ) =
      (a.powerPoly k l).coeff j * (boxAxisScale kb k * boxAxisScale lb l * 22^j) := by
  rw [box_atom_poly_coeff]
  by_cases h : a.epsDegree ≤ j
  · simp only [BoxAtom.raw,BoxAtom.entry,h,ite_true,Int.cast_mul,Int.cast_sum]
    simp only [mul_sum,sum_mul]
    apply sum_congr rfl
    intro i hi
    let v := j-a.epsDegree-i
    have hv : a.epsDegree+i+v = j := by
      dsimp [v]; have := mem_range.mp hi; omega
    rw [← box_int_axis_sound _ _ _ _ _ _ hk,← box_int_axis_sound _ _ _ _ _ _ hl]
    rw [show (22:ℚ)^j = 22^a.epsDegree*22^i*22^v by rw [← pow_add,← pow_add,hv]]
    dsimp [v,boxAxisScale]
    rw [div_pow,one_pow]
    field_simp <;> ring
  · simp [BoxAtom.raw,BoxAtom.entry,h]

theorem box_raw_sound (s : List BoxAtom) (kb lb k l j : ℕ) (hk : k ≤ kb) (hl : l ≤ lb) :
    (boxRaw s kb lb k l j:ℚ) =
      (boxAtomsPoly s k l).coeff j * (boxAxisScale kb k * boxAxisScale lb l * 22^j) := by
  induction s with
  | nil => simp [boxRaw,boxAtomsPoly]
  | cons a t ih =>
    simp only [boxRaw,List.map_cons,List.sum_cons,Int.cast_add] at ih ⊢
    rw [box_atom_raw_sound a kb lb k l j hk hl,ih]
    simp [boxAtomsPoly,add_mul]

def boxSeedScale (kb lb prec k l : ℕ) : ℚ :=
  2^prec * ((kb:ℚ)/21)^k * ((lb:ℚ)/4)^l

theorem box_scaled_raw_ratio (s : List BoxAtom) (kb lb prec k l j : ℕ)
    (hk : k ≤ kb) (hl : l ≤ lb) :
    (((boxRaw s kb lb k l j * (2^prec * kb^k * lb^l : ℕ):ℤ):ℚ)/(boxSeedDen kb lb k l j:ℚ)) =
      (boxAtomsPoly s k l).coeff j * boxSeedScale kb lb prec k l := by
  let n := boxRaw s kb lb k l j * (2^prec * kb^k * lb^l : ℕ)
  let d := boxSeedDen kb lb k l j
  have hd : 0 < d := by dsimp [d,boxSeedDen]; positivity
  have hd' : (0:ℚ) < d := by exact_mod_cast hd
  change (n:ℚ)/(d:ℚ) = _
  apply (div_eq_iff hd'.ne').2
  dsimp [n,d,boxSeedDen,boxSeedScale,boxAxisScale]
  push_cast
  rw [box_raw_sound _ _ _ _ _ _ hk hl]
  unfold boxAxisScale
  rw [show (63:ℚ)^k = 3^k*21^k by rw [← mul_pow]; norm_num,
      show (12:ℚ)^l = 3^l*4^l by rw [← mul_pow]; norm_num]
  rw [div_pow,div_pow]
  field_simp

theorem box_seed_rounds_down (s : List BoxAtom) (kb lb prec k l j : ℕ)
    (hk : k ≤ kb) (hl : l ≤ lb) :
    let c := (boxAtomsPoly s k l).coeff j * boxSeedScale kb lb prec k l
    (boxSeed s kb lb prec k l j:ℚ) ≤ c ∧ c < (boxSeed s kb lb prec k l j:ℚ)+1 := by
  let n := boxRaw s kb lb k l j * (2^prec * kb^k * lb^l : ℕ)
  let d := boxSeedDen kb lb k l j
  have hd : 0 < d := by dsimp [d,boxSeedDen]; positivity
  have hd' : (0:ℚ) < d := by exact_mod_cast hd
  have h := box_scaled_raw_ratio s kb lb prec k l j hk hl
  change (n:ℚ)/(d:ℚ) = _ at h
  change ((n/(d:ℤ):ℤ):ℚ) ≤ _ ∧ _ < ((n/(d:ℤ):ℤ):ℚ)+1
  rw [← h]
  constructor
  · apply (le_div_iff₀ hd').2
    exact_mod_cast Int.ediv_mul_le n (by exact_mod_cast hd : 0 < (d:ℤ)).ne'
  · apply (div_lt_iff₀ hd').2
    exact_mod_cast Int.lt_ediv_add_one_mul_self (a := n) (by exact_mod_cast hd : (0:ℤ)<d)

end RefinedBMV.AllNCubic.Interior
