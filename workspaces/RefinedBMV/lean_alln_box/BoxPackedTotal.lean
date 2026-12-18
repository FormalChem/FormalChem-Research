import BoxMaterialColumns
import BoxBlockData
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.ModEq

namespace RefinedBMV.AllNCubic.Interior
open Finset

def BoxSeedLayout.totalFits (c : BoxSeedLayout) (k : ℕ) (limit : ℤ) : Prop :=
  0≤limit ∧ ∀ i : Fin (c.qCap+1),
    c.sourceBase*((2^c.precision*c.betaCap^k*c.qCap^i.val:ℕ):ℤ) <
      limit*(boxSeedDen c.betaCap c.qCap k i.val 0:ℤ)

instance (c : BoxSeedLayout) (k : ℕ) (limit : ℤ) : Decidable (c.totalFits k limit) := by
  unfold BoxSeedLayout.totalFits; infer_instance

private theorem digit_bound (c : BoxSeedLayout) (col : ℤ) (j : ℕ) (m : Bool) :
    |(if m then (-1)^j*boxBlockDigit c.sourceWidth j col else boxBlockDigit c.sourceWidth j col)|≤c.sourceBase := by
  have p : 0<c.sourceBase := by
    unfold BoxSeedLayout.sourceBase
    exact_mod_cast (show 0<(1 <<< c.sourceWidth:ℕ) by simp [Nat.shiftLeft_eq])
  let x := col/((1 <<< (c.sourceWidth*j):ℕ):ℤ)
  have hn := Int.emod_nonneg x p.ne'
  have hl := Int.emod_lt_of_pos x p
  have h : |boxBlockDigit c.sourceWidth j col|≤c.sourceBase := by
    change |x%c.sourceBase-c.sourceBase/2|≤c.sourceBase
    rw [abs_le];constructor <;> omega
  cases m <;> simpa [abs_mul] using h

private theorem entry_bound (c : BoxSeedLayout) (k l j : ℕ) (hl : l≤c.qCap) (x limit : ℤ)
    (hx : |x|≤c.sourceBase) (safe : c.totalFits k limit) : |c.round x k l j|≤limit := by
  let s : ℤ := ((2^c.precision*c.betaCap^k*c.qCap^l:ℕ):ℤ)
  let d : ℤ := (boxSeedDen c.betaCap c.qCap k l j:ℤ)
  have hd : 0<d := by dsimp [d,boxSeedDen];positivity
  have he : (boxSeedDen c.betaCap c.qCap k l 0:ℤ)≤d := by
    dsimp [d,boxSeedDen];simp only [pow_zero,mul_one]
    exact_mod_cast Nat.le_mul_of_pos_right _ (by positivity)
  have upper := (safe.2 ⟨l,by omega⟩).trans_le (mul_le_mul_of_nonneg_left he safe.1)
  change c.sourceBase*s<limit*d at upper
  obtain ⟨lo,hi⟩ := abs_le.mp hx
  have hs : 0≤s := Int.natCast_nonneg _
  have A := mul_le_mul_of_nonneg_right lo hs
  have B := mul_le_mul_of_nonneg_right hi hs
  change |x*s/d|≤limit
  rw [abs_le]
  constructor
  · apply (Int.le_ediv_iff_mul_le hd).2
    rw [neg_mul] at A ⊢;omega
  · exact ((Int.ediv_lt_iff_lt_mul hd).2 (B.trans_lt upper)).le

private theorem horner_congr_mod (m a b : ℤ) (n : ℕ) (f g : ℕ → ℤ)
    (hab : a ≡ b [ZMOD m]) (h : ∀ i<n, f i ≡ g i [ZMOD m]) :
    boxHorner a n f ≡ boxHorner b n g [ZMOD m] := by
  have aux (xs : List ℕ) (hx : ∀ i∈xs, i<n) :
      xs.foldr (fun i t => f i+a*t) 0 ≡ xs.foldr (fun i t => g i+b*t) 0 [ZMOD m] := by
    induction xs with
    | nil => rfl
    | cons i s ih =>
      exact (h i (hx i (by simp))).add (hab.mul (ih fun j hj => hx j (by simp [hj])))
  exact aux (List.range n) (fun _ => List.mem_range.mp)

private theorem horner_one_abs (n : ℕ) (f : ℕ → ℤ) (limit : ℤ) (h : ∀ j<n, |f j|≤limit) :
    |boxHorner 1 n f|≤(n:ℤ)*limit := by
  rw [box_horner_sum]
  simp only [one_pow,mul_one]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _j ∈ range n,limit := sum_le_sum fun j hj => h j (mem_range.mp hj)
    _ = _ := by simp [nsmul_eq_mul]

theorem box_total_from_checked_word (c : BoxSeedLayout) (raw word total limit : ℤ) (k : ℕ) (major : Bool)
    (safe : c.totalFits k limit)
    (room : 2*((c.qCap+1:ℕ):ℤ)*((c.degree+1:ℕ):ℤ)*limit <
      ((1 <<< c.jetWidth:ℕ):ℤ)-2)
    (size : |total|≤((c.qCap+1:ℕ):ℤ)*((c.degree+1:ℕ):ℤ)*limit)
    (signed : c.roundedWord raw k major=word)
    (value : word%(((1 <<< c.jetWidth:ℕ):ℤ)-1)=total%(((1 <<< c.jetWidth:ℕ):ℤ)-1)) :
    ({c with jetWidth:=0}:BoxSeedLayout).roundedWord raw k major=total := by
  let b : ℤ := (1 <<< c.jetWidth:ℕ)
  let f := fun l j => c.round (if major then (-1)^j*boxBlockDigit c.sourceWidth j (c.sourceColumn raw l)
                     else boxBlockDigit c.sourceWidth j (c.sourceColumn raw l)) k l j
  let s := boxHorner 1 (c.qCap+1) fun l => boxHorner 1 (c.degree+1) (f l)
  have target : ({c with jetWidth:=0}:BoxSeedLayout).roundedWord raw k major=s := by
    rw [box_round_as_columns]
    simp only [Nat.shiftLeft_zero,Nat.cast_one,one_pow] <;> rfl
  have hb : b ≡ 1 [ZMOD b-1] := by apply Int.modEq_iff_dvd.2; use -1;ring
  have hp : b^c.jetStride ≡ 1 [ZMOD b-1] := by simpa using hb.pow c.jetStride
  have congruence : c.roundedWord raw k major ≡ s [ZMOD b-1] :=
    horner_congr_mod _ _ _ _ _ _ hp (fun l _ => horner_congr_mod _ _ _ _ _ _ hb (fun _ _ => Int.ModEq.rfl))
  have bound : |s|≤((c.qCap+1:ℕ):ℤ)*(((c.degree+1:ℕ):ℤ)*limit) :=
    horner_one_abs _ _ _ fun l hl => horner_one_abs _ _ _ fun j _ =>
      entry_bound c k l j (Nat.le_of_lt_succ hl) _ limit (digit_bound c _ j major) safe
  rw [signed] at congruence
  have eqmod := (congruence.symm.trans (show word ≡ total [ZMOD b-1] from value)).add_right ((b-1)/2)
  change (s+(b-1)/2)%(b-1)=(total+(b-1)/2)%(b-1) at eqmod
  let r := ((c.qCap+1:ℕ):ℤ)*((c.degree+1:ℕ):ℤ)*limit
  have hr : 2*r<b-2 := by simpa only [r,b,mul_assoc,Nat.cast_ofNat] using room
  change |total|≤r at size
  have hs : |s|≤r := by simpa only [r,mul_assoc] using bound
  rw [abs_le] at hs size
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at eqmod
  rw [target]; omega

end RefinedBMV.AllNCubic.Interior
