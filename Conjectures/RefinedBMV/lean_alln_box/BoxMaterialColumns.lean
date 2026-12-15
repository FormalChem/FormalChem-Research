import BoxRoundColumns
import BoxJetInputRows

namespace RefinedBMV.AllNCubic.Interior
open Finset

def boxColumnPack (b : ℤ) (xs : Array ℤ) : ℤ :=
  xs.foldr (fun v z => v+b*z) 0

private theorem read_list (b : ℤ) (hb : 0<b) (xs : List ℤ)
    (h : ∀ v ∈ xs, 0≤v ∧ v<b) (i : ℕ) (hi : i<xs.length) :
    ((xs.foldr (fun v z => v+b*z) 0 / b^i)%b)=xs[i]?.getD 0 := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    have ha := h a (by simp)
    have ht : ∀ v ∈ t, 0≤v ∧ v<b := fun v hv => h v (by simp [hv])
    have H : (a::t).foldr (fun v z => v+b*z) 0 = a+t.foldr (fun v z => v+b*z) 0*b := by
      rw [List.foldr_cons,mul_comm b]
    rw [H]
    cases i with
    | zero => simp [Int.emod_eq_of_lt ha.1 ha.2]
    | succ i =>
      rw [pow_succ',←Int.ediv_ediv_of_nonneg hb.le,Int.add_mul_ediv_right _ _ hb.ne',
        Int.ediv_eq_zero_of_lt ha.1 ha.2,zero_add]
      simpa only [List.getElem?_cons_succ] using ih ht i (by simpa using hi)

theorem box_material_column (c : BoxSeedLayout) (raw : ℤ) (xs : Array ℤ)
    (hs : c.degree+1≤c.sourceStride) (hn : c.qCap+1≤xs.size)
    (h : ∀ v ∈ xs.toList, 0≤v ∧ v< (2:ℤ)^(c.sourceWidth*c.sourceStride))
    (hc : raw+boxLaneBias c.sourceWidth (c.sourceStride*(c.qCap+1)) =
      boxColumnPack ((2:ℤ)^(c.sourceWidth*c.sourceStride)) xs)
    (l : ℕ) (hl : l<c.qCap+1) :
    c.sourceColumn raw l = (xs[l]?.getD 0) % ((2:ℤ)^(c.sourceWidth*(c.degree+1))) := by
  let b := (2:ℤ)^(c.sourceWidth*c.sourceStride)
  have hd : (2:ℤ)^(c.sourceWidth*(c.degree+1)) ∣ b :=
    pow_dvd_pow _ (Nat.mul_le_mul_left _ hs)
  have hb : 0<b := by dsimp [b]; positivity
  have hr := read_list b hb xs.toList h l (by simpa using (hl.trans_le hn))
  simp only [Array.foldr_toList,Array.getElem?_toList] at hr
  simp only [BoxSeedLayout.sourceColumn,hc,Nat.shiftLeft_eq,one_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [←Nat.mul_assoc,pow_mul (2:ℤ) (c.sourceWidth*c.sourceStride) l,←Int.emod_emod_of_dvd _ hd]
  exact congrArg (fun z : ℤ => z % ((2:ℤ)^(c.sourceWidth*(c.degree+1)))) hr

def BoxSeedLayout.materialRound (c : BoxSeedLayout) (col : ℤ) (k : ℕ) (m : Bool) (l : ℕ) :=
  boxHorner ((1 <<< c.jetWidth:ℕ):ℤ) (c.degree+1) fun j =>
    let z := (col / ((1 <<< (c.sourceWidth*j):ℕ):ℤ))%c.sourceBase - c.sourceBase/2
    c.round (if m then (-1)^j*z else z) k l j

def BoxSeedLayout.materialNorm (c : BoxSeedLayout) (col : ℤ) (k : ℕ) (δ : BoxScalarTable) (l : ℕ) :=
  (∑ j ∈ range (c.degree+1), |c.round (((col/((1 <<< (c.sourceWidth*j):ℕ):ℤ))%c.sourceBase)-c.sourceBase/2) k l j|) +
    (c.degree+1:ℕ)*δ k l

theorem box_material_round (c : BoxSeedLayout) (raw : ℤ) (k : ℕ) (m : Bool) (col : ℕ → ℤ)
    (hc : ∀ l, l<c.qCap+1 → c.sourceColumn raw l=col l) :
    c.roundedWord raw k m = boxHorner (((1 <<< c.jetWidth:ℕ):ℤ)^c.jetStride) (c.qCap+1)
      (fun l => c.materialRound (col l) k m l) := by
  rw [box_round_as_columns]
  apply box_horner_congr
  intro l hl
  unfold BoxSeedLayout.roundColumn
  rw [hc l hl]
  rfl

theorem box_material_norm (c : BoxSeedLayout) (raw : ℤ) (k w : ℕ) (δ : BoxScalarTable) (col : ℕ → ℤ)
    (hc : ∀ l, l<c.qCap+1 → c.sourceColumn raw l=col l) :
    c.normWord raw k w δ = boxHorner ((1 <<< w:ℕ):ℤ) (c.qCap+1)
      (fun l => c.materialNorm (col l) k δ l) := by
  rw [box_norm_as_columns]
  apply box_horner_congr
  intro l hl
  unfold BoxSeedLayout.normColumn
  rw [hc l hl]
  rfl

end RefinedBMV.AllNCubic.Interior
