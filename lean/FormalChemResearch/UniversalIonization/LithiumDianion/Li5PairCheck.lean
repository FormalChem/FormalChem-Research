module

public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5Coordinate
public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5FarPair
public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5Box

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.LithiumDianion

structure PairCertificate where
  intercept : ℚ
  left : ℚ
  right : ℚ
  cut : ℚ
  lowerDistance : ℚ
  upperCloseDistance : ℚ

def checkPairCertificate (l₁ u₁ l₂ u₂ g B : ℚ) (p : PairCertificate) : Bool :=
  let a := (l₁+u₁)/2
  let b := (l₂+u₂)/2
  let gap := max (u₁-l₂) (u₂-l₁)
  let dl := p.lowerDistance
  let du := p.upperCloseDistance
  decide (0 ≤ l₁ ∧ 0 ≤ l₂ ∧ 0 < a ∧ 0 < b ∧ -1 ≤ p.cut ∧ p.cut ≤ 1 ∧
    0 < dl ∧ dl^2 ≤ a^2+b^2-2*a*b*p.cut) &&
  checkFarCorners a b l₁ u₁ l₂ u₂ g B p.intercept p.left p.right dl (a+b) &&
  decide (p.cut = 1 ∨ (0 < du ∧ gap^2+2*u₁*u₂*(1-p.cut) ≤ du^2 ∧
    p.intercept + max (p.left*l₁) (p.left*u₁) + max (p.right*l₂) (p.right*u₂) ≤
      (l₁^2+l₂^2+5/2)/du + minQuad (-3*B) g B p.cut 1))

private theorem max_slope (m l r u : ℝ) (hl : l ≤ r) (hu : r ≤ u) :
    m*r ≤ max (m*l) (m*u) := by
  rcases le_total 0 m with h|h
  · exact (mul_le_mul_of_nonneg_left hu h).trans (le_max_right ..)
  · exact (mul_le_mul_of_nonpos_left hl h).trans (le_max_left ..)

theorem checkPairCertificate_sound (l₁ u₁ l₂ u₂ g B : ℚ) (p : PairCertificate)
    (r s D t : ℝ) (h₁ : (l₁:ℝ) ≤ r ∧ r ≤ u₁) (h₂ : (l₂:ℝ) ≤ s ∧ s ≤ u₂)
    (ht : -1 ≤ t ∧ t ≤ 1) (hD : 0 < D) (dist : D^2 = r^2+s^2-2*r*s*t)
    (ok : checkPairCertificate l₁ u₁ l₂ u₂ g B p = true) :
    p.intercept+p.left*r+p.right*s ≤ (r^2+s^2+5/2)/D+g*t-3*B*t^2+B := by
  simp only [checkPairCertificate, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hl₁,hl₂,ha,hb,hcutl,hcutu,hdl,hlo⟩,far⟩,close⟩ := ok
  let a := (l₁+u₁)/2
  let b := (l₂+u₂)/2
  have ha' : 0 < (a:ℝ) := Rat.cast_pos.mpr ha
  have hb' : 0 < (b:ℝ) := Rat.cast_pos.mpr hb
  have hd' : 0 < (p.lowerDistance:ℝ) := Rat.cast_pos.mpr hdl
  by_cases h : t ≤ (p.cut:ℝ)
  · let H := Real.sqrt ((a:ℝ)^2+(b:ℝ)^2-2*a*b*t)
    have Hlo : (p.lowerDistance:ℝ)^2 ≤ (a:ℝ)^2+(b:ℝ)^2-2*a*b*t := by
      have aux : p.lowerDistance^2 ≤ a^2+b^2-2*a*b*p.cut := hlo
      exact (by exact_mod_cast aux : (p.lowerDistance:ℝ)^2 ≤ (a:ℝ)^2+(b:ℝ)^2-2*a*b*p.cut) |>.trans
        (by nlinarith only [mul_nonneg (mul_nonneg ha'.le hb'.le) (sub_nonneg.mpr h)])
    have Hsq := Real.sq_sqrt ((sq_nonneg _).trans Hlo)
    have Hpos : 0 < H := Real.sqrt_pos.mpr ((sq_pos_of_pos hd').trans_le Hlo)
    have hl : (p.lowerDistance:ℝ) ≤ H := by
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) Hpos.le
      exact Hlo.trans_eq Hsq.symm
    have hu : H ≤ ((a+b:ℚ):ℝ) := by
      push_cast
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
      dsimp only [H]; rw [Hsq]
      nlinarith only [mul_nonneg (mul_nonneg ha'.le hb'.le) (show 0 ≤ t+1 by linarith only [ht.1])]
    apply li5_far_pair_sound a b l₁ u₁ l₂ u₂ g B _ _ _ _ _ r s D t H h₁ h₂ Hpos hD ⟨hl,hu⟩ _ dist far
    apply (eq_div_iff (show 2*(a:ℝ)*b ≠ 0 by positivity)).mpr
    dsimp only [H]; rw [Hsq]; ring
  · rcases close with hc | ⟨hdu,hd2,hmin⟩
    · exact False.elim (h (by rw [hc, Rat.cast_one]; exact ht.2))
    have hc : (p.cut:ℝ) ≤ t := le_of_not_ge h
    have hdu' : 0 < (p.upperCloseDistance:ℝ) := Rat.cast_pos.mpr hdu
    let gap := max (u₁-l₂) (u₂-l₁)
    have hu₁ : 0 ≤ (u₁:ℝ) := ((Rat.cast_nonneg.mpr hl₁).trans h₁.1).trans h₁.2
    have hu₂ : 0 ≤ (u₂:ℝ) := ((Rat.cast_nonneg.mpr hl₂).trans h₂.1).trans h₂.2
    have hgap : |r-s| ≤ (gap:ℝ) := by
      dsimp [gap]; push_cast
      exact abs_le.mpr ⟨by linarith only [le_max_right ((u₁:ℝ)-l₂) ((u₂:ℝ)-l₁),h₁.1,h₂.2],
                         by linarith only [le_max_left ((u₁:ℝ)-l₂) ((u₂:ℝ)-l₁),h₂.1,h₁.2]⟩
    have hs₁ : 0 ≤ r := (Rat.cast_nonneg.mpr hl₁).trans h₁.1
    have hs₂ : 0 ≤ s := (Rat.cast_nonneg.mpr hl₂).trans h₂.1
    have hmul : r*s*(1-t) ≤ (u₁:ℝ)*(u₂:ℝ)*(1-(p.cut:ℝ)) := by
      exact mul_le_mul (mul_le_mul h₁.2 h₂.2 hs₂ hu₁) (sub_le_sub_left hc 1)
        (sub_nonneg.mpr ht.2) (mul_nonneg hu₁ hu₂)
    have hg2 := sq_le_sq₀ (abs_nonneg (r-s)) ((abs_nonneg _).trans hgap) |>.mpr hgap
    rw [sq_abs] at hg2
    have hcap : (gap:ℝ)^2+2*(u₁:ℝ)*u₂*(1-(p.cut:ℝ)) ≤ (p.upperCloseDistance:ℝ)^2 := by
      exact_mod_cast hd2
    have hdist : D ≤ p.upperCloseDistance := by
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) hdu'.le
      nlinarith only [dist,hg2,hmul,hcap]
    have hr2 := (sq_le_sq₀ (Rat.cast_nonneg.mpr hl₁) hs₁).mpr h₁.1
    have hs2 := (sq_le_sq₀ (Rat.cast_nonneg.mpr hl₂) hs₂).mpr h₂.1
    have hrep : (((l₁:ℝ)^2+l₂^2+5/2)/p.upperCloseDistance) ≤ (r^2+s^2+5/2)/D :=
      (div_le_div_of_nonneg_right (by linarith only [hr2,hs2]) hdu'.le).trans
        (div_le_div_of_nonneg_left (by positivity) hD hdist)
    have angular := minQuad_le (-3*B) g B p.cut 1 t hc (by simpa using ht.2)
    have lhs := (Rat.cast_le (K := ℝ)).mpr hmin
    push_cast at lhs angular
    linarith only [lhs,angular,hrep,max_slope p.left _ _ _ h₁.1 h₁.2,
      max_slope p.right _ _ _ h₂.1 h₂.2]

end AtomicIonization.LithiumDianion
