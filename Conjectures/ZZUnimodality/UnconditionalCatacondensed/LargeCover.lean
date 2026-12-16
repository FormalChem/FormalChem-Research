import Conjectures.ZZUnimodality.UnconditionalCatacondensed.ActivityCover

namespace ZZCatacondensedUnimod.NoValley

structure LargeBox where
  lo : ℚ
  hi : ℚ
  A : ℚ
  x : ℚ

def largeSegment (b : LargeBox) : Segment := ⟨b.lo,b.hi,b.A⟩

/-- The tangent at x to the reciprocal square gives a quadratic minorant.
All constants in the discriminant check are rational. -/
def scalarOK {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (l u A x : K) : Prop :=
  let a := A*(1+u)
  let d := 2*l-a+7*l*(max 0 (max (l-1) (1-u)))^2
  let B := 4*(13/14)*l*(1+l)
  let c := (27/100)*(3/2+u)
  let t := d*B/(x+c)^3
  0 < l ∧ 0 ≤ A ∧ 0 < x ∧ a ≤ 2*l ∧ 0 < d ∧
    d+2*a < t*(3*x+c)-t^2/2

def largeOK (b : LargeBox) : Prop :=
  1 < b.lo ∧ b.lo ≤ b.hi ∧ scalarOK (1/(b.hi-1)) (1/(b.lo-1)) b.A b.x

instance : DecidablePred largeOK := fun b => by unfold largeOK scalarOK; dsimp; infer_instance

def largeTable : List (Zone × List LargeBox) :=
[
  (⟨1/3, 3/5, 1⟩, [
    ⟨4/3, 7/5, 6/5, 4041/1000⟩,
    ⟨7/5, 22/15, 6/5, 31/10⟩,
    ⟨22/15, 3/2, 6/5, 2779/1000⟩,
    ⟨3/2, 23/15, 6/5, 2447/1000⟩,
    ⟨23/15, 47/30, 6/5, 1077/500⟩,
    ⟨47/30, 8/5, 6/5, 1891/1000⟩]),
  (⟨3/5, 39/50, 7/10⟩, [
    ⟨8/5, 649/400, 7/6, 219/125⟩,
    ⟨649/400, 329/200, 280/249, 1617/1000⟩,
    ⟨329/200, 169/100, 140/129, 669/500⟩,
    ⟨169/100, 347/200, 70/69, 1141/1000⟩,
    ⟨347/200, 703/400, 20/21, 11/10⟩,
    ⟨703/400, 89/50, 280/303, 513/500⟩]),
  (⟨39/50, 4/5, 13/20⟩, [
    ⟨89/50, 9/5, 5/6, 1021/1000⟩]),
  (⟨4/5, 13/10, 3/5⟩, [
    ⟨9/5, 293/160, 3/4, 489/500⟩,
    ⟨293/160, 149/80, 96/133, 921/1000⟩,
    ⟨149/80, 303/160, 16/23, 877/1000⟩,
    ⟨303/160, 77/40, 96/143, 211/250⟩,
    ⟨77/40, 313/160, 24/37, 411/500⟩,
    ⟨313/160, 159/80, 32/51, 807/1000⟩,
    ⟨159/80, 41/20, 48/79, 759/1000⟩,
    ⟨41/20, 169/80, 4/7, 751/1000⟩,
    ⟨169/80, 87/40, 48/89, 151/200⟩,
    ⟨87/40, 23/10, 24/47, 711/1000⟩]),
  (⟨13/10, 8/5, 7/10⟩, [
    ⟨23/10, 19/8, 7/13, 727/1000⟩,
    ⟨19/8, 49/20, 28/55, 93/125⟩,
    ⟨49/20, 13/5, 14/29, 89/125⟩]),
  (⟨8/5, 33/20, 9/10⟩, [
    ⟨13/5, 53/20, 9/16, 363/500⟩]),
  (⟨33/20, 7/4, 19/20⟩, [
    ⟨53/20, 27/10, 19/33, 717/1000⟩,
    ⟨27/10, 11/4, 19/34, 723/1000⟩]),
  (⟨7/4, 7/3, 1⟩, [
    ⟨11/4, 271/96, 4/7, 703/1000⟩,
    ⟨271/96, 139/48, 96/175, 709/1000⟩,
    ⟨139/48, 73/24, 48/91, 341/500⟩,
    ⟨73/24, 51/16, 24/49, 137/200⟩,
    ⟨51/16, 10/3, 16/35, 681/1000⟩])]
theorem largeChecked : checked largeSegment largeOK largeTable := by decide +kernel

theorem real_box {b : LargeBox} {s : ℝ} (ok : largeOK b)
    (lo : (b.lo:ℝ) ≤ 1+s) (hi : 1+s ≤ (b.hi:ℝ)) :
    ∃ l u x : ℝ, l ≤ 1/s ∧ 1/s ≤ u ∧ scalarOK l u b.A x := by
  refine ⟨↑(1/(b.hi-1)),↑(1/(b.lo-1)),↑b.x,?_,?_,?_⟩
  · push_cast
    have h : (1:ℝ) < b.lo := by exact_mod_cast ok.1
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · push_cast
    have h : (1:ℝ) < b.lo := by exact_mod_cast ok.1
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · have ha := ok.2.2
    unfold scalarOK at ha ⊢
    dsimp only at ha ⊢
    obtain ⟨a,hA,hx,c,d,e⟩ := ha
    refine ⟨by exact_mod_cast a, by exact_mod_cast hA, by exact_mod_cast hx,
      by exact_mod_cast c, ?_, ?_⟩
    · simpa only [Rat.cast_zero,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,
        Rat.cast_max,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr d
    · simpa only [Rat.cast_zero,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,
        Rat.cast_max,Rat.cast_one,Rat.cast_ofNat,Rat.cast_div] using (Rat.cast_lt (K := ℝ)).mpr e

end ZZCatacondensedUnimod.NoValley
