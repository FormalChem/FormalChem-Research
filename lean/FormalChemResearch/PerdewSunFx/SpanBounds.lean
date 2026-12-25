module

public import FormalChemResearch.PerdewSunFx.BoxCodes

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Minorant Partition
set_option maxHeartbeats 1400000

@[expose] def lowerTest (p x y : ℕ) :=
  x < y || (x == y && panels.all (fun s => (unpack p).l != s.right))

@[expose] def fits (p : ℕ) (inv : Bool) (l h u v : ℕ) :=
  if inv then
    lowerTest p ((unpack p).l * 2^80) (l*u*10^9) && h*v*10^9 ≤ (unpack p).r * 2^80
  else
    lowerTest p ((unpack p).l * v) (l*10^9) &&
      (h*10^9 ≤ (unpack p).r * u || lastKnot ≤ (unpack p).r)

@[expose] def inverse (w : ℕ) : Bool := 25 ≤ address w % 50

@[expose] def origin (w : ℕ) : Cell :=
  let i := (radial[address w/50%24]?).getD (0,0)
  let j := (angle[address w%25]?).getD (0,0)
  ⟨i.1,i.2,j.1,j.2⟩

@[expose] def atProfile (w : ℕ) := follow 32 (address w / 1200) (origin w)

@[expose] def profileCheck (w : ℕ) : Bool :=
  match atProfile w with
  | none => false
  | some b =>
    b.r ≤ 2^40 && b.t ≤ 2^40 &&
    fits (header (first w)) (inverse w) (2^40+b.r) (2^40+b.t) b.u b.v &&
    fits (header (second w)) (inverse w) (2^40-b.t) (2^40-b.r) b.u b.v

private theorem left_test {p x y : ℕ} (hl : lowerTest p x y = true) {t : ℝ}
    (h₁ : x ≤ y → (unpack p).l ≤ t*10^9)
    (h₂ : x < y → (unpack p).l < t*10^9) (hr : t*10^9 ≤ (unpack p).r) :
    inSpan p t := by
  simp only [lowerTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hl
  rcases hl with h|⟨e,h⟩
  · exact ⟨h₁ h.le,hr,.inl (h₂ h)⟩
  exact ⟨h₁ e.le,hr,.inr fun s hs => bne_iff_ne.mp (List.all_eq_true.mp h s hs)⟩

theorem fits_sound {p l h u v : ℕ} {inv : Bool} (ok : fits p inv l h u v = true)
    {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t)
    (hl : l ≤ a*2^40) (hh : a*2^40 ≤ h) (hu : u ≤ t*2^40) (hv : t*2^40 ≤ v) :
    a / (if inv then t⁻¹ else t) ≤ Reciprocal.node lastKnot →
    inSpan p (a / if inv then t⁻¹ else t) := by
  intro hcap
  cases inv
  · simp only [fits,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok hcap ⊢
    have e := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) (unpack p).l)
    refine left_test ok.1 ?_ ?_ ?_
    · intro h
      have he : ((unpack p).l:ℝ)*v ≤ l*(10:ℝ)^9 := by exact_mod_cast h
      rw [div_mul_eq_mul_div,le_div_iff₀ ht]
      linarith only [he,hl,e]
    · intro h
      have he : ((unpack p).l:ℝ)*v < l*(10:ℝ)^9 := by exact_mod_cast h
      rw [div_mul_eq_mul_div,lt_div_iff₀ ht]
      linarith only [he,hl,e]
    · rcases ok.2 with hbound|hbound
      case inr =>
        rw [Reciprocal.node] at hcap
        exact ((le_div_iff₀ (by norm_num : (0:ℝ)<10^9)).mp hcap).trans (by exact_mod_cast hbound)
      have he : (h:ℝ)*10^9 ≤ (unpack p).r*(u:ℝ) := by exact_mod_cast hbound
      rw [div_mul_eq_mul_div,div_le_iff₀ ht]
      linarith only [he,hh,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (unpack p).r)]
  · simp only [fits,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq,div_inv_eq_mul] at ok ⊢
    have e := mul_le_mul hl hu (Nat.cast_nonneg _) (by positivity)
    refine left_test ok.1 ?_ ?_ ?_
    · intro h
      have he : ((unpack p).l:ℝ)*2^80 ≤ (l:ℝ)*u*10^9 := by exact_mod_cast h
      linarith only [he,e]
    · intro h
      have he : ((unpack p).l:ℝ)*2^80 < (l:ℝ)*u*10^9 := by exact_mod_cast h
      linarith only [he,e]
    · have he : (h:ℝ)*v*10^9 ≤ (unpack p).r*(2:ℝ)^80 := by exact_mod_cast ok.2
      linarith only [he,mul_le_mul hh hv (by positivity) (Nat.cast_nonneg _)]

end FormalChemResearch.PerdewSunFx.D128
