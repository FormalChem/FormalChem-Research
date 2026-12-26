module

public import FormalChemResearch.PerdewSunFx.Sub120.Signal
public import FormalChemResearch.PerdewSunFx.Sub120.SampleIndex

public section
namespace FormalChemResearch.PerdewSunFx.Sub120

open Samples Set
set_option maxHeartbeats 1500000

@[expose] def ordinate (ws : List ℕ) (i : ℕ) : Modes → Option ℤ
  | [] => some 0
  | (k,z) :: ms =>
    match query ws (k*i), ordinate ws i ms with
    | some v, some b => some (z * (if 0 ≤ z then upper v else lower v : ℕ) + b)
    | _, _ => none

theorem ordinate_sound {ws : List ℕ} (hs : ∀ w ∈ ws, Bounded w) (i : ℕ) (ms : Modes)
    {b : ℤ} (hb : ordinate ws i ms = some b) :
    10^9 * signal ms (grid i) ≤ (b:ℝ) := by
  induction ms generalizing b with
  | nil =>
    simp [ordinate] at hb
    simp [signal,total,← hb]
  | cons p ps ih =>
    obtain ⟨k,z⟩ := p
    rw [ordinate] at hb
    split at hb
    · rename_i v d hv hd
      have hu := query_sound hs hv
      have hj := ih hd
      cases hb
      have e : (↑(k*i:ℕ):ℝ) / 131072 = k * grid i := by rw [grid,Nat.cast_mul,mul_div_assoc]
      rw [e] at hu
      simp only [signal,total,List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul,
        Int.cast_natCast,mul_add] at hj ⊢
      refine add_le_add ?_ hj
      split
      · rename_i hz
        have hh := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by norm_num)).mp hu.2)
          (show (0:ℝ) ≤ z by exact_mod_cast hz)
        linarith only [hh]
      · rename_i hz
        have hh := mul_le_mul_of_nonpos_left ((div_le_iff₀ (by norm_num)).mp hu.1)
          (show (z:ℝ) ≤ 0 by exact_mod_cast le_of_not_ge hz)
        linarith only [hh]
    · contradiction

@[expose] def edgeOK (i h k c : ℕ) (z a : ℤ) : Bool :=
  16 * (131072:ℤ) * scaleAt i * (131072*z - 2^33*10^9*k) + (c:ℤ)*h^2*10^9 ≤
    a * (16*131072^2*2^33*scaleAt i:ℤ)

@[expose] def chordOK (ws : List ℕ) (i h : ℕ) (ms : Modes) (l r : ℤ) : Bool :=
  match ordinate ws i ms, ordinate ws (i+h) ms with
  | some p, some q => edgeOK i h i (costAt i ms) p l &&
      edgeOK i h (i+h) (costAt i ms) q r
  | _, _ => false

private theorem edge_bound {i h k c : ℕ} {z a : ℤ} {s : ℝ}
    (hz : 10^9 * s ≤ z) (ha : edgeOK i h k c z a = true) :
    10^9 * ((s + (c:ℝ)/scaleAt i * (h/131072:ℝ)^2/16) / 2^33 - grid k) ≤ a := by
  have hi := scale_pos i
  have hr : 16 * (131072:ℝ) * scaleAt i * (131072*z - 2^33*10^9*k) +
      (c:ℝ)*h^2*10^9 ≤ a * (16*131072^2*2^33*scaleAt i:ℝ) := by
    exact_mod_cast of_decide_eq_true ha
  unfold grid
  field_simp
  linarith only [hr, mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℝ) (scaleAt i))]

theorem secant_sound {ws : List ℕ} (hs : ∀ w ∈ ws, Bounded w)
    {i h : ℕ} {ms : Modes} {l r : ℤ} (ok : chordOK ws i h ms l r = true)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    let x := blend t (grid i) (grid (i+h))
    10^9 * (signal ms x / 2^33 - x) ≤ blend t l r := by
  rw [chordOK] at ok
  split at ok
  · rename_i p q hp hq
    rw [Bool.and_eq_true] at ok
    have hl := edge_bound (ordinate_sound hs i ms hp) ok.1
    have hr := edge_bound (ordinate_sound hs (i+h) ms hq) ok.2
    have hi := signal_chord i h ms ht
    dsimp only
    unfold blend at hi ⊢
    linarith only [hi,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hr ht.1]
  · contradiction

end FormalChemResearch.PerdewSunFx.Sub120
