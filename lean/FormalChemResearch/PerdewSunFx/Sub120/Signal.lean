module

public import FormalChemResearch.PerdewSunFx.Sub120.Chord
public import FormalChemResearch.PerdewSunFx.Sub120.Wedge

public section
namespace FormalChemResearch.PerdewSunFx.Sub120

open Set
set_option maxHeartbeats 1000000

@[expose] noncomputable def grid (i : ℕ) : ℝ := i/131072

@[expose] def scaleAt (i : ℕ) := if i = 0 then 1 else i^2

@[expose] def bend (i k : ℕ) :=
  if i = 0 then k^2 else min (k^2*i^2) (262144*(k*i+131072))

@[expose] def costAt (i : ℕ) (ms : Modes) :=
  (ms.map (fun m => m.2.natAbs * bend i m.1)).sum

theorem scale_pos (i : ℕ) : 0 < scaleAt i := by
  unfold scaleAt
  split <;> first | decide | positivity

theorem mode_chord (i h k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    |Si (k*blend t (grid i) (grid (i+h))) -
      blend t (Si (k*grid i)) (Si (k*grid (i+h)))| ≤
      (bend i k:ℝ) / scaleAt i * (h/131072:ℝ)^2/16 := by
  have hp : 0 ≤ (k:ℝ)*grid i := by unfold grid; positivity
  have hh : (k:ℝ)*grid i ≤ k*grid (i+h) := by unfold grid; gcongr; omega
  have e := Si_chord hp hh ht
  rw [show (k:ℝ)*blend t (grid i) (grid (i+h)) =
      blend t (k*grid i) (k*grid (i+h)) by unfold blend; ring]
  by_cases hi : i = 0
  · refine e.1.trans_eq ?_
    simp [bend,scaleAt,hi,grid]
    ring
  simp only [bend,scaleAt,hi,↓reduceIte,Nat.cast_min,Nat.cast_pow,Nat.cast_mul,Nat.cast_add,
    Nat.cast_ofNat]
  rcases le_total ((k:ℝ)^2*i^2) (262144*(k*(i:ℝ)+131072)) with l|l
  · rw [min_eq_left l]
    refine e.1.trans_eq ?_
    unfold grid
    push_cast
    field_simp
    ring
  · have hk : k ≠ 0 := by intro he; norm_num [he] at l
    rw [min_eq_right l]
    refine (e.2 (by unfold grid; positivity)).trans_eq ?_
    unfold grid
    push_cast
    field_simp
    ring

theorem signal_chord (i h : ℕ) (ms : Modes) {t : ℝ} (ht : t ∈ Icc 0 1) :
    signal ms (blend t (grid i) (grid (i+h))) ≤
      blend t (signal ms (grid i)) (signal ms (grid (i+h))) +
      (costAt i ms:ℝ) / scaleAt i * (h/131072:ℝ)^2/16 := by
  induction ms with
  | nil => simp [signal,total,blend,costAt]
  | cons m ms ih =>
    have he := mul_le_mul_of_nonneg_left (mode_chord i h m.1 ht) (abs_nonneg (m.2:ℝ))
    rw [← abs_mul] at he
    have hh := (le_abs_self _).trans he
    simp only [signal,total,blend,costAt,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,
      Nat.cast_natAbs,Int.cast_abs] at ih hh ⊢
    simp only [div_eq_mul_inv] at ih hh ⊢
    linarith only [ih,hh]

end FormalChemResearch.PerdewSunFx.Sub120
