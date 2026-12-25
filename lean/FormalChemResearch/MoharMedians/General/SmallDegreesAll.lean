module

public import FormalChemResearch.MoharMedians.D4.Main
public import FormalChemResearch.MoharMedians.General.UpperAndSquare
public import FormalChemResearch.MoharMedians.General.Pilot6
public import FormalChemResearch.MoharMedians.General.Pilot7
public import FormalChemResearch.MoharMedians.General.SmallDegrees.D3
public import FormalChemResearch.MoharMedians.General.SmallDegrees.D8
public import FormalChemResearch.MoharMedians.General.SmallDegrees.D9
public import FormalChemResearch.MoharMedians.General.SmallDegrees.D11
public import FormalChemResearch.MoharMedians.General.SmallDegrees.D12
public import FormalChemResearch.MoharMedians.General.SmallDegrees.D13
public import FormalChemResearch.MoharMedians.General.SmallDegrees.D14
public import FormalChemResearch.MoharMedians.General.SmallDegrees.D15
public import FormalChemResearch.MoharMedians.General.SmallDegrees.D16
public import FormalChemResearch.MoharMedians.General.SmallDegrees.D18
public import FormalChemResearch.MoharMedians.General.SmallDegrees.D19
public import FormalChemResearch.MoharMedians.General.SmallDegrees.D20
public import FormalChemResearch.MoharMedians.General.SmallDegrees.D21
public import FormalChemResearch.MoharMedians.General.SmallDegrees.D22
public import FormalChemResearch.MoharMedians.General.SmallDegrees.D23
public import FormalChemResearch.MoharMedians.General.SmallDegrees.D24
public import FormalChemResearch.MoharMedians.General.SmallDegrees.D25
public import FormalChemResearch.MoharMedians.General.SmallDegrees.D27
public import FormalChemResearch.MoharMedians.General.SmallDegrees.D28
public import FormalChemResearch.MoharMedians.General.SmallDegrees.D29
public import FormalChemResearch.MoharMedians.General.SmallDegrees.D30
public import FormalChemResearch.MoharMedians.General.SmallDegrees.D31
public import FormalChemResearch.MoharMedians.General.SmallDegrees.D32
public import FormalChemResearch.MoharMedians.General.SmallDegrees.D33
public import FormalChemResearch.MoharMedians.General.SmallDegrees.D34
public import FormalChemResearch.MoharMedians.General.SmallDegrees.D35
public import FormalChemResearch.MoharMedians.General.SmallDegrees.D36
public import FormalChemResearch.MoharMedians.General.SmallDegrees.D38
public import FormalChemResearch.MoharMedians.General.SmallDegrees.D39

@[expose] public section

namespace FormalChemResearch.MoharMedians

open Classical

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem neg_tail_lt_of_lower_median {t : ℝ}
    (hmedian : t ≤ (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues₀
      ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩) :
    2 * Fintype.card {v : V // (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues v < t} < Fintype.card V := by
  let n := Fintype.card V
  let hA := Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G
  let mid : Fin n := ⟨n / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩
  let reorder : Fin n ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  have index_gt_mid (v : {v : V // hA.eigenvalues v < t}) :
      n / 2 < (reorder.symm v.1).val := by
    refine lt_of_not_ge ?_
    intro h
    have hle : reorder.symm v.1 ≤ mid := h
    have hlt : hA.eigenvalues₀ (reorder.symm v.1) < t := v.2
    exact (not_lt_of_ge (hmedian.trans (hA.eigenvalues₀_antitone hle))) hlt
  let toSuffix (v : {v : V // hA.eigenvalues v < t}) : Fin (n - (n / 2 + 1)) :=
    ⟨(reorder.symm v.1).val - (n / 2 + 1), by
      have hlt := (reorder.symm v.1).isLt
      have hmid := index_gt_mid v
      omega⟩
  have hcount := Fintype.card_le_of_injective toSuffix (fun a b hab => by
    apply Subtype.ext
    apply reorder.symm.injective
    apply Fin.ext
    have ha := index_gt_mid a
    have hb := index_gt_mid b
    have hval := congrArg Fin.val hab
    change (reorder.symm a.1).val - (n / 2 + 1) =
      (reorder.symm b.1).val - (n / 2 + 1) at hval
    omega)
  rw [Fintype.card_fin] at hcount
  change 2 * Fintype.card {v : V // hA.eigenvalues v < t} < n
  have hn : 0 < n := Fintype.card_pos
  omega

theorem smallDegreeBounds_square {k : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ v, G.degree v ≤ k ^ 2 + 1) :
    (2 * Fintype.card {v : V // (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues v <
      -Real.sqrt (((k ^ 2 + 1 : ℕ) : ℝ) - 1)} < Fintype.card V) ∧
    -Real.sqrt (((k ^ 2 + 1 : ℕ) : ℝ) - 1) ≤ (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues₀
      ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩ := by
  have hs : (((k ^ 2 + 1 : ℕ) : ℝ) - 1) = (k : ℝ) ^ 2 := by
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, add_sub_cancel_right]
  rw [hs, Real.sqrt_sq (show 0 ≤ (k : ℝ) by positivity)]
  have hmedian := mohar_lower_bound_perfect_square G hk hdeg
  exact ⟨neg_tail_lt_of_lower_median G hmedian, hmedian⟩

theorem smallDegreeBounds {d : ℕ} (hd3 : 3 ≤ d) (hd40 : d < 40)
    (hdeg : ∀ v, G.degree v ≤ d) :
    (2 * Fintype.card {v : V // (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues v < -Real.sqrt (d - 1)} <
      Fintype.card V) ∧
    -Real.sqrt (d - 1) ≤ (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues₀
      ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩ := by
  interval_cases d
  · exact ⟨mohar_d3_neg_tail_lt G hdeg, mohar_d3_lower_bound G hdeg⟩
  · have hs : ((4 : ℕ) : ℝ) - 1 = 3 := by norm_num
    rw [hs]
    exact ⟨FormalChemResearch.MoharMedians.D4.mohar_d4_neg_tail_lt_general G hdeg,
      FormalChemResearch.MoharMedians.D4.mohar_d4_lower_median_ge_neg_sqrt_three_general G hdeg⟩
  · exact smallDegreeBounds_square G (k := 2) (by decide) hdeg
  · exact ⟨mohar_d6_neg_tail_lt G hdeg, mohar_d6_lower_bound G hdeg⟩
  · exact ⟨mohar_d7_neg_tail_lt G hdeg, mohar_d7_lower_bound G hdeg⟩
  · exact ⟨mohar_d8_neg_tail_lt G hdeg, mohar_d8_lower_bound G hdeg⟩
  · exact ⟨mohar_d9_neg_tail_lt G hdeg, mohar_d9_lower_bound G hdeg⟩
  · exact smallDegreeBounds_square G (k := 3) (by decide) hdeg
  · exact ⟨mohar_d11_neg_tail_lt G hdeg, mohar_d11_lower_bound G hdeg⟩
  · exact ⟨mohar_d12_neg_tail_lt G hdeg, mohar_d12_lower_bound G hdeg⟩
  · exact ⟨mohar_d13_neg_tail_lt G hdeg, mohar_d13_lower_bound G hdeg⟩
  · exact ⟨mohar_d14_neg_tail_lt G hdeg, mohar_d14_lower_bound G hdeg⟩
  · exact ⟨mohar_d15_neg_tail_lt G hdeg, mohar_d15_lower_bound G hdeg⟩
  · exact ⟨mohar_d16_neg_tail_lt G hdeg, mohar_d16_lower_bound G hdeg⟩
  · exact smallDegreeBounds_square G (k := 4) (by decide) hdeg
  · exact ⟨mohar_d18_neg_tail_lt G hdeg, mohar_d18_lower_bound G hdeg⟩
  · exact ⟨mohar_d19_neg_tail_lt G hdeg, mohar_d19_lower_bound G hdeg⟩
  · exact ⟨mohar_d20_neg_tail_lt G hdeg, mohar_d20_lower_bound G hdeg⟩
  · exact ⟨mohar_d21_neg_tail_lt G hdeg, mohar_d21_lower_bound G hdeg⟩
  · exact ⟨mohar_d22_neg_tail_lt G hdeg, mohar_d22_lower_bound G hdeg⟩
  · exact ⟨mohar_d23_neg_tail_lt G hdeg, mohar_d23_lower_bound G hdeg⟩
  · exact ⟨mohar_d24_neg_tail_lt G hdeg, mohar_d24_lower_bound G hdeg⟩
  · exact ⟨mohar_d25_neg_tail_lt G hdeg, mohar_d25_lower_bound G hdeg⟩
  · exact smallDegreeBounds_square G (k := 5) (by decide) hdeg
  · exact ⟨mohar_d27_neg_tail_lt G hdeg, mohar_d27_lower_bound G hdeg⟩
  · exact ⟨mohar_d28_neg_tail_lt G hdeg, mohar_d28_lower_bound G hdeg⟩
  · exact ⟨mohar_d29_neg_tail_lt G hdeg, mohar_d29_lower_bound G hdeg⟩
  · exact ⟨mohar_d30_neg_tail_lt G hdeg, mohar_d30_lower_bound G hdeg⟩
  · exact ⟨mohar_d31_neg_tail_lt G hdeg, mohar_d31_lower_bound G hdeg⟩
  · exact ⟨mohar_d32_neg_tail_lt G hdeg, mohar_d32_lower_bound G hdeg⟩
  · exact ⟨mohar_d33_neg_tail_lt G hdeg, mohar_d33_lower_bound G hdeg⟩
  · exact ⟨mohar_d34_neg_tail_lt G hdeg, mohar_d34_lower_bound G hdeg⟩
  · exact ⟨mohar_d35_neg_tail_lt G hdeg, mohar_d35_lower_bound G hdeg⟩
  · exact ⟨mohar_d36_neg_tail_lt G hdeg, mohar_d36_lower_bound G hdeg⟩
  · exact smallDegreeBounds_square G (k := 6) (by decide) hdeg
  · exact ⟨mohar_d38_neg_tail_lt G hdeg, mohar_d38_lower_bound G hdeg⟩
  · exact ⟨mohar_d39_neg_tail_lt G hdeg, mohar_d39_lower_bound G hdeg⟩

theorem mohar_small_d_neg_tail_lt {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {d : ℕ} (hd3 : 3 ≤ d) (hd40 : d < 40) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d) :
    2 * Fintype.card {v : V // (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues v < -Real.sqrt (d - 1)} <
      Fintype.card V :=
  (smallDegreeBounds G hd3 hd40 hdeg).1

theorem mohar_small_d_lower_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {d : ℕ} (hd3 : 3 ≤ d) (hd40 : d < 40) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d) :
    -Real.sqrt (d - 1) ≤ (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues₀
      ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩ :=
  (smallDegreeBounds G hd3 hd40 hdeg).2

end FormalChemResearch.MoharMedians
