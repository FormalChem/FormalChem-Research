module

public import FormalChemResearch.CoupledCluster.Support.WedgeLowRank
public import FormalChemResearch.CoupledCluster.Support.SupportContraction

@[expose] public section


set_option autoImplicit false
set_option relaxedAutoImplicit false

open Module

namespace FormalChemResearch.CoupledCluster.Trivectors

noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Number of parameters in a Grassmann chart and a projective fibre,
capped by the ambient projective dimension. -/
def projectiveParameters (s : ℕ) : ℕ :=
  min 34 (s * (7 - s) + (s.choose 3 - 1))

theorem three_parameter_counts :
    projectiveParameters 3 = 12 ∧ projectiveParameters 5 = 19 ∧
    projectiveParameters 6 = 25 ∧ projectiveParameters 7 = 34 := by decide

/-- One uniform ambient estimate for the two largest support dimensions. -/
def stratumBound (s : ℕ) := if 6 ≤ s then 34 else projectiveParameters s

theorem max_incidence_bound :
    max (12 + 3 * (21 - 6)) (max (19 + 3 * (21 - 10)) (34 + 3 * (21 - 12))) = 61 ∧
    61 < (62 : ℕ) := by decide

namespace Trivector

variable (ω : Trivector K V)

omit [FiniteDimensional K V] in
theorem reduced_cases {a : Coords K} (ha : Reduced ω a) :
    (a = Coords.simple K ∧ a.supportDim = 3 ∧ a.psi.rank = 6) ∨
    (a = Coords.five K ∧ a.supportDim = 5 ∧ a.psi.rank = 10) ∨
    (6 ≤ a.supportDim ∧ 12 ≤ a.psi.rank) := by
  rcases ha.2 with hb|hp
  · by_cases h : a.d = 0
    · have he : a = Coords.simple K := congrArg₂ Coords.mk hb h
      exact .inl ⟨he, by rw [he]; exact Coords.simple_ranks K⟩
    · obtain ⟨k,hk⟩ := Function.ne_iff.mp h
      exact .inr (.inr ⟨a.tail_nonzero k hk, a.pure_tail_bound k hk⟩)
  · rcases a.pivot_dichotomy hp with he|he
    · exact .inr (.inl ⟨he, by rw [he]; exact Coords.five_ranks K⟩)
    · exact .inr (.inr he)

variable (hd : finrank K V = 7) (hn : ω ≠ 0)

/-- Use the same adapted basis for the contraction and wedge matrices. -/
def coordinates := Classical.choose (exists_reduced ω hd hn)

theorem coordinates_reduced : Reduced ω (coordinates ω hd hn) :=
  (exists_reduced ω hd hn).choose_spec

def supportDim := Coords.supportDim (coordinates ω hd hn)

theorem supportDim_eq_contraction_rank :
    supportDim ω hd hn = finrank K (LinearMap.range ω.curryLeft) :=
  represents_support ω (coordinates_reduced ω hd hn).1 hd

def psi := Coords.psi (coordinates ω hd hn)

theorem support_cases :
    (supportDim ω hd hn = 3 ∧ (psi ω hd hn).rank = 6) ∨
    (supportDim ω hd hn = 5 ∧ (psi ω hd hn).rank = 10) ∨
    (6 ≤ supportDim ω hd hn ∧ 12 ≤ (psi ω hd hn).rank) := by
  rcases reduced_cases ω (coordinates_reduced ω hd hn) with h|h|h
  · exact .inl h.2
  · exact .inr (.inl h.2)
  · exact .inr (.inr h)

theorem no_support_four : supportDim ω hd hn ≠ 4 := by
  have := support_cases ω hd hn
  omega

theorem support_three_normal_form (h : supportDim ω hd hn ≤ 3) :
    Represents ω (Coords.simple K) ∧ (psi ω hd hn).rank = 6 := by
  have hr := coordinates_reduced ω hd hn
  unfold supportDim at h
  rcases reduced_cases ω hr with hc|hc|hc
  · exact ⟨hc.1 ▸ hr.1, hc.2.2⟩
  · omega
  · omega

theorem support_five_normal_form (h : supportDim ω hd hn = 5) :
    Represents ω (Coords.five K) ∧ (psi ω hd hn).rank = 10 := by
  have hr := coordinates_reduced ω hd hn
  unfold supportDim at h
  rcases reduced_cases ω hr with hc|hc|hc
  · omega
  · exact ⟨hc.1 ▸ hr.1, hc.2.2⟩
  · omega

theorem wedge_rank_ge_twelve (h : 6 ≤ supportDim ω hd hn) :
    12 ≤ (psi ω hd hn).rank := by
  have := support_cases ω hd hn
  omega

theorem rank_bound_of_contraction_rank
    (h : 6 ≤ finrank K (LinearMap.range ω.curryLeft)) :
    12 ≤ (psi ω hd hn).rank :=
  wedge_rank_ge_twelve ω hd hn ((supportDim_eq_contraction_rank ω hd hn).symm ▸ h)

theorem wedge_kernel_le_nine (h : 6 ≤ supportDim ω hd hn) :
    finrank K (LinearMap.ker (psi ω hd hn).mulVecLin) ≤ 9 := by
  have h₁ := wedge_rank_ge_twelve ω hd hn h
  have h₂ := (psi ω hd hn).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi] at h₂
  have hc : Fintype.card PairIndex = 21 := by simp [PairIndex, Mixed]
  rw [hc] at h₂
  unfold Matrix.rank at h₁
  omega

end Trivector

open Trivector

theorem z411_all_nonzero_trivectors_ci_margin (ω : Trivector K V)
    (hd : finrank K V = 7) (hn : ω ≠ 0) :
    stratumBound (supportDim ω hd hn) + 3 * (21 - (psi ω hd hn).rank) < 62 := by
  rcases support_cases ω hd hn with ⟨hs,hr⟩ | ⟨hs,hr⟩ | ⟨hs,hr⟩
  · rw [hs, hr]; decide
  · rw [hs, hr]; decide
  · rw [stratumBound, ite_eq_left hs]
    omega

end

end FormalChemResearch.CoupledCluster.Trivectors
