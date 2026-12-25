module

public import Mathlib
public import Chemlib.Kinetics.ReactionNetworkInstances
public import FormalChem.Dynamics.GlobalAttractor

@[expose] public section
noncomputable section
namespace LowerEndotacticPersistence

open Chemlib.Kinetics MeasureTheory Filter Set

/-- Keep the channel index separate from the complexes, including parallel channels. -/
structure Network (S R : Type*) where
  src : R → S → ℝ
  dst : R → S → ℝ

variable {S R : Type*} [Fintype S] [Fintype R]

def mon (x y : S → ℝ) : ℝ := ∏ i, x i ^ y i

namespace Network
variable (N : Network S R)

def change (e : R) := N.dst e - N.src e

def field (k : R → ℝ) (x : S → ℝ) : S → ℝ :=
  ∑ e, (k e * mon x (N.src e)) • N.change e

def directional (r : S → ℝ) : Prop :=
  ∀ e, r ⬝ᵥ N.change e ≠ 0 →
    (∀ j, r ⬝ᵥ N.change j ≠ 0 → r ⬝ᵥ N.src e ≤ r ⬝ᵥ N.src j) →
    0 < r ⬝ᵥ N.change e

def IsLowerEndotactic := ∀ r : S → ℝ, 0 ≤ r → N.directional r
def IsOrdinaryEndotactic := ∀ r, N.directional r

theorem common_witness {r : S → ℝ} (hr : N.directional r)
    {e : R} (he : r ⬝ᵥ N.change e < 0) :
    ∃ j, 0 < r ⬝ᵥ N.change j ∧ ∀ k, r ⬝ᵥ N.change k < 0 → r ⬝ᵥ N.src j < r ⬝ᵥ N.src k := by
  classical
  let A := Finset.univ.filter fun k => r ⬝ᵥ N.change k ≠ 0
  have mem (k) : k ∈ A ↔ r ⬝ᵥ N.change k ≠ 0 := by simp [A]
  obtain ⟨j,hj,hm⟩ := A.exists_min_image (fun k => r ⬝ᵥ N.src k) ⟨e,(mem e).mpr he.ne⟩
  have low := fun k hk => hm k ((mem k).mpr hk)
  refine ⟨j, hr j ((mem j).mp hj) low, fun k hk => lt_of_not_ge fun h => ?_⟩
  exact hk.not_ge (hr k hk.ne fun i hi => h.trans (low i hi)).le

theorem isDirEndotactic_iff_witness (r : S → ℝ) :
    N.directional r ↔ ∀ e, r ⬝ᵥ N.change e < 0 →
      ∃ j, 0 < r ⬝ᵥ N.change j ∧ r ⬝ᵥ N.src j < r ⬝ᵥ N.src e := by
  constructor
  · intro h e he
    obtain ⟨j,hj,hm⟩ := N.common_witness h he
    exact ⟨j,hj,hm e he⟩
  · intro h e he hm
    rcases he.lt_or_gt with hn | hp
    · obtain ⟨j,hj,hl⟩ := h e hn
      exact (hl.not_ge (hm j hj.ne')).elim
    exact hp

theorem isLowerEndotactic_iff_witness :
    N.IsLowerEndotactic ↔ ∀ r : S → ℝ, 0 ≤ r → ∀ e, r ⬝ᵥ N.change e < 0 →
      ∃ j, 0 < r ⬝ᵥ N.change j ∧ r ⬝ᵥ N.src j < r ⬝ᵥ N.src e := by
  simp only [IsLowerEndotactic, isDirEndotactic_iff_witness]

/-- Coordinatewise local absolute continuity and the equation a.e. -/
structure Solution (k : ℝ → R → ℝ) (x : ℝ → S → ℝ) : Prop where
  pos : ∀ t ≥ 0, IsPos (x t)
  ac : ∀ T ≥ 0, ∀ i, AbsolutelyContinuousOnInterval (fun t => x t i) 0 T
  ode : ∀ᵐ t, 0 < t → HasDerivAt x (N.field (k t) (x t)) t

end Network

def RateBox (a b : ℝ) (k : ℝ → R → ℝ) : Prop :=
  (∀ e, AEMeasurable (fun t => k t e) (volume.restrict (Ici 0))) ∧
  ∀ᵐ t, 0 ≤ t → ∀ e, k t e ∈ Icc a b

variable {C : Type*} [Fintype C] [DecidableEq S] [DecidableEq C] [DecidableEq R]
  (G : ReactionNetwork S C R)

def ofNatNetwork : Network S R where
  src e i := G.complexVec (G.source e) i
  dst e i := G.complexVec (G.target e) i

theorem realMassAction_ofNatNetwork (k : Rates R) (x : S → ℝ) :
    (ofNatNetwork G).field k x = G.massActionVF k x := by
  rw [G.massActionVF_eq_sum]
  simp only [Network.field, mon, ofNatNetwork, Real.rpow_natCast]
  rfl

end LowerEndotacticPersistence
