module

public import FormalChemResearch.CoupledCluster.Boundary.Mixed
public import FormalChemResearch.CoupledCluster.Classification

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster.Fibre
open CCSD

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def BaseEquations (x : Base) :=
  ∀ w, CCSD.wedge rfl (old x) (old x) (missing 4 w) = 0

theorem base_of_half (x : Base)
    (h : ∀ w, ∑ j, summand (old x) (missing 4 w) (col 4 j) = 0) : BaseEquations x :=
  fun w => by rw [half_columns, h, mul_zero]

theorem base0 : BaseEquations Witness0.x := by
  apply base_of_half
  decide +kernel

theorem base6 : BaseEquations Witness6.x := by
  apply base_of_half
  decide +kernel

variable (K : Type) [Field K] [CharZero K]

theorem fibre_iff (x : Base) (hx : BaseEquations x) (y : Fin 60 → K) :
    state x y ∈ singlesOff K 5 6 ∩ ccsdZeroLocus K 5 6 ↔
      y ∈ ((z511FiberMatrix x).map (Int.castRingHom K)).mulVecLin.ker := by
  rw [ccsd_singles_off_eq_ccd, LinearMap.mem_ker]
  constructor
  · intro h
    funext i
    have hz : CCSD.wedge rfl (splitD x y) (splitD x y) (mixed i) = 0 := h.2 (mixed i)
    rw [mixed_row] at hz
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by norm_num))).resolve_left
      (pow_ne_zero _ (by norm_num))
  · intro h
    refine ⟨fun a => rfl, ?_⟩
    intro z
    change CCSD.wedge rfl (splitD x y) (splitD x y) z = 0
    obtain ⟨⟨i,w⟩,rfl⟩ := missing_surjective z
    change CCSD.wedge rfl (splitD x y) (splitD x y) (missing i w) = 0
    by_cases hi : i = 4
    · rw [hi, old_row, hx, Int.cast_zero]
    · let j : Fin 60 := ⟨15*i.val+w.val, by omega⟩
      have he : mixed j = missing i w := by
        have hh : rowHole j = i := Fin.ext (by simp only [rowHole, j]; omega)
        have hv : rowPair j = w := Fin.ext (by simp only [rowPair, j]; omega)
        rw [mixed, hh, hv]
      rw [← he, mixed_row]
      have hh : ((z511FiberMatrix x).map (Int.castRingHom K)).mulVec y j = 0 := congrFun h j
      rw [hh, mul_zero, mul_zero]

theorem z511_singles_off_fibres [IsAlgClosed K] :
    ¬ IsCompleteIntersection (ccsdZeroLocus K 5 6) ∧
    ∀ (x : Base) (r : ℕ), (x = Witness0.x ∧ r = 4) ∨ (x = Witness6.x ∧ r = 6) →
      ∃ V : Submodule K (Fin 60 → K), Module.finrank K V = r ∧
        ∀ y, state x y ∈ singlesOff K 5 6 ∩ ccsdZeroLocus K 5 6 ↔ y ∈ V := by
  obtain ⟨hn,⟨_,h₀⟩,_,h₆⟩ := z511_ccsd_fibre_obstruction K
  refine ⟨hn, ?_⟩
  rintro x r (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨_, h₀, fibre_iff K _ base0⟩
  · exact ⟨_, h₆, fibre_iff K _ base6⟩

end FormalChemResearch.CoupledCluster.Fibre
