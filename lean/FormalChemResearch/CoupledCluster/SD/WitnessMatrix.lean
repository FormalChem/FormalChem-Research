module

public import FormalChemResearch.CoupledCluster.SD.WitnessData

@[expose] public section


noncomputable section
open Matrix Module

namespace FormalChemResearch.CCSD.Four

abbrev T := Occ 4 3 × Occ 4 3
abbrev A1 := Occ 4 1 × Occ 4 1

def tangent0 : Matrix T A1 ℤ :=
  Matrix.of fun (z : T) (a : A1) => if h : inside a z then
    (-1 : ℤ)^crossings a (rest a z h (show 3 = 1+2 from rfl)) * D0 (rest a z h rfl)
  else 0

def idx (I : Finset (Fin 4)) : ℕ := if 0 ∈ I then 0 else if 1 ∈ I then 1 else
  if 2 ∈ I then 2 else 3

def inv0 : Matrix A1 T ℤ :=
  Matrix.of fun (a : A1) (z : T) =>
    let i := 4*idx a.1.val + idx a.2.val
    let j := 4*idx z.1.valᶜ + idx z.2.valᶜ
    (#[1, 0, 0, 0, 0, -2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, -2, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 4, 0, 0, 0, 0, -2] : Array ℤ)[i*16+j]!

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem tangent0_unit : tangent0 * inv0 = (6:ℤ) • (1 : Matrix T T ℤ) := by
  ext i j
  rw [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply]
  revert i j
  decide +kernel

variable (F : Type) [Field F] [CharZero F]

theorem tangent0_surjective :
    Function.Surjective (fun u : Singles F => wedge rfl u (Int.castRingHom F ∘ D0)) := by
  let M := tangent0.map (Int.castRingHom F)
  have he : M * inv0.map (Int.castRingHom F) = (6 : F) • (1 : Matrix T T F) := by
    rw [show M = _ from rfl, ← Matrix.map_mul,tangent0_unit]
    ext i j
    rw [Matrix.map_apply,Matrix.smul_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.one_apply]
    split <;> simp
  have hr := Matrix.rank_mul_le_left M (inv0.map (Int.castRingHom F))
  rw [he, Matrix.rank_of_det_ne_zero (by rw [Matrix.det_smul,Matrix.det_one]; norm_num)] at hr
  have hs := Matrix.mulVec_surjective_iff_rank_eq_card.mpr (le_antisymm M.rank_le_card_height hr)
  intro y
  obtain ⟨u,hu⟩ := hs y
  refine ⟨u,?_⟩
  rw [← hu]
  funext z
  change wedge rfl u (Int.castRingHom F ∘ D0) z = _
  rw [wedge,Matrix.mulVec_apply,dotProduct]
  apply Finset.sum_congr rfl
  intro a _
  change _ = Int.castRingHom F (tangent0 z a) * u a
  rw [tangent0,Matrix.of_apply]
  split <;> simp
  ring

theorem S4_rank : (singleMatrix (Int.castRingHom F ∘ S4)).rank = 4 := by
  have h : singleMatrix (Int.castRingHom F ∘ S4) = (3:F) • 1 := by
    ext i j
    simp [singleMatrix, S4, Matrix.one_apply]
  rw [h, rank_of_det_ne_zero (by rw [Matrix.det_smul,Matrix.det_one]; norm_num)]
  simp [Occ,Fintype.card_finset_len]

theorem tangent4_surjective :
    Function.Surjective (multiplySingle (Int.castRingHom F ∘ S4)) := by
  have hu := kernel_bound (Int.castRingHom F ∘ S4)
  rw [S4_rank, show dualBound 4 = 0 by decide] at hu
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  have he := (multiplySingle (Int.castRingHom F ∘ S4)).finrank_range_add_finrank_ker
  rw [finrank_pi,card_exc,show Nat.choose 4 2 = 6 by decide] at he
  rw [finrank_pi,card_exc,show Nat.choose 4 3 = 4 by decide]
  have := kernel_lower (Int.castRingHom F ∘ S4)
  omega

end FormalChemResearch.CCSD.Four
