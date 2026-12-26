module

public import FormalChemResearch.CoupledCluster.SD.Representative

@[expose] public section


noncomputable section
open Module

namespace FormalChemResearch.CCSD.Four

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

private def fibre0 : FibreCertificate 0 36 where
  col := #v[fun b => if b = (⟨{0,1},by decide⟩,⟨{0,1},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{0,1},by decide⟩,⟨{0,2},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{0,1},by decide⟩,⟨{0,3},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{0,1},by decide⟩,⟨{1,2},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{0,1},by decide⟩,⟨{1,3},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{0,1},by decide⟩,⟨{2,3},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{0,2},by decide⟩,⟨{0,1},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{0,2},by decide⟩,⟨{0,2},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{0,2},by decide⟩,⟨{0,3},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{0,2},by decide⟩,⟨{1,2},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{0,2},by decide⟩,⟨{1,3},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{0,2},by decide⟩,⟨{2,3},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{0,3},by decide⟩,⟨{0,1},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{0,3},by decide⟩,⟨{0,2},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{0,3},by decide⟩,⟨{0,3},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{0,3},by decide⟩,⟨{1,2},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{0,3},by decide⟩,⟨{1,3},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{0,3},by decide⟩,⟨{2,3},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{1,2},by decide⟩,⟨{0,1},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{1,2},by decide⟩,⟨{0,2},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{1,2},by decide⟩,⟨{0,3},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{1,2},by decide⟩,⟨{1,2},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{1,2},by decide⟩,⟨{1,3},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{1,2},by decide⟩,⟨{2,3},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{1,3},by decide⟩,⟨{0,1},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{1,3},by decide⟩,⟨{0,2},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{1,3},by decide⟩,⟨{0,3},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{1,3},by decide⟩,⟨{1,2},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{1,3},by decide⟩,⟨{1,3},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{1,3},by decide⟩,⟨{2,3},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{2,3},by decide⟩,⟨{0,1},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{2,3},by decide⟩,⟨{0,2},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{2,3},by decide⟩,⟨{0,3},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{2,3},by decide⟩,⟨{1,2},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{2,3},by decide⟩,⟨{1,3},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{2,3},by decide⟩,⟨{2,3},by decide⟩) then 1 else 0].get
  pivot := #v[(⟨{0,1},by decide⟩,⟨{0,1},by decide⟩),
    (⟨{0,1},by decide⟩,⟨{0,2},by decide⟩),
    (⟨{0,1},by decide⟩,⟨{0,3},by decide⟩),
    (⟨{0,1},by decide⟩,⟨{1,2},by decide⟩),
    (⟨{0,1},by decide⟩,⟨{1,3},by decide⟩),
    (⟨{0,1},by decide⟩,⟨{2,3},by decide⟩),
    (⟨{0,2},by decide⟩,⟨{0,1},by decide⟩),
    (⟨{0,2},by decide⟩,⟨{0,2},by decide⟩),
    (⟨{0,2},by decide⟩,⟨{0,3},by decide⟩),
    (⟨{0,2},by decide⟩,⟨{1,2},by decide⟩),
    (⟨{0,2},by decide⟩,⟨{1,3},by decide⟩),
    (⟨{0,2},by decide⟩,⟨{2,3},by decide⟩),
    (⟨{0,3},by decide⟩,⟨{0,1},by decide⟩),
    (⟨{0,3},by decide⟩,⟨{0,2},by decide⟩),
    (⟨{0,3},by decide⟩,⟨{0,3},by decide⟩),
    (⟨{0,3},by decide⟩,⟨{1,2},by decide⟩),
    (⟨{0,3},by decide⟩,⟨{1,3},by decide⟩),
    (⟨{0,3},by decide⟩,⟨{2,3},by decide⟩),
    (⟨{1,2},by decide⟩,⟨{0,1},by decide⟩),
    (⟨{1,2},by decide⟩,⟨{0,2},by decide⟩),
    (⟨{1,2},by decide⟩,⟨{0,3},by decide⟩),
    (⟨{1,2},by decide⟩,⟨{1,2},by decide⟩),
    (⟨{1,2},by decide⟩,⟨{1,3},by decide⟩),
    (⟨{1,2},by decide⟩,⟨{2,3},by decide⟩),
    (⟨{1,3},by decide⟩,⟨{0,1},by decide⟩),
    (⟨{1,3},by decide⟩,⟨{0,2},by decide⟩),
    (⟨{1,3},by decide⟩,⟨{0,3},by decide⟩),
    (⟨{1,3},by decide⟩,⟨{1,2},by decide⟩),
    (⟨{1,3},by decide⟩,⟨{1,3},by decide⟩),
    (⟨{1,3},by decide⟩,⟨{2,3},by decide⟩),
    (⟨{2,3},by decide⟩,⟨{0,1},by decide⟩),
    (⟨{2,3},by decide⟩,⟨{0,2},by decide⟩),
    (⟨{2,3},by decide⟩,⟨{0,3},by decide⟩),
    (⟨{2,3},by decide⟩,⟨{1,2},by decide⟩),
    (⟨{2,3},by decide⟩,⟨{1,3},by decide⟩),
    (⟨{2,3},by decide⟩,⟨{2,3},by decide⟩)].get
  left := #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].get
  right := #v[35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24].get

theorem representative0 (K : Type) [Field K] [CharZero K] :
    finrank K (multiplySingle (diagonalS K 0)).ker = 36 ∧ 12 ≤ HessianRank (diagonalS K 0) := by
  have h := fibre0.sound K (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hu := kernel_bound (diagonalS K 0)
  rw [diag_rank K 0 (by decide)] at hu
  exact ⟨le_antisymm (hu.trans (by decide)) h.1, h.2⟩

end FormalChemResearch.CCSD.Four
