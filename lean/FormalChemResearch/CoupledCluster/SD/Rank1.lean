module

public import FormalChemResearch.CoupledCluster.SD.Representative

@[expose] public section


noncomputable section
open Module

namespace FormalChemResearch.CCSD.Four

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

private def fibre1 : FibreCertificate 1 27 where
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
    fun b => if b = (⟨{1,3},by decide⟩,⟨{0,1},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{1,3},by decide⟩,⟨{0,2},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{1,3},by decide⟩,⟨{0,3},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{2,3},by decide⟩,⟨{0,1},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{2,3},by decide⟩,⟨{0,2},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{2,3},by decide⟩,⟨{0,3},by decide⟩) then 1 else 0].get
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
    (⟨{1,3},by decide⟩,⟨{0,1},by decide⟩),
    (⟨{1,3},by decide⟩,⟨{0,2},by decide⟩),
    (⟨{1,3},by decide⟩,⟨{0,3},by decide⟩),
    (⟨{2,3},by decide⟩,⟨{0,1},by decide⟩),
    (⟨{2,3},by decide⟩,⟨{0,2},by decide⟩),
    (⟨{2,3},by decide⟩,⟨{0,3},by decide⟩)].get
  left := #v[3, 4, 5, 9, 10, 11, 15, 16, 17, 18, 19, 20].get
  right := #v[26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15].get

theorem representative1 (K : Type) [Field K] [CharZero K] :
    finrank K (multiplySingle (diagonalS K 1)).ker = 27 ∧ 12 ≤ HessianRank (diagonalS K 1) := by
  have h := fibre1.sound K (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hu := kernel_bound (diagonalS K 1)
  rw [diag_rank K 1 (by decide)] at hu
  exact ⟨le_antisymm (hu.trans (by decide)) h.1, h.2⟩

end FormalChemResearch.CCSD.Four
