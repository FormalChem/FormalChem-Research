module

public import FormalChemResearch.CoupledCluster.SD.Representative

@[expose] public section


noncomputable section
open Module

namespace FormalChemResearch.CCSD.Four

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

private def fibre3 : FibreCertificate 3 20 where
  col := #v[fun b => if b = (⟨{0,1},by decide⟩,⟨{0,2},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{0,1},by decide⟩,⟨{1,2},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{0,1},by decide⟩,⟨{2,3},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{0,2},by decide⟩,⟨{0,1},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{0,1},by decide⟩,⟨{0,1},by decide⟩) then -1 else if b = (⟨{0,2},by decide⟩,⟨{0,2},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{0,2},by decide⟩,⟨{1,2},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{0,2},by decide⟩,⟨{1,3},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{0,1},by decide⟩,⟨{1,3},by decide⟩) then 1 else if b = (⟨{0,2},by decide⟩,⟨{2,3},by decide⟩) then -1 else 0,
    fun b => if b = (⟨{0,3},by decide⟩,⟨{1,2},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{1,2},by decide⟩,⟨{0,1},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{1,2},by decide⟩,⟨{0,2},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{1,2},by decide⟩,⟨{0,3},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{0,1},by decide⟩,⟨{0,1},by decide⟩) then -1 else if b = (⟨{1,2},by decide⟩,⟨{1,2},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{0,2},by decide⟩,⟨{0,3},by decide⟩) then 1 else if b = (⟨{1,2},by decide⟩,⟨{1,3},by decide⟩) then -1 else 0,
    fun b => if b = (⟨{0,1},by decide⟩,⟨{0,3},by decide⟩) then 1 else if b = (⟨{1,2},by decide⟩,⟨{2,3},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{1,3},by decide⟩,⟨{0,2},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{0,3},by decide⟩,⟨{0,2},by decide⟩) then 1 else if b = (⟨{1,3},by decide⟩,⟨{1,2},by decide⟩) then -1 else 0,
    fun b => if b = (⟨{2,3},by decide⟩,⟨{0,1},by decide⟩) then 1 else 0,
    fun b => if b = (⟨{1,3},by decide⟩,⟨{0,1},by decide⟩) then 1 else if b = (⟨{2,3},by decide⟩,⟨{0,2},by decide⟩) then -1 else 0,
    fun b => if b = (⟨{0,3},by decide⟩,⟨{0,1},by decide⟩) then 1 else if b = (⟨{2,3},by decide⟩,⟨{1,2},by decide⟩) then 1 else 0].get
  pivot := #v[(⟨{0,1},by decide⟩,⟨{0,2},by decide⟩),
    (⟨{0,1},by decide⟩,⟨{1,2},by decide⟩),
    (⟨{0,1},by decide⟩,⟨{2,3},by decide⟩),
    (⟨{0,2},by decide⟩,⟨{0,1},by decide⟩),
    (⟨{0,2},by decide⟩,⟨{0,2},by decide⟩),
    (⟨{0,2},by decide⟩,⟨{1,2},by decide⟩),
    (⟨{0,2},by decide⟩,⟨{1,3},by decide⟩),
    (⟨{0,1},by decide⟩,⟨{1,3},by decide⟩),
    (⟨{0,3},by decide⟩,⟨{1,2},by decide⟩),
    (⟨{1,2},by decide⟩,⟨{0,1},by decide⟩),
    (⟨{1,2},by decide⟩,⟨{0,2},by decide⟩),
    (⟨{1,2},by decide⟩,⟨{0,3},by decide⟩),
    (⟨{1,2},by decide⟩,⟨{1,2},by decide⟩),
    (⟨{0,2},by decide⟩,⟨{0,3},by decide⟩),
    (⟨{0,1},by decide⟩,⟨{0,3},by decide⟩),
    (⟨{1,3},by decide⟩,⟨{0,2},by decide⟩),
    (⟨{0,3},by decide⟩,⟨{0,2},by decide⟩),
    (⟨{2,3},by decide⟩,⟨{0,1},by decide⟩),
    (⟨{1,3},by decide⟩,⟨{0,1},by decide⟩),
    (⟨{0,3},by decide⟩,⟨{0,1},by decide⟩)].get
  left := #v[2, 6, 7, 8, 11, 13, 14, 15, 16, 17, 18, 19].get
  right := #v[17, 15, 18, 11, 8, 16, 19, 6, 13, 2, 7, 14].get

theorem representative3 (K : Type) [Field K] [CharZero K] :
    finrank K (multiplySingle (diagonalS K 3)).ker = 20 ∧ 12 ≤ HessianRank (diagonalS K 3) := by
  have h := fibre3.sound K (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hu := kernel_bound (diagonalS K 3)
  rw [diag_rank K 3 (by decide)] at hu
  exact ⟨le_antisymm (hu.trans (by decide)) h.1, h.2⟩

end FormalChemResearch.CCSD.Four
