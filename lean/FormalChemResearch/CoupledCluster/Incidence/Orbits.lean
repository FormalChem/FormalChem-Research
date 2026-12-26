module

public import FormalChemResearch.CoupledCluster.Incidence.Covariance
public import FormalChemResearch.CoupledCluster.Boundary.Evaluation
public import FormalChemResearch.CoupledCluster.Fibre

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster.Ordered.Incidence
open Matrix Certificate

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def orbitEntry (r : ℕ) (i : Fin 40) (j : Fin 60) : ℤ :=
  ∑ a : Fin 4, if a.val < r then
    invSign4 a ⟨3-i.val/10,by omega⟩ (pair4List ⟨j.val/10,by omega⟩).val.1
      (pair4List ⟨j.val/10,by omega⟩).val.2 *
    invSign5 a.castSucc (pair5List ⟨9-i.val%10,by omega⟩).val.1
      (pair5List ⟨9-i.val%10,by omega⟩).val.2 (pair5List ⟨j.val%10,by omega⟩).val.1
      (pair5List ⟨j.val%10,by omega⟩).val.2
    else 0

theorem orbit_cast (r : ℕ) (i : Fin 40) (j : Fin 60) :
    w510Matrix (stdMat45Alpha r) i j = (orbitEntry r i j : ℂ) := by
  simp only [w510Matrix, of_apply, orbitEntry, Int.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a.castSucc]
  · change mat45 (stdMat45Alpha r) a a.castSucc * _ * _ = _
    rw [mat45_stdMat45Alpha, stdMat45, of_apply]
    by_cases ha : a.val < r <;> simp [ha]
  · intro b _ hb
    change mat45 (stdMat45Alpha r) a b * _ * _ = 0
    have h : a.val ≠ b.val := fun e => hb (Fin.ext e.symm)
    simp [mat45_stdMat45Alpha, stdMat45, h]
  · simp

theorem orbit_lower {t : ℕ} (r : ℕ) (rows : Fin t → Fin 40)
    (b : Fin t → Certificate.Row 60)
    (h : ∀ i j, integrate (orbitEntry r (rows i)) (b j) % 10007 = if i = j then 1 else 0) :
    t ≤ (w510Matrix (stdMat45Alpha r)).rank := by
  let W := w510Matrix (stdMat45Alpha r)
  let B := ((sparse b).map (Int.castRingHom ℂ))ᵀ
  let M := Matrix.of fun i j => integrate (orbitEntry r (rows i)) (b j)
  have he : (W * B).submatrix rows id = M.map (Int.castRingHom ℂ) := by
    ext i j
    rw [submatrix_apply, Matrix.mul_apply]
    simp only [W,B,M, Matrix.transpose_apply, Matrix.map_apply,
      sparse, of_apply, id_eq, orbit_cast, Int.coe_castRingHom, ← Certificate.dot,
      Int.cast_sum, Int.cast_mul]
    apply Finset.sum_congr rfl; intro k _; exact mul_comm _ _
  have hle := (W * B).rank_submatrix_le rows id
  rw [he, rank_of_det_ne_zero (mod_det M h), Fintype.card_fin] at hle
  exact hle.trans (rank_mul_le_left _ _)

private def rows1 : Fin 18 → Fin 40 := #v[0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 20, 21, 22, 23, 24, 25].get
private def vectors1 : Fin 18 → Certificate.Row 60 :=
  #v[[(34, 1)],
    [(35, 10006)],
    [(36, 1)],
    [(37, 1)],
    [(38, 10006)],
    [(39, 1)],
    [(44, 10006)],
    [(45, 1)],
    [(46, 10006)],
    [(47, 10006)],
    [(48, 1)],
    [(49, 10006)],
    [(54, 1)],
    [(55, 10006)],
    [(56, 1)],
    [(57, 1)],
    [(58, 10006)],
    [(59, 1)]].get

theorem orbit1 : 18 ≤ (w510Matrix (stdMat45Alpha 1)).rank := by
  apply orbit_lower 1 rows1 vectors1
  apply @Fibre.check _ _ (fun _ _ => Int.decEq _ _)
  decide +kernel


private def rows2 : Fin 27 → Fin 40 := #v[0, 1, 2, 6, 7, 8, 10, 11, 12, 16, 17, 18, 3, 4, 5, 13, 14, 15, 30, 31, 32, 20, 21, 22, 23, 24, 25].get
private def vectors2 : Fin 27 → Certificate.Row 60 :=
  #v[[(11, 1)],
    [(12, 10006)],
    [(13, 1)],
    [(17, 1)],
    [(18, 10006)],
    [(19, 1)],
    [(21, 10006)],
    [(22, 1)],
    [(23, 10006)],
    [(27, 10006)],
    [(28, 1)],
    [(29, 10006)],
    [(37, 1)],
    [(38, 10006)],
    [(39, 1)],
    [(47, 10006)],
    [(48, 1)],
    [(49, 10006)],
    [(51, 1)],
    [(52, 10006)],
    [(53, 1)],
    [(54, 1)],
    [(55, 10006)],
    [(56, 1)],
    [(57, 1)],
    [(58, 10006)],
    [(59, 1)]].get

theorem orbit2 : 27 ≤ (w510Matrix (stdMat45Alpha 2)).rank := by
  apply orbit_lower 2 rows2 vectors2
  apply @Fibre.check _ _ (fun _ _ => Int.decEq _ _)
  decide +kernel


private def rows3 : Fin 34 → Fin 40 := #v[0, 3, 4, 6, 7, 9, 1, 2, 8, 20, 10, 11, 12, 26, 27, 16, 17, 18, 5, 30, 33, 34, 23, 24, 13, 14, 15, 31, 32, 21, 22, 36, 37, 25].get
private def vectors3 : Fin 34 → Certificate.Row 60 :=
  #v[[(0, 1)],
    [(2, 10006)],
    [(3, 1)],
    [(5, 1)],
    [(6, 10006)],
    [(9, 1)],
    [(12, 10006)],
    [(13, 1)],
    [(19, 1)],
    [(20, 10006)],
    [(21, 10006)],
    [(22, 5004), (45, 5004), (57, 5003)],
    [(23, 5003), (46, 5003), (58, 5004)],
    [(25, 10006)],
    [(26, 1)],
    [(27, 10006)],
    [(28, 1)],
    [(29, 10006)],
    [(39, 1)],
    [(40, 1)],
    [(42, 10006)],
    [(43, 1)],
    [(22, 5004), (45, 5003), (57, 5004)],
    [(23, 5003), (46, 5004), (58, 5003)],
    [(47, 10006)],
    [(48, 1)],
    [(49, 10006)],
    [(52, 10006)],
    [(53, 1)],
    [(55, 10006)],
    [(56, 1)],
    [(22, 5003), (45, 5004), (57, 5004)],
    [(23, 5004), (46, 5003), (58, 5003)],
    [(59, 1)]].get

theorem orbit3 : 34 ≤ (w510Matrix (stdMat45Alpha 3)).rank := by
  apply orbit_lower 3 rows3 vectors3
  apply @Fibre.check _ _ (fun _ _ => Int.decEq _ _)
  decide +kernel


private def rows4 : Fin 40 → Fin 40 := #v[0, 13, 3, 4, 16, 6, 7, 19, 9, 21, 11, 1, 2, 26, 28, 18, 8, 20, 10, 23, 12, 27, 17, 29, 31, 33, 35, 36, 25, 15, 5, 30, 34, 24, 14, 39, 32, 22, 37, 38].get
private def vectors4 : Fin 40 → Certificate.Row 60 :=
  #v[[(0, 5004), (11, 5004), (22, 5003)],
    [(1, 10006)],
    [(2, 10006)],
    [(3, 5004), (38, 5003), (49, 5004)],
    [(4, 1)],
    [(5, 1)],
    [(6, 5003), (18, 5003), (29, 5004)],
    [(8, 1)],
    [(9, 1)],
    [(10, 10006)],
    [(0, 5004), (11, 5003), (22, 5004)],
    [(12, 10006)],
    [(13, 5004), (36, 5004), (59, 5004)],
    [(14, 10006)],
    [(16, 1)],
    [(6, 5003), (18, 5004), (29, 5003)],
    [(19, 1)],
    [(20, 10006)],
    [(21, 10006)],
    [(0, 5003), (11, 5004), (22, 5004)],
    [(23, 5003), (46, 5003), (58, 5004)],
    [(26, 1)],
    [(28, 1)],
    [(6, 5004), (18, 5003), (29, 5003)],
    [(30, 1)],
    [(31, 10006)],
    [(33, 1)],
    [(0, 5003), (11, 5003), (22, 5004), (34, 1)],
    [(13, 5003), (36, 5004), (59, 5004)],
    [(3, 5004), (38, 5004), (49, 5003)],
    [(39, 1)],
    [(40, 1)],
    [(43, 1)],
    [(23, 5003), (46, 5004), (58, 5003)],
    [(48, 1)],
    [(3, 5004), (38, 5004), (49, 5004)],
    [(53, 1)],
    [(56, 1)],
    [(23, 5004), (46, 5003), (58, 5003)],
    [(13, 5004), (36, 5003), (59, 5004)]].get

theorem orbit4 : 40 ≤ (w510Matrix (stdMat45Alpha 4)).rank := by
  apply orbit_lower 4 rows4 vectors4
  apply @Fibre.check _ _ (fun _ _ => Int.decEq _ _)
  decide +kernel

def z510OrbitRankLower : Fin 4 → ℕ := ![18,27,34,40]

theorem w510Matrix_std_rank (r : Fin 4) :
    z510OrbitRankLower r ≤ (w510Matrix (stdMat45Alpha (r.val + 1))).rank := by
  fin_cases r
  · exact orbit1
  · exact orbit2
  · exact orbit3
  · exact orbit4

end FormalChemResearch.CoupledCluster.Ordered.Incidence
