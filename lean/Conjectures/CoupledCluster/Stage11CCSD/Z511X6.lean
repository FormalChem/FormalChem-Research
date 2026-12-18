import Conjectures.CoupledCluster.Stage11CCSD.Minor
import Conjectures.CoupledCluster.Stage11CCSD.Fiber

namespace W4_CoupledCluster.Stage11CCSD

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def X6 : Fin 90 → ℤ :=
  #v[0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0].get

namespace X6

private def pivot : Equiv.Perm (Fin 54) where
  toFun := #v[23, 1, 24, 53, 5, 32, 28, 46, 31, 43, 38, 39, 10, 8, 50, 12, 2, 18, 4, 41, 7, 13, 11, 9, 0, 52, 14, 6, 19, 45, 20, 30, 26, 49, 34, 16, 35, 3, 22, 40, 29, 36, 37, 15, 44, 21, 51, 25, 42, 33, 47, 27, 48, 17].get
  invFun := #v[24, 1, 16, 37, 18, 4, 27, 20, 13, 23, 12, 22, 15, 21, 26, 43, 35, 53, 17, 28, 30, 45, 38, 0, 2, 47, 32, 51, 6, 40, 31, 8, 5, 49, 34, 36, 41, 42, 10, 11, 39, 19, 48, 9, 44, 29, 7, 50, 52, 33, 14, 46, 25, 3].get
  left_inv := by intro i; revert i; decide +kernel
  right_inv := by intro i; revert i; decide +kernel

private def halves : Fin 54 ≃ (Fin 27 ⊕ Fin 27) where
  toFun := #v[Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2, Sum.inr 2, Sum.inl 3, Sum.inr 3, Sum.inl 4, Sum.inr 4, Sum.inl 5, Sum.inr 5, Sum.inl 6, Sum.inr 6, Sum.inl 7, Sum.inr 7, Sum.inl 8, Sum.inr 8, Sum.inl 9, Sum.inr 9, Sum.inl 10, Sum.inr 10, Sum.inl 11, Sum.inr 11, Sum.inl 12, Sum.inr 12, Sum.inl 13, Sum.inr 13, Sum.inl 14, Sum.inr 14, Sum.inl 15, Sum.inr 15, Sum.inl 16, Sum.inr 16, Sum.inl 17, Sum.inr 17, Sum.inl 18, Sum.inr 18, Sum.inl 19, Sum.inr 19, Sum.inl 20, Sum.inr 20, Sum.inl 21, Sum.inr 21, Sum.inl 22, Sum.inr 22, Sum.inl 23, Sum.inr 23, Sum.inl 24, Sum.inr 24, Sum.inl 25, Sum.inr 25, Sum.inl 26, Sum.inr 26].get
  invFun := Sum.elim #v[0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52].get #v[1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53].get
  left_inv := by intro i; revert i; decide +kernel
  right_inv := by rintro (i | i) <;> revert i <;> decide +kernel

def cert : MinorCertificate 60 54 27 where
  rows := #v[0, 1, 2, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]
  order := pivot
  split := halves
  lower := #v[[(0, 1)],
    [(1, 1)],
    [(2, 1)],
    [(3, 1)],
    [(4, 1)],
    [(5, 1)],
    [(6, 1)],
    [(7, 1)],
    [(8, 1)],
    [(9, 1)],
    [(10, 1)],
    [(11, 1)],
    [(12, 1)],
    [(10, 1), (13, 1)],
    [(14, 1)],
    [(15, 1)],
    [(6, 1), (16, 1)],
    [(17, 1)],
    [(18, 1)],
    [(19, 1)],
    [(20, 1)],
    [(21, 1)],
    [(22, 1)],
    [(23, 1)],
    [(24, 1)],
    [(23, 1), (25, 1)],
    [(26, 1)],
    [(27, 1)],
    [(28, 1)],
    [(29, 1)],
    [(18, -1), (30, 1)],
    [(21, -1), (29, -1), (31, 1)],
    [(29, 1), (32, 1)],
    [(33, 1)],
    [(14, -1), (18, 1), (34, 1)],
    [(32, 1), (35, 1)],
    [(34, -1), (36, 1)],
    [(8, 1), (27, 1), (37, 1)],
    [(25, -1), (38, 1)],
    [(39, 1)],
    [(12, -1), (39, -1), (40, 1)],
    [(23, -1), (38, -1), (41, 1)],
    [(42, 1)],
    [(40, 1), (43, 1)],
    [(44, 1)],
    [(41, -1), (42, -1), (45, 1)],
    [(25, -1), (42, 1), (46, 1)],
    [(44, 1), (47, 1)],
    [(4, 1), (36, 1), (48, 1)],
    [(16, 1), (20, 1), (30, 1), (49, 1)],
    [(17, -1), (48, -1), (50, 1)],
    [(51, 1)],
    [(27, 1), (50, 1), (52, 1)],
    [(48, 1), (53, 1)]]

private def matrixRows : Fin 60 → SparseRow 60 :=
  #v[[(28, -1), (57, -1), (58, 1)],
    [(29, -1)],
    [(23, 1), (52, 1), (53, -1)],
    [(26, 1), (51, -1)],
    [(21, -1), (25, -1), (51, 1)],
    [(43, 1)],
    [(19, -1), (41, -1), (48, -1), (49, 1)],
    [(47, 1)],
    [(17, 1), (39, 1), (47, -1)],
    [(38, 1)],
    [(19, -1)],
    [(18, 1), (36, -1)],
    [(45, -1)],
    [(15, -1), (35, 1), (45, 1)],
    [(16, -1)],
    [(13, 1)],
    [(14, 1), (42, -1), (58, 1)],
    [(8, -1), (40, 1), (56, -1)],
    [(11, -1), (39, -1)],
    [(6, 1), (10, 1), (54, 1)],
    [(42, 1), (43, -1), (57, -1)],
    [(4, 1), (40, -1), (41, 1), (55, 1)],
    [(39, 1), (54, -1)],
    [(2, -1), (39, -1)],
    [(33, -1), (37, 1), (38, -1), (49, 1), (52, -1)],
    [(4, 1), (32, 1), (36, -1), (51, 1)],
    [(3, -1), (36, 1), (47, -1)],
    [(31, -1), (35, 1), (50, -1)],
    [(0, 1), (35, -1), (46, 1)],
    [(1, 1)],
    [(59, 1)],
    [(27, 1), (57, -1)],
    [(25, -1), (55, 1)],
    [(24, 1), (53, -1), (54, -1)],
    [(52, 1)],
    [(13, -1), (27, -1), (28, 1)],
    [(11, 1), (25, 1), (26, -1)],
    [(24, -1), (49, 1)],
    [(9, -1), (24, 1), (48, -1)],
    [(8, -1), (18, 1), (22, -1), (23, 1), (48, -1)],
    [(17, -1), (21, 1), (47, 1)],
    [(6, 1), (21, -1)],
    [(16, 1), (20, -1), (46, -1)],
    [(5, -1), (20, 1)],
    [(45, 1)],
    [(12, 1), (13, -1), (44, -1)],
    [(28, -1), (42, 1)],
    [(7, -1), (8, 1), (26, 1), (40, -1)],
    [(6, 1), (38, 1), (39, 1)],
    [(6, -1), (24, -1), (37, -1)],
    [(27, 1)],
    [(3, 1), (4, -1), (25, -1)],
    [(2, -1), (24, 1), (34, -1)],
    [(2, 1), (33, 1)],
    [(19, -1), (22, 1), (33, 1)],
    [(21, -1), (32, -1)],
    [(17, 1)],
    [(0, 1), (20, 1), (31, 1)],
    [(0, -1), (16, -1)],
    [(30, -1)]].get

private def nullVectors : Matrix (Fin 60) (Fin 6) ℤ :=
  sparse #v[[],
    [],
    [],
    [(0, 1)],
    [(1, 1)],
    [(5, 1)],
    [],
    [(0, 1), (1, -1)],
    [(2, 1)],
    [(0, -1), (2, 1)],
    [],
    [],
    [(4, 1)],
    [],
    [],
    [(5, -1)],
    [],
    [],
    [(0, 1)],
    [],
    [(5, 1)],
    [],
    [],
    [(3, 1)],
    [(3, 1)],
    [(0, 1), (1, -1)],
    [(0, 1), (1, -1)],
    [],
    [],
    [],
    [],
    [(5, -1)],
    [],
    [],
    [(3, 1)],
    [(5, -1)],
    [(0, 1)],
    [(3, -1)],
    [],
    [],
    [(2, 1)],
    [(0, -1), (2, 1)],
    [],
    [],
    [(4, 1)],
    [],
    [(5, -1)],
    [],
    [(0, 1), (2, -1), (3, 1)],
    [(3, 1)],
    [],
    [(0, 1), (1, -1)],
    [],
    [(3, 1)],
    [],
    [(0, 1), (1, -1)],
    [],
    [],
    [],
    []].get

private def omitted : Fin 6 → Fin 60 := #v[3, 4, 8, 24, 12, 5].get

theorem on_base : X6 ∈ Z410 := by
  change ∀ i, q410 X6 i = 0
  decide +kernel

private theorem entries_eq : ∀ i j, z511FiberMatrix X6 i j = entry (matrixRows i) j := by
  refine @checkAll_sound 60 60 _ (fun _ _ => Int.decEq _ _) ?_
  decide +kernel

theorem determinant : (cert.minor (z511FiberMatrix X6)).det = 1 := by
  apply cert.det_eq_one
  · decide +kernel
  · decide +kernel
  · unfold MinorCertificate.minor
    simp only [Matrix.submatrix_apply, entries_eq]
    apply checkAll_sound
    decide +kernel

theorem rank : ((z511FiberMatrix X6).map (Int.castRingHom ℚ)).rank = 54 := by
  have hu := rank_upper (z511FiberMatrix X6) matrixRows nullVectors omitted entries_eq
    (by apply checkAll_sound; decide +kernel) (by decide +kernel)
  have hl := cert.rank_lower _ determinant
  omega

end X6

theorem z511_corank6_rank_B_ge_54_witness :
    X6 ∈ Z410 ∧ (X6.cert.minor (z511FiberMatrix X6)).det = 1 ∧
    ((z511FiberMatrix X6).map (Int.castRingHom ℚ)).rank = 54 :=
  ⟨X6.on_base, X6.determinant, X6.rank⟩

end W4_CoupledCluster.Stage11CCSD
