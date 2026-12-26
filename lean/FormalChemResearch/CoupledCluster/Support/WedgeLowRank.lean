module

public import FormalChemResearch.CoupledCluster.Support.WedgeMinors

@[expose] public section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000

open Matrix

namespace FormalChemResearch.CoupledCluster.Trivectors.Coords

noncomputable section

variable (K : Type*) [Field K]

theorem simple_ranks : (simple K).supportDim = 3 ∧ (simple K).psi.rank = 6 := by
  constructor
  · have he : (simple K).tailMatrix = 0 := by
      ext i j
      rcases j with ⟨u,v⟩ | ⟨u,v⟩
      · fin_cases i <;> fin_cases v <;> simp [tailMatrix, simple, Two.skew]
      · simp [tailMatrix, simple]
    simp [supportDim, he]
  · apply le_antisymm _ (simple K).psi_rank_ge_six
    apply le_trans (row_bound _ ww _) (Fintype.card_fin _).le
    rintro (i|⟨i,k⟩|i)
    · exact .inr ⟨i,rfl⟩
    · left
      funext j
      rcases j with j | ⟨u,v⟩ | u
      · rfl
      · change (simple K).cross (i,k) (u,v) = 0
        have hz (a : Fin 3) : ((simple K).b a).dual.skew k v = 0 := by
          fin_cases k <;> fin_cases v <;> simp [simple, Two.dual, Two.skew]
        fin_cases i <;> fin_cases u <;> simp [cross, hz]
      · change (if i = u then (0:K) else 0) = 0
        simp
    · left
      funext j
      rcases j with j | ⟨u,v⟩ | u
      · change ((simple K).b i).dual.coeff j = 0
        fin_cases j <;> simp [simple, Two.dual, Two.coeff]
      · change (if u = i then (0:K) else 0) = 0
        simp
      · rfl

private theorem five_support : (five K).supportDim = 5 := by
  have hlow : 2 ≤ (five K).tailMatrix.rank := by
    let u : Fin 2 → Fin 4 := ![0,1]
    let v : Fin 2 → Mixed ⊕ Fin 4 × Fin 4 := ![.inl (2,0), .inl (2,1)]
    have h : ((five K).tailMatrix.submatrix u v).det ≠ 0 := by
      rw [det_fin_two]
      simp [tailMatrix, u, v, five, Two.skew]
    simpa using minor_bound h
  have hhigh : (five K).tailMatrix.rank ≤ 2 := by
    apply le_trans (row_bound _ ![0,1] _) (Fintype.card_fin _).le
    intro i
    fin_cases i
    · exact .inr ⟨0,rfl⟩
    · exact .inr ⟨1,rfl⟩
    all_goals
      left
      funext j
      rcases j with ⟨u,v⟩ | ⟨u,v⟩
      · fin_cases u <;> fin_cases v <;> simp [Matrix.row, tailMatrix, five, Two.skew]
      · simp [Matrix.row, tailMatrix, five]
  rw [supportDim, le_antisymm hhigh hlow]

private theorem five_upper : (five K).psi.rank ≤ 10 := by
  let f : Fin 6 ⊕ Fin 4 → PairIndex := Sum.elim ww ![uw 0 2, uw 0 3, uw 1 2, uw 1 3]
  apply le_trans (row_bound _ f _) (by simp)
  rintro (i|⟨i,k⟩|i)
  · exact .inr ⟨.inl i,rfl⟩
  · by_cases h : i.val < 2 ∧ 2 ≤ k.val
    · right
      fin_cases i <;> fin_cases k <;> try (exfalso; revert h; decide)
      · exact ⟨.inr 0,rfl⟩
      · exact ⟨.inr 1,rfl⟩
      · exact ⟨.inr 2,rfl⟩
      · exact ⟨.inr 3,rfl⟩
    left
    funext j
    rcases j with j | ⟨u,v⟩ | u
    · rfl
    · change (five K).cross (i,k) (u,v) = 0
      have hz (z : Fin 3) (hc : z.val < 2 ∨ k.val < 2) :
          ((five K).b z).dual.skew k v = 0 := by
        fin_cases z <;> fin_cases k <;> first | (exfalso; revert hc; decide) |
          (fin_cases v <;> simp [five, Two.dual, Two.skew])
      have h0 := hz 0 (.inl (by decide))
      have h1 := hz 1 (.inl (by decide))
      by_cases hi : i.val < 2
      · have h2 := hz 2 (.inr (by omega))
        fin_cases i <;> fin_cases u <;> simp [cross, h0, h1, h2]
      · have hi' : i = 2 := by omega
        subst i
        fin_cases u <;> simp [cross, h0, h1]
    · change (if i = u then (0:K) else 0) = 0
      simp
  · by_cases h : i = 2
    · subst i
      right
      refine ⟨.inl 5, ?_⟩
      funext j
      rcases j with j | ⟨u,v⟩ | u
      · change ((five K).b 2).dual.coeff j = (1 : Matrix (Fin 6) (Fin 6) K) 5 j
        fin_cases j <;> simp [five, Two.dual, Two.coeff, Matrix.one_apply]
      · change (if u = 2 then (0:K) else 0) = 0
        simp
      · change 0 = ((five K).b u).coeff 5
        fin_cases u <;> rfl
    · left
      funext j
      rcases j with j | ⟨u,v⟩ | u
      · change ((five K).b i).dual.coeff j = 0
        fin_cases i <;> first | contradiction | (fin_cases j <;> simp [five, Two.dual, Two.coeff])
      · change (if u = i then (0:K) else 0) = 0
        simp
      · rfl

theorem five_ranks : (five K).supportDim = 5 ∧ (five K).psi.rank = 10 := by
  refine ⟨five_support K, le_antisymm (five_upper K) ?_⟩
  apply (five K).cross_bound 0 ![2,3] ![(1,2),(1,3)]
  rw [det_fin_two]
  simp [cross, five, Two.skew, Two.dual]

end

end FormalChemResearch.CoupledCluster.Trivectors.Coords
