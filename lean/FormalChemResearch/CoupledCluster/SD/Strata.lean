module

public import FormalChemResearch.CoupledCluster.SD.StratumLower

@[expose] public section


noncomputable section
open Matrix MvPolynomial

namespace FormalChemResearch.CCSD

open Four FormalChemResearch.CCSD.GL

variable (K : Type) [Field K] {v r : ℕ}

theorem exists_singles3 (hr : r ≤ 3) (hv : r ≤ v) :
    ∃ s : Exc 3 v 1 → K, (singleMatrix s).rank = r := by
  let M : Matrix (Fin 3) (Fin v) K := Matrix.of fun i j =>
    if i.val = j.val ∧ i.val < r then 1 else 0
  let s : Exc 3 v 1 → K := fun a => M ((atoms 3).symm a.1) ((atoms v).symm a.2)
  have he : raw s = M := by
    ext i j
    change M ((atoms 3).symm (atoms 3 i)) ((atoms v).symm (atoms v j)) = _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  refine ⟨s,?_⟩
  rw [← raw_rank,he]
  let a : Fin r → Fin 3 := Fin.castLE hr
  let b : Fin r → Fin v := Fin.castLE hv
  have ha : Function.Injective a := fun i j h => Fin.ext (congrArg (fun z : Fin 3 => z.val) h)
  apply le_antisymm
  · have hs : Function.support M.row ⊆ ↑(Finset.univ.image a) := by
      intro i hi
      by_cases h : i.val < r
      · exact Finset.mem_image.mpr ⟨⟨i.val,h⟩,Finset.mem_univ _,rfl⟩
      · exact (hi (by ext; simp [Matrix.row,M,h])).elim
    have hu := M.rank_le_card_of_support_subset _ hs
    rwa [Finset.card_image_of_injective _ ha,Finset.card_univ,Fintype.card_fin] at hu
  · have he' : M.submatrix a b = 1 := by
      ext i j
      simp [M,Matrix.one_apply,a,b,Fin.ext_iff]
    have hl := M.rank_submatrix_le a b
    rwa [he',Matrix.rank_one,Fintype.card_fin] at hl

variable [CharZero K]

theorem stratum3_nonempty (hr : r ≤ 3) (hv : r ≤ v) :
    (rankStratum K 3 v r).Nonempty := by
  obtain ⟨s,hs⟩ := exists_singles3 K hr hv
  let d := fun b : Exc 3 v 2 => (3:K)⁻¹ * ((2:K)⁻¹ * wedge rfl s s b)
  let x := Sum.elim s d
  refine ⟨x,?_,hs⟩
  rw [mem_iff_exterior]
  intro k hk z
  have hh := Finset.card_le_univ z.1.val
  rw [z.1.property,Fintype.card_fin] at hh
  obtain rfl : k = 3 := by omega
  have hy : eval x ∘ centered K = 0 := by
    funext b
    have e : eval x ∘ S K = s := by funext; simp [x,S]
    rw [Function.comp_apply,centered,map_sub,map_mul,eval_C,dividedSquare,map_mul,eval_C,
      map_wedge,e,D,eval_X]
    exact sub_self _
  rw [ev_inc,hy,Matrix.mulVec_zero]
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem diagonal_nil (r : ℕ) (hr : r ≤ 3) :
    wedge rfl (wedge rfl (diagZ r) (diagZ r)) (wedge rfl (diagZ r) (diagZ r)) top4 = 0 := by
  interval_cases r <;> decide +kernel

theorem stratum4_nonempty (hr : r ≤ 4) : (rankStratum K 4 4 r).Nonempty := by
  by_cases he : r = 4
  · subst r
    exact ⟨point4 K,(full_smooth K).1,S4_rank K⟩
  let s := diagonalS K r
  let a := halfSquare s
  let d := (3:K)⁻¹ • a
  have h3 (z : T) : eval (pt s d) (exterior K 4 4 3 z) = 0 := by
    rw [ev3,show (3:K)⁻¹ • halfSquare s = d from rfl, sub_self,map_zero]
    rfl
  have hq : pairing K a a = 0 := by
    have hi := congrArg (Int.castRingHom K) (diagonal_nil r (by omega))
    rw [map_wedge,map_zero] at hi
    have he' : Int.castRingHom K ∘ wedge rfl (diagZ r) (diagZ r) = wedge rfl s s := by
      funext b
      rw [Function.comp_apply,map_wedge]
      rfl
    rw [he'] at hi
    have hm : pairing K (wedge rfl s s) (wedge rfl s s) = 0 := hi
    change pairing K ((2:K)⁻¹ • wedge rfl s s) ((2:K)⁻¹ • wedge rfl s s) = 0
    rw [map_smul,map_smul,LinearMap.smul_apply,hm,smul_zero,smul_zero]
  refine ⟨pt s d,mem44 _ h3 ?_,diag_rank K r hr⟩
  rw [ev4 _ _ h3]
  change (4:K)⁻¹ * (0 - 2 * pairing K ((3:K)⁻¹ • a) (a - (3:K)⁻¹ • a)) = 0
  simp [map_smul,hq]

variable [IsAlgClosed K]

theorem ccsd_three_stratum_dim (hr : r ≤ 3) (hv : r ≤ v) :
    krullDim (rankStratum K 3 v r) = stratumBound3 v r := by
  obtain ⟨x,hx⟩ := stratum3_nonempty K hr hv
  exact stratum3_dim x hx

theorem ccsd_four_stratum_dim (hr : r ≤ 4) :
    krullDim (rankStratum K 4 4 r) = stratumBound4 r := by
  obtain ⟨x,hx⟩ := stratum4_nonempty K hr
  exact stratum4_dim x hx

theorem ccsd_34_strata :
    List.map (fun i => krullDim (rankStratum K 3 4 i)) (List.range 4) = [18,21,24,26] := by
  rw [← ranks34]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  exact ccsd_three_stratum_dim K (by omega) (by omega)

theorem ccsd_35_strata :
    List.map (fun i => krullDim (rankStratum K 3 5 i)) (List.range 4) = [30,31,33,35] := by
  rw [← ranks35]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  exact ccsd_three_stratum_dim K (by omega) (by omega)

theorem ccsd_44_strata :
    List.map (fun i => krullDim (rankStratum K 4 4 i)) (List.range 5) = [35,33,34,34,35] := by
  rw [← ranks44]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  exact ccsd_four_stratum_dim K (by omega)

theorem ccsd_44_top_strata (hr : r ≤ 4) :
    krullDim (rankStratum K 4 4 r) = 35 ↔ r = 0 ∨ r = 4 := by
  rw [ccsd_four_stratum_dim K hr,top_ranks44 r hr]

end FormalChemResearch.CCSD
