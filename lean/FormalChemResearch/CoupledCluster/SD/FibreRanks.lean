module

public import FormalChemResearch.CoupledCluster.SD.Transport
public import FormalChemResearch.CoupledCluster.SD.Rank0
public import FormalChemResearch.CoupledCluster.SD.Rank1
public import FormalChemResearch.CoupledCluster.SD.Rank2
public import FormalChemResearch.CoupledCluster.SD.Rank3
public import FormalChemResearch.CoupledCluster.SD.Rank4

@[expose] public section


noncomputable section
open Module Matrix

namespace FormalChemResearch.CCSD
open Four FormalChemResearch.CCSD.GL

variable {K : Type} [Field K] {v : ℕ}

theorem ccsd_44_fibre_ranks [CharZero K] (s : Singles K) :
    finrank K (multiplySingle s).ker = 20 + dualBound (singleMatrix s).rank ∧
      12 ≤ HessianRank s := by
  obtain ⟨e,f,h⟩ := normal4 s
  rw [(onKernel e f s).finrank_eq,hessian_transport e f s,h]
  have hr : (singleMatrix s).rank ≤ 4 := by rw [← raw_rank]; exact (raw s).rank_le_width
  generalize (singleMatrix s).rank = r at hr ⊢
  interval_cases r
  · exact representative0 K
  · exact representative1 K
  · exact representative2 K
  · exact representative3 K
  · exact representative4 K

theorem reduce_columns (s : Exc 3 v 1 → K) :
    ∃ (P : Finset (Fin v)) (e : Space K v ≃ₗ[K] Space K v),
      P.card = (singleMatrix s).rank ∧
      ∀ i j, j ∉ P → raw (action (LinearEquiv.refl K _) e 1 s) i j = 0 := by
  let M := raw s
  obtain ⟨P,_,hP⟩ := Finset.exists_subset_card_eq
    (show M.rank ≤ (Finset.univ : Finset (Fin v)).card by simpa using M.rank_le_width)
  let V := Submodule.span K (Set.range M.row)
  let w (i : ↥P) : Space K v := Pi.single i.val 1
  let W := Submodule.span K (Set.range w)
  have hi : LinearIndependent K w :=
    (Pi.linearIndependent_single_one (Fin v) K).comp Subtype.val Subtype.val_injective
  have he : finrank K V = finrank K W := by
    rw [show finrank K V = M.rank from M.rank_eq_finrank_span_row.symm, ← hP,
      ← Fintype.card_coe]
    exact linearIndependent_iff_card_eq_finrank_span.mp hi
  obtain ⟨e,he'⟩ := Submodule.exists_linearEquiv_restrict_eq (LinearEquiv.ofFinrankEq V W he)
  refine ⟨P,e,hP.trans (raw_rank s),?_⟩
  intro i j hj
  rw [action_raw]
  change e (M.row i) j = 0
  let u : V := ⟨M.row i,Submodule.subset_span (Set.mem_range_self _)⟩
  have hu : e (M.row i) ∈ W := (he' u) ▸ (LinearEquiv.ofFinrankEq V W he u).property
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hu
  rw [← hc,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro a _
  have hn : j ≠ a.val := fun h => hj (h.symm ▸ a.property)
  simp [w,hn]

theorem ccsd_three_fibre_ranks (s : Exc 3 v 1 → K) :
    finrank K (multiplySingle s).ker + v.choose 3 =
      (v - (singleMatrix s).rank).choose 3 + 3 * v.choose 2 := by
  classical
  refine le_antisymm (kernel_three_bound s) ?_
  obtain ⟨P,e,hP,hs⟩ := reduce_columns s
  let t := action (LinearEquiv.refl K _) e 1 s
  let T := Pᶜ.powersetCard 3
  let idx : ↥T → Exc 3 v 3 :=
    fun a => (⟨Finset.univ, by simp⟩, ⟨a.val,(Finset.mem_powersetCard.mp a.property).2⟩)
  have hi : Function.Injective idx := fun _ _ h => Subtype.ext (congrArg (fun z => z.2.val) h)
  let J := Finset.univ.image idx
  have hc : J.card = (v - (singleMatrix s).rank).choose 3 := by
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_coe,
      Finset.card_powersetCard,Finset.card_compl,Fintype.card_fin,hP]
  have hz : Function.support (incMatrix t).row ⊆ (↑Jᶜ : Set (Exc 3 v 3)) := by
    intro z h
    apply Finset.mem_compl.mpr
    intro hj
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hj
    apply h
    funext b
    change incMatrix t (idx a) b = 0
    rw [inc_entry]
    split
    · rename_i hb
      let k := rest b (idx a) hb (show 3=2+1 from rfl)
      obtain ⟨i,hi⟩ := atom_surjective k.1
      obtain ⟨j,hj⟩ := atom_surjective k.2
      have hjk : j ∈ k.2.val := by rw [← hj]; simp [atom]
      have hjT : j ∈ a.val := (Finset.mem_sdiff.mp hjk).1
      have hjP := Finset.mem_compl.mp ((Finset.mem_powersetCard.mp a.property).1 hjT)
      have he : t k = 0 := by
        rw [← Prod.mk.eta (p := k), ← hi,← hj]
        exact hs i j hjP
      rw [he,mul_zero]
    · rfl
  have hr := (incMatrix t).rank_le_card_of_support_subset Jᶜ hz
  rw [Finset.card_compl] at hr
  have he := (multiplySingle t).finrank_range_add_finrank_ker
  rw [finrank_pi,card_exc,show Nat.choose 3 2 = 3 by decide] at he
  rw [(onKernel (LinearEquiv.refl K _) e s).finrank_eq]
  change _ ≤ finrank K (multiplySingle t).ker + _
  rw [card_exc,show Nat.choose 3 3 = 1 by decide,one_mul,hc,Matrix.rank,
    ← Matrix.toLin'_apply',incMatrix,Matrix.toLin'_toMatrix'] at hr
  have hj := Finset.card_le_univ J
  rw [hc,card_exc,show Nat.choose 3 3 = 1 by decide,one_mul] at hj
  omega

end FormalChemResearch.CCSD
