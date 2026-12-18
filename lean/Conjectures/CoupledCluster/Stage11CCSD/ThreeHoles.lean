import Conjectures.CoupledCluster.Stage11CCSD.FiberBound
import Conjectures.CoupledCluster.Stage11CCSD.Cubic

noncomputable section
open Matrix Module

namespace W4_CoupledCluster.Stage11CCSD

variable {d v : ℕ} {F : Type} [Field F]

def atom (i : Fin v) : Occ v 1 := ⟨{i}, by simp⟩

theorem atom_injective : Function.Injective (@atom v) := by
  intro i j he
  simpa [atom] using congrArg Subtype.val he

theorem atom_surjective : Function.Surjective (@atom v) := by
  intro a
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp a.property
  exact ⟨i,Subtype.ext hi.symm⟩

def remainder (T : Occ v 3) (b : Occ v 2) (h : b.val ⊆ T.val) : Occ v 1 :=
  ⟨T.val \ b.val, by rw [Finset.card_sdiff_of_subset h, T.property, b.property]⟩

def incMatrix (s : Exc d v 1 → F) := LinearMap.toMatrix' (multiplySingle s)

theorem inc_entry (s : Exc d v 1 → F) (z : Exc d v 3) (b : Exc d v 2) :
    incMatrix s z b =
      if h : inside b z then
        (-1 : F)^crossings b (rest b z h (show 3 = 2+1 from rfl)) * s (rest b z h (show 3 = 2+1 from rfl))
      else 0 := by
  rw [incMatrix, LinearMap.toMatrix'_apply]
  change wedge rfl s (Pi.single b 1) z = _
  rw [wedge_comm, wedge, Finset.sum_eq_single b]
  · split <;> simp
  · intro c _ hc
    split <;> simp [hc]
  · simp

theorem kernel_eq_of_transpose (s : Exc d v 1 → F) :
    finrank F (multiplySingle s).ker + Fintype.card (Exc d v 3) =
      finrank F (incMatrix s)ᵀ.mulVecLin.ker + Fintype.card (Exc d v 2) := by
  have h := (multiplySingle s).finrank_range_add_finrank_ker
  have ht := (incMatrix s)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi] at h ht
  have he := Matrix.rank_transpose (incMatrix s)
  rw [Matrix.rank, Matrix.rank, ← Matrix.toLin'_apply' (incMatrix s), incMatrix,
    Matrix.toLin'_toMatrix'] at he
  unfold incMatrix at ht ⊢
  omega

private def topHole : Occ 3 3 := ⟨Finset.univ, by simp⟩

private theorem topHole_eq (I : Occ 3 3) : I = topHole :=
  Subtype.ext (Finset.eq_univ_of_card _ (by rw [I.property, Fintype.card_fin]))

private def annihTerm (s : Exc 3 v 1 → F) (t : Exc 3 v 3 → F)
    (b : Occ v 2) (z : Exc 3 v 3) : Occ 3 1 → F :=
  if h : b.val ⊆ z.2.val then
    ((-1 : F)^invCount b.val (remainder z.2 b h).val * t z) •
      (singleMatrix s).col (remainder z.2 b h)
  else 0

private theorem annih_sum (s : Exc 3 v 1 → F) (t : Exc 3 v 3 → F)
    (ht : t ∈ (incMatrix s)ᵀ.mulVecLin.ker) (b : Occ v 2) :
    ∑ z, annihTerm s t b z = 0 := by
  funext i
  let H : Occ 3 2 := ⟨i.valᶜ, by rw [Finset.card_compl, i.property, Fintype.card_fin]⟩
  have ht' := congrFun (LinearMap.mem_ker.mp ht) (H,b)
  rw [mulVecLin_apply, mulVec_apply, dotProduct] at ht'
  have hH (I : Occ 3 3) : H.val ⊆ I.val := by rw [topHole_eq I]; exact Finset.subset_univ _
  have he (z : Exc 3 v 3) (h : inside (H,b) z) :
      rest (H,b) z h rfl = (i, remainder z.2 b h.2) := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change z.1.val \ i.valᶜ = i.val
    rw [topHole_eq z.1, show topHole.val = Finset.univ from rfl, ← Finset.compl_eq_univ_sdiff,
      compl_compl]
  apply mul_left_cancel₀ (pow_ne_zero (invCount H.val i.val) (neg_ne_zero.mpr (one_ne_zero : (1:F) ≠ 0)))
  rw [Finset.sum_apply, Finset.mul_sum, Pi.zero_apply, mul_zero]
  refine Eq.trans ?_ (show _ = (0:F) from ht')
  apply Finset.sum_congr rfl
  intro z _
  change _ = incMatrix s z (H,b) * t z
  rw [inc_entry]
  by_cases hz : b.val ⊆ z.2.val
  · rw [dite_eq_left (show inside (H,b) z from ⟨hH _,hz⟩), he, crossings, pow_add,
      annihTerm, dite_eq_left hz, Pi.smul_apply, smul_eq_mul]
    change _ * (_ * s (i, remainder z.2 b hz)) = _
    ring
  · rw [dite_eq_right (show ¬inside (H,b) z from fun e => hz e.2), annihTerm,
      dite_eq_right hz, Pi.zero_apply, zero_mul, mul_zero]

theorem pivot_columns (s : Exc d v 1 → F) :
    ∃ P : Finset (Fin v), P.card = (singleMatrix s).rank ∧
      LinearIndependent F (fun j : ↥P => (singleMatrix s).col (atom j.val)) := by
  classical
  let M := singleMatrix s
  obtain ⟨κ,a,ha,he,hi⟩ := exists_linearIndependent' F M.col
  let := Fintype.ofInjective a ha
  choose b hb using fun k => atom_surjective (a k)
  have hinj : Function.Injective b := by
    intro i j h
    exact ha (by rw [← hb, ← hb, h])
  let P := Finset.univ.image b
  have hk : P.card = Fintype.card κ := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  refine ⟨P, hk.trans ?_, ?_⟩
  · change _ = M.rank
    rw [rank_eq_finrank_span_cols, ← he]
    exact linearIndependent_iff_card_eq_finrank_span.mp hi
  · have hbp (j : ↥P) : ∃ k, b k = j.val := by
      obtain ⟨k,_,h⟩ := Finset.mem_image.mp j.property
      exact ⟨k,h⟩
    choose f hf using hbp
    have hf' : Function.Injective f := fun i j h => Subtype.ext (by rw [← hf, ← hf, h])
    convert hi.comp f hf' using 1
    funext i
    change M.col (atom i.val) = M.col (a (f i))
    rw [← hb, hf]

private theorem annih_injective (s : Exc 3 v 1 → F) (P : Finset (Fin v))
    (hP : LinearIndependent F (fun j : ↥P => (singleMatrix s).col (atom j.val)))
    (t : Exc 3 v 3 → F) (ht : t ∈ (incMatrix s)ᵀ.mulVecLin.ker)
    (hz : ∀ z, z.2.val ⊆ Pᶜ → t z = 0) : t = 0 := by
  classical
  by_contra hn
  have hn' : (Finset.univ.filter fun z => t z ≠ 0).Nonempty := by
    obtain ⟨z,h⟩ := Function.ne_iff.mp hn
    exact ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  obtain ⟨z,hz',hmin⟩ := Finset.exists_min_image _ (fun z => (z.2.val ∩ P).card) hn'
  have hne := (Finset.mem_filter.mp hz').2
  have hns : ¬ z.2.val ⊆ Pᶜ := fun h => hne (hz z h)
  obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp hns
  have hjP : j ∈ P := by simpa using hj'
  let b : Occ v 2 := ⟨z.2.val.erase j, by rw [Finset.card_erase_of_mem hj, z.2.property]⟩
  have hb : b.val ⊆ z.2.val := Finset.erase_subset _ _
  have hjb : j ∉ b.val := Finset.notMem_erase _ _
  have hjr : remainder z.2 b hb = atom j := by
    apply Subtype.ext
    exact (Finset.eq_of_subset_of_card_le
      (show (atom j).val ⊆ (remainder z.2 b hb).val from
        Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hj,hjb⟩))
      (by rw [(atom j).property, (remainder z.2 b hb).property])).symm
  obtain ⟨f,hf⟩ := linear_extend hP (fun i : ↥P => if i.val = j then (1:F) else 0)
  have h := congrArg f (annih_sum s t ht b)
  rw [map_sum, map_zero, Finset.sum_eq_single z] at h
  · rw [annihTerm, dite_eq_left hb, hjr, map_smul, hf ⟨j,hjP⟩] at h
    simp [hne] at h
  · intro w _ hw
    unfold annihTerm
    split
    · rename_i hw'
      obtain ⟨l,hl⟩ := atom_surjective (remainder w.2 b hw')
      have hwU : w.2.val = {l} ∪ b.val := by
        rw [← Finset.sdiff_union_of_subset hw']
        exact congrArg (· ∪ b.val) (congrArg Subtype.val hl.symm)
      have hlj : l ≠ j := by
        rintro rfl
        apply hw
        refine Prod.ext ((topHole_eq _).trans (topHole_eq _).symm) (Subtype.ext ?_)
        rw [hwU, ← Finset.sdiff_union_of_subset hb]
        exact congrArg (· ∪ b.val) (congrArg Subtype.val hjr.symm)
      by_cases hlP : l ∈ P
      · rw [← hl, map_smul, hf ⟨l,hlP⟩]
        simp [hlj]
      · have he : t w = 0 := by
          by_contra htw
          have hs : w.2.val ∩ P ⊂ z.2.val ∩ P := by
            rw [hwU]
            constructor
            · intro a ha
              obtain ⟨ha,haP⟩ := Finset.mem_inter.mp ha
              rcases Finset.mem_union.mp ha with ha | ha
              · exact (hlP (Finset.mem_singleton.mp ha ▸ haP)).elim
              · exact Finset.mem_inter.mpr ⟨hb ha,haP⟩
            · intro hh
              have h₁ := (Finset.mem_inter.mp (hh (Finset.mem_inter.mpr ⟨hj,hjP⟩))).1
              exact hjb ((Finset.mem_union.mp h₁).resolve_left (by simpa using hlj.symm))
          exact (Finset.card_lt_card hs).not_ge (hmin w
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _,htw⟩))
        simp [he]
    · exact map_zero f
  · simp

theorem kernel_three_bound (s : Exc 3 v 1 → F) :
    finrank F (multiplySingle s).ker + v.choose 3 ≤
      (v - (singleMatrix s).rank).choose 3 + 3 * v.choose 2 := by
  classical
  obtain ⟨P,hcard,hP⟩ := pivot_columns s
  let T := Pᶜ.powersetCard 3
  let idx : ↥T → Exc 3 v 3 := fun a => (topHole, ⟨a.val,(Finset.mem_powersetCard.mp a.property).2⟩)
  let W := (incMatrix s)ᵀ.mulVecLin.ker
  let f : W →ₗ[F] (↥T → F) := LinearMap.pi fun a => (LinearMap.proj (idx a)).comp W.subtype
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro t ht
    apply Subtype.ext
    apply annih_injective s P hP t.val t.property
    intro z hz
    have h := congrFun (LinearMap.mem_ker.mp ht)
      (⟨z.2.val,Finset.mem_powersetCard.mpr ⟨hz,z.2.property⟩⟩ : ↥T)
    rw [← Prod.mk.eta (p := z), topHole_eq z.1]
    exact h
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_pi, Fintype.card_coe, Finset.card_powersetCard, Finset.card_compl,
    Fintype.card_fin, hcard] at h
  have he := kernel_eq_of_transpose s
  rw [card_exc,card_exc, show Nat.choose 3 3 = 1 by decide, show Nat.choose 3 2 = 3 by decide,
    one_mul] at he
  exact he.le.trans (Nat.add_le_add_right h _)

end W4_CoupledCluster.Stage11CCSD
