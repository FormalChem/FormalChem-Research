module

public import FormalChemResearch.EnzymeCRNT.Reduction
public import FormalChemResearch.EnzymeCRNT.BaseTrajectory

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT
open scoped Fin.CommRing

-- Each block ends at its distinguished reaction. The other reactions run fast.
structure Triple {m r : ℕ} [NeZero m] (σ : Assignment m r) where
  label : Fin r
  site : Fin 3 → Fin m
  slot : Fin m → Fin 3
  first : σ (site 0) = some label
  second : σ (site 1) = some label
  third : σ (site 2) ≠ some label
  retract : ∀ j, slot (site j) = j
  advance : ∀ i, slot (i+1) = if site (slot i) = i then slot i + 1 else slot i

variable {m r : ℕ} [NeZero m] {σ : Assignment m r}

theorem triple_of_shared (h : Shared σ) : Nonempty (Triple σ) := by
  obtain ⟨a,hh,hl⟩ := h
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hh
  have hz : ∃ z, σ z ≠ some a := by
    by_contra! he
    simp [he] at hl
  obtain ⟨z,hz⟩ := hz
  have hx' := (Finset.mem_filter.mp hx).2
  have hy' := (Finset.mem_filter.mp hy).2
  let rank (i : Fin m) := (i - (z+1)).val
  have hinj : Function.Injective rank := by
    intro i j he
    exact sub_left_inj.mp (show i-(z+1) = j-(z+1) from Fin.ext he)
  have start : rank (z+1) = 0 := by simp [rank]
  have next (i : Fin m) (hi : i ≠ z) : rank (i+1) = rank i + 1 := by
    have hlt : rank i + 1 < m := by
      have he : (i - (z+1)) + 1 ≠ 0 := by
        rw [show i-(z+1)+1 = i-z by abel]
        exact sub_ne_zero.mpr hi
      have hval : rank i < m := (i-(z+1)).isLt
      by_contra! hf
      have eq : rank i + 1 = m := by omega
      apply he
      apply Fin.ext
      rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod,show (i-(z+1)).val+1 = m from eq,Nat.mod_self]
      rfl
    unfold rank
    rw [show i+1-(z+1) = i-(z+1)+1 by abel,Fin.val_add,Fin.val_one',Nat.add_mod_mod,
      Nat.mod_eq_of_lt hlt]
  have last : rank z + 1 = m := by
    have h₁ := congrArg Fin.val (show z-(z+1)+1 = (0 : Fin m) by abel)
    rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod,Fin.val_zero] at h₁
    have h₂ : rank z < m := (z-(z+1)).isLt
    change (rank z+1)%m = 0 at h₁
    by_contra hne
    rw [Nat.mod_eq_of_lt (by omega)] at h₁
    omega
  obtain ⟨u,v,hu,hv,huv⟩ : ∃ u v, σ u = some a ∧ σ v = some a ∧ rank u < rank v := by
    rcases lt_or_gt_of_ne (hinj.ne hxy) with h | h
    · exact ⟨x,y,hx',hy',h⟩
    · exact ⟨y,x,hy',hx',h⟩
  have hvz : rank v < rank z := by
    have hv' : rank v < m := (v-(z+1)).isLt
    have he : rank v ≠ rank z := hinj.ne (by rintro rfl; exact hz hv)
    omega
  let slot := fun i => if rank i ≤ rank u then (0 : Fin 3) else if rank i ≤ rank v then 1 else 2
  refine ⟨⟨a,![u,v,z],slot,hu,hv,hz,?_,?_⟩⟩
  · intro j
    fin_cases j <;> simp [slot,huv.not_ge,hvz.not_ge,(huv.trans hvz).not_ge]
  intro i
  by_cases hi : i = z
  · subst i
    simp [slot,start,hvz.not_ge,(huv.trans hvz).not_ge]
  by_cases hiu : i = u
  · subst i
    simp [slot,next _ hi,huv]
  by_cases hiv : i = v
  · subst i
    simp [slot,next _ hi,huv.not_ge,huv.le]
  have hu' := hinj.ne hiu
  have hv' := hinj.ne hiv
  unfold slot
  rw [next i hi]
  split_ifs <;> simp_all <;> omega

theorem coordinates_exist (σ : Assignment m r) : ∃ n, Nonempty (Coordinates σ n) := by
  let S := (cycleNetwork σ).stoichSubspace
  let n := Module.finrank ℝ S
  let e : Vec n ≃ₗ[ℝ] S := LinearEquiv.ofFinrankEq (Vec n) S (by simp [Vec,n])
  let f := S.subtype.comp e.toLinearMap
  have hi : Function.Injective f := S.subtype_injective.comp e.injective
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have hl (x) : g (f x) = x := DFunLike.congr_fun hg x
  refine ⟨n,⟨⟨f.toContinuousLinearMap,g.toContinuousLinearMap,fun v => (e v).property,hl,?_⟩⟩⟩
  intro z hz
  obtain ⟨v,hv⟩ := e.surjective ⟨z,hz⟩
  have he : f v = z := congrArg Subtype.val hv
  change f (g z) = z
  rw [← he,hl]
