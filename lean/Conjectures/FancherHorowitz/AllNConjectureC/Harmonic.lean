import Conjectures.FancherHorowitz.AllNConjectureC.Paths

/-! Averages of branch labels on weighted rooted trees satisfy the incoming
harmonic equations. Changing one parent pairs the nonzero summands. -/

open Finset Function
namespace FancherHorowitz.AllNConjectureC
open FixedWDAndSI1.AllNSI1
noncomputable section
variable {N : ℕ} {H : Fin N → Fin N → Prop} {x i : Fin N}

private theorem replace_parent (T : RootedTree H x) (hi : i ≠ x) (j : Fin N)
    (he : H i j) (hn : ¬ Reach T.parent j i) :
    ∃ U : RootedTree H x, U.parent = update T.parent i j := by
  let p := update T.parent i j
  have fix : p x = x := by simp [p, hi.symm, T.root_fixed]
  have hj : Reach p j x := by
    apply ((parent_tree T).path j).back (A := fun z => ¬ Reach T.parent z i → Reach p z x)
      (fun _ => .refl) _ hn
    intro a ha h
    have hne : a ≠ i := fun heq => h (heq ▸ Reach.refl)
    have hs : Reach p a (T.parent a) := by
      simpa only [p, update_of_ne hne] using (Reach.step (p := p) (x := a))
    exact hs.trans (ha fun hp => h (Reach.step.trans hp))
  have path (a) : Reach p a x := by
    apply ((parent_tree T).path a).back (A := fun z => Reach p z x) .refl
    intro z hz
    by_cases h : z = i
    · subst z
      exact Reach.step.trans (by simpa [p] using hj)
    exact Reach.step.trans (by simpa only [p,update_of_ne h] using hz)
  refine ⟨⟨p,fix,?_,fun a => iterate_eq_fixed_of_exists fix (path a)⟩,rfl⟩
  intro a ha
  by_cases h : a = i
  · simpa [h,p] using he
  simpa only [p,update_of_ne h] using T.valid_edge a ha

variable (c : RootedTree H x → Fin N → ℝ) (d : Fin N → ℝ)

def input (x : Fin N) (d c : Fin N → ℝ) (i j : Fin N) : ℝ :=
  if j = x then d i else c j

def BranchLabels (c : RootedTree H x → Fin N → ℝ) (d : Fin N → ℝ) : Prop :=
  ∀ T z, z ≠ x → c T z = input x d (c T) z (T.parent z)

private theorem same_input (hc : BranchLabels c d) (T U : RootedTree H x)
    {j k : Fin N} (hu : U.parent = update T.parent i k) (hn : ¬ Reach T.parent j i) :
    input x d (c U) i j = input x d (c T) i j := by
  unfold input
  split
  · rfl
  rename_i hj
  apply ((parent_tree T).path j).back
    (A := fun z => z ≠ x → ¬ Reach T.parent z i → c U z = c T z)
    (fun h => (h rfl).elim) _ hj hn
  intro z hz hzx hzi
  have hne : z ≠ i := fun h => hzi (h ▸ Reach.refl)
  rw [hc U z hzx,hc T z hzx,hu,update_of_ne hne]
  unfold input
  split
  · rfl
  exact hz ‹_› (fun h => hzi (Reach.step.trans h))

private theorem input_descendant (hc : BranchLabels c d) (T : RootedTree H x)
    (hi : i ≠ x) (j) (h : Reach T.parent j i) : input x d (c T) i j = c T i := by
  have aux (a) (ha : Reach T.parent a i) : a ≠ x := by
    rintro rfl
    obtain ⟨n,hn⟩ := ha
    exact hi (hn.symm.trans (iterate_fixed T.root_fixed n))
  rw [input,ite_eq_right (aux _ h)]
  apply h.back (A := fun a => Reach T.parent a i → c T a = c T i) (fun _ => rfl) _ h
  intro a hp ha
  by_cases e : a = i
  · rw [e]
  rw [hc T a (aux a ha),input,ite_eq_right (aux _ (ha.tail e))]
  exact hp (ha.tail e)

/-- An exact cancellation identity, including zero rates. -/
theorem harmonic [DecidableRel H] (hc : BranchLabels c d)
    (w : Fin N → Fin N → ℝ) (hs : ∀ a b, ¬ H a b → w a b = 0) (hi : i ≠ x) :
    ∑ T : RootedTree H x, treeWeight w T *
      ∑ j, w i j * (c T i - input x d (c T) i j) = 0 := by
  classical
  let f (p : RootedTree H x × Fin N) := treeWeight w p.1 *
    (w i p.2 * (c p.1 i - input x d (c p.1) i p.2))
  have change_one (T : RootedTree H x) (j) (hn : f (T,j) ≠ 0) :
      ∃ U : RootedTree H x, U.parent = update T.parent i j ∧
        f (U,T.parent i) = -f (T,j) := by
    have he : H i j := by
      by_contra h
      simp [f,hs i j h] at hn
    have hnr : ¬ Reach T.parent j i := fun h => by
      simp [f,input_descendant c d hc T hi j h] at hn
    obtain ⟨U,hu⟩ := replace_parent T hi j he hnr
    have hold : ¬ Reach T.parent (T.parent i) i :=
      fun h => hi ((parent_tree T).only ((parent_tree T).anti h .step))
    have h1 : c U i = input x d (c T) i j := by
      rw [hc U i hi,hu,update_self,same_input c d hc T U hu hnr]
    have h2 : input x d (c U) i (T.parent i) = c T i :=
      (same_input c d hc T U hu hold).trans (hc T i hi).symm
    have hw : treeWeight w U * w i (T.parent i) = treeWeight w T * w i j := by
      have hm := mem_erase.mpr ⟨hi,mem_univ i⟩
      have hprod : (∏ a ∈ (univ.erase x).erase i, w a (U.parent a)) =
          ∏ a ∈ (univ.erase x).erase i, w a (T.parent a) := by
        exact prod_congr rfl fun a ha => by rw [hu,update_of_ne (mem_erase.mp ha).1]
      unfold treeWeight
      rw [← prod_erase_mul _ _ hm, ← prod_erase_mul _ (fun a => w a (T.parent a)) hm,
        hprod,hu,update_self]
      ring
    refine ⟨U,hu,?_⟩
    simp only [f,h1,h2,← mul_assoc,hw]
    ring
  have pair (p : RootedTree H x × Fin N) :
      ∃ z : RootedTree H x × Fin N, f z = -f p ∧
        (if f p = 0 then z = p else
          z.1.parent = update p.1.parent i p.2 ∧ z.2 = p.1.parent i) := by
    by_cases h : f p = 0
    · exact ⟨p,by simp [h]⟩
    obtain ⟨U,hu,hf⟩ := change_one p.1 p.2 h
    exact ⟨(U,p.1.parent i),hf,by rw [ite_eq_right h]; exact ⟨hu,rfl⟩⟩
  choose g hg using pair
  have inv (p) : g (g p) = p := by
    have h := (hg p).2
    by_cases hz : f p = 0
    · rw [ite_eq_left hz] at h
      rw [h,h]
    rw [ite_eq_right hz] at h
    have h' := (hg (g p)).2
    rw [ite_eq_right (show f (g p) ≠ 0 by rw [(hg p).1]; exact neg_ne_zero.mpr hz)] at h'
    apply Prod.ext
    · apply RootedTree.ext
      rw [h'.1,h.1,h.2,update_idem,update_eq_self]
    rw [h'.2,h.1,update_self]
  simp only [mul_sum]
  rw [← Fintype.sum_prod_type f]
  apply sum_involution (fun p _ => g p) (fun p _ => by rw [(hg p).1,add_neg_cancel])
    _ (fun _ _ => mem_univ _) (fun p _ => inv p)
  intro p _ hn he
  have h := (hg p).1
  rw [he] at h
  exact hn (by linarith)

end
end FancherHorowitz.AllNConjectureC
