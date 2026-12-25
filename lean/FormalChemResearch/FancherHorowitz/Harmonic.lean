module

public import FormalChemResearch.FancherHorowitz.Branches

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz
open Finset Function Matrix Chemlib.Foundations.MatrixTree
open Exchange (Reach RootMap)
open scoped Classical

variable {V E : Type} {G : Graph V E} {x i : V}

def Labels (c : Fan G x → V → ℝ) (d : E → ℝ) :=
  ∀ T a, a ≠ x → c T a = input G x d (c T) (T.val a)

private theorem replace (T : Fan G x) (e : E) (hi : i ≠ x) (he : G.head e = i)
    (hn : ¬ Reach (previous G x T.val) (G.tail e) i) :
    ∃ U : Fan G x, U.val = update T.val i e := by
  let p := previous G x (update T.val i e)
  have eq (a : V) (h : a ≠ i) : p a = previous G x T.val a := by
    simp [p,previous,h]
  have hj : Reach p (G.tail e) x := by
    apply (T.property.2.path _).back
      (A := fun z => ¬ Reach (previous G x T.val) z i → Reach p z x) (fun _ => .refl) _ hn
    intro a ha h
    apply Reach.step.trans
    rw [eq a (fun he => h (he ▸ Reach.refl))]
    exact ha fun hp => h (Reach.step.trans hp)
  refine ⟨⟨update T.val i e, ?_, by simp [previous], ?_⟩,rfl⟩
  · intro a ha
    by_cases h : a = i
    · simp [h,he]
    simpa [h] using T.property.1 a ha
  intro a
  apply (T.property.2.path a).back (A := fun z => Reach p z x) .refl
  intro z hz
  apply Reach.step.trans
  by_cases h : z = i
  · simpa [h,p,previous,hi] using hj
  rw [eq _ h]
  exact hz

variable {c : Fan G x → V → ℝ} {d : E → ℝ}

private theorem unchanged (hc : Labels c d) (T U : Fan G x) {e f : E}
    (hu : U.val = update T.val i f) (hn : ¬ Reach (previous G x T.val) (G.tail e) i) :
    input G x d (c U) e = input G x d (c T) e := by
  unfold input
  split
  · rfl
  rename_i hj
  apply (T.property.2.path _).back
    (A := fun z => z ≠ x → ¬ Reach (previous G x T.val) z i → c U z = c T z)
    (fun h => (h rfl).elim) _ hj hn
  intro z hz hzx hzi
  have hne : z ≠ i := fun h => hzi (h ▸ Reach.refl)
  rw [hc U z hzx,hc T z hzx,hu,update_of_ne hne]
  unfold input
  split
  · rfl
  simp only [previous,ite_eq_right hzx] at hz
  exact hz ‹_› (fun h => hzi ((fan_step T hzx).trans h))

private theorem descendant (hc : Labels c d) (T : Fan G x) (hi : i ≠ x) (e : E)
    (h : Reach (previous G x T.val) (G.tail e) i) :
    input G x d (c T) e = c T i := by
  have aux (a) (ha : Reach (previous G x T.val) a i) : a ≠ x := by
    rintro rfl
    obtain ⟨n,hn⟩ := ha
    exact hi (hn.symm.trans (iterate_fixed T.property.2.fixed n))
  rw [input,ite_eq_right (aux _ h)]
  apply h.back (A := fun a => Reach (previous G x T.val) a i → c T a = c T i)
    (fun _ => rfl) _ h
  intro a hp ha
  by_cases he : a = i
  · rw [he]
  have ht := ha.tail he
  simp only [previous, ite_eq_right (aux a ha)] at ht hp
  rw [hc T a (aux a ha),input,ite_eq_right (aux _ ht)]
  exact hp ht

variable [Fintype V] [Fintype E]

def fanMass (q : E → ℝ) (T : Fan G x) := ∏ a ∈ univ.erase x, q (T.val a)

/-- Pair a marked edge with the old parent channel at its head. This
involution also covers coincident endpoints on parallel channels. -/
theorem harmonic (hc : Labels c d) (q : E → ℝ) (u : V → ℝ) (hu : u x = 0) :
    ∑ T : Fan G x, fanMass q T *
      ∑ e, q e * u (G.head e) * (c T (G.head e) - input G x d (c T) e) = 0 := by
  let f (p : Fan G x × E) := fanMass q p.1 * (q p.2 * u (G.head p.2) *
    (c p.1 (G.head p.2) - input G x d (c p.1) p.2))
  have change_one (T : Fan G x) (e : E) (hn : f (T,e) ≠ 0) :
      ∃ U : Fan G x, U.val = update T.val (G.head e) e ∧
        f (U,T.val (G.head e)) = -f (T,e) := by
    let a := G.head e
    have hi : a ≠ x := fun h => by simp [f,show G.head e = x from h,hu] at hn
    have hnr : ¬ Reach (previous G x T.val) (G.tail e) a := fun h => by
      simp [f,descendant hc T hi e h,a] at hn
    obtain ⟨U,he⟩ := replace T e hi rfl hnr
    have hold : ¬ Reach (previous G x T.val) (G.tail (T.val a)) a := by
      intro h
      have eq := T.property.2.anti h (fan_step T hi)
      exact hi (T.property.2.only (by simp [previous,hi,eq]))
    have h1 : c U a = input G x d (c T) e := by
      rw [hc U a hi,he,update_self,unchanged hc T U he hnr]
    have h2 : input G x d (c U) (T.val a) = c T a :=
      (unchanged hc T U he hold).trans (hc T a hi).symm
    have hw : fanMass q U * q (T.val a) = fanMass q T * q e := by
      have hm := mem_erase.mpr ⟨hi,mem_univ a⟩
      have hprod : (∏ b ∈ (univ.erase x).erase a, q (U.val b)) =
          ∏ b ∈ (univ.erase x).erase a, q (T.val b) :=
        prod_congr rfl fun b hb => by rw [he,update_of_ne (mem_erase.mp hb).1]
      unfold fanMass
      rw [← prod_erase_mul _ _ hm, ← prod_erase_mul _ (fun b => q (T.val b)) hm,
        hprod,he,update_self]
      ring
    refine ⟨U,he,?_⟩
    change f (U,T.val a) = _
    simp only [f,T.property.1 a hi,h1,h2,← mul_assoc,hw]
    dsimp [a]
    ring
  have pair (p : Fan G x × E) :
      ∃ z : Fan G x × E, f z = -f p ∧
        (if f p = 0 then z = p else
          z.1.val = update p.1.val (G.head p.2) p.2 ∧ z.2 = p.1.val (G.head p.2) ∧
            G.head z.2 = G.head p.2) := by
    by_cases h : f p = 0
    · exact ⟨p,by simp [h]⟩
    obtain ⟨U,hU,hf⟩ := change_one p.1 p.2 h
    have hi : G.head p.2 ≠ x := fun he => by simp [f,he,hu] at h
    exact ⟨(U,p.1.val (G.head p.2)),hf,by
      rw [ite_eq_right h]; exact ⟨hU,rfl,p.1.property.1 _ hi⟩⟩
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
    · apply Subtype.ext
      rw [h'.1,h.1,h.2.2,h.2.1,update_idem,update_eq_self]
    rw [h'.2.1,h.2.2,h.1,update_self]
  simp only [mul_sum]
  rw [← Fintype.sum_prod_type f]
  apply sum_involution (fun p _ => g p) (fun p _ => by rw [(hg p).1,add_neg_cancel])
    _ (fun _ _ => mem_univ _) (fun p _ => inv p)
  intro p _ hn he
  have h := (hg p).1
  rw [he] at h
  exact hn (by linarith)

end FormalChemResearch.FancherHorowitz
