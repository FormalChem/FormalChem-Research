module

public import FormalChemResearch.FancherHorowitz.Parent

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz
open Finset Chemlib.Foundations.MatrixTree
open scoped Classical

variable {V E : Type} [Fintype V] (G : Graph V E)
variable {F : V → Finset E} {P : V → V → V}

theorem unique_swap_free (h : UniqueFamily G F) (hd : ∀ a, Describes G a (F a) (P a)) :
    Exchange.SwapFree P := by
  intro I _ a ha e _ S hs hm i x hx
  let b := Equiv.ofInjective a ha
  let σ := Equiv.Perm.extendDomain e.symm b
  have he (j) : σ (a (e j)) = a j := by
    have he := Equiv.Perm.extendDomain_apply_image e.symm b (e j)
    rw [Equiv.symm_apply_apply] at he
    exact he
  have ho (v) (hv : v ∉ Set.range a) : σ v = v :=
    Equiv.Perm.extendDomain_apply_not_subtype e.symm b hv
  have fix (v) (hv : v ∈ S) : σ v = v := ho v (by rintro ⟨j,rfl⟩; exact hs j hv)
  have ok (r : V) : Exchange.RootMap r (Exchange.mix S (P r) (P (σ r))) := by
    by_cases hr : r ∈ Set.range a
    · obtain ⟨j,rfl⟩ := hr
      obtain ⟨k,rfl⟩ := e.surjective j
      rw [he]
      exact hm k
    rw [ho r hr, show Exchange.mix S (P r) (P r) = P r by ext; simp [Exchange.mix]]
    exact (rooted_iff G (hd r)).mp (h.1 r)
  obtain ⟨f,⟨hf,ht⟩,_⟩ := (hd (a i)).out x (fun eq => hs i (eq ▸ hx))
  have hh := channel_exchange G h hd S σ fix ok (a (e i)) f (ht.symm ▸ hx)
  rw [he] at hh
  rw [← ht, ((hd _).edge f hf).2, ((hd _).edge f (hh.mp hf)).2]

def channels (F : V → Finset E) := univ.biUnion F

theorem no_parallel (h : UniqueFamily G F) (hd : ∀ a, Describes G a (F a) (P a))
    {e f : E} (he : e ∈ channels F) (hf : f ∈ channels F)
    (ht : G.tail e = G.tail f) (hh : G.head e = G.head f) : e = f := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hf
  obtain ⟨hne, hpe⟩ := (hd i).edge e hi
  obtain ⟨hnf, hpf⟩ := (hd j).edge f hj
  let σ := Equiv.swap i j
  have fix (x : V) (hx : x ∈ ({G.tail e} : Finset V)) : σ x = x := by
    rw [mem_singleton.mp hx]
    exact Equiv.swap_apply_of_ne_of_ne hne (ht ▸ hnf)
  have heq : P i (G.tail e) = P j (G.tail e) := by rw [hpe, ht, hpf, hh]
  have ok (r : V) : Exchange.RootMap r (Exchange.mix {G.tail e} (P r) (P (σ r))) := by
    have eq : Exchange.mix {G.tail e} (P r) (P (σ r)) = P r := by
      funext x
      by_cases hx : x = G.tail e
      · subst x
        by_cases hr : r = i
        · simp [Exchange.mix, σ, hr, heq]
        by_cases hr' : r = j
        · simp [Exchange.mix, σ, hr', heq]
        simp [Exchange.mix, σ, Equiv.swap_apply_of_ne_of_ne hr hr']
      simp [Exchange.mix, hx]
    rw [eq]
    exact (rooted_iff G (hd r)).mp (h.1 r)
  have hm := channel_exchange G h hd _ σ fix ok i f (mem_singleton.mpr ht.symm)
  rw [show σ i = j from Equiv.swap_apply_left _ _] at hm
  exact ((hd i).out _ hne).unique ⟨hi,rfl⟩ ⟨hm.mp hj,ht.symm⟩

theorem channel_dominance (hl : ∀ e, G.tail e ≠ G.head e)
    (htree : ∀ r, Tree G r (F r))
    (simple : ∀ {a b}, a ∈ channels F → b ∈ channels F →
      G.tail a = G.tail b → G.head a = G.head b → a = b)
    (hd : ∀ a, Describes G a (F a) (P a))
    {L : V → V → ℤ} (hw : Exchange.Exposure P L) : Dominant G F := by
  let w (e : E) : ℝ := L (G.tail e) (G.head e)
  let u (e : E) := w e - if e ∈ channels F then 0 else 1
  refine ⟨htree, u, fun r T ht hn => ?_⟩
  have ha : cost u (F r) = cost w (F r) := by
    exact sum_congr rfl fun e he => by simp [u, show e ∈ channels F from mem_biUnion.mpr ⟨r, mem_univ _, he⟩]
  rw [ha]
  obtain ⟨p,hp⟩ := describe_tree G hl ht
  have le (e : E) : u e ≤ w e := by unfold u; split <;> linarith
  by_cases hne : p ≠ P r
  · apply lt_of_le_of_lt (show cost u T ≤ cost w T from sum_le_sum fun e _ => le e)
    unfold w
    rw [parent_cost G hp L hw.1, parent_cost G (hd r) L hw.1, Int.cast_lt]
    exact hw.2 _ _ ((rooted_iff G hp).mp ht) hne
  have eq := not_ne_iff.mp hne
  subst p
  have eq : cost w T = cost w (F r) :=
    (parent_cost G hp L hw.1).trans (parent_cost G (hd r) L hw.1).symm
  rw [← eq]
  apply sum_lt_sum (fun e _ => le e)
  by_contra! he
  have sub : T ⊆ F r := by
    intro e he'
    have hm : e ∈ channels F := by
      by_contra hm
      have := he e he'
      norm_num [u, hm] at this
    obtain ⟨h1,h2⟩ := hp.edge e he'
    obtain ⟨f,⟨hf,htf⟩,_⟩ := (hd r).out _ h1
    have hh := ((hd r).edge f hf).2
    rw [htf,h2] at hh
    have ef := simple hm (mem_biUnion.mpr ⟨r,mem_univ _,hf⟩) htf.symm hh
    exact ef.symm ▸ hf
  exact hn (Subset.antisymm sub ((htree r).2 _ sub ht.1))

theorem exposure_for_channels (hl : ∀ e, G.tail e ≠ G.head e)
    (h : UniqueFamily G F) (hd : ∀ a, Describes G a (F a) (P a))
    {L : V → V → ℤ} (hw : Exchange.Exposure P L) : Dominant G F :=
  channel_dominance G hl h.1 (fun ha hb => no_parallel G h hd ha hb) hd hw

theorem all_n_si1 (hl : ∀ e, G.tail e ≠ G.head e) (F : V → Finset E) :
    UniqueFamily G F ↔ Dominant G F := by
  refine ⟨fun h => ?_, dominant_unique G F⟩
  choose P hd using fun r => describe_tree G hl (h.1 r)
  have ht : Exchange.RootedRows P := fun r => (rooted_iff G (hd r)).mp (h.1 r)
  obtain ⟨L,hL⟩ := (Exchange.csf_induction ht (unique_swap_free G h hd)).1
  exact exposure_for_channels G hl h hd hL

theorem all_n_support_card_le (hl : ∀ e, G.tail e ≠ G.head e) (h : UniqueFamily G F) :
    (channels F).card ≤ 2 * Fintype.card V - 2 := by
  choose P hd using fun r => describe_tree G hl (h.1 r)
  have ht : Exchange.RootedRows P := fun r => (rooted_iff G (hd r)).mp (h.1 r)
  apply le_trans _ (Exchange.csf_induction ht (unique_swap_free G h hd)).2
  apply card_le_card_of_injOn (fun e => (G.tail e, G.head e))
  · intro e he
    obtain ⟨r,_,hr⟩ := mem_biUnion.mp he
    exact Exchange.mem_support.mpr ⟨r,(hd r).edge e hr⟩
  exact fun _ he _ hf eq => no_parallel G h hd he hf (congrArg Prod.fst eq) (congrArg Prod.snd eq)

end FormalChemResearch.FancherHorowitz
