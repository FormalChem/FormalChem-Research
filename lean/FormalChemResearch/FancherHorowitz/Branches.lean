module

public import FormalChemResearch.FancherHorowitz.Prescribe

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz
open Finset Relation Function Chemlib.Foundations.MatrixTree
open Exchange (Reach RootMap)
open scoped Classical

variable {V E : Type} (G : Graph V E) (x : V)

def previous (f : V → E) (i : V) := if i = x then x else G.tail (f i)

/-- At x the dummy choice does not enter the weight or any path. -/
abbrev Fan := {f : V → E // (∀ i, i ≠ x → G.head (f i) = i) ∧ RootMap x (previous G x f)}

variable {G x}

theorem fan_step (T : Fan G x) {i : V} (hi : i ≠ x) :
    Reach (previous G x T.val) i (G.tail (T.val i)) :=
  ⟨1, by simp [previous,hi]⟩

theorem first_unique (T : Fan G x) {a b r : V} (ha : a ≠ x) (hb : b ≠ x)
    (ea : G.tail (T.val a) = x) (eb : G.tail (T.val b) = x)
    (ra : Reach (previous G x T.val) r a) (rb : Reach (previous G x T.val) r b) : a = b := by
  let p := previous G x T.val
  have cmp : Reach p a b ∨ Reach p b a := by
    obtain ⟨i,rfl⟩ := ra
    obtain ⟨j,rfl⟩ := rb
    rcases le_total i j with h|h
    · exact .inl ⟨j-i,by rw [← iterate_add_apply, Nat.sub_add_cancel h]⟩
    exact .inr ⟨i-j,by rw [← iterate_add_apply, Nat.sub_add_cancel h]⟩
  by_contra h
  rcases cmp with h'|h'
  · have hp := h'.tail h
    rw [show p a = x by simp [p,previous,ha,ea]] at hp
    exact hb (T.property.2.anti (T.property.2.path b) hp)
  have hp := h'.tail (Ne.symm h)
  rw [show p b = x by simp [p,previous,hb,eb]] at hp
  exact ha (T.property.2.anti (T.property.2.path a) hp)

variable [Fintype V] [Fintype E]

omit [Fintype V] in
theorem fan_exists [Nonempty E] (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e) (x : V) :
    Nonempty (Fan G x) := by
  let H : Graph V E := ⟨G.head, G.tail⟩
  have hr : Strong H := by
    intro i j
    obtain ⟨q,hq⟩ := hs j i
    refine ⟨q,hq.1,fun v => ?_⟩
    have he : dropAcross H v = -dropAcross G v := by ext; simp [H,dropAcross]
    rw [he, dotProduct_neg, hq.2, neg_sub]
  obtain ⟨T,_,ht⟩ := prune H (drains_univ H hr x)
  obtain ⟨p,hd⟩ := describe_tree H (fun e => (hl e).symm) ht
  have ex (i : V) (hi : i ≠ x) : ∃ e, e ∈ T ∧ H.tail e = i := (hd.out i hi).exists
  choose! f hf he using ex
  refine ⟨f, he, ?_⟩
  have eq : previous G x f = p := by
    ext i
    by_cases h : i = x
    · simp [previous,h,hd.fixed]
    have hu := (hd.edge _ (hf i h)).2
    rw [he i h] at hu
    simpa [previous,h] using hu.symm
  rw [eq]
  exact (rooted_iff H hd).mp ht

def input (G : Graph V E) (x : V) (d : E → ℝ) (c : V → ℝ) (e : E) :=
  if G.tail e = x then d e else c (G.tail e)

theorem branches (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e) (T : Fan G x) :
    ∃ F : Family G, ∀ e, G.tail e = x → ∀ i, i ≠ x →
      incidence F.val i e = input G x (fun j => if j = e then 1 else 0)
        (fun r => incidence F.val r e) (T.val i) := by
  let Z := (univ.erase x).image T.val
  have reach (i : V) : Along G Z x i := by
    apply (T.property.2.path i).back (A := fun a => Along G Z x a) .refl
    intro a ha
    by_cases he : a = x
    · rw [he]; exact .refl
    simp only [previous,ite_eq_right he] at ha
    exact ha.tail ⟨T.val a,mem_image_of_mem _ (mem_erase.mpr ⟨he,mem_univ _⟩),
      rfl,T.property.1 a he⟩
  obtain ⟨w,_,_,hw⟩ := path_prices G hs Z x reach
  obtain ⟨F,hF⟩ := unique_optimum G hs w
  have ex (r : V) (hr : r ≠ x) :
      ∃ b, b ≠ x ∧ G.tail (T.val b) = x ∧ Reach (previous G x T.val) r b ∧ T.val b ∈ F.val r := by
    obtain ⟨p,hd⟩ := describe_tree G hl (hF r).1
    have tree := (rooted_iff G hd).mp (hF r).1
    have step (a : V) (ha : a ≠ r) (hp : Reach p x a) :
        p a ≠ x ∧ G.tail (T.val (p a)) = a ∧ T.val (p a) ∈ F.val r := by
      obtain ⟨e,⟨he,rfl⟩,_⟩ := hd.out a ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp (hw r _ p (hF r) hd e he hp)
      have hn := (mem_erase.mp hb).1
      rw [(hd.edge _ he).2,T.property.1 _ hn]
      exact ⟨hn,rfl,he⟩
    obtain ⟨hn,he,hmem⟩ := step x hr.symm .refl
    refine ⟨p x,hn,he,?_,hmem⟩
    apply (tree.path (p x)).back
      (A := fun a => Reach p x a → Reach (previous G x T.val) r a) (fun _ => .refl) _ .step
    intro a ha hp
    by_cases he : a = r
    · rw [he]; exact .refl
    obtain ⟨hne,heq,_⟩ := step a he hp
    have hh := fan_step T hne
    rw [heq] at hh
    exact (ha (hp.trans .step)).trans hh
  have iff (r b : V) (hb : G.tail (T.val b) = x) (hm : T.val b ∈ F.val r)
      (e : E) (he : G.tail e = x) : e ∈ F.val r ↔ T.val b = e :=
    ⟨fun h => (tree_rows G hl (hF r).1 x).2 _ hm hb _ h he, fun h => h ▸ hm⟩
  refine ⟨F,fun e he i hi => ?_⟩
  obtain ⟨a,ha,ea,ra,hm⟩ := ex i hi
  by_cases h : G.tail (T.val i) = x
  · have eq := first_unique T ha hi ea h ra .refl
    subst a
    simp [incidence,input,h,iff _ _ ea hm e he]
  obtain ⟨b,hb,eb,rb,hm'⟩ := ex _ h
  have eq := first_unique T ha hb ea eb ra ((fan_step T hi).trans rb)
  subst b
  simp [incidence,input,h,iff _ _ ea hm e he,iff _ _ eb hm' e he]

end FormalChemResearch.FancherHorowitz
