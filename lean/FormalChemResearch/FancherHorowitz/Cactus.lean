module

public import FormalChemResearch.FancherHorowitz.Rings

@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph
open Relation Finset
variable {n : ℕ} {G : Fin n → Fin n → Prop} {S : Finset (Fin n)}

/-- A construction on arbitrary labels. The base case includes vertices,
edges and bidirected cycles, with no assumptions on unused labels. -/
inductive CactusOn : Finset (Fin n) → (Fin n → Fin n → Prop) → Prop
  | piece (S : Finset (Fin n)) (R : Fin n → Fin n → Prop)
      (supp : ∀ ⦃x y⦄, R x y → x ∈ S ∧ y ∈ S)
      (hl : ∀ x, ¬ R x x) (sym : ∀ ⦃x y⦄, R x y → R y x)
      (deg : ∀ x, (exits R {x}).card ≤ 2)
      (hc : ∀ x ∈ S, ∀ y ∈ S, ReflTransGen R x y) : CactusOn S R
  | join {A B : Finset (Fin n)} {L R : Fin n → Fin n → Prop} (s : Fin n)
      (inter : A ∩ B = {s}) (left : CactusOn A L) (right : CactusOn B R) :
      CactusOn (A ∪ B) (fun x y => L x y ∨ R x y)

abbrev BuiltFromCactusBlocks (H : Fin n → Fin n → Prop) := CactusOn univ H

theorem CactusOn.properties (h : CactusOn S G) :
    BlockForest G ∧ (∀ ⦃x y⦄, G x y → x ∈ S ∧ y ∈ S) ∧ (∀ x, ¬ G x x) ∧
      ∀ x ∈ S, ∀ y ∈ S, ReflTransGen G x y := by
  induction h with
  | piece S R h l s d c => exact ⟨.block R s d,h,l,c⟩
  | @join A B L R s inter _ _ hL hR =>
    obtain ⟨ml,sl,ll,cl⟩ := hL
    obtain ⟨mr,sr,lr,cr⟩ := hR
    have sep (x) (hx : x ∈ B) : x = s ∨ x ∉ A := or_iff_not_imp_left.mpr fun hn ha =>
      hn (mem_singleton.mp (inter ▸ mem_inter.mpr ⟨ha,hx⟩))
    have m : s ∈ A ∩ B := by simp [inter]
    obtain ⟨ha,hb⟩ := mem_inter.mp m
    refine ⟨.join s (· ∈ A) (fun {_ _} e => ⟨.inr (sl e).1,.inr (sl e).2⟩)
      (fun {_ _} e => ⟨sep _ (sr e).1,sep _ (sr e).2⟩) ml mr,?_,?_,?_⟩
    · rintro x y (g|g)
      · exact ⟨mem_union_left _ (sl g).1,mem_union_left _ (sl g).2⟩
      exact ⟨mem_union_right _ (sr g).1,mem_union_right _ (sr g).2⟩
    · exact fun i g => g.elim (ll i) (lr i)
    intro x hx y hy
    apply ReflTransGen.trans (b := s)
    · rcases mem_union.mp hx with h|h
      · exact ReflTransGen.mono (fun _ _ => Or.inl) x s (cl x h s ha)
      exact ReflTransGen.mono (fun _ _ => Or.inr) x s (cr x h s hb)
    rcases mem_union.mp hy with h|h
    · exact ReflTransGen.mono (fun _ _ => Or.inl) s y (cl s ha y h)
    exact ReflTransGen.mono (fun _ _ => Or.inr) s y (cr s hb y h)

theorem conjectures_cactus_blocks [DecidableRel G] (h : BuiltFromCactusBlocks G)
    (W : Fin n → Fin n → ℝ) (hp : ∀ i j, G i j → 0 < W i j) : AllHulls G W := by
  obtain ⟨m,_,hl,hc⟩ := h.properties
  exact allHulls_minorFree hl (fun x y => hc x (mem_univ _) y (mem_univ _)) (cactus_minorFree m) W hp

theorem conjectureADom_of_cactus_blocks [DecidableRel G] (h : BuiltFromCactusBlocks G)
    (W : Fin n → Fin n → ℝ) (hp : ∀ i j, G i j → 0 < W i j) : StrictHull G W :=
  (conjectures_cactus_blocks h W hp).1

end FormalChemResearch.FancherHorowitz.FiniteGraph
