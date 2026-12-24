import Conjectures.FancherHorowitz.BipartiteGate2.Localization

/-! Transporting a dominant family between two completions of the same
positive support. The roots need not all lie in a single active component. -/

open Function Relation
namespace FancherHorowitz.BipartiteGate2
noncomputable section
open FixedWDAndSI1

variable {N : ℕ} {G H : Fin N → Fin N → Prop} {q : MatrixData N}

theorem Flow.reverse (hq : Flow G q) {x y} (h : ReflTransGen (Active q) x y) :
    ReflTransGen (Active q) y x := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact (hq.back he).trans ih

private theorem import_tree (hg : Flow G q) {β : TreeFamily H}
    (hr : Respects q β) (r : Fin N) (T : RootedTree G r) :
    ∃ U : RootedTree G r,
      (∀ x, ReflTransGen (Active q) x r → U.parent x = (β r).parent x) ∧
      ∀ x, ¬ReflTransGen (Active q) x r → U.parent x = T.parent x :=
  splice (P := fun x => ReflTransGen (Active q) x r) (β r) T .refl .refl
    (fun x hx hn => (hg.back (hr r x hn hx)).trans hx)
    (fun x hx hn => hg.edge (hr r x hn hx))

theorem agree_on_active [DecidableRel G] (hConn : ∀ a b, ReflTransGen G a b)
    (hg : Flow G q) (hh : Flow H q) {β : TreeFamily H} (hb : IsDominant H β)
    (hr : Respects q β) :
    ∃ α : TreeFamily G, IsDominant G α ∧ Respects q α ∧
      ∀ r x, ReflTransGen (Active q) x r → (α r).parent x = (β r).parent x := by
  classical
  obtain ⟨L,hL⟩ := csf_integerDominates ((all_N_dominant_iff_csf H β).mp hb)
  let w : MatrixData N := fun e => (L e.1 e.2 : ℝ)
  obtain ⟨α,ha,hs,hopt⟩ := exists_respecting hConn hg w
  refine ⟨α,ha,hs,fun r => ?_⟩
  obtain ⟨A,hi,ho⟩ := import_tree hg hr r (α r)
  obtain ⟨B,hj,hp⟩ := import_tree hh hs r (β r)
  have hle := hopt r A (by
    intro x hx
    by_cases hm : ReflTransGen (Active q) x r
    · rw [hi x hm]
      exact iff_of_true (hs r x hx hm) (hr r x hx hm)
    · rw [ho x hm])
  have he : cutTreeScore A w + cutTreeScore B w =
      cutTreeScore (α r) w + cutTreeScore (β r) w := by
    simp only [cutTreeScore,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : ReflTransGen (Active q) x r
    · rw [hi x hx,hj x hx,add_comm]
    · rw [ho x hx,hp x hx]
  have heq : B = β r := by
    by_contra hn
    have hlt : cutTreeScore B w < cutTreeScore (β r) w := by
      have h := Int.lt_of_add_one_le (hL r B hn)
      simp only [cutTreeScore,w]
      exact_mod_cast h
    linarith only [he,hle,hlt]
  intro x hx
  rw [← hj x hx,heq]

private theorem energy_congr (hg : Flow G q) (hh : Flow H q)
    {α : TreeFamily G} {β : TreeFamily H} (ha : IsDominant G α) (hb : IsDominant H β)
    (hs : Respects q α) (hr : Respects q β)
    (he : ∀ r x, ReflTransGen (Active q) x r → (α r).parent x = (β r).parent x)
    (S : Finset (Fin N)) (d : MatrixData N) :
    energy S d q α = energy S d q β := by
  let g (r) := G_factor d α r - G_factor d β r
  have eq (a b) (h : Active q a b) : g a = g b := by
    have erase (i : Fin N) : Finset.univ.erase i = Finset.univ.filter (fun j => j ≠ i) :=
      by ext; simp
    simp only [g,G_factor_eq_cutTreeScore,cutTreeScore,erase,Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : ReflTransGen (Active q) x a
    · simp only [he a x hx,he b x (hx.tail h),sub_self]
    · have hxa : x ≠ a := by rintro rfl; exact hx .refl
      have hxb : x ≠ b := by rintro rfl; exact hx (hg.back h)
      simp [hxa,hxb,outside_agree hg ha hs h x hx,outside_agree hh hb hr h x hx]
  rw [← sub_eq_zero,energy,energy,← Finset.sum_sub_distrib,
    ← hg.telescopes (fun x => cutIndicator S x * g x)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rcases (hg.nonneg e).eq_or_lt with hz|hp
  · simp [← hz]
  · rw [← eq e.1 e.2 hp]
    simp only [cost,g]
    ring

/-- Local trees transfer with exactly the same energy, even if the connecting
arcs and all their costs change. -/
theorem transfer [DecidableRel G] (hConn : ∀ a b, ReflTransGen G a b)
    (hg : Flow G q) (hh : Flow H q) {β : TreeFamily H} (hb : IsDominant H β)
    (hr : Respects q β) (S : Finset (Fin N)) (d : MatrixData N) :
    ∃ α : TreeFamily G, IsDominant G α ∧ Respects q α ∧ energy S d q α = energy S d q β := by
  obtain ⟨α,ha,hs,he⟩ := agree_on_active hConn hg hh hb hr
  exact ⟨α,ha,hs,energy_congr hg hh ha hb hs hr he S d⟩

end
end FancherHorowitz.BipartiteGate2
