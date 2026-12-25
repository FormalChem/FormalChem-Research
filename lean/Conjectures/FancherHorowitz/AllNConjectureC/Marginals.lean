import Conjectures.FancherHorowitz.AllNConjectureC.Harmonic

/-! For a prescribed source, one distribution on unique families reproduces
all edge marginals out of that source, for all roots simultaneously. -/

open Finset Function Relation
namespace FancherHorowitz.AllNConjectureC
open FixedWDAndSI1.AllNSI1
noncomputable section
variable {N : ℕ} {G : Fin N → Fin N → Prop} {x : Fin N}

private theorem first_unique (T : RootedTree (swap G) x) {a b r : Fin N}
    (ha : a ≠ x) (hb : b ≠ x) (ea : T.parent a = x) (eb : T.parent b = x)
    (pa : Reach T.parent r a) (pb : Reach T.parent r b) : a = b := by
  have cmp : Reach T.parent a b ∨ Reach T.parent b a := by
    obtain ⟨i,rfl⟩ := pa
    obtain ⟨j,rfl⟩ := pb
    rcases le_total i j with h|h
    · exact .inl ⟨j-i,by rw [← iterate_add_apply,Nat.sub_add_cancel h]⟩
    exact .inr ⟨i-j,by rw [← iterate_add_apply,Nat.sub_add_cancel h]⟩
  by_contra h
  rcases cmp with p|p
  · have hp := p.tail h
    rw [ea] at hp
    exact hb ((parent_tree T).anti ((parent_tree T).path b) hp)
  have hp := p.tail (Ne.symm h)
  rw [eb] at hp
  exact ha ((parent_tree T).anti ((parent_tree T).path a) hp)

private theorem branches [DecidableRel G] (hc : ∀ i j, ReflTransGen G i j) (x : Fin N) :
    ∃ A : RootedTree (swap G) x → TreeFamily G,
      (∀ T, IsUniquelyConstructable G (A T)) ∧
      ∀ b, BranchLabels (fun T i => M_mat (A T) i (x,b)) (fun i => if i = b then 1 else 0) := by
  have ex (T : RootedTree (swap G) x) :
      ∃ α : TreeFamily G, IsUniquelyConstructable G α ∧
        ∀ r, r ≠ x → (α r).parent x ≠ x ∧ T.parent ((α r).parent x) = x ∧
          Reach T.parent r ((α r).parent x) := by
    let H (a b) := b ≠ x ∧ T.parent b = a
    have hr (i) : ReflTransGen H x i := by
      apply ((parent_tree T).path i).back (A := fun a => ReflTransGen H x a) .refl
      intro a ha
      by_cases e : a = x
      · rw [e]
      exact ha.tail ⟨e,rfl⟩
    have hs (a b) (h : H a b) : G a b := h.2 ▸ (show G (T.parent b) b from T.valid_edge b h.1)
    obtain ⟨α,hu,hp⟩ := prescribe_paths hc hs hr
    refine ⟨α,hu,fun r h => ⟨(hp r x h.symm .refl).1,(hp r x h.symm .refl).2,?_⟩⟩
    apply ((parent_tree (α r)).path ((α r).parent x)).back
      (A := fun a => Reach (α r).parent x a → Reach T.parent r a)
      (fun _ => .refl) _ .step
    intro a ha p
    by_cases he : a = r
    · rw [he]; exact .refl
    exact (ha (p.trans .step)).trans ⟨1,(hp r a he p).2⟩
  choose A hu hp using ex
  refine ⟨A,hu,fun b T i hi => ?_⟩
  obtain ⟨hne,he,hr⟩ := hp T i hi
  by_cases h : T.parent i = x
  · have eq := first_unique T hne hi he h hr .refl
    simp [input,h,M_mat,RootedTree.usesEdge,hi.symm,eq]
  obtain ⟨hne',he',hr'⟩ := hp T _ h
  have eq := first_unique T hne hne' he he' hr (Reach.step.trans hr')
  simp [input,h,M_mat,RootedTree.usesEdge,hi.symm,Ne.symm h,eq]

variable [DecidableRel G]

private theorem dual_sum (W : Fin N → Fin N → ℝ) (v c : Fin N → ℝ) (x : Fin N) :
    (∑ i, adjObs G W v i * c i) =
      ∑ i, (v i - v x) * ∑ j, balFlux G W j i * (c i - c j) := by
  let u i := v i - v x
  have he (i j) : v i - v j = u i - u j := by unfold u; ring
  have hx : u x = 0 := sub_self _
  simp only [adjObs,he,hx,sub_zero,mul_sub,sum_sub_distrib,sub_mul,← Finset.sum_mul,balFlux_stationary]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    ring
  · simp only [Finset.mul_sum,Finset.sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold u; ring

private theorem expected
    (W : Fin N → Fin N → ℝ) (v : Fin N → ℝ) (b : Fin N)
    (c : RootedTree (swap G) x → Fin N → ℝ) (hz : ∀ T, c T x = 0)
    (hc : BranchLabels c (fun i => if i = b then 1 else 0)) :
    let w := swap (balFlux G W)
    (∑ T, treeWeight w T * ∑ i, adjObs G W v i * c T i) =
      treeSum (swap G) w x * (balFlux G W x b * (v b - v x)) := by
  intro w
  let d (i : Fin N) : ℝ := if i = b then 1 else 0
  have hs (a z) (h : ¬ swap G a z) : w a z = 0 := by
    change ¬ G z a at h
    simp [w,balFlux,h]
  have hrow (i) (hi : i ≠ x) :
      (∑ T, treeWeight w T * ∑ j, w i j * (c T i - c T j)) =
        treeSum (swap G) w x * (w i x * d i) := by
    have h := harmonic c d hc w hs hi
    have aux (T) : (∑ j, w i j * (c T i - input x d (c T) i j)) =
        (∑ j, w i j * (c T i - c T j)) - w i x * d i := by
      rw [← add_sum_erase _ _ (mem_univ x),
          ← add_sum_erase _ (fun j => w i j * (c T i - c T j)) (mem_univ x)]
      have eq : (∑ j ∈ univ.erase x, w i j * (c T i - input x d (c T) i j)) =
          ∑ j ∈ univ.erase x, w i j * (c T i - c T j) :=
        sum_congr rfl fun j hj => by rw [input,ite_eq_right (mem_erase.mp hj).1]
      rw [eq,input,ite_eq_left rfl,hz]
      ring
    simp only [aux,mul_sub (treeWeight w _),sum_sub_distrib,← Finset.sum_mul] at h
    exact sub_eq_zero.mp h
  simp_rw [dual_sum (G := G) W v _ x]
  conv_lhs => enter [2,T]; rw [Finset.mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ i, (v i - v x) * (treeSum (swap G) w x * (w i x * d i)) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i = x
      · simp [hi]
      rw [← hrow i hi,Finset.mul_sum]
      exact sum_congr rfl fun T _ => mul_left_comm _ _ _
    _ = _ := by simp [d,mul_ite,w,swap]; ring

/-- The distribution depends on the source and rates alone. Its support
consists of families realizing prescribed paths from the source. -/
theorem source_marginals (hc : ∀ i j, ReflTransGen G i j)
    (W : Fin N → Fin N → ℝ) (hW : ∀ a b, G a b → 0 < W a b) (x : Fin N) :
    ∃ θ : TreeFamily G → ℝ, UniqueWeights G θ ∧
      ∀ r b, P_mat G W r (x,b) = ∑ α, θ α * M_mat α r (x,b) := by
  classical
  have : NeZero N := ⟨Nat.ne_of_gt (Nat.zero_le x.val |>.trans_lt x.isLt)⟩
  obtain ⟨A,hu,hl⟩ := branches hc x
  let w := swap (balFlux G W)
  let z := treeSum (swap G) w x
  have hw (i j) (h : swap G i j) : 0 < w i j := by
    change G j i at h
    change 0 < balFlux G W j i
    rw [balFlux,ite_eq_left h]
    exact mul_pos (treeSum_pos_of_connected G W hc hW j) (hW _ _ h)
  have hz : 0 < z := treeSum_pos_of_connected _ w
    (fun a b => ReflTransGen.swap a b (hc b a)) hw x
  let p (T : RootedTree (swap G) x) := treeWeight w T / z
  let θ (α : TreeFamily G) := ∑ T with A T = α, p T
  have int (f : TreeFamily G → ℝ) :
      (∑ α, θ α * f α) = (∑ T, treeWeight w T * f (A T)) / z := by
    rw [← sum_fiberwise univ A (fun T => treeWeight w T * f (A T)),sum_div]
    exact sum_congr rfl fun α _ => by
      unfold θ
      rw [Finset.sum_mul,sum_div]
      exact sum_congr rfl fun T hT => by simp only [(mem_filter.mp hT).2,p,div_mul_eq_mul_div]
  refine ⟨θ,⟨fun α => sum_nonneg fun T _ => div_nonneg (prod_nonneg fun i hi =>
    (hw _ _ (T.valid_edge i (mem_erase.mp hi).1)).le) hz.le,?_,?_⟩,?_⟩
  · intro α hn
    exact sum_eq_zero fun T hT => (hn ((mem_filter.mp hT).2 ▸ hu T)).elim
  · simpa [show (∑ T : RootedTree (swap G) x, treeWeight w T) = z from rfl,
      div_self hz.ne'] using int (fun _ => 1)
  intro r b
  let u (i : Fin N) : ℝ := (if r = i then 1 else 0) - (if x = i then 1 else 0)
  have dot (f : Fin N → ℝ) : (∑ i, u i * f i) = f r - f x := by
    simp [u,sub_mul,ite_mul,sum_sub_distrib]
  obtain ⟨v,hv⟩ := adjObs_surjective_zeroSum G W hc hW u (by simp [u,sum_sub_distrib])
  have he := adjoint_edge_identity_all_N G W (fun i j h => (hW i j h).le) v x b
  rw [hv,dot,show P_mat G W x (x,b) = 0 by simp [P_mat],sub_zero] at he
  have h := expected W v b (fun T i => M_mat (A T) i (x,b)) (fun T => by simp [M_mat]) (hl b)
  change (∑ T, treeWeight w T * ∑ i, adjObs G W v i * M_mat (A T) i (x,b)) =
    z * (balFlux G W x b * (v b - v x)) at h
  have hdot (T) : (∑ i, u i * M_mat (A T) i (x,b)) = M_mat (A T) r (x,b) := by
    rw [dot,show M_mat (A T) x (x,b) = 0 by simp [M_mat],sub_zero]
  simp only [hv,hdot] at h
  rw [int (fun α => M_mat α r (x,b)),h,he,mul_div_cancel_left₀ _ hz.ne']

end
end FancherHorowitz.AllNConjectureC
