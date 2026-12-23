import Conjectures.FancherHorowitz.FixedWDAndSI1.K5Orbital.Trees

namespace FancherHorowitz.FixedWDAndSI1.K5Orbital

variable (π : Equiv.Perm V)

private theorem iterate_conjugate (p : V → V) (u : V) :
    ((fun v => π (p (π.symm v)))^[5]) u = π ((p^[5]) (π.symm u)) := by
  have h : Function.Semiconj π p (fun v => π (p (π.symm v))) := by
    intro v
    simp
  simpa only [Equiv.apply_symm_apply] using (h.iterate_right 5 (π.symm u)).symm

def relabelTree (r : V) : RootedTree G (π.symm r) ≃ RootedTree G r where
  toFun T := ⟨fun u => π (T.parent (π.symm u)),
    by simp [T.root_fixed],
    fun u hu => by
      have h : π.symm u ≠ T.parent (π.symm u) :=
        T.valid_edge _ (π.symm.injective.ne hu)
      simpa [G, completeDigraph] using π.injective.ne h,
    fun u => by simp [iterate_conjugate, T.reaches_root]⟩
  invFun T := ⟨fun u => π.symm (T.parent (π u)),
    by simp [T.root_fixed],
    fun u hu => by
      have h : π u ≠ T.parent (π u) :=
        T.valid_edge _ (by simpa using π.injective.ne hu)
      simpa [G, completeDigraph] using π.symm.injective.ne h,
    fun u => (iterate_conjugate π.symm T.parent u).trans
      (congrArg π.symm (T.reaches_root (π u)))⟩
  left_inv T := RootedTree.ext (by funext u; simp)
  right_inv T := RootedTree.ext (by funext u; simp)

def relabel (σ : TreeFamily G) : TreeFamily G :=
  fun r => relabelTree π r (σ (π.symm r))

@[simp] theorem relabel_cancel (σ : TreeFamily G) :
    relabel π.symm (relabel π σ) = σ := by
  funext r
  apply RootedTree.ext
  funext v
  simp [relabel, relabelTree]
  exact congrArg (fun k => (σ k).parent v) (π.symm_apply_apply r)

theorem relabel_multiset (σ : TreeFamily G) (u v : V) :
    edgeMultiset (relabel π σ) (u,v) = edgeMultiset σ (π.symm u, π.symm v) := by
  refine Finset.card_equiv π.symm fun r => ?_
  rw [Finset.mem_filter, Finset.mem_filter]
  simp [RootedTree.usesEdge, relabel, relabelTree,
    π.eq_symm_apply]
  exact decide_eq_true_iff

theorem relabel_unique {σ : TreeFamily G} (h : IsUniquelyConstructable G σ) :
    IsUniquelyConstructable G (relabel π σ) := by
  intro τ ht
  have he : relabel π.symm τ = σ := by
    apply h
    funext ⟨u,v⟩
    rw [relabel_multiset, ht, relabel_multiset]
    simp
  rw [← he]
  exact (relabel_cancel π.symm τ).symm

private theorem weight (r : V) (T : RootedTree G (π.symm r)) (W : V → V → ℝ) :
    treeWeight W (relabelTree π r T) = treeWeight (fun u v => W (π u) (π v)) T := by
  refine Finset.prod_equiv π.symm (fun u => ?_) (fun u _ => ?_)
  · simp [π.symm.injective.ne_iff]
  · simp [relabelTree]

theorem relabel_dominant {σ : TreeFamily G} (h : IsDominant G σ) :
    IsDominant G (relabel π σ) := by
  obtain ⟨W, hp, hm⟩ := h
  refine ⟨fun u v => W (π.symm u) (π.symm v),
    fun _ _ huv => hp _ _ (π.symm.injective.ne huv), ?_⟩
  intro r T hT
  obtain ⟨U, rfl⟩ := (relabelTree π r).surjective T
  have hne : U ≠ σ (π.symm r) := fun h => hT (congrArg (relabelTree π r) h)
  simpa only [relabel, weight, Equiv.symm_apply_apply] using hm (π.symm r) U hne

end FancherHorowitz.FixedWDAndSI1.K5Orbital
