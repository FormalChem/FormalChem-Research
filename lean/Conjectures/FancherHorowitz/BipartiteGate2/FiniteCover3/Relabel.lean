import Conjectures.FancherHorowitz.BipartiteGate2.Dual

/-! Equivariance of the mixed potential, including the mixture itself.
The permutation may relabel both sides simultaneously. -/

namespace FancherHorowitz.BipartiteGate2.FiniteCover3
noncomputable section

variable {N : ℕ} {G H : Fin N → Fin N → Prop}
    (e : Equiv.Perm (Fin N)) (hg : ∀ x y, G x y ↔ H (e x) (e y))

include hg in
private def rename (α : TreeFamily G) : TreeFamily H := fun r =>
  let T := α (e.symm r)
  let p x := e (T.parent (e.symm x))
  have hp : Function.Semiconj e T.parent p := fun x => by simp [p]
  ⟨p,by simp [p,T.root_fixed],
    fun x hx => by
      simpa [p] using (hg _ _).mp (T.valid_edge (e.symm x) (e.symm.injective.ne hx)),
    fun x => by simpa [T.reaches_root] using (hp.iterate_right N (e.symm x)).symm⟩

/-- Conjugate every parent map and move its root by the same permutation. -/
def familyEquiv : TreeFamily G ≃ TreeFamily H where
  toFun := rename e hg
  invFun := rename e.symm (fun x y => by simpa using (hg (e.symm x) (e.symm y)).symm)
  left_inv α := by
    funext r
    apply RootedTree.ext
    funext x
    simpa [rename] using congrArg (fun y => (α y).parent x) (e.symm_apply_apply r)
  right_inv α := by
    funext r
    apply RootedTree.ext
    funext x
    simpa [rename] using congrArg (fun y => (α y).parent x) (e.apply_symm_apply r)

private theorem uses (α : TreeFamily G) (r x y : Fin N) :
    (familyEquiv e hg α (e r)).usesEdge (e x,e y) = (α r).usesEdge (x,y) := by
  have he := congrArg (fun z => (α z).parent x) (e.symm_apply_apply r)
  simp [familyEquiv,rename,RootedTree.usesEdge,e.injective.ne_iff,he]

private theorem counts (α : TreeFamily G) (x y : Fin N) :
    edgeMultiset (familyEquiv e hg α) (e x,e y) = edgeMultiset α (x,y) := by
  simp only [edgeMultiset,Finset.card_filter]
  rw [← Equiv.sum_comp e]
  simp only [uses e hg]

private theorem unique_iff (α : TreeFamily G) :
    IsUniquelyConstructable H (familyEquiv e hg α) ↔ IsUniquelyConstructable G α := by
  constructor
  · intro hu β he
    apply (familyEquiv e hg).injective
    apply hu
    funext p
    obtain ⟨x,hx⟩ := e.surjective p.1
    obtain ⟨y,hy⟩ := e.surjective p.2
    rw [show p = (e x,e y) from Prod.ext hx.symm hy.symm,counts,counts,he]
  · intro hu β he
    obtain ⟨γ,rfl⟩ := (familyEquiv e hg).surjective β
    apply congrArg (familyEquiv e hg)
    apply hu
    funext ⟨x,y⟩
    rw [← counts e hg γ,← counts e hg α,he]

variable [DecidableRel G] [DecidableRel H]

private theorem weights_iff {θ : TreeFamily G → ℝ} {η : TreeFamily H → ℝ}
    (hθ : ∀ α, η (familyEquiv e hg α) = θ α) :
    UniqueWeights H η ↔ UniqueWeights G θ := by
  unfold UniqueWeights
  rw [← (familyEquiv e hg).forall_congr_right,← (familyEquiv e hg).forall_congr_right,
    ← (familyEquiv e hg).sum_comp]
  simp only [hθ,unique_iff e hg]

/-- In particular, this transports arbitrary independent permutations on
the three left vertices and on the complement, with no connectivity or
cardinality assumption on the graph. -/
theorem mixed_relabel_iff {S T : Finset (Fin N)} {d u : MatrixData N}
    {θ : TreeFamily G → ℝ} {η : TreeFamily H → ℝ} {ψ φ : Fin N → ℝ}
    (hs : ∀ x, e x ∈ T ↔ x ∈ S) (hd : ∀ x y, u (e x,e y) = d (x,y))
    (hθ : ∀ α, η (familyEquiv e hg α) = θ α) (hp : ∀ x, φ (e x) = ψ x) :
    MixedBinaryCutPotential H T u η φ ↔ MixedBinaryCutPotential G S d θ ψ := by
  have factor (α : TreeFamily G) (x) :
      G_factor u (familyEquiv e hg α) (e x) = G_factor d α x := by
    unfold G_factor
    apply Fintype.sum_equiv (e.prodCongr e).symm
    rintro ⟨a,b⟩
    obtain ⟨i,rfl⟩ := e.surjective a
    obtain ⟨j,rfl⟩ := e.surjective b
    simp [M_mat,uses e hg,hd]
  have mix (x) : (∑ β, η β * G_factor u β (e x)) = ∑ α, θ α * G_factor d α x := by
    rw [← (familyEquiv e hg).sum_comp]
    simp only [factor,hθ]
  unfold MixedBinaryCutPotential
  rw [weights_iff e hg hθ]
  apply and_congr_right
  intro _
  rw [← e.forall_congr_right]
  apply forall_congr'
  intro x
  rw [← e.forall_congr_right]
  simp only [← hg,cutIndicator,hs,hd,mix,hp]

include hg in
theorem mixed_exists_relabel_iff {S T : Finset (Fin N)} {d u : MatrixData N}
    (hs : ∀ x, e x ∈ T ↔ x ∈ S) (hd : ∀ x y, u (e x,e y) = d (x,y)) :
    (∃ η φ, MixedBinaryCutPotential H T u η φ) ↔
      ∃ θ ψ, MixedBinaryCutPotential G S d θ ψ := by
  constructor
  · rintro ⟨η,φ,h⟩
    exact ⟨η ∘ familyEquiv e hg,φ ∘ e,
      (mixed_relabel_iff e hg hs hd (fun _ => rfl) (fun _ => rfl)).mp h⟩
  · rintro ⟨θ,ψ,h⟩
    refine ⟨θ ∘ (familyEquiv e hg).symm,ψ ∘ e.symm,?_⟩
    exact (mixed_relabel_iff e hg hs hd (fun _ => by simp) (fun _ => by simp)).mpr h

end
end FancherHorowitz.BipartiteGate2.FiniteCover3
