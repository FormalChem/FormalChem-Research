import Conjectures.FancherHorowitz.FixedWDAndSI1.QAdaptive

/-! Transport along an arbitrary permutation, using the same source-first
convention for rates, flows, and data as in the tree definitions. -/

open Finset Relation
namespace FancherHorowitz.FixedWDAndSI1.N5
noncomputable section
variable {N : ℕ} {G : Fin N → Fin N → Prop}

def reindex {α : Type} (e : Equiv.Perm (Fin N)) (x : Fin N → Fin N → α) :=
  fun i j => x (e.symm i) (e.symm j)

def datum (e : Equiv.Perm (Fin N)) (d : Fin N × Fin N → ℝ) :=
  fun ij : Fin N × Fin N => d (e.symm ij.1, e.symm ij.2)

variable (e : Equiv.Perm (Fin N))

@[simp] theorem reindex_inv {α : Type} (x : Fin N → Fin N → α) :
    reindex e.symm (reindex e x) = x := by funext i j; simp [reindex]

@[simp] theorem inv_reindex {α : Type} (x : Fin N → Fin N → α) :
    reindex e (reindex e.symm x) = x := by funext i j; simp [reindex]

@[simp] theorem inv_data (d : Fin N × Fin N → ℝ) :
    datum e (datum e.symm d) = d := by funext ⟨i,j⟩; simp [datum]

theorem connected_map (h : ∀ a b, ReflTransGen G a b) :
    ∀ a b, ReflTransGen (reindex e G) a b := by
  intro a b
  simpa [Function.onFun] using (h (e.symm a) (e.symm b)).lift e
    (show ∀ i j, G i j → reindex e G (e i) (e j) by simp [reindex])

theorem circ_map {q : Fin N → Fin N → ℝ} (hq : Circulation G q) :
    Circulation (reindex e G) (reindex e q) := by
  refine ⟨fun _ _ => hq.nonneg _ _, fun _ _ => hq.support _ _, fun a => ?_⟩
  unfold reindex
  rw [e.symm.sum_comp (q _), e.symm.sum_comp (fun j => q j _), hq.balance]

theorem independent_map {q : Fin N → Fin N → ℝ} {v : Fin N → ℝ}
    (hi : IndependentFlowSupport v q) :
    IndependentFlowSupport (v ∘ e.symm) (reindex e q) := by
  intro z hs hb hu
  have hz : reindex e.symm z = 0 := by
    refine hi _ (fun a b h => hs (e a) (e b) ?_) (fun a => ?_) (fun a => ?_)
    · intro hab
      exact h (mem_filter.mpr ⟨mem_univ _, by simpa [reindex] using (mem_filter.mp hab).2⟩)
    · simp only [reindex, Equiv.symm_symm, Equiv.sum_comp e (z _), Equiv.sum_comp e (fun j => z j (e a)), hb]
    · simpa [reindex] using (Equiv.sum_comp e (fun b => z (e a) b *
        ((v ∘ e.symm) (e a) - (v ∘ e.symm) b))).trans (hu (e a))
  funext i j
  simpa [reindex] using congrFun (congrFun hz (e.symm i)) (e.symm j)

theorem independent_iff (q : Fin N → Fin N → ℝ) (v : Fin N → ℝ) :
    IndependentFlowSupport (v ∘ e.symm) (reindex e q) ↔ IndependentFlowSupport v q :=
  ⟨fun h => by simpa [Function.comp_def] using independent_map e.symm h,
   independent_map e⟩

private theorem iterate_map (p : Fin N → Fin N) (k : ℕ) (v : Fin N) :
    ((fun u => e (p (e.symm u)))^[k]) v = e ((p^[k]) (e.symm v)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp

def rows (r : Fin N) : RootedTree G (e.symm r) ≃ RootedTree (reindex e G) r where
  toFun T :=
    ⟨fun u => e (T.parent (e.symm u)), by simp [T.root_fixed],
      fun u hu => by simpa [reindex] using T.valid_edge (e.symm u) (e.symm.injective.ne hu),
      fun u => by simp [iterate_map, T.reaches_root]⟩
  invFun T :=
    ⟨fun u => e.symm (T.parent (e u)), by simp [T.root_fixed],
      fun u hu => by
        have h := T.valid_edge (e u) (fun he => hu (e.injective (he.trans (e.apply_symm_apply r).symm)))
        simpa [reindex] using h,
      fun u => (iterate_map e.symm T.parent N u).trans (congrArg e.symm (T.reaches_root (e u)))⟩
  left_inv T := RootedTree.ext (by funext u; simp)
  right_inv T := RootedTree.ext (by funext u; simp)

private theorem uses_map {r : Fin N} (T : RootedTree G (e.symm r)) (u v : Fin N) :
    ((rows e r) T).usesEdge (u,v) = T.usesEdge (e.symm u,e.symm v) := by
  simp only [RootedTree.usesEdge, rows, Equiv.coe_fn_mk, e.symm.injective.ne_iff]
  congr 1
  rw [← e.eq_symm_apply]

def families : TreeFamily G ≃ TreeFamily (reindex e G) where
  toFun α r := rows e r (α (e.symm r))
  invFun β r := ⟨fun u => e.symm ((β (e r)).parent (e u)), by simp [(β _).root_fixed],
    fun u hu => by simpa [reindex] using (β (e r)).valid_edge (e u) (e.injective.ne hu),
    fun u => (iterate_map e.symm _ N u).trans (by simp [(β _).reaches_root])⟩
  left_inv α := by funext r; apply RootedTree.ext; funext u; simp [rows]; exact congrArg (fun i => (α i).parent u) (e.symm_apply_apply r)
  right_inv β := by funext r; apply RootedTree.ext; funext u; simp [rows]; exact congrArg (fun i => (β i).parent u) (e.apply_symm_apply r)

theorem unique_map (α : TreeFamily G) :
    IsUniquelyConstructable (reindex e G) (families e α) ↔ IsUniquelyConstructable G α := by
  have hm (β : TreeFamily G) (a b : Fin N) :
      edgeMultiset (families e β) (a,b) = edgeMultiset β (e.symm a,e.symm b) := by
    unfold edgeMultiset
    apply card_bij' (fun i _ => e.symm i) (fun i _ => e i) <;>
      simp [families, uses_map]
    intro i h
    exact (congrArg (fun j => (β j).usesEdge (e.symm a,e.symm b)) (e.symm_apply_apply i)).trans h
  constructor
  · intro h β he
    apply (families e).injective
    apply h
    funext ⟨a,b⟩
    rw [hm, hm, he]
  · intro h γ he
    obtain ⟨β,rfl⟩ := (families e).surjective γ
    apply congrArg (families e)
    apply h
    funext ⟨a,b⟩
    simpa [hm] using congrFun he (e a,e b)

theorem factor_map (α : TreeFamily G) (d : Fin N × Fin N → ℝ) (r : Fin N) :
    G_factor (datum e d) (families e α) r = G_factor d α (e.symm r) := by
  unfold G_factor
  exact Fintype.sum_equiv (Equiv.prodCongr e.symm e.symm) _ _
    (fun ⟨a,b⟩ => by simp [M_mat, families, uses_map, datum])

theorem energy_map (α : TreeFamily G) (q : Fin N → Fin N → ℝ)
    (v : Fin N → ℝ) (d : Fin N × Fin N → ℝ) :
    circulationEnergy (reindex e q) (v ∘ e.symm) (datum e d) (families e α) =
    circulationEnergy q v d α := by
  exact Fintype.sum_equiv e.symm _ _ fun a => Fintype.sum_equiv e.symm _ _ fun b => by
    simp only [reindex, Function.comp_apply, factor_map, datum]

def Wins (G : Fin N → Fin N → Prop) (q : Fin N → Fin N → ℝ) (v : Fin N → ℝ)
    (d : Fin N × Fin N → ℝ) : Prop :=
  ∃ α : TreeFamily G, IsUniquelyConstructable G α ∧ 0 ≤ circulationEnergy q v d α

theorem wins_iff (q : Fin N → Fin N → ℝ) (v : Fin N → ℝ) (d : Fin N × Fin N → ℝ) :
    Wins (reindex e G) (reindex e q) (v ∘ e.symm) (datum e d) ↔ Wins G q v d := by
  unfold Wins
  rw [← (families (G := G) e).exists_congr_right]
  simp only [unique_map, energy_map]

theorem adaptive_iff (v : Fin N → ℝ) (d : Fin N × Fin N → ℝ) :
    AdaptiveBound (reindex e G) (v ∘ e.symm) (datum e d) ↔ AdaptiveBound G v d := by
  have h (p : Fin N → Fin N → ℝ) (hp : p ∈ CirculationSimplex G) :
      reindex e p ∈ CirculationSimplex (reindex e G) := by
    refine ⟨circ_map e hp.1, ?_⟩
    exact (Fintype.sum_equiv e.symm _ _ fun a => e.symm.sum_comp (p (e.symm a))).trans hp.2
  constructor
  · exact fun H q hq => (wins_iff e q v d).mp (H _ (h q hq))
  · intro H p hp
    have hq : reindex e.symm p ∈ CirculationSimplex G := by
      refine ⟨by simpa using circ_map e.symm hp.1, ?_⟩
      exact (Fintype.sum_equiv e _ _ fun a => Equiv.sum_comp e (p (e a))).trans hp.2
    have hw := (wins_iff (G := G) e _ v d).mpr (H _ hq)
    simpa [Wins] using hw

variable [DecidableRel G]
instance : DecidableRel (reindex e G) := fun a b => inferInstanceAs (Decidable (G (e.symm a) (e.symm b)))

theorem arcMixture_iff (q : Fin N → Fin N → ℝ) (v : Fin N → ℝ) :
    ArcMixture (reindex e G) (reindex e q) (v ∘ e.symm) ↔ ArcMixture G q v := by
  rw [← forall_data_iff_arcMixture, ← forall_data_iff_arcMixture]
  constructor
  · exact fun h d => (wins_iff e q v d).mp (h _)
  · intro h d
    have hw := (wins_iff (G := G) e q v (datum e.symm d)).mpr (h _)
    simpa [Wins] using hw

omit [DecidableRel G] in
private theorem wt_map (W : Fin N → Fin N → ℝ) (r) (T : RootedTree G (e.symm r)) :
    treeWeight (reindex e W) (rows e r T) = treeWeight W T := by
  unfold treeWeight
  refine prod_equiv e.symm (fun u => ?_) (fun u _ => ?_)
  · simp [e.symm.injective.ne_iff]
  · simp [reindex, rows]

set_option maxHeartbeats 800000 in
theorem conjectureC_iff (W : Fin N → Fin N → ℝ) (d : Fin N × Fin N → ℝ) :
    ConjectureC (reindex e G) (reindex e W) (datum e d) ↔ ConjectureC G W d := by
  have ht (r) : treeSum (reindex e G) (reindex e W) r = treeSum G W (e.symm r) := by
    unfold treeSum
    rw [← (rows (G := G) e r).sum_comp]
    simp only [wt_map]
  have hs (r) : steadyState (reindex e G) (reindex e W) r = steadyState G W (e.symm r) := by
    simp only [steadyState, ht, e.symm.sum_comp (treeSum G W)]
  have hf (r) : F_vec (reindex e G) (reindex e W) (datum e d) r = F_vec G W d (e.symm r) := by
    refine Fintype.sum_equiv (Equiv.prodCongr e.symm e.symm) _ _ ?_
    rintro ⟨a,b⟩
    unfold P_mat
    rw [ht, ← (rows (G := G) e r).sum_comp]
    simp [wt_map, datum, uses_map]
  have hl (r) : logResponse (reindex e G) (reindex e W) (datum e d) r =
      logResponse G W d (e.symm r) := by
    simp only [logResponse, hf, hs, e.symm.sum_comp (fun i => steadyState G W i * F_vec G W d i)]
  have hu (θ : TreeFamily (reindex e G) → ℝ) :
      UniqueWeights (reindex e G) θ ↔ UniqueWeights G (θ ∘ families e) := by
    unfold UniqueWeights
    rw [← (families (G := G) e).forall_congr_right (q := fun σ => 0 ≤ θ σ),
        ← (families (G := G) e).forall_congr_right
          (q := fun σ => ¬ IsUniquelyConstructable _ σ → θ σ = 0),
        ← (families (G := G) e).sum_comp]
    simp only [unique_map, Function.comp_apply]
  let E := Equiv.arrowCongr (families (G := G) e).symm (Equiv.refl ℝ)
  refine E.exists_congr fun θ => and_congr (hu θ) (e.symm.forall_congr fun r => ?_)
  rw [hl, ← (families (G := G) e).sum_comp]
  apply iff_of_eq
  apply congrArg (Eq _)
  apply sum_congr rfl
  intro α _
  simp only [hs, factor_map, e.symm.sum_comp (fun i => steadyState G W i * G_factor d α i)]
  rfl

end
end FancherHorowitz.FixedWDAndSI1.N5
