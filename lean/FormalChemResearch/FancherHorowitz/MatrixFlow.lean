module

public import FormalChemResearch.FancherHorowitz.Rows

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
open Finset Relation
noncomputable section
variable {N : ℕ} {G : Fin N → Fin N → Prop}

structure Balanced (H : Fin N → Fin N → Prop) (p : Fin N → Fin N → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ p i j
  support : ∀ i j, ¬ H i j → p i j = 0
  balance : ∀ i, ∑ j, p i j = ∑ j, p j i

def positivePairs (p : Fin N → Fin N → ℝ) :=
  Finset.filter (fun x : Fin N × Fin N => 0 < p x.fst x.snd) univ

def drift (v : Fin N → ℝ) (p : Fin N → Fin N → ℝ) :=
  fun i => ∑ j, p i j * (v i - v j)

def IndependentMatrix (v : Fin N → ℝ) (p : Fin N → Fin N → ℝ) :=
  ∀ z : Fin N → Fin N → ℝ, (∀ i j, (i,j) ∉ positivePairs p → z i j = 0) →
    (∀ i, ∑ j, z i j = ∑ j, z j i) → (∀ i, ∑ j, z i j * (v i - v j) = 0) → z = 0

def totalData (d : Fin N × Fin N → ℝ) (A : Profile G) :=
  fun i => ∑ a, entry A i a * d a

def parentData {i : Fin N} (T : Row G i) (d : Fin N × Fin N → ℝ) :=
  ∑ j ∈ univ.erase i, d (j,T.parent j)

theorem totalData_parent (d : Fin N × Fin N → ℝ) (A : Profile G) (i : Fin N) :
    totalData d A i = parentData (A i) d := by
  simp [totalData, Fintype.sum_prod_type, entry, Row.usesEdge, parentData, ite_and,
    ite_mul]
  rw [← Finset.sum_erase_add _ _ (mem_univ i), ite_eq_left rfl, add_zero, ← sum_erase_eq_sub (mem_univ i)]
  exact sum_congr rfl fun _ h => ite_eq_right (mem_erase.mp h).1

def payoff (q : Fin N → Fin N → ℝ) (v : Fin N → ℝ) (d : Fin N × Fin N → ℝ) (A : Profile G) :=
  ∑ i, ∑ j, q i j * ((v i - v j) * (totalData d A i + d (i,j)))

def reindex {α : Type} (e : Equiv.Perm (Fin N)) (p : Fin N → Fin N → α) :=
  fun i j => p (e.symm i) (e.symm j)

def datum (e : Equiv.Perm (Fin N)) (d : Fin N × Fin N → ℝ) :=
  fun a : Fin N × Fin N => d (e.symm a.fst,e.symm a.snd)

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

theorem circ_map {q : Fin N → Fin N → ℝ} (hq : Balanced G q) :
    Balanced (reindex e G) (reindex e q) := by
  refine ⟨fun _ _ => hq.nonneg _ _, fun _ _ => hq.support _ _, fun a => ?_⟩
  unfold reindex
  rw [e.symm.sum_comp (q _), e.symm.sum_comp (fun j => q j _), hq.balance]

theorem independent_map {q : Fin N → Fin N → ℝ} {v : Fin N → ℝ}
    (hi : IndependentMatrix v q) :
    IndependentMatrix (v ∘ e.symm) (reindex e q) := by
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
    IndependentMatrix (v ∘ e.symm) (reindex e q) ↔ IndependentMatrix v q :=
  ⟨fun h => by simpa [Function.comp_def] using independent_map e.symm h,
   independent_map e⟩

theorem iterate_map (p : Fin N → Fin N) (k : ℕ) (v : Fin N) :
    ((fun u => e (p (e.symm u)))^[k]) v = e ((p^[k]) (e.symm v)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp

def rows (r : Fin N) : Row G (e.symm r) ≃ Row (reindex e G) r where
  toFun t := Row.ofSteps (fun i => e (t.parent (e.symm i))) (by simp [t.root_fixed])
    (fun i h => by simpa [reindex] using t.valid_edge _ (e.symm.injective.ne h))
    (fun i => by simp [iterate_map,t.reaches_root])
  invFun t := Row.ofSteps (fun i => e.symm (t.parent (e i))) (by simp [t.root_fixed])
    (fun i h => by
      have hi := t.valid_edge (e i) (fun he => h (e.injective (he.trans (e.apply_symm_apply r).symm)))
      simpa [reindex] using hi)
    (fun i => (iterate_map e.symm _ N i).trans (congrArg e.symm (t.reaches_root (e i))))
  left_inv _ := Row.ext (by funext i; simp [Row.ofSteps])
  right_inv _ := Row.ext (by funext i; simp [Row.ofSteps])

private theorem uses_map {r : Fin N} (T : Row G (e.symm r)) (u v : Fin N) :
    ((rows e r) T).usesEdge (u,v) = T.usesEdge (e.symm u,e.symm v) := by
  simp only [Row.usesEdge, rows, Row.ofSteps, Equiv.coe_fn_mk, e.symm.injective.ne_iff]
  congr 1
  rw [← e.eq_symm_apply]

def families : Profile G ≃ Profile (reindex e G) where
  toFun t := fun i => rows e i (t (e.symm i))
  invFun t i := Row.ofSteps (fun j => e.symm ((t (e i)).parent (e j))) (by simp [(t _).root_fixed])
    (fun j h => by simpa [reindex] using (t (e i)).valid_edge (e j) (e.injective.ne h))
    (fun j => (iterate_map e.symm _ N j).trans (by simp [(t _).reaches_root]))

  left_inv α := by funext r; apply Row.ext; funext u; simp [rows, Row.ofSteps]; exact congrArg (fun i => (α i).parent u) (e.symm_apply_apply r)
  right_inv β := by funext r; apply Row.ext; funext u; simp [rows, Row.ofSteps]; exact congrArg (fun i => (β i).parent u) (e.apply_symm_apply r)

theorem unique_map (α : Profile G) :
    Identifiable (reindex e G) (families e α) ↔ Identifiable G α := by
  have hm (β : Profile G) (a b : Fin N) :
      edgeMultiset (families e β) (a,b) = edgeMultiset β (e.symm a,e.symm b) := by
    change (univ.filter fun i => (families e β i).usesEdge (a,b)).card = (univ.filter fun i => (β i).usesEdge (e.symm a,e.symm b)).card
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

theorem factor_map (α : Profile G) (d : Fin N × Fin N → ℝ) (r : Fin N) :
    totalData (datum e d) (families e α) r = totalData d α (e.symm r) := by
  unfold totalData
  exact Fintype.sum_equiv (Equiv.prodCongr e.symm e.symm) _ _
    (fun ⟨a,b⟩ => by simp [entry, families, uses_map, datum])

theorem energy_map (α : Profile G) (q : Fin N → Fin N → ℝ)
    (v : Fin N → ℝ) (d : Fin N × Fin N → ℝ) :
    payoff (reindex e q) (v ∘ e.symm) (datum e d) (families e α) =
    payoff q v d α := by
  exact Fintype.sum_equiv e.symm _ _ fun a => Fintype.sum_equiv e.symm _ _ fun b => by
    simp only [reindex, Function.comp_apply, factor_map, datum]

def Wins (H : Fin N → Fin N → Prop) (q : Fin N → Fin N → ℝ) (v : Fin N → ℝ)
    (d : Fin N × Fin N → ℝ) :=
  ∃ A : Profile H, Identifiable H A ∧ 0 ≤ payoff q v d A

theorem wins_iff (q : Fin N → Fin N → ℝ) (v : Fin N → ℝ) (d : Fin N × Fin N → ℝ) :
    Wins (reindex e G) (reindex e q) (v ∘ e.symm) (datum e d) ↔ Wins G q v d := by
  unfold Wins
  rw [← (families (G := G) e).exists_congr_right]
  simp only [unique_map, energy_map]

end

end FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
