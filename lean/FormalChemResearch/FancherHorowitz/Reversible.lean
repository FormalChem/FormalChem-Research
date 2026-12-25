module

public import FormalChemResearch.FancherHorowitz.Gibbs
public import FormalChemResearch.FancherHorowitz.Spanning

@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph
noncomputable section
open Chemlib.Dynamics.DetailedBalance Chemlib.StatisticalMechanics.BoltzmannGibbs
open Gibbs OrderFive
variable {N : ℕ} {G : Fin N → Fin N → Prop} {a b : Fin N}
def undirectedEdge (t : Row G a) := fun i j =>
  (i ≠ a ∧ t.parent i = j) ∨ (j ≠ a ∧ t.parent j = i)
private def shiftParent (t : Row G a) (x : Fin N) := fun i =>
  if i = a ∨ i = x then x else t.parent i

private theorem shift_reaches (T : Row G a) (b : Fin N) (k : ℕ) (v : Fin N)
    (h : T.parent^[k] v = b) : (shiftParent T b)^[k] v = b := by
  induction k generalizing v with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    by_cases hv : v = a ∨ v = b
    · simp [shiftParent, hv, Function.iterate_fixed (show shiftParent T b b = b by simp [shiftParent])]
    · rw [show shiftParent T b v = T.parent v by simp [shiftParent, hv]]
      exact ih _ h

private def shiftRoot (hsym : ∀ i j, G i j → G j i) (T : Row G a) (hne : b ≠ a)
    (hb : T.parent b = a) : Row G b :=
  Row.ofSteps (shiftParent T b) (by simp [shiftParent]) (fun v hv => by

    by_cases ha : v = a
    · subst v
      simpa [shiftParent, hb] using hsym _ _ (T.valid_edge b hne)
    · simpa [shiftParent, ha, hv] using T.valid_edge v ha

    ) (fun v => by
    apply iterate_eq_fixed_of_exists (by simp [shiftParent])

    have reach (k : ℕ) (u : Fin N) (h : T.parent^[k] u = a) :
        ∃ j, (shiftParent T b)^[j] u = b := by
      induction k generalizing u with
      | zero =>
        have hu : u = a := h
        exact ⟨1, by simp [shiftParent, hu]⟩
      | succ k ih =>
        by_cases hu : u = a ∨ u = b
        · exact ⟨1, by simp [shiftParent, hu]⟩
        · obtain ⟨j, hj⟩ := ih _ (by simpa only [Function.iterate_succ_apply] using h)
          exact ⟨j + 1, by simpa [Function.iterate_succ_apply, shiftParent, hu] using hj⟩
    exact reach N v (T.reaches_root v)

    )

private theorem shift_edges (hsym : ∀ u v, G u v → G v u) (T : Row G a)
    (hne : b ≠ a) (hb : T.parent b = a) (u v : Fin N) :
    undirectedEdge (shiftRoot hsym T hne hb) u v ↔ undirectedEdge T u v := by
  change ((u ≠ b ∧ shiftParent T b u = v) ∨ (v ≠ b ∧ shiftParent T b v = u)) ↔ _
  grind [undirectedEdge, shiftParent]

private theorem shift_weight (hsym : ∀ u v, G u v → G v u) (T : Row G a)
    (hne : b ≠ a) (hb : T.parent b = a) (W : Fin N → Fin N → ℝ) (π : Fin N → ℝ)
    (hπ : ∀ v, 0 < π v)
    (h : ∀ u v, G u v → π u * W u v = π v * W v u) :
    rowMass W (shiftRoot hsym T hne hb) / π b = rowMass W T / π a := by
  let S := shiftRoot hsym T hne hb
  have he : (Finset.univ.erase b).erase a = (Finset.univ.erase a).erase b := by
    ext v
    simp [and_comm]
  have hp : (∏ v ∈ (Finset.univ.erase b).erase a, W v (S.parent v)) =
      ∏ v ∈ (Finset.univ.erase a).erase b, W v (T.parent v) := by
    refine Finset.prod_congr he fun v hv => ?_
    have ⟨ha, hv'⟩ := Finset.mem_erase.mp hv
    simp [S, shiftRoot, Row.ofSteps, shiftParent, ha, (Finset.mem_erase.mp hv').1]
  have hba := h b a (hb ▸ T.valid_edge b hne)
  apply (div_eq_div_iff (hπ b).ne' (hπ a).ne').mpr
  change rowMass W S * π a = _
  rw [rowMass, rowMass, Exchange.productScore, Exchange.productScore,
    ← Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ a⟩),
    ← Finset.prod_erase_mul (Finset.univ.erase a) _
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ b⟩), hp, hb]
  simp only [S, shiftRoot, Row.ofSteps, shiftParent, true_or, ite_true]
  linear_combination -(∏ v ∈ (Finset.univ.erase a).erase b, W v (T.parent v)) * hba

theorem reorient_exists (hsym : ∀ u v, G u v → G v u) (T : Row G a)
    (k : ℕ) (hk : T.parent^[k] b = a) :
    ∃ S : Row G b, (∀ u v, undirectedEdge S u v ↔ undirectedEdge T u v) ∧
      ∀ (W : Fin N → Fin N → ℝ) (π : Fin N → ℝ),
        (∀ v, 0 < π v) → (∀ u v, G u v → π u * W u v = π v * W v u) →
        rowMass W S / π b = rowMass W T / π a := by
  induction k generalizing a T with
  | zero =>
    have hab : b = a := hk
    subst a
    exact ⟨T, fun _ _ => Iff.rfl, fun _ _ _ _ => rfl⟩
  | succ k ih =>
    let c := T.parent^[k] b
    by_cases hc : c = a
    · exact ih T hc
    · have hca : T.parent c = a := by simpa only [Function.iterate_succ_apply'] using hk
      let S := shiftRoot hsym T hc hca
      obtain ⟨R, he, hw⟩ := ih S (shift_reaches T c k b rfl)
      exact ⟨R, fun u v => (he u v).trans (shift_edges hsym T hc hca u v),
        fun W π hπ h => (hw W π hπ h).trans (shift_weight hsym T hc hca W π hπ h)⟩

private theorem eq_of_edges_subset (T S : Row G a)
    (h : ∀ v, v ≠ a → undirectedEdge T v (S.parent v)) : S = T := by
  apply Row.ext
  funext v
  by_contra hv
  have step (u : Fin N) (hu : S.parent u ≠ T.parent u) :
      S.parent (S.parent u) ≠ T.parent (S.parent u) := by
    have hua : u ≠ a := by rintro rfl; exact hu (S.root_fixed.trans T.root_fixed.symm)
    rcases h u hua with ⟨_, he⟩ | ⟨_, he⟩
    · exact (hu he.symm).elim
    · intro hh
      have hcycle : S.parent^[2] u = u := hh.trans he
      have hroot : S.parent^[2 * N] u = a := by
        rw [two_mul, Function.iterate_add_apply, S.reaches_root]
      rw [Function.iterate_mul, Function.iterate_fixed hcycle] at hroot
      exact hua hroot
  have diff (k : ℕ) : S.parent (S.parent^[k] v) ≠ T.parent (S.parent^[k] v) := by
    induction k with
    | zero => exact hv
    | succ k ih => rw [Function.iterate_succ_apply']; exact step _ ih
  exact diff N (by rw [S.reaches_root, S.root_fixed, T.root_fixed])

noncomputable def reorient (s : ∀ i j, G i j → G j i) (t : Row G a) (j : Fin N) :=
  Classical.choose (reorient_exists s t N (t.reaches_root j))

private theorem reorient_edges (hsym : ∀ u v, G u v → G v u) (T : Row G a)
    (b u v : Fin N) : undirectedEdge (reorient hsym T b) u v ↔ undirectedEdge T u v :=
  (reorient_exists hsym T N (T.reaches_root b)).choose_spec.1 u v

private theorem reorient_reorient (hsym : ∀ u v, G u v → G v u) (T : Row G a)
    (b : Fin N) : reorient hsym (reorient hsym T b) a = T := by
  apply eq_of_edges_subset T
  intro v hv
  exact (reorient_edges hsym T b _ _).mp
    ((reorient_edges hsym (reorient hsym T b) a _ _).mp (Or.inl ⟨hv, rfl⟩))

private def reorientEquiv (s : ∀ i j, G i j → G j i) (i j : Fin N) : Row G i ≃ Row G j where
  toFun t := reorient s t j
  invFun t := reorient s t i
  left_inv t := reorient_reorient s t j
  right_inv t := reorient_reorient s t i

def symFamily (s : ∀ i j, G i j → G j i) (t : Row G a) : Profile G := reorient s t

theorem symFamily_isDominant (hsym : ∀ u v, G u v → G v u) (T : Row G a) :
    Strict G (symFamily hsym T) := by
  classical
  let W (u v : Fin N) : ℝ := if undirectedEdge T u v then 2 else 1
  have pos (u v : Fin N) : 0 < W u v := by dsimp [W]; split <;> norm_num
  refine ⟨W, fun u v _ => pos u v, fun r S hS => ?_⟩
  have htwo (v : Fin N) (hv : v ∈ Finset.univ.erase r) :
      W v ((symFamily hsym T r).parent v) = 2 :=
    ite_eq_left ((reorient_edges hsym T r _ _).mp (Or.inl ⟨(Finset.mem_erase.mp hv).1, rfl⟩))
  unfold rowMass Exchange.productScore
  apply Finset.prod_lt_prod₀ (fun v _ => pos v (S.parent v))
  · intro v hv
    rw [htwo v hv]
    dsimp [W]
    split <;> norm_num
  · have hex : ∃ v, v ≠ r ∧ ¬undirectedEdge T v (S.parent v) := by
      by_contra! h
      exact hS (eq_of_edges_subset _ S fun v hv => (reorient_edges hsym T r _ _).mpr (h v hv))
    obtain ⟨v, hv, he⟩ := hex
    have hm : v ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩
    exact ⟨v, hm, by rw [htwo v hm]; norm_num [W, he]⟩

variable [DecidableRel G] {W : Fin N → Fin N → ℝ}
def edgeMatrix (H : Fin N → Fin N → Prop) [DecidableRel H] (w : Fin N → Fin N → ℝ) :=
  Matrix.of fun i j => if H i j then w i j else 0
def Reversible (H : Fin N → Fin N → Prop) [DecidableRel H] (w : Fin N → Fin N → ℝ) :=
  ∃ p, (∀ i, 0 < p i) ∧ IsDetailedBalanced (edgeMatrix H w) p

theorem reversible_boltzmann [NeZero N] (β : ℝ) (H : Fin N → ℝ) (hb : 0 < β)
    (h : ∀ i j, edgeMatrix G W j i = Real.exp (-(β * (H i - H j))) * edgeMatrix G W i j) :
    Reversible G W :=
  ⟨boltz β H,boltz_pos β H hb,gibbs_edge_balance β H hb _ h⟩

theorem conjectureADom_detailedBalance (hsym : ∀ u v, G u v → G v u)
    (_hloop : ∀ u, ¬G u u) (hW : ∀ u v, G u v → 0 < W u v)
    (hdb : Reversible G W) (hsum : ∀ r, 0 < partition G W r) :
    StrictHull G W := by
  classical
  rcases isEmpty_or_nonempty (Fin N) with h | h
  · let := h
    let : Unique (Profile G) := Pi.uniqueOfIsEmpty _
    refine ⟨fun _ => 1, fun _ => zero_le_one, fun σ hσ => ?_, by simp, fun r _ => h.elim r⟩
    exact (hσ ⟨fun _ _ => 1, fun u => h.elim u, fun r => h.elim r⟩).elim
  obtain ⟨r₀⟩ := h
  obtain ⟨π, hπ, hb⟩ := hdb

  have hflux (i j) (h : G i j) : π i * W i j = π j * W j i := by
    simpa [edgeMatrix,h,hsym i j h] using hb i j

  have scale (r : Fin N) (T : Row G r₀) :
      rowMass W (reorient hsym T r) / π r = rowMass W T / π r₀ :=
    (reorient_exists hsym T N (T.reaches_root r)).choose_spec.2 W π hπ hflux
  have sumScale (r : Fin N) : partition G W r / π r = partition G W r₀ / π r₀ := by
    simp only [partition, Finset.sum_div]
    exact (Fintype.sum_equiv (reorientEquiv hsym r₀ r) _ _ fun T => (scale r T).symm).symm
  let w (T : Row G r₀) := rowMass W T / partition G W r₀
  have ratio (r : Fin N) (T : Row G r₀) :
      rowMass W (reorient hsym T r) / partition G W r = w T := by
    calc
      _ = (rowMass W (reorient hsym T r) / π r) / (partition G W r / π r) :=
        (div_div_div_cancel_right₀ (hπ r).ne' _ _).symm
      _ = w T := by rw [scale, sumScale, div_div_div_cancel_right₀ (hπ r₀).ne']
  let θ (σ : Profile G) : ℝ := ∑ T, if symFamily hsym T = σ then w T else 0
  have push (f : Profile G → ℝ) :
      (∑ σ, θ σ * f σ) = ∑ T, w T * f (symFamily hsym T) := by
    simp only [θ, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun T _ => by simp
  refine ⟨θ, fun σ => Finset.sum_nonneg fun T _ => ?_, fun σ hσ => ?_, ?_, fun r e => ?_⟩
  · split
    · unfold w rowMass Exchange.productScore
      exact div_nonneg (Finset.prod_nonneg fun v hv =>
        (hW _ _ (T.valid_edge v (Finset.mem_erase.mp hv).1)).le) (hsum r₀).le
    · exact le_rfl
  · refine Finset.sum_eq_zero fun T _ => ?_
    have he : symFamily hsym T ≠ σ := fun he => hσ (he ▸ symFamily_isDominant hsym T)
    simp [he]
  · have mass := push (fun _ => 1)
    simp only [mul_one, w, ← Finset.sum_div] at mass
    rw [mass]
    exact div_self (hsum r₀).ne'
  · rw [push, prob, Finset.sum_div]
    refine (Fintype.sum_equiv (reorientEquiv hsym r₀ r) _ _ fun T => ?_).symm
    change w T * (if (reorient hsym T r).usesEdge e then 1 else 0) =
      (if (reorient hsym T r).usesEdge e then rowMass W (reorient hsym T r) else 0) /
        partition G W r
    split <;> simp [ratio]

variable (hsym : ∀ u v, G u v → G v u) (hloop : ∀ u, ¬G u u)
  (hW : ∀ u v, G u v → 0 < W u v) (hdb : Reversible G W)
  (hsum : ∀ r, 0 < partition G W r)

include hsym hloop hW hdb hsum in
theorem conjectureA_detailedBalance : Hull G W :=
  (conjectureADom_detailedBalance hsym hloop hW hdb hsum).toConjectureA

include hsym hloop hW hdb hsum in
theorem conjectureB_detailedBalance : CenteredHull G W :=
  (conjectureA_iff_conjectureB hsum).mp (conjectureA_detailedBalance hsym hloop hW hdb hsum)

include hsym hloop hW hdb hsum in
theorem conjectureC_detailedBalance (d : Fin N × Fin N → ℝ) : ClassBound G W d := by
  obtain ⟨p,hp,he⟩ := conjectureA_detailedBalance hsym hloop hW hdb hsum
  have h (i) : mean G W d i = ∑ A, p A * totalData d A i := by
    simp only [mean,he,Finset.sum_mul,totalData,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  exact ⟨p,hp,fun i j => by simp only [h,mul_sub,Finset.sum_sub_distrib]⟩
end

end FormalChemResearch.FancherHorowitz.FiniteGraph
