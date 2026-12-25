module

public import FormalChemResearch.CatalysisHopfERK.Conservation
public import FormalChemResearch.CatalysisHopfERK.Bound
public import FormalChemResearch.CatalysisHopfERK.Channels
public import FormalChemResearch.CatalysisHopfERK.Jacobian
public import FormalChemResearch.CatalysisHopfERK.RootsFull
public import FormalChemResearch.CatalysisHopfERK.RootsKonZero

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

theorem active_insertZero {k : Rates (Fin 17)} (hk : PosRates k) : Active (insertZero k) := by
  refine ⟨le_rfl, ?_⟩
  intro i hi
  fin_cases i <;> norm_num [insertZero] at * <;> apply hk

theorem ratio_on_classFull {k : Rates (Fin 18)} (hk : PosRates k) (c : State) :
    Set.InjOn (fun x : State => x 1 / x 2)
      {x | erkFullNet.PosCompatClass c x ∧ erkFullNet.IsPosEquilibrium k x} := by
  rintro x ⟨hx,ex⟩ y ⟨hy,ey⟩ hr
  exact ratio_injective (show Active k from ⟨(hk 4).le, fun i _ => hk i⟩) hx.1 hy.1
    ((stationary_iff k x).mp ex.2) ((stationary_iff k y).mp ey.2)
    (((classFull x c).mp hx.2).trans ((classFull y c).mp hy.2).symm) hr

theorem ratio_on_classKonZero {k : Rates (Fin 17)} (hk : PosRates k) (c : State) :
    Set.InjOn (fun x : State => x 1 / x 2)
      {x | erkKonZeroNet.PosCompatClass c x ∧ erkKonZeroNet.IsPosEquilibrium k x} := by
  rintro x ⟨hx,ex⟩ y ⟨hy,ey⟩ hr
  exact ratio_injective (active_insertZero hk) hx.1 hy.1
    ((stationary_iff_deleted k x).mp ex.2) ((stationary_iff_deleted k y).mp ey.2)
    (((classKonZero x c).mp hx.2).trans ((classKonZero y c).mp hy.2).symm) hr

/-- The equilibrium-count clause of Conjecture 5.10 already fails for the full model. -/
theorem full_refutes_three_state_bound :
    ¬ ∀ (k : Rates (Fin 18)) (c : State), PosRates k → IsPos c → ∀ S : Finset State,
      (∀ x ∈ S, erkFullNet.PosCompatClass c x ∧ erkFullNet.IsPosEquilibrium k x) → S.card ≤ 3 := by
  classical
  intro h
  obtain ⟨k,c,x,hk,hc,_,hi,hx⟩ := erkFull_five_posEquilibria
  have bound := h k c hk hc (Finset.univ.image x) (by
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact hx i)
  rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin] at bound
  omega

open RatesCurve Polynomial

theorem erkFull_atMost_five_posEquilibria {k : Rates (Fin 18)} (hk : PosRates k)
    {c : State} (hc : IsPos c) (S : Finset State)
    (hyp : ∀ x ∈ S, erkFullNet.PosCompatClass c x ∧ erkFullNet.IsPosEquilibrium k x) :
    S.card ≤ 5 := by
  have ha : Active k := ⟨(hk 4).le,fun i _ => hk i⟩
  have ht : TopTerm (A k) 1 :=
    ((TopTerm.const (mul_pos (hk 4) (add_pos (hk 16) (hk 17)))).mul TopTerm.var).plus
      (by rw [natDegree_C]; decide)
  apply class_count ha (regular ha ht) hc S
  intro x hx
  obtain ⟨h,he⟩ := hyp x hx
  exact ⟨he.1,(stationary_iff k x).mp he.2,(classFull x c).mp h.2⟩

theorem erkKonZero_atMost_three_posEquilibria {k : Rates (Fin 17)} (hk : PosRates k)
    {c : State} (hc : IsPos c) (S : Finset State)
    (hyp : ∀ x ∈ S, erkKonZeroNet.PosCompatClass c x ∧ erkKonZeroNet.IsPosEquilibrium k x) :
    S.card ≤ 3 := by
  have ha := active_insertZero hk
  have ht : TopTerm (A (insertZero k)) 0 := by
    unfold A
    rw [show insertZero k 4 = 0 by rfl, zero_mul, map_zero, zero_mul, zero_add]
    exact TopTerm.const (mul_pos (hk 16) (hk 14))
  apply class_count ha (regular ha ht) hc S
  intro x hx
  obtain ⟨h,he⟩ := hyp x hx
  exact ⟨he.1,(stationary_iff_deleted k x).mp he.2,(classKonZero x c).mp h.2⟩

theorem exhaustive {n : ℕ} {P : State → Prop} (x : Fin n → State) (hi : Function.Injective x)
    (h : ∀ i, P (x i)) (bound : ∀ T : Finset State, (∀ y ∈ T, P y) → T.card ≤ n)
    (y : State) : P y ↔ ∃ i, y = x i := by
  classical
  refine ⟨fun hy => ?_, by rintro ⟨i,rfl⟩; exact h i⟩
  let T := Finset.univ.image x
  have hc : T.card = n := by
    unfold T
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]
  have hm : y ∈ T := by
    by_contra hn
    have hb := bound (insert y T) (by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact h i)
    rw [Finset.card_insert_of_notMem hn,hc] at hb
    omega
  obtain ⟨i,_,hxy⟩ := Finset.mem_image.mp hm
  exact ⟨i,hxy.symm⟩

theorem IndexOne.not_left {J : Matrix Nine Nine ℂ} (h : IndexOne J) :
    ¬ ∀ z : ℂ, J.charpoly.IsRoot z → z.re < 0 := by
  intro hall
  have hc := h.1
  have pos : 0 < (J.charpoly.roots.filter (fun z => 0 < z.re)).card := by omega
  obtain ⟨z,hz⟩ := Multiset.card_pos_iff_exists_mem.mp pos
  obtain ⟨hz,hp⟩ := Multiset.mem_filter.mp hz
  exact hp.not_ge (hall z (Polynomial.isRoot_of_mem_roots hz)).le

namespace FullWitness

theorem family (u : Fin 5 → ℝ) (hu : ∀ i, u i ∈ Set.Ioo (lo i) (hi i))
    (hp : ∀ i, poly (u i) = 0) :
    Function.Injective (point ∘ u) ∧
    ∀ y, erkFullNet.PosCompatClass (point (u 0)) y ∧ erkFullNet.IsPosEquilibrium rates y ↔
      ∃ i, y = point (u i) := by
  have facts := fun i => physical (hu i) (hp i)
  have mono : StrictMono u := fun i j hij =>
    (hu i).2.trans ((separated hij).trans (hu j).1)
  have inj : Function.Injective (point ∘ u) := by
    intro i j hij
    apply mono.injective
    rw [← (facts i).2.2, ← (facts j).2.2]
    change point (u i) = point (u j) at hij
    rw [hij]
  refine ⟨inj,exhaustive (point ∘ u) inj (fun i => ?_)
    (erkFull_atMost_five_posEquilibria rates_pos (facts 0).1.1)⟩
  exact ⟨⟨(facts i).1.1,compatFull _ _ ((facts i).2.1.trans (facts 0).2.1.symm)⟩,
    (facts i).1⟩

theorem unique_in_interval {i : Fin 5} {x y : ℝ} (hx : x ∈ Set.Ioo (lo i) (hi i))
    (px : poly x = 0) (hy : y ∈ Set.Ioo (lo i) (hi i)) (py : poly y = 0) : x = y := by
  have roots (j : Fin 5) : ∃ u ∈ Set.Ioo (lo j) (hi j), poly u = 0 ∧ (j = i → u = y) := by
    by_cases h : j = i
    · subst j; exact ⟨y,hy,py,fun _ => rfl⟩
    obtain ⟨u,hu,pu⟩ := isolated j
    exact ⟨u,hu,pu,fun e => (h e).elim⟩
  choose u hu hp using roots
  have facts := fun j => physical (hu j) (hp j).1
  have fx := physical hx px
  obtain ⟨j,hj⟩ := ((family u hu (fun j => (hp j).1)).2 (point x)).mp
    ⟨⟨fx.1.1,compatFull _ _ (fx.2.1.trans (facts 0).2.1.symm)⟩,fx.1⟩
  have eq : x = u j := by rw [← fx.2.2, ← (facts j).2.2,hj]
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((hx.2.trans ((separated h).trans (hu j).1)).ne eq)
  · exact eq.trans ((hp j).2 h.symm)
  · exact False.elim (((hu j).2.trans ((separated h).trans hx.1)).ne eq.symm)

end FullWitness

namespace KonZeroWitness

theorem family (u : Fin 3 → ℝ) (hu : ∀ i, u i ∈ Set.Ioo (lo i) (hi i))
    (hp : ∀ i, poly (u i) = 0) :
    Function.Injective (point ∘ u) ∧
    ∀ y, erkKonZeroNet.PosCompatClass (point (u 0)) y ∧ erkKonZeroNet.IsPosEquilibrium rates y ↔
      ∃ i, y = point (u i) := by
  have facts := fun i => physical (hu i) (hp i)
  have mono : StrictMono u := fun i j hij =>
    (hu i).2.trans ((separated hij).trans (hu j).1)
  have inj : Function.Injective (point ∘ u) := by
    intro i j hij
    apply mono.injective
    rw [← (facts i).2.2, ← (facts j).2.2]
    change point (u i) = point (u j) at hij
    rw [hij]
  refine ⟨inj,exhaustive (point ∘ u) inj (fun i => ?_)
    (erkKonZero_atMost_three_posEquilibria rates_pos (facts 0).1.1)⟩
  exact ⟨⟨(facts i).1.1,compatKonZero _ _ ((facts i).2.1.trans (facts 0).2.1.symm)⟩,
    (facts i).1⟩

theorem unique_in_interval {i : Fin 3} {x y : ℝ} (hx : x ∈ Set.Ioo (lo i) (hi i))
    (px : poly x = 0) (hy : y ∈ Set.Ioo (lo i) (hi i)) (py : poly y = 0) : x = y := by
  have roots (j : Fin 3) : ∃ u ∈ Set.Ioo (lo j) (hi j), poly u = 0 ∧ (j = i → u = y) := by
    by_cases h : j = i
    · subst j; exact ⟨y,hy,py,fun _ => rfl⟩
    obtain ⟨u,hu,pu⟩ := isolated j
    exact ⟨u,hu,pu,fun e => (h e).elim⟩
  choose u hu hp using roots
  have facts := fun j => physical (hu j) (hp j).1
  have fx := physical hx px
  obtain ⟨j,hj⟩ := ((family u hu (fun j => (hp j).1)).2 (point x)).mp
    ⟨⟨fx.1.1,compatKonZero _ _ (fx.2.1.trans (facts 0).2.1.symm)⟩,fx.1⟩
  have eq : x = u j := by rw [← fx.2.2, ← (facts j).2.2,hj]
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((hx.2.trans ((separated h).trans (hu j).1)).ne eq)
  · exact eq.trans ((hp j).2 h.symm)
  · exact False.elim (((hu j).2.trans ((separated h).trans hx.1)).ne eq.symm)

end KonZeroWitness

end CatalysisHopfERK.ERK
