module

public import FormalChemResearch.FancherHorowitz.CutBound

@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.Cuts
open Function Relation OrderFive
noncomputable section
variable {N : ℕ} {G : Fin N → Fin N → Prop}

variable {a b c : Fin N}

theorem change_root (T : Row G c) (hne : a ≠ c) (he : G c b)
    (hit : ∃ k, (T.parent^[k]) b = a) :
    ∃ U : Row G a, (∀ d, parentData U d + d (a,T.parent a) =
      parentData T d + d (c,b)) ∧ U.parent c = b := by
  let p := update (update T.parent c b) a a
  have ha : p a = a := update_self _ _ _
  have hc : p c = b := by simp [p,hne.symm]
  have other (x) (hx : x ≠ a) (hy : x ≠ c) : p x = T.parent x := by
    simp [p,hx,hy]
  have along (k y) (h : (T.parent^[k]) y = a) : ∃ j, (p^[j]) y = a := by
    induction k generalizing y with
    | zero => exact ⟨0,h⟩
    | succ k ih =>
      by_cases hya : y = a
      · exact ⟨0,hya⟩
      have hyc : y ≠ c := by
        rintro rfl
        exact hne (h.symm.trans (iterate_fixed T.root_fixed _))
      obtain ⟨j,hj⟩ := ih (T.parent y) (by simpa only [iterate_succ_apply] using h)
      exact ⟨j+1,by rw [iterate_succ_apply,other _ hya hyc,hj]⟩
  obtain ⟨j,hj⟩ := along _ _ hit.choose_spec
  have fromC : ∃ m, (p^[m]) c = a := ⟨j+1,by rw [iterate_succ_apply,hc,hj]⟩
  have reach (k y) (h : (T.parent^[k]) y = c) : ∃ j, (p^[j]) y = a := by
    induction k generalizing y with
    | zero => exact (show y = c from h).symm ▸ fromC
    | succ k ih =>
      by_cases hya : y = a
      · exact ⟨0,hya⟩
      by_cases hyc : y = c
      · rw [hyc]; exact fromC
      obtain ⟨i,hi⟩ := ih (T.parent y) (by simpa only [iterate_succ_apply] using h)
      exact ⟨i+1,by rw [iterate_succ_apply,other _ hya hyc,hi]⟩
  have valid (x) (hx : x ≠ a) : G x (p x) := by
    by_cases hy : x = c
    · rwa [hy,hc]
    rw [other _ hx hy]
    exact T.valid_edge x hy
  let U : Row G a := ⟨p,⟨ha,fun x => reach N x (T.reaches_root x)⟩,valid⟩
  refine ⟨U,fun d => ?_,hc⟩
  have hsum : ∑ x, d (x,if x = a then T.parent a else p x) =
      ∑ x, d (x,if x = c then b else T.parent x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x = a
    · simp [hx,hne]
    by_cases hy : x = c
    · simp [hy,hne.symm,hc]
    simp [hx,hy,other _ hx hy]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a),
    ← Finset.sum_erase_add _ (fun x => d (x,if x = c then b else T.parent x))
      (Finset.mem_univ c)] at hsum
  have part (r y : Fin N) (f : Fin N → Fin N) :
      (∑ x ∈ Finset.univ.erase r, d (x, if x = r then y else f x)) =
        ∑ x ∈ Finset.univ.erase r, d (x, f x) :=
    Finset.sum_congr rfl fun x hx => by rw [ite_eq_right (Finset.mem_erase.mp hx).1]
  simpa only [part,ite_true,parentData,U] using hsum

theorem change_root_unique_in (T : Row G c) (hne : a ≠ c)
    (hb : b ≠ c) (he : G c b) (hi : ∀ i, G i c → i = a) :
    ∃ U : Row G a, ∀ d, parentData U d + d (a,c) = parentData T d + d (c,b) := by
  have hit (k y) (h : (T.parent^[k]) y = c) (hy : y ≠ c) :
      T.parent a = c ∧ ∃ j, (T.parent^[j]) y = a := by
    induction k generalizing y with
    | zero => exact (hy h).elim
    | succ k ih =>
      by_cases heq : T.parent y = c
      · have hya := hi y (heq ▸ T.valid_edge y hy)
        exact ⟨hya ▸ heq,0,hya⟩
      obtain ⟨ha,j,hj⟩ := ih _ (by simpa only [iterate_succ_apply] using h) heq
      exact ⟨ha,j+1,by rw [iterate_succ_apply,hj]⟩
  obtain ⟨ha,h⟩ := hit N b (T.reaches_root b) hb
  obtain ⟨U,hu,_⟩ := change_root T hne he h
  exact ⟨U,fun d => by simpa only [ha] using hu d⟩

/-- At a right vertex with a unique incoming arc the unrestricted maximum
d-score family already satisfies every two-step inequality through it. -/
theorem unique_in_potential [DecidableRel G] (hConn : ∀ i j, ReflTransGen G i j)
    (S : Finset (Fin N)) (hG : PureBipartite G S)
    (hin : ∀ r, r ∉ S → ∃! a, G a r) (d : Fin N × Fin N → ℝ) :
    ∃ α : Profile G, Strict G α ∧ ∃ ψ, BinaryCutPotential G S d α ψ := by
  classical
  obtain ⟨α,hα,opt⟩ := lexicographic_dominance (trees_of_strongly_connected hConn) d 0 0
  have ex (r) : ∃ a, r ∉ S → G a r ∧ ∀ i, G i r → i = a := by
    by_cases hr : r ∈ S
    · exact ⟨r,fun hn => (hn hr).elim⟩
    obtain ⟨a,ha,hu⟩ := hin r hr
    exact ⟨a,fun _ => ⟨ha,hu⟩⟩
  choose p hp using ex
  let ψ (r) := if r ∈ S then 0 else -(totalData d α (p r) + d (p r,r))
  refine ⟨α,hα,ψ,fun i j he => ?_⟩
  by_cases hi : i ∈ S
  · have hj := (hG i j he).mp hi
    have hu := (hp j hj).2 i he
    simp only [ψ,cutIndicator,ite_eq_left hi,ite_eq_right hj,← hu]
    linarith
  · have hj := not_not.mp (mt (hG i j he).mpr hi)
    have hpi := (hG _ _ (hp i hi).1).mpr hi
    obtain ⟨U,hu⟩ := change_root_unique_in (α i) (show p i ≠ i from fun h => hi (h ▸ hpi))
      (fun h => hi (h ▸ hj)) he (hp i hi).2
    simp only [ψ,cutIndicator,ite_eq_left hj,ite_eq_right hi,totalData_parent]
    linarith only [hu d,(opt (p i) U).1]

open Gibbs Matrix Finset
variable [DecidableRel G]

def stationaryLaw (H : Fin N → Fin N → Prop) [DecidableRel H] (W : Fin N → Fin N → ℝ) :=
  fun i => partition H W i / ∑ j, partition H W j

theorem cut_eq8 {S : Finset (Fin N)} {d : Fin N × Fin N → ℝ} {A : Profile G}
    (hc : ∀ i j, ReflTransGen G i j) (hb : BinaryCutBound G S d A)
    (W : Fin N → Fin N → ℝ) (hp : ∀ i j, G i j → 0 < W i j) :
    let π := stationaryLaw G W
    let Q := fun i => adjObs G W (cutIndicator S) i / π i
    observable π Q (center π (mean G W d)) ≤ observable π Q (center π (totalData d A)) := by
  intro π Q
  let u := adjObs G W (cutIndicator S)
  have pos (i) : 0 < π i := by
    have ht := Gibbs.treeSum_pos G W hp ⟨fun r => (trees_of_strongly_connected hc r).some⟩
    exact div_pos (ht i) (sum_pos (fun j _ => ht j) ⟨i,mem_univ _⟩)
  have hz : ∑ i, u i = 0 := by
    simp only [u,adjObs,drift,mul_sub,sum_sub_distrib,sub_eq_zero]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [← sum_mul,← sum_mul,balFlux_stationary]
  have ev (x : Fin N → ℝ) : observable π Q (center π x) = ∑ i, u i * x i := by
    change (∑ i, π i * (u i / π i) * (x i - π ⬝ᵥ x)) = _
    simp only [mul_div_cancel₀ _ (pos _).ne',mul_sub,sum_sub_distrib,← sum_mul,hz,zero_mul,sub_zero]
  rw [ev,ev]
  exact hb W fun i j h => (hp i j h).le

theorem bipartite_unique_in_eq8 (hc : ∀ i j, ReflTransGen G i j)
    (S : Finset (Fin N)) (hg : PureBipartite G S) (hin : ∀ j, j ∉ S → ∃! i, G i j)
    (d : Fin N × Fin N → ℝ) :
    ∃ A : Profile G, Strict G A ∧ BinaryCutBound G S d A ∧
      ∀ W : Fin N → Fin N → ℝ, (∀ i j, G i j → 0 < W i j) →
        let π := stationaryLaw G W
        let Q := fun i => adjObs G W (cutIndicator S) i / π i
        observable π Q (center π (mean G W d)) ≤ observable π Q (center π (totalData d A)) := by
  obtain ⟨A,ha,ψ,hψ⟩ := unique_in_potential hc S hg hin d
  have hb := binaryCutBound_of_potential ha hψ
  exact ⟨A,ha,hb,cut_eq8 hc hb⟩

end

end FormalChemResearch.FancherHorowitz.FiniteGraph.Cuts
