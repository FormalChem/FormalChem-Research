import Conjectures.Mohar.Extensions.SixthDefect

namespace MoharGeneral
namespace Laplacian
open Matrix Finset
set_option maxHeartbeats 1200000
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def W (v u : V) := (G.adjMatrix ℤ ^ 2) v u
def B (d : ℕ) (v u : V) := W G v u - if v = u then (d:ℤ)-1 else 0
def R (v : V) := ∑ u, W G v u
def normSq (x : V → ℤ) := ∑ a, x a ^ 2
def E (d : ℕ) (v u : V) := W G v u * normSq (B G d v - B G d u)
def cost (d : ℕ) (v : V) :=
  2*((d:ℤ)^2 - R G v)*normSq (B G d v) + ∑ u, E G d v u

private theorem symm (v u : V) : W G v u = W G u v :=
  ((G.isSymm_adjMatrix (α := ℤ)).pow 2).apply _ _

private theorem nn (v u : V) : 0 ≤ W G v u := by
  unfold W
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
  positivity

private theorem diag (v : V) : W G v v = G.degree v := by
  unfold W; rw [pow_two, G.adjMatrix_mul_self_apply_self]

private theorem row (v : V) : R G v = ∑ u ∈ G.neighborFinset v, (G.degree u : ℤ) := by
  simp only [R, W, pow_two, G.adjMatrix_mul_apply]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => by
    simpa [Matrix.mulVec, dotProduct] using
      G.adjMatrix_mulVec_const_apply (α := ℤ) (a := 1) (v := u)

private theorem common {v u z : V} (h : G.Adj v z) (h' : G.Adj u z) : 0 < W G v u := by
  rw [W, pow_two, G.adjMatrix_mul_apply]
  apply sum_pos'
  · intro a _
    simp only [SimpleGraph.adjMatrix_apply]; split <;> norm_num
  · exact ⟨z, (G.mem_neighborFinset _ _).mpr h, by simp [SimpleGraph.adjMatrix_apply, h'.symm]⟩

private theorem bs (d : ℕ) (v u : V) : B G d v u = B G d u v := by
  simp only [B, symm G v u, eq_comm (a := v) (b := u)]

private theorem br (d : ℕ) (v : V) : ∑ u, B G d v u = R G v - ((d:ℤ)-1) := by
  simp [B, R, sum_sub_distrib]

omit [DecidableEq V] in
private theorem sq_nn (f : V → ℤ) : 0 ≤ normSq f := sum_nonneg fun _ _ => sq_nonneg _
omit [DecidableEq V] in
private theorem sq_pos {f : V → ℤ} (h : f ≠ 0) : 0 < normSq f := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact sum_pos' (fun a _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩

private theorem energy_nn (d : ℕ) (v u : V) : 0 ≤ E G d v u :=
  mul_nonneg (nn G v u) (sq_nn _)

variable {d : ℕ} (hd : 4 ≤ d) (hdeg : ∀ v, G.degree v ≤ d)
include hdeg

private theorem cap (v : V) : R G v ≤ (G.degree v : ℤ)*d := by
  rw [row]
  simpa using sum_le_sum (s := G.neighborFinset v) (fun u _ =>
    show (G.degree u : ℤ) ≤ d by exact_mod_cast hdeg u)

private theorem bound (v : V) : R G v ≤ (d:ℤ)^2 := by
  rw [pow_two]
  exact (cap G hdeg v).trans (by gcongr; exact hdeg v)

include hd

private theorem full (v : V) (hv : (d:ℤ)^2 - 1 ≤ R G v) : G.degree v = d := by
  by_contra hn
  have hlt : (G.degree v:ℤ) ≤ d-1 := by have := hdeg v; omega
  nlinarith [cap G hdeg v, mul_le_mul_of_nonneg_right hlt (Int.natCast_nonneg d)]

/-- A saturated vertex with local energy below two has no exceptional two-step neighbor. -/
private theorem flat (v : V) (hv : R G v = (d:ℤ)^2) (he : ∑ u, E G d v u < 2)
    (u : V) (hu : 0 < W G v u) : B G d v = B G d u := by
  by_contra hn
  have hs := sq_pos (sub_ne_zero.mpr hn)
  have hpos : 0 < E G d v u := mul_pos hu hs
  have hle := single_le_sum (s := univ) (fun w _ => energy_nn G d v w) (mem_univ u)
  have hw : W G v u = 1 := by
    have hh : W G v u * normSq (B G d v - B G d u) < 2 := hle.trans_lt he
    nlinarith
  have hsq : normSq (B G d v - B G d u) ≤ 1 := by
    rw [E, hw, one_mul] at hle; omega
  have hnear : (d:ℤ)^2 - 1 ≤ R G u := by
    have hdiff : ∑ a, (B G d v a - B G d u a) ≤ normSq (B G d v - B G d u) := by
      apply sum_le_sum
      intro a _
      rw [Pi.sub_apply]
      rcases le_or_gt (B G d v a - B G d u a) 0 with h | h
      · exact h.trans (sq_nonneg _)
      have : 1 ≤ B G d v a - B G d u a := h
      nlinarith
    rw [sum_sub_distrib, br, br, hv] at hdiff
    omega
  have hdu := full G hd hdeg u hnear
  have hdv := full G hd hdeg v (by omega)
  have hother (z : V) (hz : z ≠ u) (hwz : 0 < W G v z) : B G d v = B G d z := by
    by_contra hz'
    have hp : 0 < E G d v z := mul_pos hwz (sq_pos (sub_ne_zero.mpr hz'))
    have hpair := sum_le_sum_of_subset_of_nonneg (f := E G d v)
      (subset_univ ({z,u} : Finset V)) (fun i _ _ => energy_nn G d v i)
    rw [sum_pair hz] at hpair
    omega
  have hmono (z : V) : B G d v z ≤ B G d u z := by
    by_cases hzu : z = u
    · subst z
      have ne : v ≠ u := fun e => hn (by rw [e])
      simp [B, ne, hw, diag, hdu]
    by_cases hz : 0 < W G v z
    · have hz' := hother z hzu hz
      rw [bs G d u z, ← hz', bs G d v z, ← hz']
      simp [B, diag, hdv, hw, show v ≠ u from fun e => hn (by rw [e])]
    have hvz : v ≠ z := by intro e; subst z; rw [diag, hdv] at hz; omega
    simp only [B, ite_eq_right hvz, ite_eq_right (Ne.symm hzu), sub_zero]
    exact (not_lt.mp hz).trans (nn G u z)
  have hlt := sum_lt_sum (s := univ) (fun a _ => hmono a) (by
    obtain ⟨a,ha⟩ := Function.ne_iff.mp hn
    exact ⟨a, mem_univ _, (hmono a).lt_of_ne ha⟩)
  rw [br, br, hv] at hlt
  have := bound G hdeg u
  omega

private theorem regular_neighbor (v : V) (hv : R G v = (d:ℤ)^2)
    (z : V) (hz : G.Adj v z) : G.degree z = d := by
  by_contra hn
  have hh : (G.degree z:ℤ) < d := by have := hdeg z; omega
  have ht := sum_lt_sum (s := G.neighborFinset v)
    (fun i _ => show (G.degree i : ℤ) ≤ d by exact_mod_cast hdeg i)
    ⟨z, (G.mem_neighborFinset _ _).mpr hz, hh⟩
  rw [← row, hv, sum_const, G.card_neighborFinset_eq_degree, full G hd hdeg v (by omega),
    nsmul_eq_mul, pow_two] at ht
  exact lt_irrefl _ ht

private theorem plane (v : V) (hv : R G v = (d:ℤ)^2)
    (he : ∑ u, E G d v u < 2) : HasProjectivePlane (d-1) := by
  classical
  let S := univ.filter fun u => 0 < W G v u
  let T := S.biUnion (fun i => G.neighborFinset i)
  have hrow (u : V) (hu : u ∈ S) : B G d v = B G d u :=
    flat G hd hdeg v hv he u (mem_filter.mp hu).2
  have hr (u : V) (hu : u ∈ S) : R G u = (d:ℤ)^2 := by
    have h := br G d u
    rw [← hrow u hu, br, hv] at h
    omega
  have hreg (u : V) (hu : u ∈ S) : G.degree u = d := full G hd hdeg u (by rw [hr u hu]; omega)
  have hon (u : V) (hu : u ∈ S) : B G d v u = 1 := by
    rw [hrow u hu, B, diag, hreg u hu, ite_eq_left rfl]; omega
  have hin : v ∈ S := by
    simp [S, diag, full G hd hdeg v (by omega)]; omega
  have hoff (u : V) (hu : u ∉ S) : B G d v u = 0 := by
    have hn : v ≠ u := fun e => hu (e ▸ hin)
    have hw : W G v u = 0 := le_antisymm (not_lt.mp fun h =>
      hu (mem_filter.mpr ⟨mem_univ _, h⟩)) (nn G _ _)
    simp [B, hn, hw]
  have hs : S.card = (d-1)^2+(d-1)+1 := by
    have h := br G d v
    rw [← sum_subset (subset_univ S) (fun i _ hi => hoff i hi),
      sum_congr rfl (fun i hi => hon i hi), sum_const, nsmul_eq_mul, mul_one, hv] at h
    have heq : (S.card : ℤ) = ((d:ℤ)-1)^2+((d:ℤ)-1)+1 := by linarith
    exact_mod_cast (show (S.card : ℤ) = ((↑(d-1 : ℕ):ℤ))^2+↑(d-1 : ℕ)+1 by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; exact heq)
  have left (i : V) (hi : i ∈ S) (j : V) (hij : G.Adj i j) : j ∈ T :=
    mem_biUnion.mpr ⟨i,hi,(G.mem_neighborFinset _ _).mpr hij⟩
  have right (j : V) (hj : j ∈ T) (i : V) (hij : G.Adj j i) : i ∈ S := by
    obtain ⟨k,hk,hkj⟩ := mem_biUnion.mp hj
    by_contra hn
    have h := hoff i hn
    have hk' : k ≠ i := fun e => hn (e ▸ hk)
    rw [hrow k hk, B, ite_eq_right hk', sub_zero] at h
    exact (common G ((G.mem_neighborFinset _ _).mp hkj) hij.symm).ne' h
  have htreg (j : V) (hj : j ∈ T) : G.degree j = d := by
    obtain ⟨i,hi,hij⟩ := mem_biUnion.mp hj
    exact regular_neighbor G hd hdeg i (hr i hi) j ((G.mem_neighborFinset _ _).mp hij)
  have cut (X Y : Finset V) (hc : ∀ i ∈ X, ∀ j, G.Adj i j → j ∈ Y)
      (hg : ∀ i ∈ X, G.degree i = d) :
      (∑ i ∈ X, ∑ j ∈ Y, G.adjMatrix ℤ i j) = (X.card:ℤ)*d := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro i hi
    rw [sum_subset (subset_univ Y) (fun j _ hj => by
      simp [SimpleGraph.adjMatrix_apply, show ¬ G.Adj i j from fun h => hj (hc i hi j h)])]
    simpa [Matrix.mulVec, dotProduct, hg i hi] using
      G.adjMatrix_mulVec_const_apply (α := ℤ) (a := 1) (v := i)
  have ht : T.card = S.card := by
    have hh := cut T S right htreg
    erw [sum_comm] at hh
    have hsym (i j : V) : G.adjMatrix ℤ j i = G.adjMatrix ℤ i j :=
      (G.isSymm_adjMatrix (α := ℤ)).apply _ _
    have h : (T.card:ℤ)*d = (S.card:ℤ)*d := by
      rw [← hh, ← cut S T left hreg]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => hsym i j
    exact_mod_cast mul_right_cancel₀ (by omega : (d:ℤ) ≠ 0) h
  let m := (d-1)^2+(d-1)+1
  let e : Fin m ≃ S := Fintype.equivOfCardEq (by simp [hs, m])
  let f : Fin m ≃ T := Fintype.equivOfCardEq (by simp [ht, hs, m])
  let N : Matrix (Fin m) (Fin m) ℤ := fun i j => G.adjMatrix ℤ (e i) (f j)
  refine ⟨N, fun i j => ?_, ?_⟩
  · simp only [N, SimpleGraph.adjMatrix_apply]; split <;> simp
  ext i j
  have hmul : (N * Nᵀ) i j = W G (e i) (e j) := by
    rw [Matrix.mul_apply, W, pow_two, Matrix.mul_apply]
    calc
      _ = ∑ k : Fin m, G.adjMatrix ℤ (e i) (f k) * G.adjMatrix ℤ (f k) (e j) :=
        sum_congr rfl fun k _ => by
          change G.adjMatrix ℤ (e i) (f k) * G.adjMatrix ℤ (e j) (f k) = _
          rw [(G.isSymm_adjMatrix (α := ℤ)).apply (e j) (f k)]
      _ = _ := by
        rw [f.sum_comp (fun k : T => G.adjMatrix ℤ (e i) k * G.adjMatrix ℤ k (e j))]
        refine (sum_attach T (fun k => G.adjMatrix ℤ (e i) k * G.adjMatrix ℤ k (e j))).trans ?_
        apply sum_subset (subset_univ T)
        intro k _ hk
        simp [SimpleGraph.adjMatrix_apply, show ¬ G.Adj (e i) k from
          fun h => hk (left _ (e i).property k h)]
  have hh := hon _ (e j).property
  rw [hrow _ (e i).property, B] at hh
  have heq : (e i).val = (e j).val ↔ i = j :=
    ⟨fun h => e.injective (Subtype.ext h), fun h => by rw [h]⟩
  simp only [heq] at hh
  rw [hmul, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply]
  change _ = (↑(d-1 : ℕ):ℤ) • (if i = j then (1:ℤ) else 0) + 1
  split <;> split_ifs at hh <;> simp_all only [smul_eq_mul, mul_one, mul_zero] <;> omega

private theorem cost_bound (hnp : ¬HasProjectivePlane (d-1)) (v : V)
    (h : B G d v ≠ 0) : 2 ≤ cost G d v := by
  have hs := sum_nonneg (s := univ) fun u _ => energy_nn G d v u
  rcases (bound G hdeg v).eq_or_lt with he | he
  · rw [cost, he, sub_self, mul_zero, zero_mul, zero_add]
    exact le_of_not_gt fun hlt => hnp (plane G hd hdeg v he hlt)
  have hn : 1 ≤ normSq (B G d v) := sq_pos h
  have ht : 1 ≤ (d:ℤ)^2 - R G v := by omega
  unfold cost
  nlinarith

private theorem leaf (v : V) (h : G.degree v = 1) : 4 ≤ cost G d v := by
  have hnn : B G d v ≠ 0 := by
    intro he
    have := congrFun he v
    simp [B, diag, h] at this
    omega
  have hr := cap G hdeg v
  rw [h, Nat.cast_one, one_mul] at hr
  have hn : 1 ≤ normSq (B G d v) := sq_pos hnn
  have ht : 2 ≤ (d:ℤ)^2 - R G v := by nlinarith
  have hs := sum_nonneg (s := univ) fun u _ => energy_nn G d v u
  unfold cost
  nlinarith

omit hdeg in
private theorem center (v : V) (hv : B G d v = 0) :
    ∃ u, G.degree u = 1 ∧ G.Adj u v := by
  have h := congrFun hv v
  simp [B, diag] at h
  obtain ⟨u, hu⟩ := (G.degree_pos_iff_exists_adj v).mp (by omega)
  refine ⟨u, SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr ⟨v, hu.symm, ?_⟩, hu.symm⟩
  intro w hw
  by_contra hn
  have hh := congrFun hv w
  simp [B, Ne.symm hn] at hh
  exact (common G hu hw.symm).ne' hh

private theorem total (hnp : ¬HasProjectivePlane (d-1)) :
    2*(Fintype.card V:ℤ) ≤ ∑ v, cost G d v := by
  classical
  let Z := univ.filter fun v => B G d v = 0
  let L := univ.filter fun v => G.degree v = 1
  have hc : Z.card ≤ L.card := by
    have hh (v : Z) : ∃ u : L, G.Adj u v := by
      obtain ⟨u,hu,h⟩ := center G hd v (mem_filter.mp v.property).2
      exact ⟨⟨u, mem_filter.mpr ⟨mem_univ _, hu⟩⟩, h⟩
    choose f hf using hh
    have hinj : Function.Injective f := by
      intro v w e
      have h := hf v
      rw [e] at h
      exact Subtype.ext ((SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp
        (show G.degree (f w) = 1 from (mem_filter.mp (f w).property).2)).unique h (hf w))
    simpa using Fintype.card_le_of_injective f hinj
  have hh (v : V) : 2 + (if v ∈ L then (2:ℤ) else 0) ≤
      cost G d v + (if v ∈ Z then 2 else 0) := by
    by_cases hl : v ∈ L
    · have := leaf G hd hdeg v (mem_filter.mp hl).2; split_ifs <;> omega
    by_cases hz : v ∈ Z
    · have hn : 0 ≤ cost G d v :=
        add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (bound G hdeg v)))
          (sq_nn _)) (sum_nonneg fun u _ => energy_nn G d v u)
      simp [hl,hz,hn]
    simpa [hl,hz] using cost_bound G hd hdeg hnp v
      (fun h => hz (mem_filter.mpr ⟨mem_univ _, h⟩))
  have hs := sum_le_sum (s := univ) fun v _ => hh v
  simp [sum_add_distrib] at hs
  omega

omit hd hdeg in
private theorem cost_eq (k : ℕ) :
    ((∑ v, cost G k v : ℤ) : ℝ) = 2 * ∑ i, sixthQ k (eigenvalue G i) := by
  have hw (v u : V) : (W G v u : ℝ) = (G.adjMatrix ℝ ^ 2) v u := by
    simp only [W, SimpleGraph.adjMatrix_pow_apply_eq_card_walk, Int.cast_natCast]
  have hb (v u : V) : (B G k v u : ℝ) =
      (G.adjMatrix ℝ ^ 2 - ((k:ℝ)-1) • (1 : Matrix V V ℝ)) v u := by
    by_cases h : v = u <;> simp [B, hw, h]
  rw [sixth_weighted_laplacian, Finset.mul_sum, Int.cast_sum]
  apply sum_congr rfl
  intro v _
  simp only [cost, E, R, normSq, Pi.sub_apply, Int.cast_add, Int.cast_mul, Int.cast_sub,
    Int.cast_ofNat, Int.cast_pow, Int.cast_natCast, Int.cast_sum, hb, hw]
  ring

/-- No nonsquare assumption is needed: even a single flat saturated row
would give a square incidence matrix on the two-step support. -/
theorem sixth_trace_lower (hnp : ¬HasProjectivePlane (d-1)) :
    (Fintype.card V : ℝ) ≤ ∑ i, sixthQ d (eigenvalue G i) := by
  have h : 2*(Fintype.card V:ℝ) ≤ ((∑ v, cost G d v : ℤ) : ℝ) := by
    exact_mod_cast total G hd hdeg hnp
  rw [cost_eq] at h
  linarith

end Laplacian
end MoharGeneral
