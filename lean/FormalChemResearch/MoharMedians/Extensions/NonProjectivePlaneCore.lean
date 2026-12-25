module

public import FormalChemResearch.MoharMedians.General.UpperAndSquare
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

open Matrix Unitary
open scoped BigOperators

namespace FormalChemResearch.MoharMedians

def IsProjectivePlaneIncidenceMatrix (q : ℕ)
    (N : Matrix (Fin (q ^ 2 + q + 1)) (Fin (q ^ 2 + q + 1)) ℤ) : Prop :=
  (∀ i j, N i j = 0 ∨ N i j = 1) ∧
    N * Nᵀ = (q : ℤ) • (1 : Matrix _ _ ℤ) + Matrix.of (fun _ _ => 1)

def HasProjectivePlane (q : ℕ) : Prop :=
  ∃ N, IsProjectivePlaneIncidenceMatrix q N

-- Each chosen sign makes the first equation solvable for the first coordinate.
-- Substitution leaves the last coordinate available for the induction.
theorem signed_elimination (n : ℕ)
    (L : (Fin (n + 1) → ℚ) →ₗ[ℚ] (Fin n → ℚ)) :
    ∃ z, z (Fin.last n) = 1 ∧ ∀ i, (L z i) ^ 2 = (z i.castSucc) ^ 2 := by
  induction n with
  | zero =>
    exact ⟨fun _ => 1, rfl, fun i => i.elim0⟩
  | succ n ih =>
    let e : Fin (n + 2) → ℚ := Fin.cons 1 0
    let a := L e 0
    obtain ⟨s, hs, hsa⟩ : ∃ s : ℚ, s ^ 2 = 1 ∧ s - a ≠ 0 := by
      by_cases h : a = 1
      · exact ⟨-1, by norm_num, by rw [h]; norm_num⟩
      · exact ⟨1, by norm_num, sub_ne_zero.mpr (Ne.symm h)⟩
    let head (t : Fin (n + 1) → ℚ) : ℚ := L (Fin.cons 0 t) 0 / (s - a)
    let lift : (Fin (n + 1) → ℚ) →ₗ[ℚ] (Fin (n + 2) → ℚ) :=
      { toFun := fun t => Fin.cons (head t) t
        map_add' := fun t u => by
          have he : Fin.cons (0 : ℚ) (t + u) = Fin.cons (α := fun _ => ℚ) 0 t + Fin.cons (α := fun _ => ℚ) 0 u := by
            funext i
            refine Fin.cases ?_ (fun j => ?_) i <;> simp
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [head, he, add_div]
          · simp
        map_smul' := fun c t => by
          have he : Fin.cons (0 : ℚ) (c • t) = c • Fin.cons (α := fun _ => ℚ) 0 t := by
            funext i
            refine Fin.cases ?_ (fun j => ?_) i <;> simp
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [head, he, mul_div_assoc]
          · simp }
    let tail : (Fin (n + 1) → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
      { toFun := fun t i => L (lift t) i.succ
        map_add' := fun t u => by funext i; simp
        map_smul' := fun c t => by funext i; simp }
    obtain ⟨t, ht, htail⟩ := ih tail
    refine ⟨lift t, ?_, ?_⟩
    · change Fin.cons (α := fun _ => ℚ) (head t) t (Fin.last n).succ = 1
      simpa using ht
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · have he : lift t = head t • e + Fin.cons (α := fun _ => ℚ) 0 t := by
          funext j
          refine Fin.cases ?_ (fun k => ?_) j <;> simp [lift, e]
        have hhead : head t * (s - a) = L (Fin.cons 0 t) 0 :=
          div_mul_cancel₀ _ hsa
        have hh : L (lift t) 0 = s * head t := by
          rw [he, map_add, map_smul]
          change head t * a + L (Fin.cons 0 t) 0 = _
          linear_combination -hhead
        change (L (lift t) 0) ^ 2 = (head t) ^ 2
        rw [hh, mul_pow, hs, one_mul]
      · exact htail j

-- The transpose of the Euler four-square matrix for (2, 1, 1, 0), divided by six.
def fourSquareInverse (z : Fin 4 → ℚ) : Fin 4 → ℚ :=
  ![(2 * z 0 - z 1 - z 2) / 6, (z 0 + 2 * z 1 - z 3) / 6,
    (z 0 + 2 * z 2 + z 3) / 6, (z 1 - z 2 + 2 * z 3) / 6]

theorem fourSquareInverse_norm (z : Fin 4 → ℚ) :
    (∑ i, z i ^ 2) = 6 * ∑ i, fourSquareInverse z i ^ 2 := by
  simp [Fin.sum_univ_four, fourSquareInverse, Fin.isValue]
  ring

def blockInverse : (Fin 44 → ℚ) →ₗ[ℚ] (Fin 44 → ℚ) where
  toFun z i :=
    let p := (finProdFinEquiv (m := 11) (n := 4)).symm i
    fourSquareInverse (fun j => z (finProdFinEquiv (p.1, j))) p.2
  map_add' z w := by
    funext i
    simp only [Pi.add_apply]
    generalize (finProdFinEquiv (m := 11) (n := 4)).symm i = p
    generalize p.2 = j
    fin_cases j <;> simp [fourSquareInverse] <;> ring
  map_smul' c z := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    generalize (finProdFinEquiv (m := 11) (n := 4)).symm i = p
    generalize p.2 = j
    fin_cases j <;> simp [fourSquareInverse] <;> ring

theorem blockInverse_norm (z : Fin 44 → ℚ) :
    (∑ i, z i ^ 2) = 6 * ∑ i, blockInverse z i ^ 2 := by
  let e := finProdFinEquiv (m := 11) (n := 4)
  rw [← e.sum_comp (fun i => z i ^ 2), ← e.sum_comp (fun i => blockInverse z i ^ 2)]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h (j : Fin 4) : blockInverse z (e (i, j)) =
      fourSquareInverse (fun k => z (e (i, k))) j := by
    change fourSquareInverse (fun k => z (e ((e.symm (e (i, j))).1, k)))
      ((e.symm (e (i, j))).2) = _
    simp
  simp_rw [h]
  exact fourSquareInverse_norm _

theorem three_dvd_of_sq_add_sq {b c : ℤ} (h : (3 : ℤ) ∣ b ^ 2 + c ^ 2) :
    (3 : ℤ) ∣ b ∧ (3 : ℤ) ∣ c := by
  have hmod (z : ℤ) : (z : ZMod 3) = 0 ↔ (3 : ℤ) ∣ z := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num
  have hh : (b : ZMod 3) ^ 2 + (c : ZMod 3) ^ 2 = 0 := by
    exact_mod_cast (hmod _).2 h
  have check : ∀ x y : ZMod 3, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  exact ⟨(hmod _).mp (check _ _ hh).1, (hmod _).mp (check _ _ hh).2⟩

theorem no_six_integer (a b c : ℤ) (ha : a ≠ 0)
    (h : 6 * a ^ 2 = b ^ 2 + c ^ 2) : False := by
  obtain ⟨⟨b', hb⟩, ⟨c', hc⟩⟩ := three_dvd_of_sq_add_sq (b := b) (c := c)
    (h ▸ (show (3 : ℤ) ∣ 6 * a ^ 2 from ⟨2 * a ^ 2, by ring⟩))
  have hs : 2 * a ^ 2 = 3 * (b' ^ 2 + c' ^ 2) := by
    rw [hb, hc] at h
    nlinarith only [h]
  have hd : (3 : ℤ) ∣ a ^ 2 := by
    refine ⟨a ^ 2 - (b' ^ 2 + c' ^ 2), ?_⟩
    linear_combination -hs
  obtain ⟨a'', ha''⟩ := (three_dvd_of_sq_add_sq (c := 0) (by simpa using hd)).1
  have hn : a'' ≠ 0 := by
    intro hz
    apply ha
    simp [ha'', hz]
  have he : 6 * a'' ^ 2 = b' ^ 2 + c' ^ 2 := by
    rw [ha''] at hs
    nlinarith only [hs]
  exact no_six_integer a'' b' c' hn he
termination_by a.natAbs
decreasing_by
  rw [ha'', Int.natAbs_mul]
  have := Int.natAbs_pos.mpr hn
  norm_num
  omega

theorem no_six_rational (a b : ℚ) (h : 6 * a ^ 2 = b ^ 2 + 1) : False := by
  let A : ℤ := a.num * b.den
  let B : ℤ := b.num * a.den
  let C : ℤ := (a.den : ℤ) * b.den
  have ha : a ≠ 0 := by
    intro hz
    rw [hz] at h
    nlinarith
  have hA : A ≠ 0 := by
    have hn : a.num ≠ 0 := by
      intro hz
      apply ha
      rw [← a.num_div_den, hz]
      simp
    exact mul_ne_zero hn (by exact_mod_cast b.den_ne_zero)
  apply no_six_integer A B C hA
  have he : (6 : ℚ) * (A : ℚ) ^ 2 = (B : ℚ) ^ 2 + (C : ℚ) ^ 2 := by
    have hA' : (A : ℚ) = a * (C : ℚ) := by
      rw [← a.num_div_den]
      push_cast [A, C]
      field_simp [a.den_ne_zero]
    have hB' : (B : ℚ) = b * (C : ℚ) := by
      rw [← b.num_div_den]
      push_cast [B, C]
      field_simp [b.den_ne_zero]
    rw [hA', hB']
    linear_combination (C : ℚ) ^ 2 * h
  exact_mod_cast he

/-- The order-six Bruck–Ryser obstruction over the rationals. -/
theorem bruck_ryser_order_six (N : Matrix (Fin 43) (Fin 43) ℚ) :
    N * Nᵀ ≠ (6 : ℚ) • (1 : Matrix _ _ ℚ) + Matrix.of (fun _ _ => 1) := by
  intro hN
  let truncate : (Fin 44 → ℚ) →ₗ[ℚ] (Fin 43 → ℚ) :=
    { toFun := fun x i => x i.castSucc
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L := Nᵀ.mulVecLin.comp (truncate.comp blockInverse)
  obtain ⟨z, hz, hy⟩ := signed_elimination 43 L
  let x := blockInverse z
  let u : Fin 43 → ℚ := truncate x
  let y := Nᵀ *ᵥ u
  have hy' (i : Fin 43) : y i ^ 2 = z i.castSucc ^ 2 := hy i
  have hnorm : (∑ i, y i ^ 2) = 6 * (∑ i, u i ^ 2) + (∑ i, u i) ^ 2 := by
    have H : y ⬝ᵥ y = u ⬝ᵥ ((N * Nᵀ) *ᵥ u) := by
      rw [← mulVec_mulVec]
      exact dotProduct_transpose_mulVec N y u
    have hJ : (Matrix.of (fun _ _ => (1 : ℚ)) *ᵥ u) = fun _ : Fin 43 => ∑ i, u i := by
      funext i
      simp [mulVec, dotProduct]
    rw [hN, add_mulVec, smul_mulVec, one_mulVec, hJ, dotProduct_add, dotProduct_smul] at H
    simpa only [dotProduct, sq, smul_eq_mul, Finset.sum_mul] using H
  have hblock := blockInverse_norm z
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := fun i => blockInverse z i ^ 2), hz] at hblock
  change (∑ i : Fin 43, z i.castSucc ^ 2) + 1 ^ 2 =
    6 * ((∑ i : Fin 43, u i ^ 2) + x (Fin.last 43) ^ 2) at hblock
  simp_rw [hy'] at hnorm
  exact no_six_rational (x (Fin.last 43)) (∑ i, u i) (by linarith)

theorem not_hasProjectivePlane_six : ¬ HasProjectivePlane 6 := by
  rintro ⟨N, -, hN⟩
  apply bruck_ryser_order_six (N.map (Int.castRingHom ℚ))
  have h := congrArg (fun M : Matrix (Fin 43) (Fin 43) ℤ => M.map (Int.castRingHom ℚ)) hN
  change (N * Nᵀ).map (Int.castRingHom ℚ) = _ at h
  rw [Matrix.map_mul, Matrix.transpose_map] at h
  rw [h]
  ext i j
  change (((6 : ℤ) • (1 : Matrix (Fin 43) (Fin 43) ℤ) +
    Matrix.of (fun _ _ => 1) : Matrix (Fin 43) (Fin 43) ℤ) i j : ℚ) =
    ((6 : ℚ) • (1 : Matrix (Fin 43) (Fin 43) ℚ) + Matrix.of (fun _ _ => 1) : Matrix (Fin 43) (Fin 43) ℚ) i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply]
  split <;> norm_num


/-- Upper bound for the number of vertices within three steps of one vertex. -/
def projectivePlaneBallBound (d : ℕ) : ℕ :=
  1 + d + d * (d - 1) + d * (d - 1) ^ 2

noncomputable def projectivePlaneGapPolynomial (d x : ℝ) : ℝ :=
  (x ^ 2 - (d - 1)) * (x ^ 2 - d ^ 2)

noncomputable def projectivePlaneGap (d : ℕ) : ℝ :=
  1 / ((projectivePlaneBallBound d : ℝ) * (4 * (d : ℝ) ^ 4) * (48 * (d : ℝ) ^ 3))

section Graph

open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def defectMatrix (d : ℕ) : Matrix V V ℤ :=
  (G.adjMatrix ℤ ^ 2 - ((d : ℤ) - 1) • 1) * (G.adjMatrix ℤ ^ 2 - (d : ℤ) ^ 2 • 1)

theorem defectMatrix_expand (d : ℕ) :
    defectMatrix G d = G.adjMatrix ℤ ^ 4 -
      (((d : ℤ) - 1) + (d : ℤ) ^ 2) • G.adjMatrix ℤ ^ 2 +
      (((d : ℤ) - 1) * (d : ℤ) ^ 2) • 1 := by
  simp only [defectMatrix, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, smul_smul, add_smul]
  rw [← pow_add (G.adjMatrix ℤ) 2 2, mul_comm ((d : ℤ) ^ 2)]
  norm_num
  abel

theorem adj_pow_nonneg (k : ℕ) (u v : V) : 0 ≤ (G.adjMatrix ℤ ^ k) u v := by
  rw [G.adjMatrix_pow_apply_eq_card_walk]
  positivity

theorem adj_pow_component (k : ℕ) {u v : V}
    (h : G.connectedComponentMk u ≠ G.connectedComponentMk v) :
    (G.adjMatrix ℤ ^ k) u v = 0 := by
  rw [G.adjMatrix_pow_apply_eq_card_walk]
  rw [SimpleGraph.card_set_walk_length_eq]
  have hz : G.finsetWalkLength k u v = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    (fun p _ => h (SimpleGraph.ConnectedComponent.sound p.reachable))
  simp [hz]

omit [DecidableEq V] in
theorem degree_induce_of_closed (s : Set V)
    (hclosed : ∀ {u v : V}, u ∈ s → G.Adj u v → v ∈ s) (u : s) :
    (G.induce s).degree u = G.degree u.val := by
  let e : (G.induce s).neighborSet u ≃ G.neighborSet u.val :=
    { toFun := fun v => ⟨v.val.val, v.property⟩
      invFun := fun v => ⟨⟨v.val, hclosed u.property v.property⟩, v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [SimpleGraph.card_neighborSet_eq_degree] using Fintype.card_congr e

theorem adj_pow_induce_of_closed (s : Set V)
    (hclosed : ∀ {u v : V}, u ∈ s → G.Adj u v → v ∈ s) (k : ℕ) (u v : s) :
    ((G.induce s).adjMatrix ℤ ^ k) u v = (G.adjMatrix ℤ ^ k) u.val v.val := by
  induction k generalizing u v with
  | zero =>
    simp [Matrix.one_apply, Subtype.ext_iff]
  | succ k ih =>
    simp only [pow_succ', SimpleGraph.adjMatrix_mul_apply]
    let e : ((G.induce s).neighborSet u) ≃ G.neighborSet u.val :=
      { toFun := fun w => ⟨w.val.val, w.property⟩
        invFun := fun w => ⟨⟨w.val, hclosed u.property w.property⟩, w.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Finset.sum_subtype ((G.induce s).neighborFinset u)
      (fun w => (G.induce s).mem_neighborFinset u w)
      (fun w => ((G.induce s).adjMatrix ℤ ^ k) w v),
      Finset.sum_subtype (G.neighborFinset u.val) (fun w => G.mem_neighborFinset u.val w)
      (fun w => (G.adjMatrix ℤ ^ k) w v.val)]
    refine Fintype.sum_equiv e _ _ (fun w => ?_)
    simpa only [e, Equiv.coe_fn_mk] using ih w.val v

theorem defectMatrix_induce_of_closed (s : Set V)
    (hclosed : ∀ {u v : V}, u ∈ s → G.Adj u v → v ∈ s) (d : ℕ) (u v : s) :
    defectMatrix (G.induce s) d u v = defectMatrix G d u.val v.val := by
  simp only [defectMatrix_expand, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    adj_pow_induce_of_closed G s hclosed, Matrix.one_apply, Subtype.ext_iff]

theorem defectMatrix_other_component (d : ℕ) {u v : V}
    (h : G.connectedComponentMk u ≠ G.connectedComponentMk v) :
    defectMatrix G d u v = 0 := by
  have huv : u ≠ v := fun e => h (congrArg G.connectedComponentMk e)
  simp only [defectMatrix_expand, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    adj_pow_component G _ h, Matrix.one_apply, ite_eq_right huv, smul_zero, sub_zero, add_zero]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem distance_prefix (hconn : G.Connected) {u v : V} (p : G.Walk u v)
    (hp : p.length = G.dist u v) (k : ℕ) (hk : k ≤ p.length) :
    G.dist u (p.getVert k) = k := by
  have h₁ := G.dist_le (p.take k)
  have h₂ := G.dist_le (p.drop k)
  have h₃ : G.dist u v ≤ G.dist u (p.getVert k) + G.dist (p.getVert k) v :=
    hconn.dist_triangle
  rw [p.take_length, min_eq_left hk] at h₁
  rw [p.drop_length] at h₂
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem distance_parent (hconn : G.Connected) (u v : V) (k : ℕ)
    (hk : G.dist u v = k + 1) : ∃ w, G.dist u w = k ∧ G.Adj w v := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  have hlen : k + 1 = p.length := hk.symm.trans hp.symm
  refine ⟨p.getVert k, distance_prefix G hconn p hp k (by omega), ?_⟩
  have he := p.adj_getVert_succ (i := k) (by omega : k < p.length)
  rwa [hlen, p.getVert_length] at he

theorem distance_layer_bound (hconn : G.Connected) {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d) (u : V) (k : ℕ) :
    (Finset.univ.filter (fun v => G.dist u v = k + 2)).card ≤
      (Finset.univ.filter (fun v => G.dist u v = k + 1)).card * (d - 1) := by
  let t := Finset.univ.filter (fun v => G.dist u v = k + 1)
  let S (w : V) := (G.neighborFinset w).filter (fun v => G.dist u v = k + 2)
  have hcover : Finset.univ.filter (fun v => G.dist u v = k + 2) ⊆ t.biUnion S := by
    intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    obtain ⟨w, hw, hwv⟩ := distance_parent G hconn u v (k + 1) hv'
    exact Finset.mem_biUnion.mpr ⟨w, by simp [t, hw], by simp [S, hwv, hv']⟩
  have hS (w : V) (hw : w ∈ t) : (S w).card ≤ d - 1 := by
    have hw' := (Finset.mem_filter.mp hw).2
    obtain ⟨v, hv, hvw⟩ := distance_parent G hconn u w k hw'
    have hsub : S w ⊆ (G.neighborFinset w).erase v := by
      intro j hj
      obtain ⟨hj', hdist⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_erase.mpr ⟨fun he => by rw [he, hv] at hdist; omega, hj'⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset w v).mpr hvw.symm),
      SimpleGraph.card_neighborFinset_eq_degree]
    exact Nat.sub_le_sub_right (hdeg w) _
  calc
    _ ≤ (t.biUnion S).card := Finset.card_le_card hcover
    _ ≤ ∑ w ∈ t, (S w).card := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ t, (d - 1) := Finset.sum_le_sum hS
    _ = _ := by simp [t]

theorem card_le_ball_bound (hconn : G.Connected) {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d) (u : V) (hu : ∀ v, G.dist u v ≤ 3) :
    Fintype.card V ≤ projectivePlaneBallBound d := by
  let t (k : ℕ) := Finset.univ.filter (fun v => G.dist u v = k)
  have h₀ : (t 0).card = 1 := by
    rw [show t 0 = {u} by ext v; simpa [t] using (hconn.dist_eq_zero_iff (u := u) (v := v)).trans eq_comm]
    simp
  have h₁ : (t 1).card ≤ d := by
    rw [show t 1 = G.neighborFinset u by ext v; simp [t, SimpleGraph.dist_eq_one_iff_adj]]
    simpa using hdeg u
  have h₂ := (distance_layer_bound G hconn hdeg u 0).trans (Nat.mul_le_mul_right (d - 1) h₁)
  have h₃ := (distance_layer_bound G hconn hdeg u 1).trans (Nat.mul_le_mul_right (d - 1) h₂)
  have hcover : (Finset.univ : Finset V) ⊆ (t 0 ∪ t 1) ∪ (t 2 ∪ t 3) := by
    intro v _
    have hv := hu v
    simp only [Finset.mem_union, t, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hcount := Finset.card_le_card hcover
  have hpair := Finset.card_union_le (t 0 ∪ t 1) (t 2 ∪ t 3)
  have hp₀ := Finset.card_union_le (t 0) (t 1)
  have hp₂ := Finset.card_union_le (t 2) (t 3)
  change (t 2).card ≤ d * (d - 1) at h₂
  change (t 3).card ≤ d * (d - 1) * (d - 1) at h₃
  rw [Finset.card_univ] at hcount
  unfold projectivePlaneBallBound
  rw [pow_two, ← mul_assoc]
  omega

theorem defectMatrix_row_nonzero_of_large (hconn : G.Connected) {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d) (hlarge : projectivePlaneBallBound d < Fintype.card V)
    (u : V) : ∃ v, defectMatrix G d u v ≠ 0 := by
  have hex : ∃ v, 3 < G.dist u v := by
    by_contra! h
    exact (not_le_of_gt hlarge) (card_le_ball_bound G hconn hdeg u h)
  obtain ⟨w, hw⟩ := hex
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u w
  let v := p.getVert 4
  have hlen : 4 ≤ p.length := by omega
  have hv : G.dist u v = 4 := distance_prefix G hconn p hp 4 hlen
  have hne : u ≠ v := by
    intro e
    rw [e, SimpleGraph.dist_self] at hv
    omega
  have h₂ : (G.adjMatrix ℤ ^ 2) u v = 0 := by
    rw [G.adjMatrix_pow_apply_eq_card_walk]
    rw [SimpleGraph.card_set_walk_length_eq]
    have hz : G.finsetWalkLength 2 u v = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun q hq => by
        have h := G.dist_le q
        rw [hv, SimpleGraph.mem_finsetWalkLength_iff.mp hq] at h
        omega)
    simp [hz]
  have h₄ : 0 < (G.adjMatrix ℤ ^ 4) u v := by
    rw [G.adjMatrix_pow_apply_eq_card_walk]
    rw [SimpleGraph.card_set_walk_length_eq]
    exact_mod_cast Finset.card_pos.mpr
      (show (G.finsetWalkLength 4 u v).Nonempty from
        ⟨p.take 4, SimpleGraph.mem_finsetWalkLength_iff.mpr (by rw [p.take_length, min_eq_left hlen])⟩)
  refine ⟨v, ?_⟩
  simpa only [defectMatrix_expand, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    h₂, Matrix.one_apply, ite_eq_right hne, smul_zero, sub_zero, add_zero] using h₄.ne'


-- The shifted square has integral nonnegative entries. The scaled
-- idempotence equation forces its entries to be the indicator of an equivalence relation.
theorem regular_defectMatrix_zero [Nonempty V] {d : ℕ}
    (hconn : G.Connected) (hd : 3 ≤ d) (hreg : ∀ v, G.degree v = d)
    (hz : defectMatrix G d = 0) :
    HasProjectivePlane (d - 1) ∧
      (G.IsBipartite ∨
        Fintype.card V = (d - 1) ^ 2 + (d - 1) + 1 ∧
          G.adjMatrix ℤ ^ 2 = ((d : ℤ) - 1) • 1 + Matrix.of (fun _ _ => 1)) := by
  let q : ℕ := d - 1
  let m : ℕ := q ^ 2 + q + 1
  let A := G.adjMatrix ℤ
  let K := A ^ 2 - (q : ℤ) • 1
  have hqd : q + 1 = d := by dsimp [q]; omega
  have hq : (q : ℤ) = (d : ℤ) - 1 := by omega
  have hm : (m : ℤ) = (d : ℤ) ^ 2 - q := by
    push_cast [m]
    nlinarith [hq]
  have hdiag (i : V) : K i i = 1 := by
    simp only [K, A, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ite_eq_left,
      smul_eq_mul, mul_one, pow_two, G.adjMatrix_mul_self_apply_self, hreg, hq]
    ring
  have hoff (i j : V) (hij : i ≠ j) : K i j = (A ^ 2) i j := by
    simp only [K, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ite_eq_right hij,
      smul_zero, sub_zero]
  have hnonneg (i j : V) : 0 ≤ K i j := by
    by_cases he : i = j
    · subst j
      rw [hdiag]
      norm_num
    · rw [hoff i j he]
      exact adj_pow_nonneg G 2 i j
  have hsym (i j : V) : K i j = K j i := by
    have ht : Kᵀ = K := by
      simp only [K, pow_two, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
        Matrix.transpose_one, A, G.transpose_adjMatrix]
    exact (congrFun (congrFun ht j) i)
  have hrows (i : V) : ∑ j, K i j = m := by
    have hA (j : V) : ∑ k, A j k = (d : ℤ) := by
      simpa [A, Matrix.mulVec, dotProduct] using
        (G.adjMatrix_mulVec_const_apply_of_regular (α := ℤ) (a := 1) hreg (v := j))
    have hone : (∑ j, (1 : Matrix V V ℤ) i j) = 1 := by simp [Matrix.one_apply]
    have hsum : (∑ j, (A ^ 2) i j) = (d : ℤ) ^ 2 := by
      simp only [pow_two, A, G.adjMatrix_mul_apply]
      rw [Finset.sum_comm]
      simp only [show ∀ j, (∑ k, G.adjMatrix ℤ j k) = (d : ℤ) from hA,
        Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, hreg, nsmul_eq_mul]
    simp only [K, Matrix.sub_apply, Matrix.smul_apply, Finset.sum_sub_distrib, smul_eq_mul,
      ← Finset.mul_sum, hsum, hone, mul_one, hm]
  have hproj : K * K = (m : ℤ) • K := by
    have he : A ^ 2 - (d : ℤ) ^ 2 • (1 : Matrix V V ℤ) =
        K - (m : ℤ) • 1 := by
      dsimp only [K]
      rw [sub_sub, ← add_smul, hm]
      congr 2
      ring
    change (A ^ 2 - ((d : ℤ) - 1) • 1) * (A ^ 2 - (d : ℤ) ^ 2 • 1) = 0 at hz
    rw [← hq, ← show K = A ^ 2 - (q : ℤ) • 1 from rfl, he, mul_sub,
      Matrix.mul_smul, Matrix.mul_one, sub_eq_zero] at hz
    exact hz
  have hbool (i j : V) : K i j = 0 ∨ K i j = 1 := by
    have hsq : (∑ j, K i j ^ 2) = m := by
      have hh := congrFun (congrFun hproj i) i
      simpa only [Matrix.mul_apply, ← hsym i, ← pow_two, Matrix.smul_apply,
        hdiag, smul_eq_mul, mul_one] using hh
    have hs : ∑ j, (K i j ^ 2 - K i j) = 0 := by
      rw [Finset.sum_sub_distrib, hsq, hrows, sub_self]
    have hn (j : V) : 0 ≤ K i j ^ 2 - K i j := by
      rcases eq_or_lt_of_le (hnonneg i j) with he | hp
      · rw [← he]; norm_num
      · have h₁ : 0 ≤ K i j - 1 := by omega
        nlinarith only [mul_nonneg (hnonneg i j) h₁]
    have hj := Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) => hn k)
      (Finset.mem_univ j)
    rw [hs] at hj
    have he : K i j * (K i j - 1) = 0 := by linarith only [hj, hn j]
    exact (mul_eq_zero.mp he).imp id sub_eq_zero.mp
  have htrans {i j k : V} (hij : K i j = 1) (hjk : K j k = 1) : K i k = 1 := by
    have hle : K i j * K j k ≤ (K * K) i k := by
      rw [Matrix.mul_apply]
      exact Finset.single_le_sum (fun w _ => mul_nonneg (hnonneg i w) (hnonneg w k))
        (Finset.mem_univ j)
    rw [hij, hjk, hproj, Matrix.smul_apply] at hle
    rcases hbool i k with h | h
    · rw [h, smul_zero] at hle
      norm_num at hle
    · exact h
  have htwo {i j k : V} (hij : G.Adj i j) (hjk : G.Adj j k) : K i k = 1 := by
    by_cases he : i = k
    · simpa only [he] using hdiag k
    rcases hbool i k with h | h
    · rw [hoff i k he, pow_two] at h
      change (G.adjMatrix ℤ * G.adjMatrix ℤ) i k = 0 at h
      rw [G.adjMatrix_mul_apply] at h
      have hle := Finset.single_le_sum
        (fun w (_ : w ∈ G.neighborFinset i) => show 0 ≤ G.adjMatrix ℤ w k by
          by_cases hrel : G.Adj w k <;> simp [SimpleGraph.adjMatrix_apply, hrel])
        ((G.mem_neighborFinset i j).mpr hij)
      rw [h, SimpleGraph.adjMatrix_apply, ite_eq_left hjk] at hle
      norm_num at hle
    · exact h
  have htransport {i v w j : V} (hiv : K i v = 1)
      (hvw : G.Adj v w) (hij : G.Adj i j) : K w j = 1 := by
    by_cases he : i = v
    · exact htwo hvw.symm (he ▸ hij)
    rw [hoff i v he, pow_two] at hiv
    change (G.adjMatrix ℤ * G.adjMatrix ℤ) i v = 1 at hiv
    rw [G.adjMatrix_mul_apply] at hiv
    have hex : ∃ u ∈ G.neighborFinset i, G.Adj u v := by
      by_contra! hn
      have hh : ∑ u ∈ G.neighborFinset i, G.adjMatrix ℤ u v = 0 :=
        Finset.sum_eq_zero fun u hu => by simp [SimpleGraph.adjMatrix_apply, hn u hu]
      rw [hh] at hiv
      norm_num at hiv
    obtain ⟨u, hu, huv⟩ := hex
    exact htrans (htwo hvw.symm huv.symm) (htwo ((G.mem_neighborFinset i u).mp hu).symm hij)
  let C (v : V) := {i : V | K v i = 1}
  have hcard (v : V) : Fintype.card (C v) = m := by
    have hb (i : V) : K v i = if K v i = 1 then 1 else 0 := by
      rcases hbool v i with h | h <;> simp [h]
    have hs : (∑ i, if K v i = 1 then (1 : ℤ) else 0) = m :=
      (Finset.sum_congr rfl (fun i _ => (hb i).symm)).trans (hrows v)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at hs
    rw [Fintype.card_subtype]
    change (Finset.univ.filter (fun i => K v i = 1)).card = m
    exact_mod_cast hs
  obtain ⟨v⟩ := ‹Nonempty V›
  have hpos : 0 < (G.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg]
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  have hvw := (G.mem_neighborFinset v w).mp hw
  have hclosed_all (S : Set V) (hv : v ∈ S)
      (hclosed : ∀ {i j : V}, i ∈ S → G.Adj i j → j ∈ S) (i : V) : i ∈ S := by
    have hw {j k : V} (p : G.Walk j k) : k ∈ S → j ∈ S := by
      induction p with
      | nil => exact id
      | cons ha _ ih => exact fun hk => hclosed (ih hk) ha.symm
    exact hw (hconn.preconnected i v).some hv
  have hvwClass {i j : V} (hi : i ∈ C v) (hij : G.Adj i j) : j ∈ C w :=
    htransport ((hsym i v).trans hi) hvw hij
  have hwvClass {i j : V} (hi : i ∈ C w) (hij : G.Adj i j) : j ∈ C v :=
    htransport ((hsym i w).trans hi) hvw.symm hij
  have hcases : G.IsBipartite ∨ Fintype.card V = m ∧
      A ^ 2 = ((d : ℤ) - 1) • 1 + Matrix.of (fun _ _ => 1) := by
    by_cases he : K v w = 1
    · have hall (i : V) : i ∈ C v := hclosed_all (C v) (hdiag v)
        (fun hi ha => htrans he (hvwClass hi ha)) i
      right
      constructor
      · have e : V ≃ C v :=
          { toFun := fun i => ⟨i, hall i⟩
            invFun := Subtype.val
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact (Fintype.card_congr e).trans (hcard v)
      · have hK : K = Matrix.of (fun _ _ => 1) := by
          ext i j
          exact htrans ((hsym i v).trans (hall i)) (hall j)
        rw [← hK, ← hq]
        dsimp only [K]
        abel
    · have hall (i : V) : i ∈ C v ∪ C w := hclosed_all (C v ∪ C w) (Or.inl (hdiag v))
        (fun hi h => hi.elim (fun hv => Or.inr (hvwClass hv h)) (fun hw => Or.inl (hwvClass hw h))) i
      left
      refine (show G.IsBipartiteWith (C v) (C w) from ⟨Set.disjoint_left.mpr ?_, ?_⟩).isBipartite
      · intro i hi hj
        apply he
        exact htrans hi ((hsym i w).trans hj)
      · intro i j hij
        exact (hall i).elim (fun hi => Or.inl ⟨hi, hvwClass hi hij⟩)
          (fun hi => Or.inr ⟨hi, hwvClass hi hij⟩)
  refine ⟨?_, hcases⟩
  let ev : Fin m ≃ C v := Fintype.equivOfCardEq (by simp [hcard])
  let ew : Fin m ≃ C w := Fintype.equivOfCardEq (by simp [hcard])
  let N : Matrix (Fin m) (Fin m) ℤ := fun i j => A (ev i).val (ew j).val
  refine ⟨N, fun i j => ?_, ?_⟩
  · by_cases h : G.Adj (ev i).val (ew j).val <;> simp [N, A, SimpleGraph.adjMatrix_apply, h]
  · ext i j
    have hmul : (N * Nᵀ) i j = (A ^ 2) (ev i).val (ev j).val := by
      rw [Matrix.mul_apply, pow_two, Matrix.mul_apply]
      change (∑ k, A (ev i).val (ew k).val * A (ev j).val (ew k).val) = _
      have hsymA (a b : V) : A a b = A b a := by
        change G.adjMatrix ℤ a b = G.adjMatrix ℤ b a
        simp only [SimpleGraph.adjMatrix_apply, G.adj_comm a b]
      calc
        _ = ∑ k, A (ev i).val (ew k).val * A (ew k).val (ev j).val :=
          Finset.sum_congr rfl (fun k _ => by rw [hsymA (ev j).val (ew k).val])
        _ = _ := ?_
      rw [ew.sum_comp (fun k : C w => A (ev i).val k.val * A k.val (ev j).val),
        ← Finset.sum_subtype (Finset.univ.filter (fun k => k ∈ C w))
          (fun k => by simp) (fun k => A (ev i).val k * A k (ev j).val)]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k _ hk
      have hn : ¬G.Adj (ev i).val k := by
        intro h
        exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          htransport ((hsym _ _).trans (ev i).property) hvw h⟩)
      simp [A, SimpleGraph.adjMatrix_apply, hn]
    rw [hmul]
    have hh : K (ev i).val (ev j).val = 1 :=
      htrans ((hsym _ _).trans (ev i).property) (ev j).property
    have heq : (ev i).val = (ev j).val ↔ i = j :=
      ⟨fun h => ev.injective (Subtype.ext h), fun h => congrArg (fun k => (ev k).val) h⟩
    simp only [K, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, heq] at hh
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply]
    change (A ^ 2) (ev i).val (ev j).val = (q : ℤ) • (if i = j then 1 else 0) + 1
    omega


end Graph

end FormalChemResearch.MoharMedians
