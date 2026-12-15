import Conjectures.CoupledCluster.CCZ511CharZeroAndDualIncidence
import Conjectures.CoupledCluster.CCZ412KrullTools
import Conjectures.CoupledCluster.CCInfiniteFamiliesAndPfaffian

/-! Global variable-kernel hole-rank-1 exclusion bound on `Z(4, 10) = ccdZeroLocus 4 6`.

We prove that the locus of points `x ∈ Z(4, 10) ⊂ ℂ^90` whose `60 × 60` fiber matrix
`z511FiberMatrix x` annihilates a nonzero decomposable tensor `h ⊗ ω ∈ H_4 ⊗ Λ² V_6`
has Krull dimension at most `70` (strictly below `dim Z(4, 10) = 75`), via:
1. `(GL_4 × GL_6)`-equivariance of `z410ZeroSet` and `z511FiberMatrix`;
2. polynomial Gaussian-elimination charts covering all three skew-symmetric rank strata
   `rank(ω) ∈ {2, 4, 6}`;
3. lifting Stage 8's `rank(ω) = 2` bound (`≤ 58`) over `ℙ(H_4) × Gr(2, 6)` (`11 + 58 = 69`);
4. exact diagonal `6 × 6` Jacobian minors for `rank(ω) = 4` (`≤ 54`) lifted over
   `ℙ(H_4) × ℙ({rank ω = 4})` (`16 + 54 = 70`);
5. invertibility of wedging with `e_01 + e_23 + e_45` (`det = 2`) for `rank(ω) = 6`,
   forcing `x` into a `GL_4`-translate of the `45`-dim hole-star subspace (`3 + 45 = 48`). -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

open scoped BigOperators Matrix
open Matrix MvPolynomial
open W4_CoupledCluster.CCInfiniteFamiliesAndPfaffian
open W4_CoupledCluster.CCZ511SupportAndP3
open W4_CoupledCluster.CCZ511CharZeroAndDualIncidence
open W4_CoupledCluster.CCZ412CoordBridge W4_CoupledCluster.CCZ412KrullTools

namespace W4_CoupledCluster.CCZ511GlobalVariableKernel

/-! ## Section 1: Combinatorial indices, exterior maps, and `GL_4 × GL_6` equivariance -/

section Combinatorics

private def subsets : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (subsets k xs).map (x :: ·) ++ subsets (k + 1) xs

private def basis4_2 : Array (List ℕ) := #[[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]]
private def basis6_2 : Array (List ℕ) :=
  #[[0, 1], [0, 2], [0, 3], [0, 4], [0, 5],
    [1, 2], [1, 3], [1, 4], [1, 5],
    [2, 3], [2, 4], [2, 5],
    [3, 4], [3, 5],
    [4, 5]]
private def basis6_4 : Array (List ℕ) :=
  #[[0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 2, 5], [0, 1, 3, 4], [0, 1, 3, 5],
    [0, 1, 4, 5], [0, 2, 3, 4], [0, 2, 3, 5], [0, 2, 4, 5], [0, 3, 4, 5],
    [1, 2, 3, 4], [1, 2, 3, 5], [1, 2, 4, 5], [1, 3, 4, 5], [2, 3, 4, 5]]

private def basis (n k : ℕ) := (subsets k (List.range n)).toArray

private theorem basis4_2_eq : basis 4 2 = basis4_2 := by decide +kernel
private theorem basis6_2_eq : basis 6 2 = basis6_2 := by decide +kernel
private theorem basis6_4_eq : basis 6 4 = basis6_4 := by decide +kernel

private def inversions (xs : List ℕ) : ℕ :=
  match xs with
  | [] => 0
  | x :: ys => ys.countP (· < x) + inversions ys

private def permSign (xs : List ℕ) : ℤ := (-1) ^ inversions xs

private def remaining (n : ℕ) (xs : List ℕ) := (List.range n).filter (fun i => !xs.contains i)

private def vp (u : Fin 15) := basis6_2[u.val]!

private def hSign (a b : Fin 4) : ℤ :=
  if a = b then 0 else permSign (remaining 4 [a.val, b.val] ++ [a.val, b.val])

private def hNum (a b : Fin 4) : ℕ :=
  basis4_2.toList.idxOf (remaining 4 [a.val, b.val])

private def hNumFin (a b : Fin 4) : Fin 6 := Fin.ofNat 6 (hNum a b)

private def vNum (u v : Fin 15) : ℕ :=
  basis6_2.toList.idxOf (remaining 6 (vp u ++ vp v))

private def vNumFin (u v : Fin 15) : Fin 15 := Fin.ofNat 15 (vNum u v)

private def vSign (u v : Fin 15) : ℤ :=
  if (vp u).any (fun k => (vp v).contains k) then 0
  else permSign (remaining 6 (vp u ++ vp v) ++ vp u ++ vp v)

private def pair4 (p : Fin 6) : Fin 4 × Fin 4 :=
  match p.val with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3)
  | 3 => (1, 2) | 4 => (1, 3) | _ => (2, 3)

private theorem pair4_vals :
    pair4 0 = (0, 1) ∧ pair4 1 = (0, 2) ∧ pair4 2 = (0, 3) ∧
    pair4 3 = (1, 2) ∧ pair4 4 = (1, 3) ∧ pair4 5 = (2, 3) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem fin4_vec_injective {α : Type*} {a b c d : α}
    (h : ([a, b, c, d] : List α).Nodup) :
    Function.Injective ![a, b, c, d] := by
  have hget (i : Fin 4) : (![a, b, c, d] : Fin 4 → α) i = [a, b, c, d][i.val] := by
    fin_cases i <;> rfl
  intro i j hij
  rw [hget i, hget j] at hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff h).mp hij)

private theorem fin4_vec_dup {α : Type*} {a b c d : α}
    (h : ¬ ([a, b, c, d] : List α).Nodup) :
    ∃ i j : Fin 4, i ≠ j ∧ (![a, b, c, d] : Fin 4 → α) i = ![a, b, c, d] j := by
  by_contra hc
  push Not at hc
  apply h
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hi' : i < 4 := hi
  have hj' : j < 4 := hj
  have hget (k : Fin 4) : (![a, b, c, d] : Fin 4 → α) k = [a, b, c, d][k.val] := by
    fin_cases k <;> rfl
  have heq : (![a, b, c, d] : Fin 4 → α) ⟨i, hi'⟩ = ![a, b, c, d] ⟨j, hj'⟩ := by
    rw [hget, hget]; exact hij
  by_contra hne
  exact hc ⟨i, hi'⟩ ⟨j, hj'⟩ (fun e => hne (Fin.ext (congrArg Fin.val e))) heq

private theorem fin6_vec_injective {α : Type*} {a b c d e f : α}
    (h : ([a, b, c, d, e, f] : List α).Nodup) :
    Function.Injective ![a, b, c, d, e, f] := by
  have hget (i : Fin 6) : (![a, b, c, d, e, f] : Fin 6 → α) i = [a, b, c, d, e, f][i.val] := by
    fin_cases i <;> rfl
  intro i j hij
  rw [hget i, hget j] at hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff h).mp hij)

private def pair6 (p : Fin 15) : Fin 6 × Fin 6 :=
  match p.val with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4) | 4 => (0, 5)
  | 5 => (1, 2) | 6 => (1, 3) | 7 => (1, 4) | 8 => (1, 5)
  | 9 => (2, 3) | 10 => (2, 4) | 11 => (2, 5)
  | 12 => (3, 4) | 13 => (3, 5) | _ => (4, 5)

private def four6 (r : Fin 15) (i : Fin 4) : Fin 6 :=
  match r.val, i.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, _ => 3
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 2 | 1, _ => 4
  | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 2 | 2, _ => 5
  | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 3 | 3, _ => 4
  | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => 3 | 4, _ => 5
  | 5, 0 => 0 | 5, 1 => 1 | 5, 2 => 4 | 5, _ => 5
  | 6, 0 => 0 | 6, 1 => 2 | 6, 2 => 3 | 6, _ => 4
  | 7, 0 => 0 | 7, 1 => 2 | 7, 2 => 3 | 7, _ => 5
  | 8, 0 => 0 | 8, 1 => 2 | 8, 2 => 4 | 8, _ => 5
  | 9, 0 => 0 | 9, 1 => 3 | 9, 2 => 4 | 9, _ => 5
  | 10, 0 => 1 | 10, 1 => 2 | 10, 2 => 3 | 10, _ => 4
  | 11, 0 => 1 | 11, 1 => 2 | 11, 2 => 3 | 11, _ => 5
  | 12, 0 => 1 | 12, 1 => 2 | 12, 2 => 4 | 12, _ => 5
  | 13, 0 => 1 | 13, 1 => 3 | 13, 2 => 4 | 13, _ => 5
  | _, 0 => 2 | _, 1 => 3 | _, 2 => 4 | _, _ => 5

private def pairOf4 (a b : Fin 4) : Fin 6 :=
  Fin.ofNat 6 (basis4_2.toList.idxOf [a.val, b.val])

private def pairOf6 (a b : Fin 6) : Fin 15 :=
  Fin.ofNat 15 (basis6_2.toList.idxOf [a.val, b.val])

private theorem pair4_lt : ∀ p : Fin 6, (pair4 p).1 < (pair4 p).2 := by decide +kernel
private theorem pair6_lt : ∀ p : Fin 15, (pair6 p).1 < (pair6 p).2 := by decide +kernel
private theorem pair4_inj : Function.Injective pair4 := by decide +kernel
private theorem pair6_inj : Function.Injective pair6 := by decide +kernel

private theorem pairOf4_spec :
    ∀ a b : Fin 4, a < b → pair4 (pairOf4 a b) = (a, b) := by decide +kernel
private theorem pairOf6_spec :
    ∀ a b : Fin 6, a < b → pair6 (pairOf6 a b) = (a, b) := by decide +kernel
private theorem pairOf4_pair4 : ∀ p : Fin 6, pairOf4 (pair4 p).1 (pair4 p).2 = p := by
  decide +kernel
private theorem pairOf6_pair6 : ∀ p : Fin 15, pairOf6 (pair6 p).1 (pair6 p).2 = p := by
  decide +kernel

private theorem pair4_basis : ∀ p : Fin 6,
    basis4_2[p.val]! = [(pair4 p).1.val, (pair4 p).2.val] := by decide +kernel
private theorem pair6_basis : ∀ p : Fin 15,
    vp p = [(pair6 p).1.val, (pair6 p).2.val] := by decide +kernel

private theorem fiber_entry_eq {R : Type*} [CommRing R] (x : Fin 90 → R) (i j : Fin 60) :
    z511FiberMatrix x i j =
      (hSign (i.divNat (m := 4) (n := 15)) (j.divNat (m := 4) (n := 15)) *
        vSign (i.modNat (m := 4) (n := 15)) (j.modNat (m := 4) (n := 15)) : ℤ) •
        x (finProdFinEquiv
          (hNumFin (i.divNat (m := 4) (n := 15)) (j.divNat (m := 4) (n := 15)),
           vNumFin (i.modNat (m := 4) (n := 15)) (j.modNat (m := 4) (n := 15)))) := by
  classical
  let a := i.divNat (m := 4) (n := 15)
  let b := j.divNat (m := 4) (n := 15)
  let u := i.modNat (m := 4) (n := 15)
  let v := j.modNat (m := 4) (n := 15)
  have hvp_eq : ∀ k : Fin 15, (basis 6 2)[k.val]! = vp k := fun k => by rw [basis6_2_eq]; rfl
  change (if a.val = b.val ∨ ¬ List.Disjoint (basis 6 2)[u.val]! (basis 6 2)[v.val]! then 0 else _) =
    (hSign a b * vSign u v : ℤ) • x (finProdFinEquiv (hNumFin a b, vNumFin u v))
  rw [hvp_eq u, hvp_eq v]
  have hd : (vp u).any (fun k => (vp v).contains k) = true ↔
      ¬ List.Disjoint (vp u) (vp v) := by simp [List.disjoint_left]
  simp only [hSign, vSign, hd, Fin.val_inj]
  by_cases he : a = b
  · simp [he]
  by_cases hn : List.Disjoint (vp u) (vp v)
  · rw [ite_eq_right (by tauto), ite_eq_right he, ite_eq_right (not_not.mpr hn)]
    congr 2
    · rw [show i.val / 15 = a.val from rfl, show j.val / 15 = b.val from rfl]
      clear he; clear_value a b; revert a b; decide +kernel
    · rw [show i.val % 15 = u.val from rfl, show j.val % 15 = v.val from rfl]
      clear hn hd; clear_value u v; revert u v; decide +kernel
    · rw [show i.val / 15 = a.val from rfl, show j.val / 15 = b.val from rfl,
          show i.val % 15 = u.val from rfl, show j.val % 15 = v.val from rfl]
      have hf : (vp u).any (fun k => (vp v).contains k) = false := by
        cases h : (vp u).any (fun k => (vp v).contains k) with
        | false => rfl
        | true => exact absurd (hd.mp h) (not_not.mpr hn)
      have hfin : ∀ (p : Fin 6) (q : Fin 15),
          Fin.ofNat 90 (p.val * 15 + q.val) = finProdFinEquiv (m := 6) (n := 15) (p, q) := by
        decide +kernel
      rw [← hfin]
      congr 1
      congr 1
      · congr 1
        clear hn hd hf; clear_value a b; revert a b he; decide +kernel
      · clear he hn hd; clear_value u v; revert u v hf; decide +kernel
  · simp [hn]

private theorem countP_ofFn {n : ℕ} (f : Fin n → ℕ) (p : ℕ → Bool) :
    (List.ofFn f).countP p = (Finset.univ.filter fun i : Fin n => p (f i) = true).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.countP_cons, ih (fun i => f i.succ)]
    have hsplit : (Finset.univ.filter fun i : Fin (n + 1) => p (f i) = true) =
        (if p (f 0) = true then {0} else ∅) ∪
        ((Finset.univ.filter fun i : Fin n => p (f i.succ) = true).map
          ⟨Fin.succ, Fin.succ_injective n⟩) := by
      ext i
      cases i using Fin.cases with
      | zero => split_ifs with h <;> simp [h]
      | succ i => split_ifs <;> simp
    have hdisj : Disjoint (if p (f 0) = true then ({0} : Finset (Fin (n + 1))) else ∅)
        ((Finset.univ.filter fun i : Fin n => p (f i.succ) = true).map
          ⟨Fin.succ, Fin.succ_injective n⟩) := by
      split_ifs <;> simp
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map]
    split_ifs <;> simp [add_comm]

private theorem inversions_ofFn {n : ℕ} (f : Fin n → ℕ) :
    inversions (List.ofFn f) =
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ f p.2 < f p.1).card := by
  induction n with
  | zero => simp [inversions]
  | succ n ih =>
    rw [List.ofFn_succ, inversions, countP_ofFn, ih (fun i => f i.succ)]
    let e0 : Fin n ↪ Fin (n + 1) × Fin (n + 1) :=
      ⟨fun j => (0, j.succ), fun a b h => Fin.succ_injective n (congrArg Prod.snd h)⟩
    let e1 : Fin n × Fin n ↪ Fin (n + 1) × Fin (n + 1) :=
      ⟨fun p => (p.1.succ, p.2.succ), fun a b h =>
        Prod.ext (Fin.succ_injective n (congrArg Prod.fst h))
                 (Fin.succ_injective n (congrArg Prod.snd h))⟩
    let s0 : Finset (Fin (n + 1) × Fin (n + 1)) :=
      (Finset.univ.filter fun j : Fin n => f j.succ < f 0).map e0
    let s1 : Finset (Fin (n + 1) × Fin (n + 1)) :=
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ f p.2.succ < f p.1.succ).map e1
    have hdisj : Disjoint s0 s1 := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      simp only [s0, s1, Finset.mem_map] at hx0 hx1
      obtain ⟨j, _, rfl⟩ := hx0
      obtain ⟨p, _, hp⟩ := hx1
      exact Fin.succ_ne_zero p.1 (congrArg Prod.fst hp)
    have hunion :
        ((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter
          fun p => p.1 < p.2 ∧ f p.2 < f p.1) = s0 ∪ s1 := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, s0, s1,
        Finset.mem_map]
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero =>
          simp only [lt_irrefl, false_and, false_iff, not_or, not_exists, not_and]
          exact ⟨fun j _ h => Fin.succ_ne_zero j (congrArg Prod.snd h),
                 fun p _ h => Fin.succ_ne_zero p.1 (congrArg Prod.fst h)⟩
        | succ b =>
          simp only [Fin.succ_pos, true_and]
          constructor
          · intro h; exact Or.inl ⟨b, h, rfl⟩
          · rintro (⟨j, hj, hb⟩ | ⟨p, _, h0⟩)
            · have e : j = b := Fin.succ_injective n (congrArg Prod.snd hb)
              rwa [← e]
            · exact (Fin.succ_ne_zero p.1 (congrArg Prod.fst h0)).elim
      | succ a =>
        cases b using Fin.cases with
        | zero =>
          simp only [Fin.not_lt_zero, false_and, false_iff, not_or, not_exists, not_and]
          exact ⟨fun j _ h => Fin.succ_ne_zero a (congrArg Prod.fst h).symm,
                 fun p _ h => Fin.succ_ne_zero p.2 (congrArg Prod.snd h)⟩
        | succ b =>
          constructor
          · rintro ⟨hab, hf⟩
            exact Or.inr ⟨(a, b), ⟨Fin.succ_lt_succ_iff.mp hab, hf⟩, rfl⟩
          · rintro (⟨j, _, h0⟩ | ⟨p, hp, h1⟩)
            · exact (Fin.succ_ne_zero a (congrArg Prod.fst h0).symm).elim
            · have e1' : p.1 = a := Fin.succ_injective n (congrArg Prod.fst h1)
              have e2' : p.2 = b := Fin.succ_injective n (congrArg Prod.snd h1)
              rw [← e1', ← e2']
              exact ⟨Fin.succ_lt_succ_iff.mpr hp.1, hp.2⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    simp

private theorem inversions_append_count {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (σ.sign : ℤ) = permSign (List.ofFn fun i : Fin n => (σ i).val) := by
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  have hcard : inversions (List.ofFn fun i : Fin n => (σ i).val) =
      (pairs.filter fun p => (σ p.2).val < (σ p.1).val).card := by
    rw [inversions_ofFn]
    congr 1
    ext p
    simp [pairs]
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.vandermonde fun i : Fin n => (i.val : ℤ)
  have hdet_sub : (M.submatrix σ id).det = (σ.sign : ℤ) * M.det := by
    rw [Matrix.det_permute]; rfl
  have hM : M.det = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((j.val : ℤ) - (i.val : ℤ)) := by
    rw [Matrix.det_vandermonde]
  have hMσ : (M.submatrix σ id).det =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (((σ j).val : ℤ) - ((σ i).val : ℤ)) := by
    have he : M.submatrix σ id = Matrix.vandermonde fun i : Fin n => ((σ i).val : ℤ) := by
      ext i j; simp [M, Matrix.vandermonde]
    rw [he, Matrix.det_vandermonde]
  have hprod_pairs (f : Fin n → ℤ) :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (f j - f i)) = ∏ p ∈ pairs, (f p.2 - f p.1) := by
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    · intro x₁ _ x₂ _ h; cases x₁; cases x₂; simp_all
    · intro p hp; simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨⟨p.1, p.2⟩, by simp [hp], rfl⟩
    · intros; rfl
  have hpos : (∏ p ∈ pairs, ((p.2.val : ℤ) - (p.1.val : ℤ))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have hlt : p.1.val < p.2.val := (Finset.mem_filter.mp hp).2
    omega
  have hsign_prod :
      (∏ p ∈ pairs, (((σ p.2).val : ℤ) - ((σ p.1).val : ℤ))) =
      (-1 : ℤ) ^ (pairs.filter fun p => (σ p.2).val < (σ p.1).val).card *
        ∏ p ∈ pairs, ((p.2.val : ℤ) - (p.1.val : ℤ)) := by
    have hsplit : (∏ p ∈ pairs, (((σ p.2).val : ℤ) - ((σ p.1).val : ℤ))) =
        ∏ p ∈ pairs, ((if (σ p.2).val < (σ p.1).val then (-1 : ℤ) else 1) *
          |((σ p.2).val : ℤ) - ((σ p.1).val : ℤ)|) := by
      apply Finset.prod_congr rfl
      intro p _
      split_ifs with h
      · rw [abs_of_neg (by omega)]; ring
      · rw [abs_of_nonneg (by omega)]; ring
    rw [hsplit, Finset.prod_mul_distrib]
    congr 1
    · rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    · refine Finset.prod_bij
        (fun p _ => if (σ p.1) < (σ p.2) then (σ p.1, σ p.2) else (σ p.2, σ p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        split_ifs with h
        · exact h
        · exact lt_of_le_of_ne (not_lt.mp h) (fun e => hp.ne (σ.injective e.symm))
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        split_ifs at heq with h₁ h₂ h₂
        · exact Prod.ext (σ.injective (congrArg Prod.fst heq)) (σ.injective (congrArg Prod.snd heq))
        · have e1 : p₁.1 = p₂.2 := σ.injective (congrArg Prod.fst heq)
          have e2 : p₁.2 = p₂.1 := σ.injective (congrArg Prod.snd heq)
          exact absurd (e1 ▸ e2 ▸ hp₁) (not_lt.mpr hp₂.le)
        · have e1 : p₁.2 = p₂.1 := σ.injective (congrArg Prod.fst heq)
          have e2 : p₁.1 = p₂.2 := σ.injective (congrArg Prod.snd heq)
          exact absurd (e1 ▸ e2 ▸ hp₂) (not_lt.mpr hp₁.le)
        · exact Prod.ext (σ.injective (congrArg Prod.snd heq)) (σ.injective (congrArg Prod.fst heq))
      · intro q hq
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        by_cases h : σ.symm q.1 < σ.symm q.2
        · refine ⟨(σ.symm q.1, σ.symm q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ?_⟩
          simp [hq]
        · have h' : σ.symm q.2 < σ.symm q.1 :=
            lt_of_le_of_ne (not_lt.mp h) (fun e => hq.ne (σ.symm.injective e.symm))
          refine ⟨(σ.symm q.2, σ.symm q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩, ?_⟩
          simp [not_lt.mpr hq.le]
      · intro p hp
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        split_ifs with h
        · have hv : (σ p.1).val < (σ p.2).val := h
          rw [abs_of_nonneg (by omega)]
        · have h' : (σ p.2).val < (σ p.1).val :=
            lt_of_le_of_ne (not_lt.mp h) (fun e => hp.ne (σ.injective (Fin.ext e.symm)))
          rw [abs_of_neg (by omega)]; ring
  rw [hMσ, hM, hprod_pairs, hprod_pairs, hsign_prod] at hdet_sub
  rw [permSign, hcard]
  exact mul_right_cancel₀ hpos hdet_sub.symm

end Combinatorics

section ExteriorAction

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem det_fin_four (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3 +
               M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 - M 1 2 * M 2 0 * M 3 3 +
               M 1 2 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 - M 1 1 * M 2 0 * M 3 3 +
               M 1 1 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 - M 1 1 * M 2 0 * M 3 2 +
               M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.succAbove,
    Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  norm_num
  ring

def det2 (M : Matrix (Fin 4) (Fin 4) R) (r₀ r₁ c₀ c₁ : Fin 4) : R :=
  M r₀ c₀ * M r₁ c₁ - M r₀ c₁ * M r₁ c₀

theorem det4_laplace_pairs (M : Matrix (Fin 4) (Fin 4) R) :
    (det2 M 0 1 0 1 * det2 M 2 3 2 3 + det2 M 2 3 0 1 * det2 M 0 1 2 3) -
    (det2 M 0 2 0 1 * det2 M 1 3 2 3 + det2 M 1 3 0 1 * det2 M 0 2 2 3) +
    (det2 M 0 3 0 1 * det2 M 1 2 2 3 + det2 M 1 2 0 1 * det2 M 0 3 2 3) = M.det := by
  simp only [det_fin_four, det2]
  ring

def wedge2 {n m : ℕ} (pair : Fin m → Fin n × Fin n) (g : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin m) (Fin m) R :=
  .of fun p q =>
    g (pair p).1 (pair q).1 * g (pair p).2 (pair q).2 -
    g (pair p).1 (pair q).2 * g (pair p).2 (pair q).1

abbrev wedge2_4 (g : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 6) (Fin 6) R := wedge2 pair4 g
abbrev wedge2_6 (g : Matrix (Fin 6) (Fin 6) R) : Matrix (Fin 15) (Fin 15) R := wedge2 pair6 g

theorem wedge2_map {n m : ℕ} (pair : Fin m → Fin n × Fin n) (φ : R →+* S)
    (g : Matrix (Fin n) (Fin n) R) :
    (wedge2 pair g).map φ = wedge2 pair (g.map φ) := by
  ext p q
  simp [wedge2]

theorem wedge2_one {n m : ℕ} (pair : Fin m → Fin n × Fin n)
    (hlt : ∀ p, (pair p).1 < (pair p).2) (hinj : Function.Injective pair) :
    wedge2 pair (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext p q
  simp only [wedge2, of_apply, Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq
    have hne : (pair p).1 ≠ (pair p).2 := (hlt p).ne
    simp [hne, hne.symm]
  · have hne : pair p ≠ pair q := fun h => hpq (hinj h)
    have h1 : ¬((pair p).1 = (pair q).1 ∧ (pair p).2 = (pair q).2) := by
      intro ⟨h1, h2⟩; exact hne (Prod.ext h1 h2)
    have h2 : ¬((pair p).1 = (pair q).2 ∧ (pair p).2 = (pair q).1) := by
      intro ⟨h1, h2⟩
      have ha := hlt p
      have hb := hlt q
      rw [h1, h2] at ha
      exact lt_asymm ha hb
    by_cases h11 : (pair p).1 = (pair q).1 <;> by_cases h22 : (pair p).2 = (pair q).2
    · exact (h1 ⟨h11, h22⟩).elim
    · by_cases h12 : (pair p).1 = (pair q).2 <;> by_cases h21 : (pair p).2 = (pair q).1
      · exact (h2 ⟨h12, h21⟩).elim
      · simp [hpq, h22, h21]
      · simp [hpq, h22, h12]
      · simp [hpq, h22, h12]
    · by_cases h12 : (pair p).1 = (pair q).2 <;> by_cases h21 : (pair p).2 = (pair q).1
      · exact (h2 ⟨h12, h21⟩).elim
      · simp [hpq, h11, h21]
      · simp [hpq, h11, h12]
      · simp [hpq, h11, h12]
    · by_cases h12 : (pair p).1 = (pair q).2 <;> by_cases h21 : (pair p).2 = (pair q).1
      · exact (h2 ⟨h12, h21⟩).elim
      · simp [hpq, h11, h21]
      · simp [hpq, h11, h12]
      · simp [hpq, h11, h12]

theorem wedge2_mul {n m : ℕ} (pair : Fin m → Fin n × Fin n)
    (hlt : ∀ p, (pair p).1 < (pair p).2) (hinj : Function.Injective pair)
    (hsurj : ∀ a b : Fin n, a < b → ∃ k : Fin m, pair k = (a, b))
    (A B : Matrix (Fin n) (Fin n) R) :
    wedge2 pair (A * B) = wedge2 pair A * wedge2 pair B := by
  ext p q
  simp only [wedge2, of_apply, Matrix.mul_apply]
  have hexp :
      (∑ x, A (pair p).1 x * B x (pair q).1) * (∑ y, A (pair p).2 y * B y (pair q).2) -
      (∑ x, A (pair p).1 x * B x (pair q).2) * (∑ y, A (pair p).2 y * B y (pair q).1) =
      ∑ x : Fin n, ∑ y : Fin n,
        A (pair p).1 x * A (pair p).2 y *
          (B x (pair q).1 * B y (pair q).2 - B x (pair q).2 * B y (pair q).1) := by
    have hmul (c d : Fin n → R) : (∑ x, c x) * (∑ y, d y) = ∑ x, ∑ y, c x * d y := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => Finset.mul_sum ..
    rw [hmul, hmul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro x _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro y _
    ring
  rw [hexp, ← Fintype.sum_prod_type']
  let f (z : Fin n × Fin n) : R :=
    A (pair p).1 z.1 * A (pair p).2 z.2 *
      (B z.1 (pair q).1 * B z.2 (pair q).2 - B z.1 (pair q).2 * B z.2 (pair q).1)
  change ∑ z : Fin n × Fin n, f z = _
  have hpart : (Finset.univ : Finset (Fin n × Fin n)) =
      (Finset.univ.filter fun z : Fin n × Fin n => z.1 < z.2) ∪
      ((Finset.univ.filter fun z : Fin n × Fin n => z.1 = z.2) ∪
       (Finset.univ.filter fun z : Fin n × Fin n => z.2 < z.1)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact lt_trichotomy a b
  have hd1 : Disjoint (Finset.univ.filter fun z : Fin n × Fin n => z.1 < z.2)
      ((Finset.univ.filter fun z : Fin n × Fin n => z.1 = z.2) ∪
       (Finset.univ.filter fun z : Fin n × Fin n => z.2 < z.1)) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hz1 hz2
    rcases hz2 with h | h
    · exact hz1.ne h
    · exact lt_asymm hz1 h
  have hd2 : Disjoint (Finset.univ.filter fun z : Fin n × Fin n => z.1 = z.2)
      (Finset.univ.filter fun z : Fin n × Fin n => z.2 < z.1) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
    exact hz2.ne hz1.symm
  rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
  have hdiag : ∑ z ∈ Finset.univ.filter (fun z : Fin n × Fin n => z.1 = z.2), f z = 0 := by
    apply Finset.sum_eq_zero; intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    simp only [f, hz]; ring
  rw [hdiag, zero_add]
  have hgt : ∑ z ∈ Finset.univ.filter (fun z : Fin n × Fin n => z.2 < z.1), f z =
      ∑ z ∈ Finset.univ.filter (fun z : Fin n × Fin n => z.1 < z.2), f (z.2, z.1) := by
    refine Finset.sum_bij (fun z _ => (z.2, z.1)) ?_ ?_ ?_ ?_
    · intro z hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
    · intro z₁ _ z₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro z hz; exact ⟨(z.2, z.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩, rfl⟩
    · intros; rfl
  rw [hgt, ← Finset.sum_add_distrib]
  refine Finset.sum_bij (fun z hz => (hsurj z.1 z.2 (Finset.mem_filter.mp hz).2).choose) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro z₁ hz₁ z₂ hz₂ h
    have h1 := (hsurj z₁.1 z₁.2 (Finset.mem_filter.mp hz₁).2).choose_spec
    have h2 := (hsurj z₂.1 z₂.2 (Finset.mem_filter.mp hz₂).2).choose_spec
    rw [h] at h1
    exact h1.symm.trans h2
  · intro k _
    refine ⟨pair k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt k⟩, ?_⟩
    exact hinj (hsurj (pair k).1 (pair k).2 (hlt k)).choose_spec
  · intro z hz
    have hspec := (hsurj z.1 z.2 (Finset.mem_filter.mp hz).2).choose_spec
    simp only [f, hspec]
    ring

theorem wedge2_4_one : wedge2_4 (1 : Matrix (Fin 4) (Fin 4) R) = 1 :=
  wedge2_one pair4 pair4_lt pair4_inj

theorem wedge2_4_mul (A B : Matrix (Fin 4) (Fin 4) R) :
    wedge2_4 (A * B) = wedge2_4 A * wedge2_4 B :=
  wedge2_mul pair4 pair4_lt pair4_inj (fun a b h => ⟨pairOf4 a b, pairOf4_spec a b h⟩) A B

theorem wedge2_6_one : wedge2_6 (1 : Matrix (Fin 6) (Fin 6) R) = 1 :=
  wedge2_one pair6 pair6_lt pair6_inj

theorem wedge2_6_mul (A B : Matrix (Fin 6) (Fin 6) R) :
    wedge2_6 (A * B) = wedge2_6 A * wedge2_6 B :=
  wedge2_mul pair6 pair6_lt pair6_inj (fun a b h => ⟨pairOf6 a b, pairOf6_spec a b h⟩) A B

def act90 (gH : Matrix (Fin 4) (Fin 4) R) (gV : Matrix (Fin 6) (Fin 6) R) (x : Fin 90 → R) :
    Fin 90 → R :=
  fun i =>
    let p := (finProdFinEquiv (m := 6) (n := 15)).symm i
    ∑ h : Fin 6, ∑ v : Fin 15,
      wedge2_4 gH p.1 h * wedge2_6 gV p.2 v * x (finProdFinEquiv (h, v))

theorem act90_map (φ : R →+* S) (gH : Matrix (Fin 4) (Fin 4) R)
    (gV : Matrix (Fin 6) (Fin 6) R) (x : Fin 90 → R) (i : Fin 90) :
    φ (act90 gH gV x i) = act90 (gH.map φ) (gV.map φ) (φ ∘ x) i := by
  simp only [act90, map_sum, map_mul, Function.comp_apply, ← wedge2_map]
  rfl

theorem act90_one (x : Fin 90 → R) : act90 1 1 x = x := by
  funext i
  simp only [act90, wedge2_4_one, wedge2_6_one, Matrix.one_apply]
  let p := (finProdFinEquiv (m := 6) (n := 15)).symm i
  change (∑ h : Fin 6, ∑ v : Fin 15,
    (if p.1 = h then 1 else 0) * (if p.2 = v then 1 else 0) * x (finProdFinEquiv (h, v))) = x i
  rw [Finset.sum_eq_single p.1]
  · rw [Finset.sum_eq_single p.2]
    · simp only [↓reduceIte, mul_one, one_mul]
      exact congrArg x ((finProdFinEquiv (m := 6) (n := 15)).apply_symm_apply i)
    · intro v _ hv; simp [hv.symm]
    · simp
  · intro h _ hh; apply Finset.sum_eq_zero; intro v _; simp [hh.symm]
  · simp

theorem act90_mul (gH₁ gH₂ : Matrix (Fin 4) (Fin 4) R)
    (gV₁ gV₂ : Matrix (Fin 6) (Fin 6) R) (x : Fin 90 → R) :
    act90 (gH₁ * gH₂) (gV₁ * gV₂) x = act90 gH₁ gV₁ (act90 gH₂ gV₂ x) := by
  funext i
  let p := (finProdFinEquiv (m := 6) (n := 15)).symm i
  change (∑ h : Fin 6, ∑ v : Fin 15,
      wedge2_4 (gH₁ * gH₂) p.1 h * wedge2_6 (gV₁ * gV₂) p.2 v * x (finProdFinEquiv (h, v))) =
    ∑ h₁ : Fin 6, ∑ v₁ : Fin 15,
      wedge2_4 gH₁ p.1 h₁ * wedge2_6 gV₁ p.2 v₁ *
      act90 gH₂ gV₂ x (finProdFinEquiv (h₁, v₁))
  simp only [wedge2_4_mul, wedge2_6_mul, Matrix.mul_apply, act90, Equiv.symm_apply_apply]
  have hL :
      (∑ h : Fin 6, ∑ v : Fin 15,
        (∑ h₁, wedge2_4 gH₁ p.1 h₁ * wedge2_4 gH₂ h₁ h) *
        (∑ v₁, wedge2_6 gV₁ p.2 v₁ * wedge2_6 gV₂ v₁ v) * x (finProdFinEquiv (h, v))) =
      ∑ h : Fin 6, ∑ v : Fin 15, ∑ h₁ : Fin 6, ∑ v₁ : Fin 15,
        (wedge2_4 gH₁ p.1 h₁ * wedge2_6 gV₁ p.2 v₁) *
        (wedge2_4 gH₂ h₁ h * wedge2_6 gV₂ v₁ v * x (finProdFinEquiv (h, v))) := by
    apply Finset.sum_congr rfl; intro h _
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro h₁ _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro v₁ _
    ring
  have hR :
      (∑ h₁ : Fin 6, ∑ v₁ : Fin 15,
        wedge2_4 gH₁ p.1 h₁ * wedge2_6 gV₁ p.2 v₁ *
        ∑ h : Fin 6, ∑ v : Fin 15,
          wedge2_4 gH₂ h₁ h * wedge2_6 gV₂ v₁ v * x (finProdFinEquiv (h, v))) =
      ∑ h₁ : Fin 6, ∑ v₁ : Fin 15, ∑ h : Fin 6, ∑ v : Fin 15,
        (wedge2_4 gH₁ p.1 h₁ * wedge2_6 gV₁ p.2 v₁) *
        (wedge2_4 gH₂ h₁ h * wedge2_6 gV₂ v₁ v * x (finProdFinEquiv (h, v))) := by
    apply Finset.sum_congr rfl; intro h₁ _
    apply Finset.sum_congr rfl; intro v₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro h _
    rw [Finset.mul_sum]
  rw [hL, hR]
  conv_lhs =>
    arg 2; ext h; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro h₁ _
  conv_lhs =>
    arg 2; ext h; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

def act60Mat (gH : Matrix (Fin 4) (Fin 4) R) (gV : Matrix (Fin 6) (Fin 6) R) :
    Matrix (Fin 60) (Fin 60) R :=
  .of fun i j =>
    gH (i.divNat (m := 4) (n := 15)) (j.divNat (m := 4) (n := 15)) *
    wedge2_6 gV (i.modNat (m := 4) (n := 15)) (j.modNat (m := 4) (n := 15))

theorem act60Mat_one : act60Mat (1 : Matrix (Fin 4) (Fin 4) R) 1 = 1 := by
  ext i j
  simp only [act60Mat, of_apply, wedge2_6_one, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · have hne : i.divNat (m := 4) (n := 15) ≠ j.divNat (m := 4) (n := 15) ∨
        i.modNat (m := 4) (n := 15) ≠ j.modNat (m := 4) (n := 15) := by
      by_contra hc
      push Not at hc
      apply h
      have e := (finProdFinEquiv (m := 4) (n := 15)).symm.injective (Prod.ext hc.1 hc.2)
      exact e
    rcases hne with ha | hb
    · simp [h, ha]
    · simp [h, hb]

theorem act60Mat_mul (gH₁ gH₂ : Matrix (Fin 4) (Fin 4) R)
    (gV₁ gV₂ : Matrix (Fin 6) (Fin 6) R) :
    act60Mat (gH₁ * gH₂) (gV₁ * gV₂) = act60Mat gH₁ gV₁ * act60Mat gH₂ gV₂ := by
  ext i j
  simp only [act60Mat, of_apply, wedge2_6_mul, Matrix.mul_apply]
  rw [← Equiv.sum_comp (finProdFinEquiv (m := 4) (n := 15)), Fintype.sum_prod_type]
  have hdiv : ∀ (a : Fin 4) (u : Fin 15),
      (finProdFinEquiv (m := 4) (n := 15) (a, u)).divNat (m := 4) (n := 15) = a := by
    intro a u; exact congrArg Prod.fst ((finProdFinEquiv (m := 4) (n := 15)).symm_apply_apply (a, u))
  have hmod : ∀ (a : Fin 4) (u : Fin 15),
      (finProdFinEquiv (m := 4) (n := 15) (a, u)).modNat (m := 4) (n := 15) = u := by
    intro a u; exact congrArg Prod.snd ((finProdFinEquiv (m := 4) (n := 15)).symm_apply_apply (a, u))
  simp_rw [hdiv, hmod, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro u _
  ring

def kronVec (h : Fin 4 → ℂ) (ω : Fin 15 → ℂ) : Fin 60 → ℂ :=
  fun i => h ⟨i.val / 15, by omega⟩ * ω ⟨i.val % 15, by omega⟩

theorem act60Mat_mulVec_kronVec (gH : Matrix (Fin 4) (Fin 4) ℂ)
    (gV : Matrix (Fin 6) (Fin 6) ℂ) (h : Fin 4 → ℂ) (ω : Fin 15 → ℂ) :
    act60Mat gH gV *ᵥ kronVec h ω = kronVec (gH *ᵥ h) (wedge2_6 gV *ᵥ ω) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, act60Mat, of_apply, kronVec]
  rw [← Equiv.sum_comp (finProdFinEquiv (m := 4) (n := 15)), Fintype.sum_prod_type]
  have hdiv : ∀ (a : Fin 4) (u : Fin 15),
      (finProdFinEquiv (m := 4) (n := 15) (a, u)).divNat (m := 4) (n := 15) = a := by
    intro a u; exact congrArg Prod.fst ((finProdFinEquiv (m := 4) (n := 15)).symm_apply_apply (a, u))
  have hmod : ∀ (a : Fin 4) (u : Fin 15),
      (finProdFinEquiv (m := 4) (n := 15) (a, u)).modNat (m := 4) (n := 15) = u := by
    intro a u; exact congrArg Prod.snd ((finProdFinEquiv (m := 4) (n := 15)).symm_apply_apply (a, u))
  have hval1 : ∀ (a : Fin 4) (u : Fin 15),
      (⟨(finProdFinEquiv (m := 4) (n := 15) (a, u)).val / 15, by omega⟩ : Fin 4) = a := by
    intro a u; exact hdiv a u
  have hval2 : ∀ (a : Fin 4) (u : Fin 15),
      (⟨(finProdFinEquiv (m := 4) (n := 15) (a, u)).val % 15, by omega⟩ : Fin 15) = u := by
    intro a u; exact hmod a u
  simp_rw [hdiv, hmod, hval1, hval2, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro u _
  change gH ⟨i.val / 15, _⟩ a * wedge2_6 gV ⟨i.val % 15, _⟩ u * (h a * ω u) =
    gH ⟨i.val / 15, _⟩ a * h a * (wedge2_6 gV ⟨i.val % 15, _⟩ u * ω u)
  ring

/-! ### Equivariance of `z410Quadric` -/

private def crossPf' (u v : Fin 6 → R) : R :=
  u 0 * v 5 + v 0 * u 5 - (u 1 * v 4 + v 1 * u 4) + (u 2 * v 3 + v 2 * u 3)

private theorem crossPf'_wedge2_4 (g : Matrix (Fin 4) (Fin 4) R) (u v : Fin 6 → R) :
    crossPf' (wedge2_4 g *ᵥ u) (wedge2_4 g *ᵥ v) = g.det * crossPf' u v := by
  have hbasis : ∀ p q : Fin 6,
      (wedge2_4 g 0 p * wedge2_4 g 5 q + wedge2_4 g 5 p * wedge2_4 g 0 q) -
      (wedge2_4 g 1 p * wedge2_4 g 4 q + wedge2_4 g 4 p * wedge2_4 g 1 q) +
      (wedge2_4 g 2 p * wedge2_4 g 3 q + wedge2_4 g 3 p * wedge2_4 g 2 q) =
      g.det * (if (p = 0 ∧ q = 5) ∨ (p = 5 ∧ q = 0) ∨ (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) then 1
               else if (p = 1 ∧ q = 4) ∨ (p = 4 ∧ q = 1) then -1 else 0) := by
    intro p q
    let cols : Fin 4 → Fin 4 := ![(pair4 p).1, (pair4 p).2, (pair4 q).1, (pair4 q).2]
    have hL := det4_laplace_pairs (g.submatrix id cols)
    have hmatch :
        (wedge2_4 g 0 p * wedge2_4 g 5 q + wedge2_4 g 5 p * wedge2_4 g 0 q) -
        (wedge2_4 g 1 p * wedge2_4 g 4 q + wedge2_4 g 4 p * wedge2_4 g 1 q) +
        (wedge2_4 g 2 p * wedge2_4 g 3 q + wedge2_4 g 3 p * wedge2_4 g 2 q) =
        (g.submatrix id cols).det := by
      rw [← hL]
      simp [wedge2, pair4, det2, cols]
    rw [hmatch]
    let c4 : Fin 6 → Fin 6 → ℤ := fun p q =>
      if (p = 0 ∧ q = 5) ∨ (p = 5 ∧ q = 0) ∨ (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) then 1
      else if (p = 1 ∧ q = 4) ∨ (p = 4 ∧ q = 1) then -1 else 0
    have hcast :
        (if (p = 0 ∧ q = 5) ∨ (p = 5 ∧ q = 0) ∨ (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) then (1 : R)
         else if (p = 1 ∧ q = 4) ∨ (p = 4 ∧ q = 1) then -1 else 0) = (c4 p q : R) := by
      simp only [c4]; split_ifs <;> simp
    rw [hcast]
    by_cases hne : c4 p q ≠ 0
    · have hinj : Function.Injective cols := by
        have hc : ∀ p q : Fin 6, c4 p q ≠ 0 →
            ([(pair4 p).1, (pair4 p).2, (pair4 q).1, (pair4 q).2] : List (Fin 4)).Nodup := by
          decide +kernel
        exact fin4_vec_injective (hc p q hne)
      let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective cols (Finite.injective_iff_bijective.mp hinj)
      have hsub : g.submatrix id cols = g.submatrix id σ := rfl
      rw [hsub, Matrix.det_permute', mul_comm, inversions_append_count σ]
      have hs : permSign (List.ofFn fun i : Fin 4 => (σ i).val) = c4 p q := by
        have hc : ∀ p q : Fin 6, c4 p q ≠ 0 →
            permSign [(pair4 p).1.val, (pair4 p).2.val, (pair4 q).1.val, (pair4 q).2.val] = c4 p q := by
          decide +kernel
        simpa [σ, cols] using hc p q hne
      rw [hs]
    · have hz : c4 p q = 0 := not_not.mp hne
      have hdup : ∃ i j : Fin 4, i ≠ j ∧ cols i = cols j := by
        have hc : ∀ p q : Fin 6, c4 p q = 0 →
            ¬ ([(pair4 p).1, (pair4 p).2, (pair4 q).1, (pair4 q).2] : List (Fin 4)).Nodup := by
          decide +kernel
        exact fin4_vec_dup (hc p q hz)
      obtain ⟨i, j, hij, heq⟩ := hdup
      rw [Matrix.det_zero_of_column_eq hij (fun k => by simp [heq]), hz, Int.cast_zero, mul_zero]
  simp only [crossPf', Matrix.mulVec, dotProduct]
  have h1 : ∀ a b : Fin 6,
      (∑ p : Fin 6, wedge2_4 g a p * u p) * (∑ q : Fin 6, wedge2_4 g b q * v q) =
      ∑ p : Fin 6, ∑ q : Fin 6, (wedge2_4 g a p * wedge2_4 g b q) * (u p * v q) := by
    intro a b
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q _
    ring
  change ((∑ p : Fin 6, wedge2_4 g 0 p * u p) * (∑ q : Fin 6, wedge2_4 g 5 q * v q) +
          (∑ p : Fin 6, wedge2_4 g 0 p * v p) * (∑ q : Fin 6, wedge2_4 g 5 q * u q)) -
         ((∑ p : Fin 6, wedge2_4 g 1 p * u p) * (∑ q : Fin 6, wedge2_4 g 4 q * v q) +
          (∑ p : Fin 6, wedge2_4 g 1 p * v p) * (∑ q : Fin 6, wedge2_4 g 4 q * u q)) +
         ((∑ p : Fin 6, wedge2_4 g 2 p * u p) * (∑ q : Fin 6, wedge2_4 g 3 q * v q) +
          (∑ p : Fin 6, wedge2_4 g 2 p * v p) * (∑ q : Fin 6, wedge2_4 g 3 q * u q)) = _
  have hswap (a b : Fin 6) :
      (∑ p : Fin 6, wedge2_4 g a p * v p) * (∑ q : Fin 6, wedge2_4 g b q * u q) =
      ∑ p : Fin 6, ∑ q : Fin 6, (wedge2_4 g b p * wedge2_4 g a q) * (u p * v q) := by
    rw [mul_comm, h1 b a]
  rw [h1 0 5, hswap 0 5, h1 1 4, hswap 1 4, h1 2 3, hswap 2 3]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have hcomb : ∀ p q : Fin 6,
      (wedge2_4 g 0 p * wedge2_4 g 5 q * (u p * v q) +
       wedge2_4 g 5 p * wedge2_4 g 0 q * (u p * v q)) -
      (wedge2_4 g 1 p * wedge2_4 g 4 q * (u p * v q) +
       wedge2_4 g 4 p * wedge2_4 g 1 q * (u p * v q)) +
      (wedge2_4 g 2 p * wedge2_4 g 3 q * (u p * v q) +
       wedge2_4 g 3 p * wedge2_4 g 2 q * (u p * v q)) =
      g.det * (if (p = 0 ∧ q = 5) ∨ (p = 5 ∧ q = 0) ∨ (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) then 1
               else if (p = 1 ∧ q = 4) ∨ (p = 4 ∧ q = 1) then -1 else 0) * (u p * v q) := by
    intro p q
    rw [← hbasis p q]
    ring
  simp_rw [hcomb]
  simp [Fin.sum_univ_six]
  ring

private def pairIn4 (r : Fin 15) (k : Fin 6) : Fin 15 :=
  match r.val, k.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 5 | 0, 4 => 6 | 0, _ => 9
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 3 | 1, 3 => 5 | 1, 4 => 7 | 1, _ => 10
  | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 4 | 2, 3 => 5 | 2, 4 => 8 | 2, _ => 11
  | 3, 0 => 0 | 3, 1 => 2 | 3, 2 => 3 | 3, 3 => 6 | 3, 4 => 7 | 3, _ => 12
  | 4, 0 => 0 | 4, 1 => 2 | 4, 2 => 4 | 4, 3 => 6 | 4, 4 => 8 | 4, _ => 13
  | 5, 0 => 0 | 5, 1 => 3 | 5, 2 => 4 | 5, 3 => 7 | 5, 4 => 8 | 5, _ => 14
  | 6, 0 => 1 | 6, 1 => 2 | 6, 2 => 3 | 6, 3 => 9 | 6, 4 => 10 | 6, _ => 12
  | 7, 0 => 1 | 7, 1 => 2 | 7, 2 => 4 | 7, 3 => 9 | 7, 4 => 11 | 7, _ => 13
  | 8, 0 => 1 | 8, 1 => 3 | 8, 2 => 4 | 8, 3 => 10 | 8, 4 => 11 | 8, _ => 14
  | 9, 0 => 2 | 9, 1 => 3 | 9, 2 => 4 | 9, 3 => 12 | 9, 4 => 13 | 9, _ => 14
  | 10, 0 => 5 | 10, 1 => 6 | 10, 2 => 7 | 10, 3 => 9 | 10, 4 => 10 | 10, _ => 12
  | 11, 0 => 5 | 11, 1 => 6 | 11, 2 => 8 | 11, 3 => 9 | 11, 4 => 11 | 11, _ => 13
  | 12, 0 => 5 | 12, 1 => 7 | 12, 2 => 8 | 12, 3 => 10 | 12, 4 => 11 | 12, _ => 14
  | 13, 0 => 6 | 13, 1 => 7 | 13, 2 => 8 | 13, 3 => 12 | 13, 4 => 13 | 13, _ => 14
  | _, 0 => 9 | _, 1 => 10 | _, 2 => 11 | _, 3 => 12 | _, 4 => 13 | _, _ => 14

private theorem pairIn4_eq_pairOf6 : ∀ (r : Fin 15) (k : Fin 6),
    pairIn4 r k = pairOf6 (four6 r (pair4 k).1) (four6 r (pair4 k).2) := by
  decide +kernel

private def wedge22 (α β : Fin 15 → R) (r : Fin 15) : R :=
  let p := pairIn4 r
  (α (p 0) * β (p 5) + α (p 5) * β (p 0)) -
  (α (p 1) * β (p 4) + α (p 4) * β (p 1)) +
  (α (p 2) * β (p 3) + α (p 3) * β (p 2))

private def wedge4_6 (g : Matrix (Fin 6) (Fin 6) R) : Matrix (Fin 15) (Fin 15) R :=
  .of fun r s => (g.submatrix (four6 r) (four6 s)).det

private theorem four6_strictMono : ∀ r : Fin 15, StrictMono (four6 r) := by
  intro r a b hab
  revert r a b hab
  decide +kernel

private def fourVirtual' : Fin 15 → (Fin 4 ↪o Fin 6) :=
  ![OrderEmbedding.ofStrictMono ![0, 1, 2, 3] (by decide),
    OrderEmbedding.ofStrictMono ![0, 1, 2, 4] (by decide),
    OrderEmbedding.ofStrictMono ![0, 1, 2, 5] (by decide),
    OrderEmbedding.ofStrictMono ![0, 1, 3, 4] (by decide),
    OrderEmbedding.ofStrictMono ![0, 1, 3, 5] (by decide),
    OrderEmbedding.ofStrictMono ![0, 1, 4, 5] (by decide),
    OrderEmbedding.ofStrictMono ![0, 2, 3, 4] (by decide),
    OrderEmbedding.ofStrictMono ![0, 2, 3, 5] (by decide),
    OrderEmbedding.ofStrictMono ![0, 2, 4, 5] (by decide),
    OrderEmbedding.ofStrictMono ![0, 3, 4, 5] (by decide),
    OrderEmbedding.ofStrictMono ![1, 2, 3, 4] (by decide),
    OrderEmbedding.ofStrictMono ![1, 2, 3, 5] (by decide),
    OrderEmbedding.ofStrictMono ![1, 2, 4, 5] (by decide),
    OrderEmbedding.ofStrictMono ![1, 3, 4, 5] (by decide),
    OrderEmbedding.ofStrictMono ![2, 3, 4, 5] (by decide)]

private def holeId' : Fin 4 ↪o Fin 4 := RelEmbedding.refl _

private def pairAt' (r : Fin 15) (k : Fin 6) : Fin 15 :=
  let a := Fin.ofNat 3 (if k.val < 3 then k.val else 5 - k.val)
  Fin.ofNat 15 (CCGlobalCIAndExcess.excIndex
    (CCGlobalCIAndExcess.quadFactors holeId' (fourVirtual' r) 0 a (k.val ≥ 3)).1)

private theorem pairAt'_eq_pairIn4 : ∀ r : Fin 15, ∀ k : Fin 6, pairAt' r k = pairIn4 r k := by
  decide +kernel

private theorem pairIn4_eq_quad (x : Fin 90 → R) (r : Fin 15) :
    z410Quadric x r =
      crossPf' (fun h => x (finProdFinEquiv (m := 6) (n := 15) (h, pairIn4 r 0)))
               (fun h => x (finProdFinEquiv (m := 6) (n := 15) (h, pairIn4 r 5))) -
      crossPf' (fun h => x (finProdFinEquiv (m := 6) (n := 15) (h, pairIn4 r 1)))
               (fun h => x (finProdFinEquiv (m := 6) (n := 15) (h, pairIn4 r 4))) +
      crossPf' (fun h => x (finProdFinEquiv (m := 6) (n := 15) (h, pairIn4 r 2)))
               (fun h => x (finProdFinEquiv (m := 6) (n := 15) (h, pairIn4 r 3))) := by
  have hslot : ∀ (h : Fin 6) (v : Fin 15),
      Fin.ofNat 90 (15 * h.val + v.val) = finProdFinEquiv (m := 6) (n := 15) (h, v) := by
    decide +kernel
  change crossPf' (fun h => x (Fin.ofNat 90 (15 * h.val + (pairAt' r 0).val)))
                  (fun h => x (Fin.ofNat 90 (15 * h.val + (pairAt' r 5).val))) -
         crossPf' (fun h => x (Fin.ofNat 90 (15 * h.val + (pairAt' r 1).val)))
                  (fun h => x (Fin.ofNat 90 (15 * h.val + (pairAt' r 4).val))) +
         crossPf' (fun h => x (Fin.ofNat 90 (15 * h.val + (pairAt' r 2).val)))
                  (fun h => x (Fin.ofNat 90 (15 * h.val + (pairAt' r 3).val))) = _
  simp_rw [pairAt'_eq_pairIn4, hslot]

private theorem z410Quadric_eq_wedge22 (x : Fin 90 → R) (r : Fin 15) :
    z410Quadric x r =
      wedge22 (fun v => x (finProdFinEquiv (m := 6) (n := 15) (0, v)))
              (fun v => x (finProdFinEquiv (m := 6) (n := 15) (5, v))) r -
      wedge22 (fun v => x (finProdFinEquiv (m := 6) (n := 15) (1, v)))
              (fun v => x (finProdFinEquiv (m := 6) (n := 15) (4, v))) r +
      wedge22 (fun v => x (finProdFinEquiv (m := 6) (n := 15) (2, v)))
              (fun v => x (finProdFinEquiv (m := 6) (n := 15) (3, v))) r := by
  rw [pairIn4_eq_quad]
  simp only [crossPf', wedge22]
  ring

theorem z410Quadric_act90_H (gH : Matrix (Fin 4) (Fin 4) R) (x : Fin 90 → R) (r : Fin 15) :
    z410Quadric (act90 gH 1 x) r = gH.det * z410Quadric x r := by
  have hslice (v : Fin 15) :
      (fun h : Fin 6 => act90 gH 1 x (finProdFinEquiv (h, v))) =
      wedge2_4 gH *ᵥ (fun h : Fin 6 => x (finProdFinEquiv (h, v))) := by
    funext h
    simp only [act90, Equiv.symm_apply_apply, wedge2_6_one, Matrix.one_apply, Matrix.mulVec,
      dotProduct]
    apply Finset.sum_congr rfl; intro h' _
    rw [Finset.sum_eq_single v]
    · simp
    · intro v' _ hv'; simp [hv'.symm]
    · simp
  rw [pairIn4_eq_quad, pairIn4_eq_quad]
  simp only [hslice, crossPf'_wedge2_4]
  ring

private def pair4Join (p q : Fin 15) : ℤ × Fin 15 :=
  let lp := vp p
  let lq := vp q
  if lp.any (fun k => lq.contains k) then (0, 0)
  else
    let sorted := (List.range 6).filter fun i => lp.contains i || lq.contains i
    let idx := basis6_4.toList.idxOf sorted
    (permSign (lp ++ lq), Fin.ofNat 15 idx)

private theorem pair4Join_basis_eq (g : Matrix (Fin 6) (Fin 6) R) (r p q : Fin 15) :
    (wedge2_6 g (pairIn4 r 0) p * wedge2_6 g (pairIn4 r 5) q +
     wedge2_6 g (pairIn4 r 5) p * wedge2_6 g (pairIn4 r 0) q) -
    (wedge2_6 g (pairIn4 r 1) p * wedge2_6 g (pairIn4 r 4) q +
     wedge2_6 g (pairIn4 r 4) p * wedge2_6 g (pairIn4 r 1) q) +
    (wedge2_6 g (pairIn4 r 2) p * wedge2_6 g (pairIn4 r 3) q +
     wedge2_6 g (pairIn4 r 3) p * wedge2_6 g (pairIn4 r 2) q) =
    ((pair4Join p q).1 : R) * wedge4_6 g r (pair4Join p q).2 := by
  let cols : Fin 4 → Fin 6 := ![(pair6 p).1, (pair6 p).2, (pair6 q).1, (pair6 q).2]
  have hL := det4_laplace_pairs (g.submatrix (four6 r) cols)
  have hpair_eq (k : Fin 6) :
      pair6 (pairIn4 r k) = (four6 r (pair4 k).1, four6 r (pair4 k).2) := by
    rw [pairIn4_eq_pairOf6]
    exact pairOf6_spec _ _ (four6_strictMono r (pair4_lt k))
  have hmatch :
      (wedge2_6 g (pairIn4 r 0) p * wedge2_6 g (pairIn4 r 5) q +
       wedge2_6 g (pairIn4 r 5) p * wedge2_6 g (pairIn4 r 0) q) -
      (wedge2_6 g (pairIn4 r 1) p * wedge2_6 g (pairIn4 r 4) q +
       wedge2_6 g (pairIn4 r 4) p * wedge2_6 g (pairIn4 r 1) q) +
      (wedge2_6 g (pairIn4 r 2) p * wedge2_6 g (pairIn4 r 3) q +
       wedge2_6 g (pairIn4 r 3) p * wedge2_6 g (pairIn4 r 2) q) =
      (g.submatrix (four6 r) cols).det := by
    rw [← hL]
    simp only [wedge2, of_apply, hpair_eq, pair4_vals, det2, submatrix_apply, cols,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hmatch]
  by_cases hdisj : (vp p).any (fun k => (vp q).contains k) = true
  · have hdup : ∃ a b : Fin 4, a ≠ b ∧ cols a = cols b := by
      have hc : ∀ p q : Fin 15, (vp p).any (fun k => (vp q).contains k) = true →
          ¬ ([(pair6 p).1, (pair6 p).2, (pair6 q).1, (pair6 q).2] : List (Fin 6)).Nodup := by
        decide +kernel
      exact fin4_vec_dup (hc p q hdisj)
    obtain ⟨a, b, hab, heq⟩ := hdup
    have hz : (g.submatrix (four6 r) cols).det = 0 :=
      Matrix.det_zero_of_column_eq hab (fun i => by simp [heq])
    simp only [hz, pair4Join, hdisj, ↓reduceIte, Int.cast_zero, zero_mul]
  · have hdisj' : (vp p).any (fun k => (vp q).contains k) = false := by
      cases h : (vp p).any (fun k => (vp q).contains k) with
      | false => rfl
      | true => exact absurd h hdisj
    let s := (pair4Join p q).2
    have hex : ∃ σ : Equiv.Perm (Fin 4),
        (∀ i : Fin 4, cols i = four6 s (σ i)) ∧
        (σ.sign : ℤ) = (pair4Join p q).1 := by
      have hmem4 : ∀ (p q : Fin 15), (vp p).any (fun k => (vp q).contains k) = false →
          let s := (pair4Join p q).2
          let l := [four6 s 0, four6 s 1, four6 s 2, four6 s 3]
          (pair6 p).1 ∈ l ∧ (pair6 p).2 ∈ l ∧ (pair6 q).1 ∈ l ∧ (pair6 q).2 ∈ l ∧
          ([(pair6 p).1, (pair6 p).2, (pair6 q).1, (pair6 q).2] : List (Fin 6)).Nodup := by
        decide +kernel
      have hm := hmem4 p q hdisj'
      have hsurj : ∀ i : Fin 4, ∃ j : Fin 4, cols i = four6 s j := by
        have hpick {x : Fin 6} (hx : x ∈ [four6 s 0, four6 s 1, four6 s 2, four6 s 3]) :
            ∃ j : Fin 4, x = four6 s j := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with h | h | h | h
          · exact ⟨0, h⟩
          · exact ⟨1, h⟩
          · exact ⟨2, h⟩
          · exact ⟨3, h⟩
        intro i
        fin_cases i
        · exact hpick hm.1
        · exact hpick hm.2.1
        · exact hpick hm.2.2.1
        · exact hpick hm.2.2.2.1
      have hinj : Function.Injective cols := fin4_vec_injective hm.2.2.2.2
      choose σ hσ using hsurj
      have hσ_inj : Function.Injective σ := by
        intro i₁ i₂ h
        apply hinj
        rw [hσ i₁, hσ i₂, h]
      let e : Equiv.Perm (Fin 4) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
      refine ⟨e, hσ, ?_⟩
      rw [inversions_append_count e]
      have hsign_eq :
          permSign (List.ofFn fun i : Fin 4 => (e i).val) =
          permSign (vp p ++ vp q) := by
        have hlt_iff (i j : Fin 4) : (e j).val < (e i).val ↔ (cols j).val < (cols i).val := by
          have h1 : e j < e i ↔ four6 s (e j) < four6 s (e i) := (four6_strictMono s).lt_iff_lt.symm
          have h2 : four6 s (e j) = cols j := (hσ j).symm
          have h3 : four6 s (e i) = cols i := (hσ i).symm
          rw [h2, h3] at h1
          exact h1
        have hlist : vp p ++ vp q = List.ofFn fun i : Fin 4 => (cols i).val := by
          rw [pair6_basis p, pair6_basis q]
          rfl
        rw [hlist]
        simp only [permSign, inversions, List.ofFn_succ, List.ofFn_zero, List.countP_cons,
          List.countP_nil, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
        have hd (i j : Fin 4) :
            decide ((e j).val < (e i).val) = decide ((cols j).val < (cols i).val) := by
          by_cases hp : (e j).val < (e i).val
          · rw [decide_eq_true hp, decide_eq_true ((hlt_iff i j).mp hp)]
          · rw [decide_eq_false hp, decide_eq_false (mt (hlt_iff i j).mpr hp)]
        have h3 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
        have d01 := hd 0 1; have d02 := hd 0 2; have d03 := hd 0 3
        have d12 := hd 1 2; have d13 := hd 1 3; have d23 := hd 2 3
        change (-1 : ℤ) ^ (_ + (_ + (_ + 0))) = (-1 : ℤ) ^ (_ + (_ + (_ + 0)))
        rw [h3, d01, d02, d03, d12, d13, d23]
      simpa only [pair4Join, hdisj', Bool.false_eq_true, ↓reduceIte] using hsign_eq
    obtain ⟨σ, hσ, hsign⟩ := hex
    have hsub : g.submatrix (four6 r) cols = (g.submatrix (four6 r) (four6 s)).submatrix id σ := by
      ext i j; simp only [Matrix.submatrix_apply, id_eq]; rw [hσ]
    rw [hsub, Matrix.det_permute', hsign]
    rfl

private theorem wedge22_wedge2_6 (g : Matrix (Fin 6) (Fin 6) R) (α β : Fin 15 → R) (r : Fin 15) :
    wedge22 (wedge2_6 g *ᵥ α) (wedge2_6 g *ᵥ β) r =
      ∑ s : Fin 15, wedge4_6 g r s * wedge22 α β s := by
  have h1 (a b : Fin 15) :
      (wedge2_6 g *ᵥ α) a * (wedge2_6 g *ᵥ β) b =
      ∑ p : Fin 15, ∑ q : Fin 15, (wedge2_6 g a p * wedge2_6 g b q) * (α p * β q) := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q _
    ring
  simp only [wedge22, h1, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have hcomb (p q : Fin 15) :
      (wedge2_6 g (pairIn4 r 0) p * wedge2_6 g (pairIn4 r 5) q * (α p * β q) +
       wedge2_6 g (pairIn4 r 5) p * wedge2_6 g (pairIn4 r 0) q * (α p * β q)) -
      (wedge2_6 g (pairIn4 r 1) p * wedge2_6 g (pairIn4 r 4) q * (α p * β q) +
       wedge2_6 g (pairIn4 r 4) p * wedge2_6 g (pairIn4 r 1) q * (α p * β q)) +
      (wedge2_6 g (pairIn4 r 2) p * wedge2_6 g (pairIn4 r 3) q * (α p * β q) +
       wedge2_6 g (pairIn4 r 3) p * wedge2_6 g (pairIn4 r 2) q * (α p * β q)) =
      ((pair4Join p q).1 : R) * wedge4_6 g r (pair4Join p q).2 * (α p * β q) := by
    rw [← pair4Join_basis_eq g r p q]
    ring
  simp_rw [hcomb]
  have hfiber (s : Fin 15) :
      (∑ p : Fin 15, ∑ q : Fin 15,
        if (pair4Join p q).2 = s then ((pair4Join p q).1 : R) * (α p * β q) else 0) =
      (α (pairIn4 s 0) * β (pairIn4 s 5) + α (pairIn4 s 5) * β (pairIn4 s 0)) -
      (α (pairIn4 s 1) * β (pairIn4 s 4) + α (pairIn4 s 4) * β (pairIn4 s 1)) +
      (α (pairIn4 s 2) * β (pairIn4 s 3) + α (pairIn4 s 3) * β (pairIn4 s 2)) := by
    have hspec : ∀ p q : Fin 15,
        let s := (pair4Join p q).2
        let c := (pair4Join p q).1
        c ≠ 0 →
          (p = pairIn4 s 0 ∧ q = pairIn4 s 5 ∧ c = 1) ∨
          (p = pairIn4 s 5 ∧ q = pairIn4 s 0 ∧ c = 1) ∨
          (p = pairIn4 s 1 ∧ q = pairIn4 s 4 ∧ c = -1) ∨
          (p = pairIn4 s 4 ∧ q = pairIn4 s 1 ∧ c = -1) ∨
          (p = pairIn4 s 2 ∧ q = pairIn4 s 3 ∧ c = 1) ∨
          (p = pairIn4 s 3 ∧ q = pairIn4 s 2 ∧ c = 1) := by decide +kernel
    have hsix : ∀ s : Fin 15,
        pair4Join (pairIn4 s 0) (pairIn4 s 5) = (1, s) ∧
        pair4Join (pairIn4 s 5) (pairIn4 s 0) = (1, s) ∧
        pair4Join (pairIn4 s 1) (pairIn4 s 4) = (-1, s) ∧
        pair4Join (pairIn4 s 4) (pairIn4 s 1) = (-1, s) ∧
        pair4Join (pairIn4 s 2) (pairIn4 s 3) = (1, s) ∧
        pair4Join (pairIn4 s 3) (pairIn4 s 2) = (1, s) := by decide +kernel
    have hcoeff (p q : Fin 15) :
        (if (pair4Join p q).2 = s then (pair4Join p q).1 else 0) =
        (if p = pairIn4 s 0 ∧ q = pairIn4 s 5 then 1 else 0) +
        (if p = pairIn4 s 5 ∧ q = pairIn4 s 0 then 1 else 0) -
        (if p = pairIn4 s 1 ∧ q = pairIn4 s 4 then 1 else 0) -
        (if p = pairIn4 s 4 ∧ q = pairIn4 s 1 then 1 else 0) +
        (if p = pairIn4 s 2 ∧ q = pairIn4 s 3 then 1 else 0) +
        (if p = pairIn4 s 3 ∧ q = pairIn4 s 2 then 1 else 0) := by
      have hdist : ∀ s : Fin 15,
          pairIn4 s 0 ≠ pairIn4 s 1 ∧ pairIn4 s 0 ≠ pairIn4 s 2 ∧
          pairIn4 s 0 ≠ pairIn4 s 3 ∧ pairIn4 s 0 ≠ pairIn4 s 4 ∧ pairIn4 s 0 ≠ pairIn4 s 5 ∧
          pairIn4 s 1 ≠ pairIn4 s 2 ∧ pairIn4 s 1 ≠ pairIn4 s 3 ∧
          pairIn4 s 1 ≠ pairIn4 s 4 ∧ pairIn4 s 1 ≠ pairIn4 s 5 ∧
          pairIn4 s 2 ≠ pairIn4 s 3 ∧ pairIn4 s 2 ≠ pairIn4 s 4 ∧ pairIn4 s 2 ≠ pairIn4 s 5 ∧
          pairIn4 s 3 ≠ pairIn4 s 4 ∧ pairIn4 s 3 ≠ pairIn4 s 5 ∧
          pairIn4 s 4 ≠ pairIn4 s 5 := by decide +kernel
      have hd := hdist s
      have hs6 := hsix s
      by_cases hc : (pair4Join p q).1 = 0
      · have hnot_match (a b : Fin 15) (hab : (pair4Join a b).1 ≠ 0) : ¬(p = a ∧ q = b) := by
          rintro ⟨rfl, rfl⟩; exact hab hc
        have n1 := hnot_match (pairIn4 s 0) (pairIn4 s 5) (by rw [hs6.1]; norm_num)
        have n2 := hnot_match (pairIn4 s 5) (pairIn4 s 0) (by rw [hs6.2.1]; norm_num)
        have n3 := hnot_match (pairIn4 s 1) (pairIn4 s 4) (by rw [hs6.2.2.1]; norm_num)
        have n4 := hnot_match (pairIn4 s 4) (pairIn4 s 1) (by rw [hs6.2.2.2.1]; norm_num)
        have n5 := hnot_match (pairIn4 s 2) (pairIn4 s 3) (by rw [hs6.2.2.2.2.1]; norm_num)
        have n6 := hnot_match (pairIn4 s 3) (pairIn4 s 2) (by rw [hs6.2.2.2.2.2]; norm_num)
        simp [hc, n1, n2, n3, n4, n5, n6]
      · by_cases hs : (pair4Join p q).2 = s
        · rw [ite_eq_left hs]
          have hor := hspec p q hc
          rw [hs] at hor
          rcases hor with ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ <;>
            simp [h1, hd, Ne.symm]
        · rw [ite_eq_right hs]
          have hnot_match (a b : Fin 15) (hab : pair4Join a b = (1, s) ∨ pair4Join a b = (-1, s)) :
              ¬(p = a ∧ q = b) := by
            rintro ⟨rfl, rfl⟩
            rcases hab with h | h <;> exact hs (congrArg Prod.snd h)
          have n1 := hnot_match _ _ (Or.inl hs6.1)
          have n2 := hnot_match _ _ (Or.inl hs6.2.1)
          have n3 := hnot_match _ _ (Or.inr hs6.2.2.1)
          have n4 := hnot_match _ _ (Or.inr hs6.2.2.2.1)
          have n5 := hnot_match _ _ (Or.inl hs6.2.2.2.2.1)
          have n6 := hnot_match _ _ (Or.inl hs6.2.2.2.2.2)
          simp [n1, n2, n3, n4, n5, n6]
    have hcast (p q : Fin 15) :
        (if (pair4Join p q).2 = s then ((pair4Join p q).1 : R) * (α p * β q) else 0) =
        (((if (pair4Join p q).2 = s then (pair4Join p q).1 else 0 : ℤ) : R)) * (α p * β q) := by
      split_ifs <;> simp
    have hterm (a b : Fin 15) :
        ∑ p : Fin 15, ∑ q : Fin 15,
          ((if p = a ∧ q = b then (1 : ℤ) else 0 : ℤ) : R) * (α p * β q) = α a * β b := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro q _ hq; simp [hq]
        · simp
      · intro p _ hp
        apply Finset.sum_eq_zero; intro q _; simp [hp]
      · simp
    simp only [hcast, hcoeff, Int.cast_add, Int.cast_sub, add_mul, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, hterm]
    ring
  simp_rw [← hfiber]
  symm
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro q _
  rw [Finset.sum_eq_single (pair4Join p q).2]
  · simp; ring
  · intro s _ hs; simp [hs.symm]
  · simp

theorem z410Quadric_act90_V (gV : Matrix (Fin 6) (Fin 6) R) (x : Fin 90 → R) (r : Fin 15) :
    z410Quadric (act90 1 gV x) r = ∑ s : Fin 15, wedge4_6 gV r s * z410Quadric x s := by
  have hslice (h : Fin 6) :
      (fun v : Fin 15 => act90 1 gV x (finProdFinEquiv (h, v))) =
      wedge2_6 gV *ᵥ (fun v : Fin 15 => x (finProdFinEquiv (h, v))) := by
    funext v
    simp only [act90, Equiv.symm_apply_apply, wedge2_4_one, Matrix.one_apply, Matrix.mulVec,
      dotProduct]
    rw [Finset.sum_eq_single h]
    · simp
    · intro h' _ hh'; apply Finset.sum_eq_zero; intro v' _; simp [hh'.symm]
    · simp
  rw [z410Quadric_eq_wedge22]
  simp only [hslice, wedge22_wedge2_6, z410Quadric_eq_wedge22,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro s _
  ring

theorem z410Quadric_act90 (gH : Matrix (Fin 4) (Fin 4) R) (gV : Matrix (Fin 6) (Fin 6) R)
    (x : Fin 90 → R) (r : Fin 15) :
    z410Quadric (act90 gH gV x) r =
      gH.det * ∑ s : Fin 15, wedge4_6 gV r s * z410Quadric x s := by
  have heq : act90 gH gV x = act90 gH 1 (act90 1 gV x) := by
    rw [← act90_mul, mul_one, one_mul]
  rw [heq, z410Quadric_act90_H, z410Quadric_act90_V]

/-! ### Equivariance of `z511FiberMatrix` -/

private theorem hSign_vals :
    hSign 0 0 = 0 ∧ hSign 0 1 = 1 ∧ hSign 0 2 = -1 ∧ hSign 0 3 = 1 ∧
    hSign 1 0 = -1 ∧ hSign 1 1 = 0 ∧ hSign 1 2 = 1 ∧ hSign 1 3 = -1 ∧
    hSign 2 0 = 1 ∧ hSign 2 1 = -1 ∧ hSign 2 2 = 0 ∧ hSign 2 3 = 1 ∧
    hSign 3 0 = -1 ∧ hSign 3 1 = 1 ∧ hSign 3 2 = -1 ∧ hSign 3 3 = 0 := by decide +kernel

private theorem hPair_vals :
    pair4 (hNumFin 0 1) = (2, 3) ∧ pair4 (hNumFin 0 2) = (1, 3) ∧ pair4 (hNumFin 0 3) = (1, 2) ∧
    pair4 (hNumFin 1 0) = (2, 3) ∧ pair4 (hNumFin 1 2) = (0, 3) ∧ pair4 (hNumFin 1 3) = (0, 2) ∧
    pair4 (hNumFin 2 0) = (1, 3) ∧ pair4 (hNumFin 2 1) = (0, 3) ∧ pair4 (hNumFin 2 3) = (0, 1) ∧
    pair4 (hNumFin 3 0) = (1, 2) ∧ pair4 (hNumFin 3 1) = (0, 2) ∧ pair4 (hNumFin 3 2) = (0, 1) := by
  decide +kernel

private theorem det4_pair_block (M : Matrix (Fin 4) (Fin 4) R) :
    M.det = ∑ i : Fin 4, ∑ j : Fin 4,
      (hSign i j : R) *
      (M (pair4 (hNumFin i j)).1 0 * M (pair4 (hNumFin i j)).2 1 -
       M (pair4 (hNumFin i j)).1 1 * M (pair4 (hNumFin i j)).2 0) *
      M i 2 * M j 3 := by
  have hs := hSign_vals
  have hp := hPair_vals
  simp only [det_fin_four, Fin.sum_univ_four,
    hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.2.2,
    Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul, neg_mul]
  ring

private theorem vSign_ne_zero_nodup :
    ∀ q r : Fin 15, vSign q r ≠ 0 →
      let p := vNumFin q r
      ([(pair6 p).1, (pair6 p).2, (pair6 q).1, (pair6 q).2, (pair6 r).1, (pair6 r).2] : List (Fin 6)).Nodup := by
  decide +kernel

private theorem hole_laplace_equivariance (gH : Matrix (Fin 4) (Fin 4) R) (a b : Fin 4) (p : Fin 6) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      gH i a * gH j b * (hSign i j : R) * wedge2_4 gH (hNumFin i j) p) =
    gH.det * (if hNumFin a b = p then (hSign a b : R) else 0) := by
  let cols : Fin 4 → Fin 4 := ![(pair4 p).1, (pair4 p).2, a, b]
  have hM : (gH.submatrix id cols).det =
      ∑ i : Fin 4, ∑ j : Fin 4,
        gH i a * gH j b * (hSign i j : R) * wedge2_4 gH (hNumFin i j) p := by
    rw [det4_pair_block]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    simp only [wedge2, of_apply, submatrix_apply, id_eq, cols, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [← hM]
  by_cases hcond : hNumFin a b = p ∧ hSign a b ≠ 0
  · obtain ⟨hp, hne⟩ := hcond
    have hinj : Function.Injective cols := by
      have hc : ∀ a b : Fin 4, hSign a b ≠ 0 →
          let p := hNumFin a b
          ([(pair4 p).1, (pair4 p).2, a, b] : List (Fin 4)).Nodup := by decide +kernel
      subst hp
      exact fin4_vec_injective (hc a b hne)
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective cols (Finite.injective_iff_bijective.mp hinj)
    have hsub : gH.submatrix id cols = gH.submatrix id σ := rfl
    rw [hsub, Matrix.det_permute', ite_eq_left hp, mul_comm, inversions_append_count σ]
    have hsign_eq : permSign (List.ofFn fun i : Fin 4 => (σ i).val) = hSign a b := by
      have hc : ∀ a b : Fin 4, hSign a b ≠ 0 →
          let p := hNumFin a b
          permSign [(pair4 p).1.val, (pair4 p).2.val, a.val, b.val] = hSign a b := by decide +kernel
      subst hp
      simpa [σ, cols] using hc a b hne
    rw [hsign_eq]
  · have hdup : ∃ i j : Fin 4, i ≠ j ∧ cols i = cols j := by
      have hc : ∀ (a b : Fin 4) (p : Fin 6), ¬(hNumFin a b = p ∧ hSign a b ≠ 0) →
          ¬ ([(pair4 p).1, (pair4 p).2, a, b] : List (Fin 4)).Nodup := by decide +kernel
      exact fin4_vec_dup (hc a b p hcond)
    obtain ⟨i, j, hij, heq⟩ := hdup
    rw [Matrix.det_zero_of_column_eq hij (fun k => by simp [heq])]
    by_cases hp : hNumFin a b = p
    · have hz : hSign a b = 0 := by tauto
      simp [hp, hz]
    · simp [hp]

private def cosetBits6 (σ : Equiv.Perm (Fin 6)) : Bool × Bool × Bool :=
  (decide (σ 1 < σ 0), decide (σ 3 < σ 2), decide (σ 5 < σ 4))

private def cosetApply6 (τ : Equiv.Perm (Fin 6)) (b : Bool × Bool × Bool) : Equiv.Perm (Fin 6) :=
  τ *
    (if b.1 then Equiv.swap 0 1 else 1) *
    (if b.2.1 then Equiv.swap 2 3 else 1) *
    (if b.2.2 then Equiv.swap 4 5 else 1)

private theorem cosetApply6_eval (τ : Equiv.Perm (Fin 6)) (b : Bool × Bool × Bool) :
    cosetApply6 τ b 0 = (if b.1 then τ 1 else τ 0) ∧
    cosetApply6 τ b 1 = (if b.1 then τ 0 else τ 1) ∧
    cosetApply6 τ b 2 = (if b.2.1 then τ 3 else τ 2) ∧
    cosetApply6 τ b 3 = (if b.2.1 then τ 2 else τ 3) ∧
    cosetApply6 τ b 4 = (if b.2.2 then τ 5 else τ 4) ∧
    cosetApply6 τ b 5 = (if b.2.2 then τ 4 else τ 5) := by
  have s01 (k : Fin 6) :
      (Equiv.swap (0 : Fin 6) 1) k = if k = 0 then 1 else if k = 1 then 0 else k := by
    fin_cases k <;> decide
  have s23 (k : Fin 6) :
      (Equiv.swap (2 : Fin 6) 3) k = if k = 2 then 3 else if k = 3 then 2 else k := by
    fin_cases k <;> decide
  have s45 (k : Fin 6) :
      (Equiv.swap (4 : Fin 6) 5) k = if k = 4 then 5 else if k = 5 then 4 else k := by
    fin_cases k <;> decide
  rcases b with ⟨b1, b2, b3⟩
  cases b1 <;> cases b2 <;> cases b3 <;>
    simp only [cosetApply6, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, s01, s23, s45,
      ↓reduceIte, Bool.false_eq_true, Fin.reduceEq, and_self]

private theorem cosetApply6_invol (σ : Equiv.Perm (Fin 6)) (b : Bool × Bool × Bool) :
    cosetApply6 (cosetApply6 σ b) b = σ := by
  have h1 := cosetApply6_eval (cosetApply6 σ b) b
  have h2 := cosetApply6_eval σ b
  apply Equiv.ext; intro k
  fin_cases k
  · change cosetApply6 (cosetApply6 σ b) b 0 = σ 0
    rw [h1.1, h2.1, h2.2.1]; cases b.1 <;> rfl
  · change cosetApply6 (cosetApply6 σ b) b 1 = σ 1
    rw [h1.2.1, h2.1, h2.2.1]; cases b.1 <;> rfl
  · change cosetApply6 (cosetApply6 σ b) b 2 = σ 2
    rw [h1.2.2.1, h2.2.2.1, h2.2.2.2.1]; cases b.2.1 <;> rfl
  · change cosetApply6 (cosetApply6 σ b) b 3 = σ 3
    rw [h1.2.2.2.1, h2.2.2.1, h2.2.2.2.1]; cases b.2.1 <;> rfl
  · change cosetApply6 (cosetApply6 σ b) b 4 = σ 4
    rw [h1.2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2]; cases b.2.2 <;> rfl
  · change cosetApply6 (cosetApply6 σ b) b 5 = σ 5
    rw [h1.2.2.2.2.2, h2.2.2.2.2.1, h2.2.2.2.2.2]; cases b.2.2 <;> rfl

private theorem vSign_ne_zero_of_disj :
    ∀ q r : Fin 15,
      (pair6 q).1 ≠ (pair6 r).1 ∧ (pair6 q).1 ≠ (pair6 r).2 ∧
      (pair6 q).2 ≠ (pair6 r).1 ∧ (pair6 q).2 ≠ (pair6 r).2 →
      vSign q r ≠ 0 := by
  decide +kernel

private theorem pair6_prod_lemma (a0 a1 b0 b1 c0 c1 : R) :
    a0 * a1 * b0 * b1 * c0 * c1 = (a0 * a1) * (b0 * b1) * (c0 * c1) := by
  ring

private theorem sign3_mul_lemma (s : R) (b1 b2 b3 : Bool) (p0 q0 p1 q1 p2 q2 : R) :
    (s * (if b1 then -1 else 1) * (if b2 then -1 else 1) * (if b3 then -1 else 1)) *
      ((if b1 then q0 else p0) * (if b2 then q1 else p1) * (if b3 then q2 else p2)) =
    s * ((if b1 then -q0 else p0) * (if b2 then -q1 else p1) * (if b3 then -q2 else p2)) := by
  cases b1 <;> cases b2 <;> cases b3 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring

private theorem sum_bool3_det_lemma (s p0 q0 p1 q1 p2 q2 : R) :
    (∑ b : Bool × Bool × Bool,
      s * ((if b.1 then -q0 else p0) * (if b.2.1 then -q1 else p1) * (if b.2.2 then -q2 else p2))) =
    s * (p0 - q0) * (p1 - q1) * (p2 - q2) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  ring

private theorem det6_pair_block (M : Matrix (Fin 6) (Fin 6) R) :
    M.det = ∑ q : Fin 15, ∑ r : Fin 15,
      (vSign q r : R) *
      (M (pair6 (vNumFin q r)).1 0 * M (pair6 (vNumFin q r)).2 1 -
       M (pair6 (vNumFin q r)).1 1 * M (pair6 (vNumFin q r)).2 0) *
      (M (pair6 q).1 2 * M (pair6 q).2 3 - M (pair6 q).1 3 * M (pair6 q).2 2) *
      (M (pair6 r).1 4 * M (pair6 r).2 5 - M (pair6 r).1 5 * M (pair6 r).2 4) := by
  let A : Finset (Equiv.Perm (Fin 6)) :=
    Finset.univ.filter fun τ => τ 0 < τ 1 ∧ τ 2 < τ 3 ∧ τ 4 < τ 5
  have hbij : M.det = ∑ τ ∈ A, ∑ b : Bool × Bool × Bool,
      ((cosetApply6 τ b).sign : ℤ) • ∏ k : Fin 6, M (cosetApply6 τ b k) k := by
    rw [Matrix.det_apply, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun x _ => cosetApply6 x.1 x.2) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hx₁).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hx₂).1).2
      have ev1 := cosetApply6_eval x₁.1 x₁.2
      have ev2 := cosetApply6_eval x₂.1 x₂.2
      have hv (k : Fin 6) : cosetApply6 x₁.1 x₁.2 k = cosetApply6 x₂.1 x₂.2 k :=
        congrArg (fun f => f k) heq
      have hb1 : x₁.2.1 = x₂.2.1 := by
        have e0 := (ev1.1.symm.trans (hv 0)).trans ev2.1
        have e1 := (ev1.2.1.symm.trans (hv 1)).trans ev2.2.1
        cases c1 : x₁.2.1 <;> cases c2 : x₂.2.1 <;> simp [c1, c2] at e0 e1 ⊢
        · exact absurd (e0 ▸ e1 ▸ h1.1) (lt_asymm h2.1)
        · exact absurd (e0 ▸ e1 ▸ h1.1) (lt_asymm h2.1)
      have hb2 : x₁.2.2.1 = x₂.2.2.1 := by
        have e2 := (ev1.2.2.1.symm.trans (hv 2)).trans ev2.2.2.1
        have e3 := (ev1.2.2.2.1.symm.trans (hv 3)).trans ev2.2.2.2.1
        cases c1 : x₁.2.2.1 <;> cases c2 : x₂.2.2.1 <;> simp [c1, c2] at e2 e3 ⊢
        · exact absurd (e2 ▸ e3 ▸ h1.2.1) (lt_asymm h2.2.1)
        · exact absurd (e2 ▸ e3 ▸ h1.2.1) (lt_asymm h2.2.1)
      have hb3 : x₁.2.2.2 = x₂.2.2.2 := by
        have e4 := (ev1.2.2.2.2.1.symm.trans (hv 4)).trans ev2.2.2.2.2.1
        have e5 := (ev1.2.2.2.2.2.symm.trans (hv 5)).trans ev2.2.2.2.2.2
        cases c1 : x₁.2.2.2 <;> cases c2 : x₂.2.2.2 <;> simp [c1, c2] at e4 e5 ⊢
        · exact absurd (e4 ▸ e5 ▸ h1.2.2) (lt_asymm h2.2.2)
        · exact absurd (e4 ▸ e5 ▸ h1.2.2) (lt_asymm h2.2.2)
      have hb : x₁.2 = x₂.2 := Prod.ext hb1 (Prod.ext hb2 hb3)
      rw [hb] at heq
      have hτ : x₁.1 = x₂.1 := by
        simp only [cosetApply6] at heq
        exact mul_right_cancel (mul_right_cancel (mul_right_cancel heq))
      exact Prod.ext hτ hb
    · intro σ _
      refine ⟨(cosetApply6 σ (cosetBits6 σ), cosetBits6 σ), ?_, cosetApply6_invol σ (cosetBits6 σ)⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      have ev := cosetApply6_eval σ (cosetBits6 σ)
      have h01 : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
      have h23 : σ 2 ≠ σ 3 := fun h => absurd (σ.injective h) (by decide)
      have h45 : σ 4 ≠ σ 5 := fun h => absurd (σ.injective h) (by decide)
      refine ⟨?_, ?_, ?_⟩
      · rw [ev.1, ev.2.1]; simp only [cosetBits6]
        by_cases h : σ 1 < σ 0
        · simp [h]
        · simp [h, lt_of_le_of_ne (not_lt.mp h) h01]
      · rw [ev.2.2.1, ev.2.2.2.1]; simp only [cosetBits6]
        by_cases h : σ 3 < σ 2
        · simp [h]
        · simp [h, lt_of_le_of_ne (not_lt.mp h) h23]
      · rw [ev.2.2.2.2.1, ev.2.2.2.2.2]; simp only [cosetBits6]
        by_cases h : σ 5 < σ 4
        · simp [h]
        · simp [h, lt_of_le_of_ne (not_lt.mp h) h45]
    · intros; rfl
  rw [hbij]
  have hinner (τ : Equiv.Perm (Fin 6)) :
      (∑ b : Bool × Bool × Bool,
        ((cosetApply6 τ b).sign : ℤ) • ∏ k : Fin 6, M (cosetApply6 τ b k) k) =
      ((τ.sign : ℤ) : R) *
      (M (τ 0) 0 * M (τ 1) 1 - M (τ 0) 1 * M (τ 1) 0) *
      (M (τ 2) 2 * M (τ 3) 3 - M (τ 2) 3 * M (τ 3) 2) *
      (M (τ 4) 4 * M (τ 5) 5 - M (τ 4) 5 * M (τ 5) 4) := by
    have s01 : (Equiv.swap (0 : Fin 6) 1).sign = -1 := Equiv.Perm.sign_swap (by decide)
    have s23 : (Equiv.swap (2 : Fin 6) 3).sign = -1 := Equiv.Perm.sign_swap (by decide)
    have s45 : (Equiv.swap (4 : Fin 6) 5).sign = -1 := Equiv.Perm.sign_swap (by decide)
    have hsign_apply (b : Bool × Bool × Bool) :
        (((cosetApply6 τ b).sign : ℤ) : R) =
        ((τ.sign : ℤ) : R) * (if b.1 then -1 else 1) * (if b.2.1 then -1 else 1) *
          (if b.2.2 then -1 else 1) := by
      rcases b with ⟨b1, b2, b3⟩
      cases b1 <;> cases b2 <;> cases b3 <;>
        simp [cosetApply6, s01, s23, s45, mul_assoc]
    have hprod_apply (b : Bool × Bool × Bool) :
        (∏ k : Fin 6, M (cosetApply6 τ b k) k) =
        (if b.1 then M (τ 0) 1 * M (τ 1) 0 else M (τ 0) 0 * M (τ 1) 1) *
        (if b.2.1 then M (τ 2) 3 * M (τ 3) 2 else M (τ 2) 2 * M (τ 3) 3) *
        (if b.2.2 then M (τ 4) 5 * M (τ 5) 4 else M (τ 4) 4 * M (τ 5) 5) := by
      have ev := cosetApply6_eval τ b
      rw [Fin.prod_univ_six, ev.1, ev.2.1, ev.2.2.1, ev.2.2.2.1, ev.2.2.2.2.1, ev.2.2.2.2.2,
        pair6_prod_lemma]
      congr 1; congr 1
      · cases b.1
        · rfl
        · exact mul_comm _ _
      · cases b.2.1
        · rfl
        · exact mul_comm _ _
      · cases b.2.2
        · rfl
        · exact mul_comm _ _
    have hterm (b : Bool × Bool × Bool) :
        ((cosetApply6 τ b).sign : ℤ) • ∏ k : Fin 6, M (cosetApply6 τ b k) k =
        ((τ.sign : ℤ) : R) *
        ((if b.1 then -(M (τ 0) 1 * M (τ 1) 0) else M (τ 0) 0 * M (τ 1) 1) *
         (if b.2.1 then -(M (τ 2) 3 * M (τ 3) 2) else M (τ 2) 2 * M (τ 3) 3) *
         (if b.2.2 then -(M (τ 4) 5 * M (τ 5) 4) else M (τ 4) 4 * M (τ 5) 5)) := by
      rw [zsmul_eq_mul, hsign_apply b, hprod_apply b]
      exact sign3_mul_lemma _ b.1 b.2.1 b.2.2 _ _ _ _ _ _
    simp_rw [hterm]
    exact sum_bool3_det_lemma _ _ _ _ _ _ _
  simp_rw [hinner]
  -- Biject A with disjoint pairs (q, r) : Fin 15 × Fin 15
  rw [← Fintype.sum_prod_type']
  let D : Finset (Fin 15 × Fin 15) := Finset.univ.filter fun qr => vSign qr.1 qr.2 ≠ 0
  have hRHS : (∑ qr : Fin 15 × Fin 15,
      (vSign qr.1 qr.2 : R) *
      (M (pair6 (vNumFin qr.1 qr.2)).1 0 * M (pair6 (vNumFin qr.1 qr.2)).2 1 -
       M (pair6 (vNumFin qr.1 qr.2)).1 1 * M (pair6 (vNumFin qr.1 qr.2)).2 0) *
      (M (pair6 qr.1).1 2 * M (pair6 qr.1).2 3 - M (pair6 qr.1).1 3 * M (pair6 qr.1).2 2) *
      (M (pair6 qr.2).1 4 * M (pair6 qr.2).2 5 - M (pair6 qr.2).1 5 * M (pair6 qr.2).2 4)) =
      ∑ qr ∈ D,
      (vSign qr.1 qr.2 : R) *
      (M (pair6 (vNumFin qr.1 qr.2)).1 0 * M (pair6 (vNumFin qr.1 qr.2)).2 1 -
       M (pair6 (vNumFin qr.1 qr.2)).1 1 * M (pair6 (vNumFin qr.1 qr.2)).2 0) *
      (M (pair6 qr.1).1 2 * M (pair6 qr.1).2 3 - M (pair6 qr.1).1 3 * M (pair6 qr.1).2 2) *
      (M (pair6 qr.2).1 4 * M (pair6 qr.2).2 5 - M (pair6 qr.2).1 5 * M (pair6 qr.2).2 4) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro qr _ hqr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hqr
    simp [hqr]
  rw [hRHS]
  refine Finset.sum_bij (fun τ _ => (pairOf6 (τ 2) (τ 3), pairOf6 (τ 4) (τ 5))) ?_ ?_ ?_ ?_
  · intro τ hτ
    have h := (Finset.mem_filter.mp hτ).2
    have hq := pairOf6_spec (τ 2) (τ 3) h.2.1
    have hr := pairOf6_spec (τ 4) (τ 5) h.2.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    apply vSign_ne_zero_of_disj
    rw [hq, hr]
    exact ⟨fun e => by have := τ.injective e; omega, fun e => by have := τ.injective e; omega,
           fun e => by have := τ.injective e; omega, fun e => by have := τ.injective e; omega⟩
  · intro τ₁ hτ₁ τ₂ hτ₂ heq
    have h1 := (Finset.mem_filter.mp hτ₁).2
    have h2 := (Finset.mem_filter.mp hτ₂).2
    have hq1 := pairOf6_spec (τ₁ 2) (τ₁ 3) h1.2.1
    have hq2 := pairOf6_spec (τ₂ 2) (τ₂ 3) h2.2.1
    have hr1 := pairOf6_spec (τ₁ 4) (τ₁ 5) h1.2.2
    have hr2 := pairOf6_spec (τ₂ 4) (τ₂ 5) h2.2.2
    have efst : pairOf6 (τ₁ 2) (τ₁ 3) = pairOf6 (τ₂ 2) (τ₂ 3) := congrArg Prod.fst heq
    have esnd : pairOf6 (τ₁ 4) (τ₁ 5) = pairOf6 (τ₂ 4) (τ₂ 5) := congrArg Prod.snd heq
    rw [efst] at hq1
    rw [esnd] at hr1
    have e2 : τ₁ 2 = τ₂ 2 := congrArg Prod.fst (hq1.symm.trans hq2)
    have e3 : τ₁ 3 = τ₂ 3 := congrArg Prod.snd (hq1.symm.trans hq2)
    have e4 : τ₁ 4 = τ₂ 4 := congrArg Prod.fst (hr1.symm.trans hr2)
    have e5 : τ₁ 5 = τ₂ 5 := congrArg Prod.snd (hr1.symm.trans hr2)
    -- Remaining two values {τ₁ 0, τ₁ 1} = {τ₂ 0, τ₂ 1}, and both sorted
    have hset : ({τ₁ 0, τ₁ 1} : Finset (Fin 6)) = {τ₂ 0, τ₂ 1} := by
      ext x
      have hx1 : x ∈ ({τ₁ 0, τ₁ 1, τ₁ 2, τ₁ 3, τ₁ 4, τ₁ 5} : Finset (Fin 6)) := by
        have := τ₁.surjective x
        obtain ⟨k, rfl⟩ := this
        fin_cases k <;> simp
      have hx2 : x ∈ ({τ₂ 0, τ₂ 1, τ₂ 2, τ₂ 3, τ₂ 4, τ₂ 5} : Finset (Fin 6)) := by
        have := τ₂.surjective x
        obtain ⟨k, rfl⟩ := this
        fin_cases k <;> simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2 ⊢
      constructor
      · rintro (rfl | rfl)
        · rcases hx2 with h | h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd (τ₁.injective (h.trans e2.symm)) (by decide)
          · exact absurd (τ₁.injective (h.trans e3.symm)) (by decide)
          · exact absurd (τ₁.injective (h.trans e4.symm)) (by decide)
          · exact absurd (τ₁.injective (h.trans e5.symm)) (by decide)
        · rcases hx2 with h | h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd (τ₁.injective (h.trans e2.symm)) (by decide)
          · exact absurd (τ₁.injective (h.trans e3.symm)) (by decide)
          · exact absurd (τ₁.injective (h.trans e4.symm)) (by decide)
          · exact absurd (τ₁.injective (h.trans e5.symm)) (by decide)
      · rintro (rfl | rfl)
        · rcases hx1 with h | h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd (τ₂.injective (h.trans e2)) (by decide)
          · exact absurd (τ₂.injective (h.trans e3)) (by decide)
          · exact absurd (τ₂.injective (h.trans e4)) (by decide)
          · exact absurd (τ₂.injective (h.trans e5)) (by decide)
        · rcases hx1 with h | h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd (τ₂.injective (h.trans e2)) (by decide)
          · exact absurd (τ₂.injective (h.trans e3)) (by decide)
          · exact absurd (τ₂.injective (h.trans e4)) (by decide)
          · exact absurd (τ₂.injective (h.trans e5)) (by decide)
    have h0mem : τ₁ 0 ∈ ({τ₂ 0, τ₂ 1} : Finset (Fin 6)) := hset ▸ by simp
    have h1mem : τ₁ 1 ∈ ({τ₂ 0, τ₂ 1} : Finset (Fin 6)) := hset ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0mem h1mem
    have e0 : τ₁ 0 = τ₂ 0 := by
      rcases h0mem with h0 | h0
      · exact h0
      · rcases h1mem with h1' | h1'
        · exact absurd (h0 ▸ h1' ▸ h1.1) (lt_asymm h2.1)
        · exact absurd (τ₁.injective (h0.trans h1'.symm)) (by decide)
    have e1 : τ₁ 1 = τ₂ 1 := by
      rcases h1mem with h1' | h1'
      · exact absurd (τ₁.injective (e0.trans h1'.symm)) (by decide)
      · exact h1'
    ext k
    fin_cases k <;> simp [e0, e1, e2, e3, e4, e5]
  · intro qr hqr
    have hne : vSign qr.1 qr.2 ≠ 0 := (Finset.mem_filter.mp hqr).2
    let p := vNumFin qr.1 qr.2
    let f : Fin 6 → Fin 6 :=
      ![(pair6 p).1, (pair6 p).2, (pair6 qr.1).1, (pair6 qr.1).2, (pair6 qr.2).1, (pair6 qr.2).2]
    have hfinj : Function.Injective f := fin6_vec_injective (vSign_ne_zero_nodup qr.1 qr.2 hne)
    let τ : Equiv.Perm (Fin 6) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · exact ⟨pair6_lt p, pair6_lt qr.1, pair6_lt qr.2⟩
    · exact Prod.ext (pairOf6_pair6 qr.1) (pairOf6_pair6 qr.2)
  · intro τ hτ
    have h := (Finset.mem_filter.mp hτ).2
    let q := pairOf6 (τ 2) (τ 3)
    let r := pairOf6 (τ 4) (τ 5)
    have hq : pair6 q = (τ 2, τ 3) := pairOf6_spec (τ 2) (τ 3) h.2.1
    have hr : pair6 r = (τ 4, τ 5) := pairOf6_spec (τ 4) (τ 5) h.2.2
    have hrem : remaining 6 (vp q ++ vp r) = [(τ 0).val, (τ 1).val] := by
      rw [pair6_basis q, pair6_basis r, hq, hr]
      have hnot_cont (l : List ℕ) (x : ℕ) : (!l.contains x) = true ↔ x ∉ l := by
        simp
      have hmem (k : ℕ) : k ∈ remaining 6 [(τ 2).val, (τ 3).val, (τ 4).val, (τ 5).val] ↔
          k = (τ 0).val ∨ k = (τ 1).val := by
        simp only [remaining, List.mem_filter, List.mem_range, hnot_cont, List.mem_cons,
          List.not_mem_nil, or_false]
        constructor
        · rintro ⟨hk, hnot⟩
          obtain ⟨i, hi⟩ := τ.surjective ⟨k, hk⟩
          have hi' : (τ i).val = k := congrArg Fin.val hi
          subst hi'
          fin_cases i
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (hnot (Or.inl rfl)).elim
          · exact (hnot (Or.inr (Or.inl rfl))).elim
          · exact (hnot (Or.inr (Or.inr (Or.inl rfl)))).elim
          · exact (hnot (Or.inr (Or.inr (Or.inr rfl)))).elim
        · rintro (rfl | rfl)
          · refine ⟨(τ 0).isLt, ?_⟩
            rintro (e | e | e | e) <;>
              exact absurd (τ.injective (Fin.ext e)) (by decide)
          · refine ⟨(τ 1).isLt, ?_⟩
            rintro (e | e | e | e) <;>
              exact absurd (τ.injective (Fin.ext e)) (by decide)
      have hsorted : (remaining 6 [(τ 2).val, (τ 3).val, (τ 4).val, (τ 5).val]).Pairwise (· < ·) :=
        List.pairwise_lt_range.filter _
      have hsorted2 : ([(τ 0).val, (τ 1).val]).Pairwise (· < ·) := by
        simp [h.1]
      have hperm : (remaining 6 [(τ 2).val, (τ 3).val, (τ 4).val, (τ 5).val]).Perm
          [(τ 0).val, (τ 1).val] :=
        (List.perm_ext_iff_of_nodup (hsorted.imp ne_of_lt) (hsorted2.imp ne_of_lt)).mpr fun k => by
          simpa using hmem k
      exact hperm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
        (hsorted.imp le_of_lt) (hsorted2.imp le_of_lt)
    have hp : pair6 (vNumFin q r) = (τ 0, τ 1) := by
      have hp' := pairOf6_spec (τ 0) (τ 1) h.1
      have heq : vNumFin q r = pairOf6 (τ 0) (τ 1) := by
        simp only [vNumFin, vNum, pairOf6, hrem]
      rw [heq, hp']
    have hsign : (τ.sign : ℤ) = vSign q r := by
      rw [inversions_append_count τ]
      have hdisj : (vp q).any (fun k => (vp r).contains k) = false := by
        rw [pair6_basis q, pair6_basis r, hq, hr]
        have h24 : (τ 2).val ≠ (τ 4).val := fun e => absurd (τ.injective (Fin.ext e)) (by decide)
        have h25 : (τ 2).val ≠ (τ 5).val := fun e => absurd (τ.injective (Fin.ext e)) (by decide)
        have h34 : (τ 3).val ≠ (τ 4).val := fun e => absurd (τ.injective (Fin.ext e)) (by decide)
        have h35 : (τ 3).val ≠ (τ 5).val := fun e => absurd (τ.injective (Fin.ext e)) (by decide)
        simp [h24, h25, h34, h35]
      unfold vSign
      rw [hdisj, ite_eq_right Bool.false_ne_true, hrem, pair6_basis q, pair6_basis r, hq, hr]
      rfl
    rw [hsign, hp, hq, hr]

private theorem virtual_laplace_equivariance (gV : Matrix (Fin 6) (Fin 6) R)
    (u v w : Fin 15) :
    (∑ q : Fin 15, ∑ r : Fin 15,
      wedge2_6 gV q u * wedge2_6 gV r v * (vSign q r : R) * wedge2_6 gV (vNumFin q r) w) =
    gV.det * (if vNumFin u v = w then (vSign u v : R) else 0) := by
  let cols : Fin 6 → Fin 6 :=
    ![(pair6 w).1, (pair6 w).2, (pair6 u).1, (pair6 u).2, (pair6 v).1, (pair6 v).2]
  have hM := det6_pair_block (gV.submatrix id cols)
  have hLHS : (gV.submatrix id cols).det =
      ∑ q : Fin 15, ∑ r : Fin 15,
        wedge2_6 gV q u * wedge2_6 gV r v * (vSign q r : R) * wedge2_6 gV (vNumFin q r) w := by
    rw [hM]
    apply Finset.sum_congr rfl; intro q _
    apply Finset.sum_congr rfl; intro r _
    simp only [wedge2, of_apply, submatrix_apply, id_eq, cols, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [← hLHS]
  by_cases hcond : vNumFin u v = w ∧ vSign u v ≠ 0
  · obtain ⟨hw, hne⟩ := hcond
    have hcol_inj : Function.Injective cols := by
      subst hw
      exact fin6_vec_injective (vSign_ne_zero_nodup u v hne)
    let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective cols (Finite.injective_iff_bijective.mp hcol_inj)
    have hsub : gV.submatrix id cols = gV.submatrix id σ := rfl
    rw [hsub, Matrix.det_permute', ite_eq_left hw, mul_comm]
    congr 1
    rw [inversions_append_count σ]
    have hsign_eq : permSign (List.ofFn fun i : Fin 6 => (σ i).val) = vSign u v := by
      have hc : ∀ u v : Fin 15, vSign u v ≠ 0 →
          let w := vNumFin u v
          permSign [(pair6 w).1.val, (pair6 w).2.val, (pair6 u).1.val, (pair6 u).2.val,
            (pair6 v).1.val, (pair6 v).2.val] = vSign u v := by decide +kernel
      subst hw
      simpa [σ, cols] using hc u v hne
    exact congrArg (Int.cast : ℤ → R) hsign_eq
  · have hdup : ∃ i j : Fin 6, i ≠ j ∧ cols i = cols j := by
      by_contra hnot
      push Not at hnot
      have hinj : Function.Injective cols := by
        intro i j hij; by_contra hne; exact hnot i j hne hij
      -- Since cols is injective on Fin 6, u and v are disjoint and w is their unique complement!
      have hdisj : vSign u v ≠ 0 :=
        vSign_ne_zero_of_disj u v ⟨fun e => absurd (hinj (show cols 2 = cols 4 from e)) (by decide),
                      fun e => absurd (hinj (show cols 2 = cols 5 from e)) (by decide),
                      fun e => absurd (hinj (show cols 3 = cols 4 from e)) (by decide),
                      fun e => absurd (hinj (show cols 3 = cols 5 from e)) (by decide)⟩
      have hw_eq : vNumFin u v = w := by
        have hsurj : Function.Surjective cols := Finite.injective_iff_surjective.mp hinj
        have hmem (k : Fin 6) : k = (pair6 w).1 ∨ k = (pair6 w).2 ↔
            k ≠ (pair6 u).1 ∧ k ≠ (pair6 u).2 ∧ k ≠ (pair6 v).1 ∧ k ≠ (pair6 v).2 := by
          constructor
          · rintro (rfl | rfl)
            · exact ⟨fun e => absurd (hinj (show cols 0 = cols 2 from e)) (by decide),
                     fun e => absurd (hinj (show cols 0 = cols 3 from e)) (by decide),
                     fun e => absurd (hinj (show cols 0 = cols 4 from e)) (by decide),
                     fun e => absurd (hinj (show cols 0 = cols 5 from e)) (by decide)⟩
            · exact ⟨fun e => absurd (hinj (show cols 1 = cols 2 from e)) (by decide),
                     fun e => absurd (hinj (show cols 1 = cols 3 from e)) (by decide),
                     fun e => absurd (hinj (show cols 1 = cols 4 from e)) (by decide),
                     fun e => absurd (hinj (show cols 1 = cols 5 from e)) (by decide)⟩
          · intro hne
            obtain ⟨idx, hidx⟩ := hsurj k
            fin_cases idx
            · exact Or.inl hidx.symm
            · exact Or.inr hidx.symm
            · exact (hne.1 hidx.symm).elim
            · exact (hne.2.1 hidx.symm).elim
            · exact (hne.2.2.1 hidx.symm).elim
            · exact (hne.2.2.2 hidx.symm).elim
        have hrem : remaining 6 (vp u ++ vp v) = [(pair6 w).1.val, (pair6 w).2.val] := by
          rw [pair6_basis u, pair6_basis v]
          have hsorted1 : (remaining 6 [(pair6 u).1.val, (pair6 u).2.val, (pair6 v).1.val, (pair6 v).2.val]).Pairwise (· < ·) :=
            List.pairwise_lt_range.filter _
          have hsorted2 : ([(pair6 w).1.val, (pair6 w).2.val]).Pairwise (· < ·) := by
            simp [pair6_lt w]
          have hnot_cont (l : List ℕ) (x : ℕ) : (!l.contains x) = true ↔ x ∉ l := by
            simp
          have hperm : (remaining 6 [(pair6 u).1.val, (pair6 u).2.val, (pair6 v).1.val, (pair6 v).2.val]).Perm
              [(pair6 w).1.val, (pair6 w).2.val] := by
            apply (List.perm_ext_iff_of_nodup (hsorted1.imp ne_of_lt) (hsorted2.imp ne_of_lt)).mpr
            intro n
            simp only [remaining, List.mem_filter, List.mem_range, hnot_cont, List.mem_cons,
              List.not_mem_nil, or_false]
            constructor
            · rintro ⟨hn, hnot⟩
              have := (hmem ⟨n, hn⟩).mpr ⟨fun e => hnot (Or.inl (congrArg Fin.val e)),
                fun e => hnot (Or.inr (Or.inl (congrArg Fin.val e))),
                fun e => hnot (Or.inr (Or.inr (Or.inl (congrArg Fin.val e)))),
                fun e => hnot (Or.inr (Or.inr (Or.inr (congrArg Fin.val e))))⟩
              rcases this with h | h
              · exact Or.inl (congrArg Fin.val h)
              · exact Or.inr (congrArg Fin.val h)
            · rintro (rfl | rfl)
              · have := (hmem (pair6 w).1).mp (Or.inl rfl)
                exact ⟨(pair6 w).1.isLt, fun hor => by
                  rcases hor with e | e | e | e
                  · exact this.1 (Fin.ext e)
                  · exact this.2.1 (Fin.ext e)
                  · exact this.2.2.1 (Fin.ext e)
                  · exact this.2.2.2 (Fin.ext e)⟩
              · have := (hmem (pair6 w).2).mp (Or.inr rfl)
                exact ⟨(pair6 w).2.isLt, fun hor => by
                  rcases hor with e | e | e | e
                  · exact this.1 (Fin.ext e)
                  · exact this.2.1 (Fin.ext e)
                  · exact this.2.2.1 (Fin.ext e)
                  · exact this.2.2.2 (Fin.ext e)⟩
          exact hperm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
            (hsorted1.imp le_of_lt) (hsorted2.imp le_of_lt)
        have heq : vNumFin u v = pairOf6 (pair6 w).1 (pair6 w).2 := by
          simp only [vNumFin, vNum, pairOf6, hrem]
        rw [heq, pairOf6_pair6]
      exact hcond ⟨hw_eq, hdisj⟩
    obtain ⟨i, j, hij, heq⟩ := hdup
    have hz : (gV.submatrix id cols).det = 0 :=
      Matrix.det_zero_of_column_eq hij (fun k => by simp [heq])
    rw [hz]
    by_cases hw : vNumFin u v = w
    · have hvz : vSign u v = 0 := by tauto
      simp [hw, hvz]
    · simp [hw]

theorem z511FiberMatrix_act90_equivariance (gH : Matrix (Fin 4) (Fin 4) R)
    (gV : Matrix (Fin 6) (Fin 6) R) (x : Fin 90 → R) :
    (act60Mat gH gV)ᵀ * z511FiberMatrix (act90 gH gV x) * act60Mat gH gV =
      (gH.det * gV.det) • z511FiberMatrix x := by
  ext i₀ j₀
  let a := i₀.divNat (m := 4) (n := 15)
  let b := j₀.divNat (m := 4) (n := 15)
  let u := i₀.modNat (m := 4) (n := 15)
  let v := j₀.modNat (m := 4) (n := 15)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
  rw [fiber_entry_eq x i₀ j₀]
  change (∑ k : Fin 60,
      (∑ l : Fin 60, act60Mat gH gV l i₀ * z511FiberMatrix (act90 gH gV x) l k) *
      act60Mat gH gV k j₀) =
    gH.det * gV.det * ((hSign a b * vSign u v : ℤ) • x (finProdFinEquiv (hNumFin a b, vNumFin u v)))
  simp_rw [fiber_entry_eq (act90 gH gV x), zsmul_eq_mul, Int.cast_mul]
  have hdiv : ∀ (c : Fin 4) (w : Fin 15),
      (finProdFinEquiv (m := 4) (n := 15) (c, w)).divNat (m := 4) (n := 15) = c := by
    intro c w; exact congrArg Prod.fst ((finProdFinEquiv (m := 4) (n := 15)).symm_apply_apply (c, w))
  have hmod : ∀ (c : Fin 4) (w : Fin 15),
      (finProdFinEquiv (m := 4) (n := 15) (c, w)).modNat (m := 4) (n := 15) = w := by
    intro c w; exact congrArg Prod.snd ((finProdFinEquiv (m := 4) (n := 15)).symm_apply_apply (c, w))
  rw [← Equiv.sum_comp (finProdFinEquiv (m := 4) (n := 15)), Fintype.sum_prod_type]
  simp_rw [← Equiv.sum_comp (finProdFinEquiv (m := 4) (n := 15)), Fintype.sum_prod_type]
  simp only [act60Mat, of_apply, hdiv, hmod, act90, Equiv.symm_apply_apply]
  change (∑ c₂ : Fin 4, ∑ w₂ : Fin 15,
      (∑ c₁ : Fin 4, ∑ w₁ : Fin 15,
        gH c₁ a * wedge2_6 gV w₁ u *
        ((hSign c₁ c₂ : R) * (vSign w₁ w₂ : R) *
          ∑ p : Fin 6, ∑ w : Fin 15,
            wedge2_4 gH (hNumFin c₁ c₂) p * wedge2_6 gV (vNumFin w₁ w₂) w *
            x (finProdFinEquiv (p, w)))) *
      (gH c₂ b * wedge2_6 gV w₂ v)) = _
  have hpull :
      (∑ c₂ : Fin 4, ∑ w₂ : Fin 15,
        (∑ c₁ : Fin 4, ∑ w₁ : Fin 15,
          gH c₁ a * wedge2_6 gV w₁ u *
          ((hSign c₁ c₂ : R) * (vSign w₁ w₂ : R) *
            ∑ p : Fin 6, ∑ w : Fin 15,
              wedge2_4 gH (hNumFin c₁ c₂) p * wedge2_6 gV (vNumFin w₁ w₂) w *
              x (finProdFinEquiv (p, w)))) *
        (gH c₂ b * wedge2_6 gV w₂ v)) =
      ∑ p : Fin 6, ∑ w : Fin 15,
        (∑ c₁ : Fin 4, ∑ c₂ : Fin 4, gH c₁ a * gH c₂ b * (hSign c₁ c₂ : R) * wedge2_4 gH (hNumFin c₁ c₂) p) *
        (∑ w₁ : Fin 15, ∑ w₂ : Fin 15, wedge2_6 gV w₁ u * wedge2_6 gV w₂ v * (vSign w₁ w₂ : R) * wedge2_6 gV (vNumFin w₁ w₂) w) *
        x (finProdFinEquiv (p, w)) := by
    let term (p : Fin 6) (w : Fin 15) (c₁ c₂ : Fin 4) (w₁ w₂ : Fin 15) : R :=
      (gH c₁ a * gH c₂ b * (hSign c₁ c₂ : R) * wedge2_4 gH (hNumFin c₁ c₂) p) *
      (wedge2_6 gV w₁ u * wedge2_6 gV w₂ v * (vSign w₁ w₂ : R) * wedge2_6 gV (vNumFin w₁ w₂) w) *
      x (finProdFinEquiv (p, w))
    have hL :
        (∑ c₂ : Fin 4, ∑ w₂ : Fin 15,
          (∑ c₁ : Fin 4, ∑ w₁ : Fin 15,
            gH c₁ a * wedge2_6 gV w₁ u *
            ((hSign c₁ c₂ : R) * (vSign w₁ w₂ : R) *
              ∑ p : Fin 6, ∑ w : Fin 15,
                wedge2_4 gH (hNumFin c₁ c₂) p * wedge2_6 gV (vNumFin w₁ w₂) w *
                x (finProdFinEquiv (p, w)))) *
          (gH c₂ b * wedge2_6 gV w₂ v)) =
        ∑ c₂ : Fin 4, ∑ w₂ : Fin 15, ∑ c₁ : Fin 4, ∑ w₁ : Fin 15, ∑ p : Fin 6, ∑ w : Fin 15,
          term p w c₁ c₂ w₁ w₂ := by
      apply Finset.sum_congr rfl; intro c₂ _
      apply Finset.sum_congr rfl; intro w₂ _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro c₁ _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro w₁ _
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro p _
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro w _
      simp only [term]; ring
    have hR :
        (∑ p : Fin 6, ∑ w : Fin 15,
          (∑ c₁ : Fin 4, ∑ c₂ : Fin 4, gH c₁ a * gH c₂ b * (hSign c₁ c₂ : R) * wedge2_4 gH (hNumFin c₁ c₂) p) *
          (∑ w₁ : Fin 15, ∑ w₂ : Fin 15, wedge2_6 gV w₁ u * wedge2_6 gV w₂ v * (vSign w₁ w₂ : R) * wedge2_6 gV (vNumFin w₁ w₂) w) *
          x (finProdFinEquiv (p, w))) =
        ∑ p : Fin 6, ∑ w : Fin 15, ∑ c₁ : Fin 4, ∑ c₂ : Fin 4, ∑ w₁ : Fin 15, ∑ w₂ : Fin 15,
          term p w c₁ c₂ w₁ w₂ := by
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro w _
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro c₁ _
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro c₂ _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro w₁ _
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hL, hR]
    -- Reorder (c₂, w₂, c₁, w₁, p, w) -> (p, w, c₁, c₂, w₁, w₂)
    have hswap1 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → R) :
        (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
      conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    -- Bubble p to front:
    conv_lhs => arg 2; ext c₂; arg 2; ext w₂; rw [hswap1]
    rw [hswap1]
    apply Finset.sum_congr rfl; intro p _
    -- Now (c₂, w₂, c₁, w₁, w): bubble w to front
    conv_lhs => arg 2; ext c₂; arg 2; ext w₂; rw [hswap1]
    rw [hswap1]
    apply Finset.sum_congr rfl; intro w _
    -- Now (c₂, w₂, c₁, w₁): bubble c₁ to front
    rw [hswap1]
    apply Finset.sum_congr rfl; intro c₁ _
    -- Now (c₂, w₂, w₁): swap w₂ and w₁
    apply Finset.sum_congr rfl; intro c₂ _
    rw [Finset.sum_comm]
  rw [hpull]
  simp_rw [hole_laplace_equivariance, virtual_laplace_equivariance]
  rw [Finset.sum_eq_single (hNumFin a b)]
  · rw [Finset.sum_eq_single (vNumFin u v)]
    · simp; ring
    · intro w _ hw; simp [hw.symm]
    · simp
  · intro p _ hp; apply Finset.sum_eq_zero; intro w _; simp [hp.symm]
  · simp

theorem z511FiberMatrix_act90_ker_iff (gH : Matrix (Fin 4) (Fin 4) ℂ)
    (gV : Matrix (Fin 6) (Fin 6) ℂ) (hgH : gH.det ≠ 0) (hgV : gV.det ≠ 0)
    (x : Point 90) (y : Fin 60 → ℂ) :
    z511FiberMatrix (act90 gH gV x) *ᵥ (act60Mat gH gV *ᵥ y) = 0 ↔
      z511FiberMatrix x *ᵥ y = 0 := by
  have hinvH : gH * gH⁻¹ = 1 := Matrix.mul_nonsing_inv gH (isUnit_iff_ne_zero.mpr hgH)
  have hinvV : gV * gV⁻¹ = 1 := Matrix.mul_nonsing_inv gV (isUnit_iff_ne_zero.mpr hgV)
  have hinvH' : gH⁻¹ * gH = 1 := Matrix.nonsing_inv_mul gH (isUnit_iff_ne_zero.mpr hgH)
  have hinvV' : gV⁻¹ * gV = 1 := Matrix.nonsing_inv_mul gV (isUnit_iff_ne_zero.mpr hgV)
  have h60L : act60Mat gH⁻¹ gV⁻¹ * act60Mat gH gV = 1 := by
    rw [← act60Mat_mul, hinvH', hinvV', act60Mat_one]
  have h60R : act60Mat gH gV * act60Mat gH⁻¹ gV⁻¹ = 1 := by
    rw [← act60Mat_mul, hinvH, hinvV, act60Mat_one]
  have heq := z511FiberMatrix_act90_equivariance gH gV x
  have hdet : gH.det * gV.det ≠ 0 := mul_ne_zero hgH hgV
  constructor
  · intro h
    have h1 : ((act60Mat gH gV)ᵀ * z511FiberMatrix (act90 gH gV x) * act60Mat gH gV) *ᵥ y = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
    rw [heq, Matrix.smul_mulVec] at h1
    exact (smul_eq_zero.mp h1).resolve_left hdet
  · intro h
    have h1 : (act60Mat gH gV)ᵀ *ᵥ (z511FiberMatrix (act90 gH gV x) *ᵥ (act60Mat gH gV *ᵥ y)) = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, heq,
        Matrix.smul_mulVec, h, smul_zero]
    have h2 := congrArg ((act60Mat gH⁻¹ gV⁻¹)ᵀ *ᵥ ·) h1
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, h60R, Matrix.transpose_one,
      Matrix.one_mulVec, Matrix.mulVec_zero] at h2
    exact h2

end ExteriorAction

/-! ## Section 2: Skew-symmetric matrices, congruence, and polynomial elimination charts -/

section SkewAndCharts

def z410ZeroSet : Set (Point 90) :=
  {x | ∀ r : Fin 15, z410Quadric x r = 0}

theorem act90_mem_z410ZeroSet (gH : Matrix (Fin 4) (Fin 4) ℂ) (gV : Matrix (Fin 6) (Fin 6) ℂ)
    {x : Point 90} (hx : x ∈ z410ZeroSet) : act90 gH gV x ∈ z410ZeroSet := by
  intro r
  rw [z410Quadric_act90]
  have h0 : ∀ s : Fin 15, wedge4_6 gV r s * z410Quadric x s = 0 := fun s => by
    rw [hx s, mul_zero]
  simp [h0]

def skew6 {R : Type*} [CommRing R] (ω : Fin 15 → R) : Matrix (Fin 6) (Fin 6) R :=
  .of fun i j =>
    if i < j then ω (pairOf6 i j)
    else if j < i then -ω (pairOf6 j i)
    else 0

theorem skew6_transpose {R : Type*} [CommRing R] (ω : Fin 15 → R) :
    (skew6 ω)ᵀ = -skew6 ω := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skew6, of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, not_lt.mpr h.le]
  · simp
  · simp [h, not_lt.mpr h.le]

theorem skew6_injective : Function.Injective (skew6 (R := ℂ)) := by
  intro ω₁ ω₂ h
  funext p
  have hp := pair6_lt p
  have he := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M (pair6 p).1 (pair6 p).2) h
  simpa [skew6, hp, pairOf6_pair6] using he

theorem skew6_smul {R : Type*} [CommRing R] (c : R) (ω : Fin 15 → R) :
    skew6 (c • ω) = c • skew6 ω := by
  ext i j
  simp only [skew6, of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem skew6_wedge2_6_mulVec {R : Type*} [CommRing R] (g : Matrix (Fin 6) (Fin 6) R)
    (ω : Fin 15 → R) :
    skew6 (wedge2_6 g *ᵥ ω) = g * skew6 ω * gᵀ := by
  ext i j
  have hexp : (g * skew6 ω * gᵀ) i j =
      ∑ p : Fin 15, (g i (pair6 p).1 * g j (pair6 p).2 - g i (pair6 p).2 * g j (pair6 p).1) * ω p := by
    have hexp0 : (g * skew6 ω * gᵀ) i j = ∑ x : Fin 6, ∑ y : Fin 6, g i x * skew6 ω x y * g j y := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      conv_rhs => arg 2; ext y; rw [← Finset.sum_mul]
    rw [hexp0, ← Fintype.sum_prod_type']
    let f (z : Fin 6 × Fin 6) : R := g i z.1 * skew6 ω z.1 z.2 * g j z.2
    have hpart : (Finset.univ : Finset (Fin 6 × Fin 6)) =
        (Finset.univ.filter fun z : Fin 6 × Fin 6 => z.1 < z.2) ∪
        ((Finset.univ.filter fun z : Fin 6 × Fin 6 => z.1 = z.2) ∪
         (Finset.univ.filter fun z : Fin 6 × Fin 6 => z.2 < z.1)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      exact lt_trichotomy a b
    have hd1 : Disjoint (Finset.univ.filter fun z : Fin 6 × Fin 6 => z.1 < z.2)
        ((Finset.univ.filter fun z : Fin 6 × Fin 6 => z.1 = z.2) ∪
         (Finset.univ.filter fun z : Fin 6 × Fin 6 => z.2 < z.1)) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hz1 hz2
      rcases hz2 with h | h
      · exact hz1.ne h
      · exact lt_asymm hz1 h
    have hd2 : Disjoint (Finset.univ.filter fun z : Fin 6 × Fin 6 => z.1 = z.2)
        (Finset.univ.filter fun z : Fin 6 × Fin 6 => z.2 < z.1) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
      exact hz2.ne hz1.symm
    change ∑ z : Fin 6 × Fin 6, f z = _
    rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
    have hdiag : ∑ z ∈ Finset.univ.filter (fun z : Fin 6 × Fin 6 => z.1 = z.2), f z = 0 := by
      apply Finset.sum_eq_zero; intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      simp [f, skew6, hz]
    rw [hdiag, zero_add]
    have hgt : ∑ z ∈ Finset.univ.filter (fun z : Fin 6 × Fin 6 => z.2 < z.1), f z =
        ∑ z ∈ Finset.univ.filter (fun z : Fin 6 × Fin 6 => z.1 < z.2), f (z.2, z.1) := by
      refine Finset.sum_bij (fun z _ => (z.2, z.1)) ?_ ?_ ?_ ?_
      · intro z hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
      · intro z₁ _ z₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro z hz; exact ⟨(z.2, z.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩, rfl⟩
      · intros; rfl
    rw [hgt, ← Finset.sum_add_distrib]
    refine Finset.sum_bij (fun z _ => pairOf6 z.1 z.2) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro z₁ hz₁ z₂ hz₂ h
      have h1 := pairOf6_spec z₁.1 z₁.2 (Finset.mem_filter.mp hz₁).2
      have h2 := pairOf6_spec z₂.1 z₂.2 (Finset.mem_filter.mp hz₂).2
      rw [h] at h1
      exact h1.symm.trans h2
    · intro p _
      exact ⟨pair6 p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, pair6_lt p⟩, pairOf6_pair6 p⟩
    · intro z hz
      have hlt : z.1 < z.2 := (Finset.mem_filter.mp hz).2
      have hsp := pairOf6_spec z.1 z.2 hlt
      simp only [f, skew6, of_apply, hlt, not_lt.mpr hlt.le, ↓reduceIte, hsp]
      ring
  rw [hexp]
  simp only [skew6, of_apply, Matrix.mulVec, dotProduct, wedge2]
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [h, ↓reduceIte, pairOf6_spec i j h]
  · simp only [lt_irrefl, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero; intro p _; ring
  · simp only [not_lt.mpr h.le, h, ↓reduceIte, pairOf6_spec j i h, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro p _; ring

/-! ### Canonical 2-forms for ranks 2, 4, 6 -/

def omega2 : Fin 15 → ℂ := Pi.single 0 1
def omega4 : Fin 15 → ℂ := Pi.single 0 1 + Pi.single 9 1
def omega6 : Fin 15 → ℂ := Pi.single 0 1 + Pi.single 9 1 + Pi.single 14 1

/-! ### General block-diagonal rank and skew-symmetric Gaussian elimination -/

private def J2 {R : Type*} [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![0, 1; -1, 0]

private theorem J2_mul_J2 {R : Type*} [CommRing R] : (J2 : Matrix (Fin 2) (Fin 2) R) * J2 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [J2]

private theorem J2_transpose {R : Type*} [CommRing R] : (J2 : Matrix (Fin 2) (Fin 2) R)ᵀ = -J2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [J2]

private theorem J2_rank : (J2 : Matrix (Fin 2) (Fin 2) ℂ).rank = 2 := by
  have hd : (J2 : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by simp [J2, Matrix.det_fin_two]
  rw [Matrix.rank_of_det_ne_zero hd, Fintype.card_fin]

private def permMat {n : ℕ} {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) R :=
  .of fun i j => if i = σ j then 1 else 0

private theorem permMat_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (σ : Equiv.Perm (Fin n)) : (permMat σ : Matrix (Fin n) (Fin n) R).map φ = permMat σ := by
  ext i j; simp [permMat, apply_ite φ]

private theorem permMat_mul_transpose {n : ℕ} {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin n)) :
    (permMat σ : Matrix (Fin n) (Fin n) R) * (permMat σ)ᵀ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permMat, of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp [eq_comm]
  · intro k _ hk
    have : i ≠ σ k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
    simp [this]
  · simp

private theorem permMat_transpose_mul {n : ℕ} {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin n)) :
    (permMat σ : Matrix (Fin n) (Fin n) R)ᵀ * permMat σ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permMat, of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ i)]
  · simp [σ.injective.eq_iff]
  · intro k _ hk; simp [hk]
  · simp

private theorem permMat_det_ne_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permMat σ : Matrix (Fin n) (Fin n) ℂ).det ≠ 0 := by
  have h := congrArg Matrix.det (permMat_mul_transpose (R := ℂ) σ)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  intro hz
  rw [hz, mul_zero] at h
  exact zero_ne_one h

private theorem permMat_conj_apply {n : ℕ} {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) R) (a b : Fin n) :
    ((permMat σ : Matrix (Fin n) (Fin n) R)ᵀ * A * (permMat σ : Matrix (Fin n) (Fin n) R)) a b =
      A (σ a) (σ b) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permMat, of_apply]
  rw [Finset.sum_eq_single (σ b)]
  · rw [Finset.sum_eq_single (σ a)]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  · intro l _ hl; simp [hl]
  · simp

private def permToFront {m : ℕ} (i j : Fin (2 + m)) : Equiv.Perm (Fin (2 + m)) :=
  let τ₁ := Equiv.swap (0 : Fin (2 + m)) i
  τ₁ * Equiv.swap (1 : Fin (2 + m)) (τ₁ j)

private theorem permToFront_zero {m : ℕ} {i j : Fin (2 + m)} (hij : i ≠ j) :
    permToFront i j 0 = i := by
  have hj' : Equiv.swap (0 : Fin (2 + m)) i j ≠ 0 := by
    intro h
    have : j = i := by
      calc j = Equiv.swap (0 : Fin (2 + m)) i (Equiv.swap 0 i j) := (Equiv.swap_apply_self 0 i j).symm
        _ = Equiv.swap (0 : Fin (2 + m)) i 0 := by rw [h]
        _ = i := Equiv.swap_apply_left 0 i
    exact hij this.symm
  have h01 : (0 : Fin (2 + m)) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_one'] at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    exact Nat.zero_ne_one hv
  simp only [permToFront, Equiv.Perm.mul_apply]
  rw [Equiv.swap_apply_of_ne_of_ne h01 hj'.symm, Equiv.swap_apply_left]

private theorem permToFront_one {m : ℕ} (i j : Fin (2 + m)) :
    permToFront i j 1 = j := by
  simp only [permToFront, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]

private theorem rank_mul_of_det_ne_zero {n : ℕ} (P A Q : Matrix (Fin n) (Fin n) ℂ)
    (hP : P.det ≠ 0) (hQ : Q.det ≠ 0) : (P * A * Q).rank = A.rank := by
  have h1 : (P * A * Q).rank ≤ A.rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have h2 : A.rank ≤ (P * A * Q).rank := by
    have hPi : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP)
    have hQi : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQ)
    have heq : A = P⁻¹ * (P * A * Q) * Q⁻¹ := by
      rw [Matrix.mul_assoc P⁻¹ (P * A * Q) Q⁻¹, Matrix.mul_assoc (P * A) Q Q⁻¹, hQi,
        Matrix.mul_one, ← Matrix.mul_assoc, hPi, Matrix.one_mul]
    conv_lhs => rw [heq]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact le_antisymm h1 h2

private theorem rank_fromBlocks_diag {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℂ)
    (D : Matrix (Fin b) (Fin b) ℂ) :
    (Matrix.fromBlocks A 0 0 D).rank = A.rank + D.rank := by
  let e : (Fin a ⊕ Fin b → ℂ) ≃ₗ[ℂ] (Fin a → ℂ) × (Fin b → ℂ) :=
    LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin b) ℂ ℂ
  have hcomm : e.toLinearMap.comp (Matrix.fromBlocks A 0 0 D).mulVecLin =
      (A.mulVecLin.prodMap D.mulVecLin).comp e.toLinearMap := by
    ext v i
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e,
        LinearEquiv.sumArrowLequivProdArrow_apply_fst, LinearMap.prodMap_apply,
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        zero_mul, Finset.sum_const_zero, add_zero]
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e,
        LinearEquiv.sumArrowLequivProdArrow_apply_snd, LinearMap.prodMap_apply,
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        zero_mul, Finset.sum_const_zero, zero_add]
  have hrange : LinearMap.range (A.mulVecLin.prodMap D.mulVecLin) =
      Submodule.prod (LinearMap.range A.mulVecLin) (LinearMap.range D.mulVecLin) := by
    ext ⟨u, v⟩
    simp only [LinearMap.mem_range, LinearMap.prodMap_apply, Submodule.mem_prod, Prod.ext_iff,
      Prod.exists]
    exact ⟨fun ⟨x, y, hx, hy⟩ => ⟨⟨x, hx⟩, ⟨y, hy⟩⟩, fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ => ⟨x, y, hx, hy⟩⟩
  have hfin1 : Module.finrank ℂ (LinearMap.range (Matrix.fromBlocks A 0 0 D).mulVecLin) =
      Module.finrank ℂ (LinearMap.range (e.toLinearMap.comp (Matrix.fromBlocks A 0 0 D).mulVecLin)) := by
    rw [LinearMap.range_comp]
    exact (LinearEquiv.finrank_map_eq e _).symm
  have hfin2 : LinearMap.range ((A.mulVecLin.prodMap D.mulVecLin).comp e.toLinearMap) =
      LinearMap.range (A.mulVecLin.prodMap D.mulVecLin) := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  let eProd : (↥(LinearMap.range A.mulVecLin) × ↥(LinearMap.range D.mulVecLin)) ≃ₗ[ℂ]
      ↥(Submodule.prod (LinearMap.range A.mulVecLin) (LinearMap.range D.mulVecLin)) :=
    { toFun := fun p => ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
      invFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [Matrix.rank, hfin1, hcomm, hfin2, hrange, ← eProd.finrank_eq, Module.finrank_prod]
  rfl

private def lowerBlock {m : ℕ} {R : Type*} [CommRing R] (K : Matrix (Fin m) (Fin 2) R) :
    Matrix (Fin (2 + m)) (Fin (2 + m)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 0 K 1)

private theorem lowerBlock_map {m : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (K : Matrix (Fin m) (Fin 2) R) :
    (lowerBlock K).map φ = lowerBlock (K.map φ) := by
  ext i j
  simp only [lowerBlock, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  cases h1 : finSumFinEquiv.symm i <;> cases h2 : finSumFinEquiv.symm j <;>
    simp [Matrix.fromBlocks, Matrix.one_apply, apply_ite φ]

private theorem lowerBlock_det {m : ℕ} {R : Type*} [CommRing R] (K : Matrix (Fin m) (Fin 2) R) :
    (lowerBlock K).det = 1 := by
  rw [lowerBlock, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
    Matrix.det_one, mul_one]

private def blockDiag2 {m : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R)
    (D : Matrix (Fin m) (Fin m) R) : Matrix (Fin (2 + m)) (Fin (2 + m)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 D)

private theorem reindex_mul_self {α β R : Type*} [Fintype α] [Fintype β] [CommRing R]
    (e : α ≃ β) (A B : Matrix α α R) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp e.symm fun k => A (e.symm i) k * B k (e.symm j)).symm

private theorem reindex_transpose_self {α β R : Type*} (e : α ≃ β) (A : Matrix α α R) :
    (Matrix.reindex e e A)ᵀ = Matrix.reindex e e Aᵀ := by
  ext i j; rfl

private theorem reindex_smul_self {α β R : Type*} [CommRing R] (e : α ≃ β) (c : R)
    (A : Matrix α α R) :
    c • Matrix.reindex e e A = Matrix.reindex e e (c • A) := by
  ext i j; rfl

private theorem blockDiag2_rank {m : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ)
    (D : Matrix (Fin m) (Fin m) ℂ) : (blockDiag2 A D).rank = A.rank + D.rank := by
  rw [blockDiag2, Matrix.reindex_apply, Matrix.rank_submatrix, rank_fromBlocks_diag]

private theorem skew_step {m : ℕ} (A : Matrix (Fin (2 + m)) (Fin (2 + m)) ℂ)
    (hskew : Aᵀ = -A) (i j : Fin (2 + m)) (hij : A i j ≠ 0) :
    let σ := permToFront (m := m) i j
    ∃ (K : Matrix (Fin m) (Fin 2) ℂ) (S : Matrix (Fin m) (Fin m) ℂ),
      Sᵀ = -S ∧
      (A i j)⁻¹ • A =
        (permMat σ * lowerBlock K) * blockDiag2 J2 S * (permMat σ * lowerBlock K)ᵀ ∧
      A.rank = 2 + S.rank := by
  intro σ
  have hne : i ≠ j := by
    intro h; subst h
    have h0 := congrArg (fun M : Matrix _ _ ℂ => M i i) hskew
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h0
    apply hij
    have : A i i + A i i = 0 := by linear_combination h0
    have : (2 : ℂ) * A i i = 0 := by ring_nf at this ⊢; exact this
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  let B : Matrix (Fin (2 + m)) (Fin (2 + m)) ℂ :=
    (A i j)⁻¹ • ((permMat σ)ᵀ * A * permMat σ)
  have hBskew : Bᵀ = -B := by
    simp only [B, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hskew, Matrix.mul_neg, Matrix.neg_mul, smul_neg, Matrix.mul_assoc]
  have hB01 : B (finSumFinEquiv (.inl 0)) (finSumFinEquiv (.inl 1)) = 1 := by
    simp only [B, Matrix.smul_apply, smul_eq_mul, permMat_conj_apply]
    have e0 : finSumFinEquiv (m := 2) (n := m) (.inl 0) = (0 : Fin (2 + m)) := by
      ext; simp [finSumFinEquiv]
    have e1 : finSumFinEquiv (m := 2) (n := m) (.inl 1) = (1 : Fin (2 + m)) := by
      ext; simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, Fin.val_one, Fin.val_one']
      exact (Nat.mod_eq_of_lt (by omega)).symm
    rw [e0, e1, permToFront_zero hne, permToFront_one, inv_mul_cancel₀ hij]
  let B' := Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm B
  have hB'skew : B'ᵀ = -B' := by
    ext x y
    simp only [B', Matrix.transpose_apply, Matrix.neg_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm]
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using
      congrArg (fun M : Matrix _ _ ℂ => M (finSumFinEquiv x) (finSumFinEquiv y)) hBskew
  have hB'11 : Matrix.toBlocks₁₁ B' = J2 := by
    ext a b
    have hdiag (c : Fin 2) : B' (.inl c) (.inl c) = 0 := by
      have h0 := congrArg (fun M : Matrix _ _ ℂ => M (.inl c) (.inl c)) hB'skew
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h0
      have : (2 : ℂ) * B' (.inl c) (.inl c) = 0 := by linear_combination h0
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    fin_cases a <;> fin_cases b
    · simpa [Matrix.toBlocks₁₁, J2] using hdiag 0
    · simpa [Matrix.toBlocks₁₁, J2, B'] using hB01
    · have h10 := congrArg (fun M : Matrix _ _ ℂ => M (.inl 0) (.inl 1)) hB'skew
      simp only [Matrix.transpose_apply, Matrix.neg_apply, B', Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_symm, hB01] at h10
      simpa [Matrix.toBlocks₁₁, J2, B'] using h10
    · simpa [Matrix.toBlocks₁₁, J2] using hdiag 1
  let C : Matrix (Fin m) (Fin 2) ℂ := Matrix.toBlocks₂₁ B'
  let D : Matrix (Fin m) (Fin m) ℂ := Matrix.toBlocks₂₂ B'
  have hB'12 : Matrix.toBlocks₁₂ B' = -Cᵀ := by
    ext a b
    have h := congrArg (fun M : Matrix _ _ ℂ => M (.inr b) (.inl a)) hB'skew
    simpa [Matrix.toBlocks₁₂, C, Matrix.toBlocks₂₁] using h
  have hDskew : Dᵀ = -D := by
    ext a b
    simp only [D, Matrix.transpose_apply, Matrix.neg_apply, Matrix.toBlocks₂₂, Matrix.of_apply]
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using
      congrArg (fun M : Matrix _ _ ℂ => M (.inr a) (.inr b)) hB'skew
  let K : Matrix (Fin m) (Fin 2) ℂ := .of fun a b => if b = 0 then C a 1 else -C a 0
  let S : Matrix (Fin m) (Fin m) ℂ := .of fun a b => D a b - (C a 0 * C b 1 - C a 1 * C b 0)
  have hSskew : Sᵀ = -S := by
    ext a b
    have hDab : D b a = -D a b := by
      simpa only [Matrix.transpose_apply, Matrix.neg_apply] using
        congrArg (fun M : Matrix _ _ ℂ => M a b) hDskew
    simp only [S, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply, hDab]
    ring
  have hB'eq : B' = Matrix.fromBlocks 1 0 K 1 * Matrix.fromBlocks J2 0 0 S *
      (Matrix.fromBlocks 1 0 K 1)ᵀ := by
    let L : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℂ := Matrix.fromBlocks 1 0 K 1
    let M : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℂ := Matrix.fromBlocks J2 0 0 S
    change B' = L * M * Lᵀ
    have hLM11 (a b : Fin 2) : (L * M) (.inl a) (.inl b) = J2 a b := by
      simp [L, M, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    have hLM12 (a : Fin 2) (b : Fin m) : (L * M) (.inl a) (.inr b) = 0 := by
      simp [L, M, Matrix.mul_apply, Fintype.sum_sum_type]
    have hLM21 (a : Fin m) (b : Fin 2) : (L * M) (.inr a) (.inl b) = C a b := by
      simp only [L, M, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero, Fin.sum_univ_two]
      fin_cases b <;> simp [K, J2]
    have hLM22 (a b : Fin m) : (L * M) (.inr a) (.inr b) = S a b := by
      simp [L, M, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    ext x y
    symm
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [Matrix.transpose_apply]
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        simp only [hLM11, hLM12, zero_mul, Finset.sum_const_zero, add_zero, L,
          Matrix.fromBlocks_apply₁₁, Matrix.one_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        exact (congrArg (fun N : Matrix _ _ ℂ => N a b) hB'11).symm
      | inr b =>
        simp only [hLM11, hLM12, zero_mul, Finset.sum_const_zero, add_zero, L,
          Matrix.fromBlocks_apply₂₁, Fin.sum_univ_two]
        have h12 := congrArg (fun N : Matrix _ _ ℂ => N a b) hB'12
        simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.neg_apply, Matrix.transpose_apply] at h12
        rw [h12]
        fin_cases a <;> simp [J2, K]
    | inr a =>
      cases y with
      | inl b =>
        simp only [hLM21, hLM22, L, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Matrix.one_apply,
          mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rfl
      | inr b =>
        simp only [hLM21, hLM22, L, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, Fin.sum_univ_two, K, S, Matrix.of_apply]
        change (C a 0 * C b 1 + C a 1 * -C b 0) + (D a b - (C a 0 * C b 1 - C a 1 * C b 0)) = D a b
        ring
  have hBeq : B = lowerBlock K * blockDiag2 J2 S * (lowerBlock K)ᵀ := by
    have hr := congrArg (Matrix.reindex finSumFinEquiv finSumFinEquiv) hB'eq
    have hB'B : Matrix.reindex finSumFinEquiv finSumFinEquiv B' = B := by
      simp only [B', Matrix.reindex_apply, Matrix.submatrix_submatrix,
        Equiv.symm_comp_self, Matrix.submatrix_id_id]
    rw [hB'B] at hr
    rw [hr]
    simp only [lowerBlock, blockDiag2, reindex_transpose_self, ← reindex_mul_self]
  have hAeq : (A i j)⁻¹ • A =
      (permMat σ * lowerBlock K) * blockDiag2 J2 S * (permMat σ * lowerBlock K)ᵀ := by
    have h1 : permMat σ * B * (permMat σ)ᵀ = (A i j)⁻¹ • A := by
      simp only [B, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      calc
        permMat σ * ((permMat σ)ᵀ * A * permMat σ) * (permMat σ)ᵀ
            = (permMat σ * (permMat σ)ᵀ) * A * (permMat σ * (permMat σ)ᵀ) := by
              simp only [Matrix.mul_assoc]
        _ = A := by rw [permMat_mul_transpose, Matrix.one_mul, Matrix.mul_one]
    rw [← h1, hBeq, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  refine ⟨K, S, hSskew, hAeq, ?_⟩
  have hdetP : (permMat σ * lowerBlock K).det ≠ 0 := by
    rw [Matrix.det_mul, lowerBlock_det, mul_one]
    exact permMat_det_ne_zero σ
  have hdetPt : (permMat σ * lowerBlock K)ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]; exact hdetP
  have hrankA : A.rank = ((A i j)⁻¹ • A).rank := by
    have hmul : (A i j)⁻¹ • A = Matrix.diagonal (fun _ : Fin (2 + m) => (A i j)⁻¹) * A * 1 := by
      ext x y; simp [Matrix.diagonal_mul]
    rw [hmul, rank_mul_of_det_ne_zero _ _ _ _ (by simp)]
    rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_ne_zero _ (inv_ne_zero hij)
  rw [hrankA, hAeq, rank_mul_of_det_ne_zero _ _ _ hdetP hdetPt, blockDiag2_rank, J2_rank]

private theorem skew_exists_lt_ne_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (hskew : Aᵀ = -A) (hne : A ≠ 0) : ∃ i j : Fin m, i < j ∧ A i j ≠ 0 := by
  have h : ∃ i j : Fin m, A i j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (Matrix.ext hc)
  obtain ⟨i, j, hij⟩ := h
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact ⟨i, j, hlt, hij⟩
  · have h0 := congrArg (fun M : Matrix _ _ ℂ => M i i) hskew
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h0
    have : (2 : ℂ) * A i i = 0 := by linear_combination h0
    exact (hij ((mul_eq_zero.mp this).resolve_left two_ne_zero)).elim
  · refine ⟨j, i, hgt, ?_⟩
    have h0 := congrArg (fun M : Matrix _ _ ℂ => M i j) hskew
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h0
    intro hz
    rw [hz] at h0
    exact hij (neg_eq_zero.mp h0.symm)

/-! ### Explicit polynomial charts for `ℙ(H_4)`, `rank(ω) = 2`, and `rank(ω) = 4` -/

def gHChart {R : Type*} [CommRing R] (i₀ : Fin 4) (t : Fin 3 → R) : Matrix (Fin 4) (Fin 4) R :=
  permMat (Equiv.swap 0 i₀) *
    !![1, 0, 0, 0;
       t 0, 1, 0, 0;
       t 1, 0, 1, 0;
       t 2, 0, 0, 1]

theorem gHChart_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (i₀ : Fin 4) (t : Fin 3 → R) :
    (gHChart i₀ t).map φ = gHChart i₀ (φ ∘ t) := by
  rw [gHChart, Matrix.map_mul, permMat_map]
  congr 1
  ext a b; fin_cases a <;> fin_cases b <;> simp

theorem gHChart_det_ne_zero (i₀ : Fin 4) (t : Point 3) : (gHChart i₀ t).det ≠ 0 := by
  rw [gHChart, Matrix.det_mul]
  have hL : (!![1, 0, 0, 0; t 0, 1, 0, 0; t 1, 0, 1, 0; t 2, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℂ).det = 1 := by
    simp [det_fin_four]
  rw [hL, mul_one]
  exact permMat_det_ne_zero _

theorem gHChart_covers (h : Fin 4 → ℂ) (hh : h ≠ 0) :
    ∃ (i₀ : Fin 4) (t : Point 3) (c : ℂ), c ≠ 0 ∧ gHChart i₀ t *ᵥ Pi.single 0 1 = c • h := by
  have hex : ∃ i₀ : Fin 4, h i₀ ≠ 0 := by
    by_contra hc; push Not at hc; exact hh (funext hc)
  obtain ⟨i₀, hi₀⟩ := hex
  let σ := Equiv.swap (0 : Fin 4) i₀
  let h' : Fin 4 → ℂ := (h i₀)⁻¹ • h
  let t : Point 3 := ![h' (σ 1), h' (σ 2), h' (σ 3)]
  refine ⟨i₀, t, (h i₀)⁻¹, inv_ne_zero hi₀, ?_⟩
  funext a
  have h1 : h' (σ 0) = 1 := by
    simp [h', σ, inv_mul_cancel₀ hi₀]
  have ha : σ (σ a) = a := Equiv.swap_apply_self 0 i₀ a
  have hL : (!![1, 0, 0, 0; t 0, 1, 0, 0; t 1, 0, 1, 0; t 2, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ
      Pi.single 0 1 = ![h' (σ 0), h' (σ 1), h' (σ 2), h' (σ 3)] := by
    funext k
    fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, t, h1]
  rw [gHChart, ← Matrix.mulVec_mulVec, hL]
  change (∑ j : Fin 4, (if a = σ j then (1 : ℂ) else 0) * (![h' (σ 0), h' (σ 1), h' (σ 2), h' (σ 3)] j)) = h' a
  have hvec (j : Fin 4) : (![h' (σ 0), h' (σ 1), h' (σ 2), h' (σ 3)] j) = h' (σ j) := by
    fin_cases j <;> rfl
  simp_rw [hvec]
  rw [Finset.sum_eq_single (σ a)]
  · simp [ha]
  · intro j _ hj
    have : a ≠ σ j := fun e => hj (by rw [e, Equiv.swap_apply_self])
    simp [this]
  · simp

private def mat42 {R : Type*} (t : Fin 8 → R) : Matrix (Fin 4) (Fin 2) R :=
  .of fun r c => t (finProdFinEquiv (r, c))

private def mat22 {R : Type*} (t : Fin 4 → R) : Matrix (Fin 2) (Fin 2) R :=
  .of fun r c => t (finProdFinEquiv (r, c))

private def lift4to6 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    Matrix (Fin 6) (Fin 6) R :=
  blockDiag2 1 M

private theorem lift4to6_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (M : Matrix (Fin 4) (Fin 4) R) :
    (lift4to6 M).map φ = lift4to6 (M.map φ) := by
  ext i j
  simp only [lift4to6, blockDiag2, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  cases (finSumFinEquiv (m := 2) (n := 4)).symm i <;>
    cases (finSumFinEquiv (m := 2) (n := 4)).symm j <;>
    simp [Matrix.fromBlocks, Matrix.one_apply, apply_ite φ]

private theorem lift4to6_mul {R : Type*} [CommRing R] (A B : Matrix (Fin 4) (Fin 4) R) :
    lift4to6 (A * B) = lift4to6 A * lift4to6 B := by
  simp only [lift4to6, blockDiag2, ← reindex_mul_self,
    Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

private theorem lift4to6_transpose {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    (lift4to6 A)ᵀ = lift4to6 Aᵀ := by
  simp only [lift4to6, blockDiag2, reindex_transpose_self,
    Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero]

private theorem lift4to6_det {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    (lift4to6 A).det = A.det := by
  rw [lift4to6, blockDiag2, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, one_mul]

private theorem lift4to6_conj_blockDiag2 {R : Type*} [CommRing R]
    (G : Matrix (Fin 4) (Fin 4) R) (S : Matrix (Fin 4) (Fin 4) R) :
    lift4to6 G * blockDiag2 J2 S * (lift4to6 G)ᵀ = blockDiag2 J2 (G * S * Gᵀ) := by
  rw [lift4to6_transpose]
  simp only [lift4to6, blockDiag2, ← reindex_mul_self,
    Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add]

def gVChart2 {R : Type*} [CommRing R] (p : Fin 15) (t : Fin 8 → R) : Matrix (Fin 6) (Fin 6) R :=
  permMat (permToFront (m := 4) (pair6 p).1 (pair6 p).2) * lowerBlock (mat42 t)

theorem gVChart2_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : Fin 15) (t : Fin 8 → R) :
    (gVChart2 p t).map φ = gVChart2 p (φ ∘ t) := by
  rw [gVChart2, Matrix.map_mul, permMat_map, lowerBlock_map]
  rfl

theorem gVChart2_det_ne_zero (p : Fin 15) (t : Point 8) : (gVChart2 p t).det ≠ 0 := by
  rw [gVChart2, Matrix.det_mul, lowerBlock_det, mul_one]
  exact permMat_det_ne_zero _

private def scaleDiag4 {R : Type*} [CommRing R] (lam : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.diagonal ![lam, 1, 1, 1]

private theorem scaleDiag4_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (lam : R) :
    (scaleDiag4 lam).map φ = scaleDiag4 (φ lam) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scaleDiag4]

private theorem scaleDiag4_det {R : Type*} [CommRing R] (lam : R) :
    (scaleDiag4 lam).det = lam := by
  simp [scaleDiag4, Matrix.det_diagonal, Fin.prod_univ_four]

def gVChart4 {R : Type*} [CommRing R] (p : Fin 15) (q : Fin 6) (t : Fin 13 → R) :
    Matrix (Fin 6) (Fin 6) R :=
  let t1 : Fin 8 → R := fun i => t (i.castLE (by decide))
  let t2 : Fin 4 → R := fun i => t ⟨8 + i.val, by omega⟩
  let lam : R := t 12
  gVChart2 p t1 *
    lift4to6 (permMat (permToFront (m := 2) (pair4 q).1 (pair4 q).2) *
      lowerBlock (mat22 t2) * scaleDiag4 lam)

theorem gVChart4_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : Fin 15) (q : Fin 6) (t : Fin 13 → R) :
    (gVChart4 p q t).map φ = gVChart4 p q (φ ∘ t) := by
  rw [gVChart4, gVChart4, Matrix.map_mul, gVChart2_map, lift4to6_map,
    Matrix.map_mul, Matrix.map_mul, permMat_map, lowerBlock_map, scaleDiag4_map]
  rfl

private theorem finSumFinEquiv_symm_val {m n : ℕ} (i : Fin (m + n)) :
    (finSumFinEquiv (m := m) (n := n)).symm i =
      if h : i.val < m then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - m, by omega⟩ := by
  apply (finSumFinEquiv (m := m) (n := n)).injective
  rw [Equiv.apply_symm_apply]
  split_ifs with h
  · ext; simp [finSumFinEquiv_apply_left]
  · ext; simp [finSumFinEquiv_apply_right]; omega

private theorem finSum24_symm (i : Fin 6) :
    (finSumFinEquiv (m := 2) (n := 4)).symm i =
      if h : i.val < 2 then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - 2, by omega⟩ :=
  finSumFinEquiv_symm_val (m := 2) (n := 4) i

private theorem finSum22_symm (i : Fin 4) :
    (finSumFinEquiv (m := 2) (n := 2)).symm i =
      if h : i.val < 2 then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - 2, by omega⟩ :=
  finSumFinEquiv_symm_val (m := 2) (n := 2) i

private theorem rank_eq_zero_imp_eq_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (h : M.rank = 0) : M = 0 := by
  have hbot : LinearMap.range M.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp h
  ext i j
  have hmem : M.mulVecLin (Pi.single j 1) ∈ LinearMap.range M.mulVecLin := ⟨Pi.single j 1, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  have hi := congrFun hmem i
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
  rw [Finset.sum_eq_single j] at hi
  · simpa using hi
  · intro x _ hx; simp [Pi.single_eq_of_ne hx]
  · simp

private theorem skew6_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (ω : Fin 15 → R) :
    (skew6 ω).map φ = skew6 (φ ∘ ω) := by
  ext i j
  simp only [skew6, Matrix.map_apply, of_apply, Function.comp_apply]
  split_ifs <;> simp

private def omega2Z_mat (i j : Fin 6) : ℤ :=
  match i.val, j.val with
  | 0, 1 => 1 | 1, 0 => -1 | _, _ => 0

private def omega4Z_mat (i j : Fin 6) : ℤ :=
  match i.val, j.val with
  | 0, 1 => 1 | 1, 0 => -1 | 2, 3 => 1 | 3, 2 => -1 | _, _ => 0

private def omega6Z_mat (i j : Fin 6) : ℤ :=
  match i.val, j.val with
  | 0, 1 => 1 | 1, 0 => -1 | 2, 3 => 1 | 3, 2 => -1 | 4, 5 => 1 | 5, 4 => -1 | _, _ => 0

private def skew6Z (ω : Fin 15 → ℤ) (i j : Fin 6) : ℤ :=
  if i < j then ω (pairOf6 i j) else if j < i then -ω (pairOf6 j i) else 0

private theorem skew6_omega2_eq :
    skew6 omega2 = blockDiag2 J2 (0 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hc : ∀ i j : Fin 6,
      skew6Z (fun k : Fin 15 => if k = 0 then 1 else 0) i j = omega2Z_mat i j := by
    decide +kernel
  have hω : ((Int.castRingHom ℂ) ∘ fun i : Fin 15 => if i = 0 then (1 : ℤ) else 0) = omega2 := by
    funext i; fin_cases i <;> simp [omega2]
  ext i j
  have h1 : skew6 omega2 i j = ((omega2Z_mat i j : ℤ) : ℂ) := by
    rw [← hω, ← skew6_map, Matrix.map_apply]
    change (((skew6Z (fun k : Fin 15 => if k = 0 then 1 else 0) i j : ℤ)) : ℂ) = _
    rw [hc i j]
  rw [h1]
  fin_cases i <;> fin_cases j <;>
    simp [omega2Z_mat, blockDiag2, J2, finSum24_symm]

private theorem skew6_omega4_eq :
    skew6 omega4 = blockDiag2 J2 (blockDiag2 J2 (0 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hc : ∀ i j : Fin 6,
      skew6Z (fun k : Fin 15 => if k = 0 ∨ k = 9 then 1 else 0) i j = omega4Z_mat i j := by
    decide +kernel
  have hω : ((Int.castRingHom ℂ) ∘ fun i : Fin 15 => if i = 0 ∨ i = 9 then (1 : ℤ) else 0) = omega4 := by
    funext i; fin_cases i <;> simp [omega4]
  ext i j
  have h1 : skew6 omega4 i j = ((omega4Z_mat i j : ℤ) : ℂ) := by
    rw [← hω, ← skew6_map, Matrix.map_apply]
    change (((skew6Z (fun k : Fin 15 => if k = 0 ∨ k = 9 then 1 else 0) i j : ℤ)) : ℂ) = _
    rw [hc i j]
  rw [h1]
  fin_cases i <;> fin_cases j <;>
    simp [omega4Z_mat, blockDiag2, J2, finSum24_symm, finSum22_symm]

private theorem skew6_omega6_eq :
    skew6 omega6 = blockDiag2 J2 (blockDiag2 J2 J2) := by
  have hc : ∀ i j : Fin 6,
      skew6Z (fun k : Fin 15 => if k = 0 ∨ k = 9 ∨ k = 14 then 1 else 0) i j = omega6Z_mat i j := by
    decide +kernel
  have hω : ((Int.castRingHom ℂ) ∘ fun i : Fin 15 => if i = 0 ∨ i = 9 ∨ i = 14 then (1 : ℤ) else 0) = omega6 := by
    funext i; fin_cases i <;> simp [omega6]
  ext i j
  have h1 : skew6 omega6 i j = ((omega6Z_mat i j : ℤ) : ℂ) := by
    rw [← hω, ← skew6_map, Matrix.map_apply]
    change (((skew6Z (fun k : Fin 15 => if k = 0 ∨ k = 9 ∨ k = 14 then 1 else 0) i j : ℤ)) : ℂ) = _
    rw [hc i j]
  rw [h1]
  fin_cases i <;> fin_cases j <;>
    simp [omega6Z_mat, blockDiag2, J2, finSum24_symm, finSum22_symm]

private theorem scaleDiag4_conj_blockDiag2 (lam : ℂ) :
    scaleDiag4 lam * blockDiag2 J2 (0 : Matrix (Fin 2) (Fin 2) ℂ) * (scaleDiag4 lam)ᵀ =
      lam • blockDiag2 J2 (0 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hsc : scaleDiag4 lam = blockDiag2 (Matrix.diagonal ![lam, 1]) (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scaleDiag4, blockDiag2, finSum22_symm]
  have hJ : Matrix.diagonal ![lam, 1] * J2 * (Matrix.diagonal ![lam, 1])ᵀ = lam • J2 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [J2]
  rw [hsc]
  simp only [blockDiag2, reindex_transpose_self, reindex_smul_self, ← reindex_mul_self,
    Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    hJ, Matrix.fromBlocks_smul, smul_zero]

theorem skew6_rank_dichotomy (ω : Fin 15 → ℂ) (hω : ω ≠ 0) :
    (skew6 ω).rank = 2 ∨ (skew6 ω).rank = 4 ∨ (skew6 ω).rank = 6 := by
  have hA0 : skew6 ω ≠ 0 := fun h => hω (skew6_injective (h.trans (by ext i j; simp [skew6])))
  obtain ⟨i, j, hij, hne⟩ := skew_exists_lt_ne_zero (skew6 ω) (skew6_transpose ω) hA0
  obtain ⟨K1, S1, hS1skew, _, hrank1⟩ := skew_step (m := 4) (skew6 ω) (skew6_transpose ω) i j hne
  by_cases hS1 : S1 = 0
  · left; rw [hrank1, hS1, Matrix.rank_zero, add_zero]
  · obtain ⟨i1, j1, _, hne1⟩ := skew_exists_lt_ne_zero S1 hS1skew hS1
    obtain ⟨K2, S2, hS2skew, _, hrank2⟩ := skew_step (m := 2) S1 hS1skew i1 j1 hne1
    by_cases hS2 : S2 = 0
    · right; left; rw [hrank1, hrank2, hS2, Matrix.rank_zero, add_zero]
    · right; right
      obtain ⟨i2, j2, hlt2, hne2⟩ := skew_exists_lt_ne_zero S2 hS2skew hS2
      have h01 : S2 0 1 ≠ 0 := by
        fin_cases i2 <;> fin_cases j2 <;> first | exact hne2 | exact absurd hlt2 (by decide)
      have hS2eq : S2 = S2 0 1 • J2 := by
        ext a b
        have hdiag (c : Fin 2) : S2 c c = 0 := by
          have h0 := congrArg (fun M : Matrix _ _ ℂ => M c c) hS2skew
          simp only [Matrix.transpose_apply, Matrix.neg_apply] at h0
          have : (2 : ℂ) * S2 c c = 0 := by linear_combination h0
          exact (mul_eq_zero.mp this).resolve_left two_ne_zero
        have h10 := congrArg (fun M : Matrix _ _ ℂ => M 0 1) hS2skew
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h10
        fin_cases a <;> fin_cases b <;> simp [J2, hdiag, h10]
      have hdetS2 : S2.det ≠ 0 := by
        rw [hS2eq, Matrix.det_smul, Fintype.card_fin]
        have hd : (J2 : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by simp [J2, Matrix.det_fin_two]
        rw [hd, mul_one]
        exact pow_ne_zero 2 h01
      have hrS2 : S2.rank = 2 := by
        rw [Matrix.rank_of_det_ne_zero hdetS2, Fintype.card_fin]
      rw [hrank1, hrank2, hrS2]

theorem skew6_rank2_chart_cover (ω : Fin 15 → ℂ) (hr : (skew6 ω).rank = 2) :
    ∃ (p : Fin 15) (t : Point 8) (c : ℂ),
      c ≠ 0 ∧ wedge2_6 (gVChart2 p t) *ᵥ omega2 = c • ω := by
  have hA0 : skew6 ω ≠ 0 := fun h => by rw [h, Matrix.rank_zero] at hr; omega
  obtain ⟨i, j, hij, hne⟩ := skew_exists_lt_ne_zero (skew6 ω) (skew6_transpose ω) hA0
  let p := pairOf6 i j
  have hp : pair6 p = (i, j) := pairOf6_spec i j hij
  obtain ⟨K1, S1, _, heq1, hrank1⟩ := skew_step (m := 4) (skew6 ω) (skew6_transpose ω) i j hne
  have hS1z : S1 = 0 := rank_eq_zero_imp_eq_zero S1 (by omega)
  subst hS1z
  let t : Point 8 := fun idx =>
    K1 ((finProdFinEquiv (m := 4) (n := 2)).symm idx).1
       ((finProdFinEquiv (m := 4) (n := 2)).symm idx).2
  have hK1 : mat42 t = K1 := by ext r c; simp [mat42, t]
  refine ⟨p, t, (skew6 ω i j)⁻¹, inv_ne_zero hne, ?_⟩
  apply skew6_injective
  rw [skew6_wedge2_6_mulVec, skew6_omega2_eq, skew6_smul, gVChart2, hp, hK1]
  exact heq1.symm

theorem skew6_rank4_chart_cover (ω : Fin 15 → ℂ) (hr : (skew6 ω).rank = 4) :
    ∃ (p : Fin 15) (q : Fin 6) (t : Point 13) (c : ℂ),
      c ≠ 0 ∧ (gVChart4 p q t).det ≠ 0 ∧
      wedge2_6 (gVChart4 p q t) *ᵥ omega4 = c • ω := by
  have hA0 : skew6 ω ≠ 0 := fun h => by rw [h, Matrix.rank_zero] at hr; omega
  obtain ⟨i, j, hij, hne⟩ := skew_exists_lt_ne_zero (skew6 ω) (skew6_transpose ω) hA0
  let p := pairOf6 i j
  have hp : pair6 p = (i, j) := pairOf6_spec i j hij
  obtain ⟨K1, S1, hS1skew, heq1, hrank1⟩ := skew_step (m := 4) (skew6 ω) (skew6_transpose ω) i j hne
  have hS1r : S1.rank = 2 := by omega
  have hS1ne : S1 ≠ 0 := fun h => by rw [h, Matrix.rank_zero] at hS1r; omega
  obtain ⟨i1, j1, hij1, hne1⟩ := skew_exists_lt_ne_zero S1 hS1skew hS1ne
  let q := pairOf4 i1 j1
  have hq : pair4 q = (i1, j1) := pairOf4_spec i1 j1 hij1
  obtain ⟨K2, S2, _, heq2, hrank2⟩ := skew_step (m := 2) S1 hS1skew i1 j1 hne1
  have hS2z : S2 = 0 := rank_eq_zero_imp_eq_zero S2 (by omega)
  subst hS2z
  let lam : ℂ := S1 i1 j1
  have hS1eq : S1 = (permMat (permToFront (m := 2) i1 j1) * lowerBlock K2 * scaleDiag4 lam) *
      blockDiag2 J2 (0 : Matrix (Fin 2) (Fin 2) ℂ) *
      (permMat (permToFront (m := 2) i1 j1) * lowerBlock K2 * scaleDiag4 lam)ᵀ := by
    have hmul := congrArg (lam • ·) heq2
    rw [smul_smul, mul_inv_cancel₀ hne1, one_smul] at hmul
    conv_lhs => rw [hmul]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← scaleDiag4_conj_blockDiag2 lam]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  let t : Point 13 := fun idx =>
    if h1 : idx.val < 8 then
      K1 ((finProdFinEquiv (m := 4) (n := 2)).symm ⟨idx.val, h1⟩).1
         ((finProdFinEquiv (m := 4) (n := 2)).symm ⟨idx.val, h1⟩).2
    else if h2 : idx.val < 12 then
      K2 ((finProdFinEquiv (m := 2) (n := 2)).symm ⟨idx.val - 8, by omega⟩).1
         ((finProdFinEquiv (m := 2) (n := 2)).symm ⟨idx.val - 8, by omega⟩).2
    else lam
  have hK1 : mat42 (fun k : Fin 8 => t (k.castLE (by decide))) = K1 := by
    ext r c; simp [mat42, t]
  have hK2 : mat22 (fun k : Fin 4 => t ⟨8 + k.val, by omega⟩) = K2 := by
    ext r c
    have hlt2 : 8 + (finProdFinEquiv (r, c)).val < 12 := by omega
    simp [mat22, t, hlt2]
  have hlam : t 12 = lam := by simp [t]
  have hdet : (gVChart4 p q t).det ≠ 0 := by
    have hdetL2 : (lowerBlock (m := 2) (mat22 fun i : Fin 4 => t ⟨8 + i.val, by omega⟩)).det = 1 :=
      lowerBlock_det _
    simp only [gVChart4, Matrix.det_mul, lift4to6_det, hdetL2, scaleDiag4_det, hlam, mul_one]
    exact mul_ne_zero (gVChart2_det_ne_zero p _) (mul_ne_zero (permMat_det_ne_zero _) hne1)
  refine ⟨p, q, t, (skew6 ω i j)⁻¹, inv_ne_zero hne, hdet, ?_⟩
  apply skew6_injective
  rw [skew6_wedge2_6_mulVec, skew6_omega4_eq, skew6_smul]
  rw [heq1, hS1eq, ← lift4to6_conj_blockDiag2]
  simp only [gVChart4, gVChart2, hp, hq, hK1, hK2, hlam, Matrix.transpose_mul, Matrix.mul_assoc]

theorem skew6_rank6_orbit (ω : Fin 15 → ℂ) (hr : (skew6 ω).rank = 6) :
    ∃ gV : Matrix (Fin 6) (Fin 6) ℂ, gV.det ≠ 0 ∧ wedge2_6 gV *ᵥ omega6 = ω := by
  have hA0 : skew6 ω ≠ 0 := fun h => by rw [h, Matrix.rank_zero] at hr; omega
  obtain ⟨i, j, hij, hne⟩ := skew_exists_lt_ne_zero (skew6 ω) (skew6_transpose ω) hA0
  obtain ⟨K1, S1, hS1skew, heq1, hrank1⟩ := skew_step (m := 4) (skew6 ω) (skew6_transpose ω) i j hne
  have hS1r : S1.rank = 4 := by omega
  have hS1ne : S1 ≠ 0 := fun h => by rw [h, Matrix.rank_zero] at hS1r; omega
  obtain ⟨i1, j1, hij1, hne1⟩ := skew_exists_lt_ne_zero S1 hS1skew hS1ne
  obtain ⟨K2, S2, hS2skew, heq2, hrank2⟩ := skew_step (m := 2) S1 hS1skew i1 j1 hne1
  have hS2r : S2.rank = 2 := by omega
  have hS2ne : S2 ≠ 0 := fun h => by rw [h, Matrix.rank_zero] at hS2r; omega
  obtain ⟨i2, j2, hlt2, hne2⟩ := skew_exists_lt_ne_zero S2 hS2skew hS2ne
  have h01 : S2 0 1 ≠ 0 := by
    fin_cases i2 <;> fin_cases j2 <;> first | exact hne2 | exact absurd hlt2 (by decide)
  let D2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![S2 0 1, 1]
  have hS2eq : S2 = D2 * J2 * D2ᵀ := by
    have hdiag (c : Fin 2) : S2 c c = 0 := by
      have h0 := congrArg (fun M : Matrix _ _ ℂ => M c c) hS2skew
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h0
      have : (2 : ℂ) * S2 c c = 0 := by linear_combination h0
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    have h10 := congrArg (fun M : Matrix _ _ ℂ => M 0 1) hS2skew
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h10
    ext a b
    fin_cases a <;> fin_cases b <;> simp [D2, J2, hdiag, h10]
  let D2' : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![S1 i1 j1 * S2 0 1, 1]
  have hS1eq : S1 = (permMat (permToFront (m := 2) i1 j1) * lowerBlock K2 *
      blockDiag2 (Matrix.diagonal ![S1 i1 j1, 1]) D2') *
      blockDiag2 J2 J2 *
      (permMat (permToFront (m := 2) i1 j1) * lowerBlock K2 *
      blockDiag2 (Matrix.diagonal ![S1 i1 j1, 1]) D2')ᵀ := by
    have hmul := congrArg (S1 i1 j1 • ·) heq2
    rw [smul_smul, mul_inv_cancel₀ hne1, one_smul] at hmul
    have hmid : S1 i1 j1 • blockDiag2 J2 S2 =
        blockDiag2 (Matrix.diagonal ![S1 i1 j1, 1]) D2' * blockDiag2 J2 J2 *
        (blockDiag2 (Matrix.diagonal ![S1 i1 j1, 1]) D2')ᵀ := by
      have hS2_mul : S1 i1 j1 • S2 = D2' * J2 * D2'ᵀ := by
        rw [hS2eq]
        ext a b; fin_cases a <;> fin_cases b <;> simp [D2, D2', J2]
      have hJ2_mul : S1 i1 j1 • J2 = Matrix.diagonal ![S1 i1 j1, 1] * J2 *
          (Matrix.diagonal ![S1 i1 j1, 1])ᵀ := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [J2]
      simp only [blockDiag2, reindex_transpose_self, reindex_smul_self, ← reindex_mul_self,
        Matrix.fromBlocks_transpose, Matrix.transpose_zero,
        Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        ← hJ2_mul, ← hS2_mul, Matrix.fromBlocks_smul, smul_zero]
    conv_lhs => rw [hmul]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, hmid]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  let P2 : Matrix (Fin 4) (Fin 4) ℂ :=
    permMat (permToFront (m := 2) i1 j1) * lowerBlock K2 *
    blockDiag2 (Matrix.diagonal ![S1 i1 j1, 1]) D2'
  let G6 : Matrix (Fin 6) (Fin 6) ℂ :=
    permMat (permToFront (m := 4) i j) * lowerBlock K1 *
    lift4to6 P2 *
    blockDiag2 (Matrix.diagonal ![skew6 ω i j, 1])
      (blockDiag2 (Matrix.diagonal ![skew6 ω i j, 1]) (Matrix.diagonal ![skew6 ω i j, 1]))
  have hdetG : G6.det ≠ 0 := by
    have hdetD2' : D2'.det ≠ 0 := by
      simp [D2', Matrix.det_diagonal, Fin.prod_univ_two, hne1, h01]
    have hdetL2 : (lowerBlock (m := 2) K2).det = 1 := lowerBlock_det K2
    have hdetL1 : (lowerBlock (m := 4) K1).det = 1 := lowerBlock_det K1
    have hdetP2 : P2.det ≠ 0 := by
      simp only [P2, Matrix.det_mul, hdetL2, mul_one, blockDiag2,
        Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal,
        Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact mul_ne_zero (permMat_det_ne_zero _) (mul_ne_zero hne1 hdetD2')
    simp only [G6, Matrix.det_mul, hdetL1, mul_one, lift4to6_det, blockDiag2,
      Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal,
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact mul_ne_zero (mul_ne_zero (permMat_det_ne_zero _) hdetP2)
      (mul_ne_zero hne (mul_ne_zero hne hne))
  refine ⟨G6, hdetG, ?_⟩
  apply skew6_injective
  rw [skew6_wedge2_6_mulVec, skew6_omega6_eq]
  have hmul1 := congrArg (skew6 ω i j • ·) heq1
  rw [smul_smul, mul_inv_cancel₀ hne, one_smul] at hmul1
  have hscale : skew6 ω i j • blockDiag2 J2 (blockDiag2 J2 J2) =
      blockDiag2 (Matrix.diagonal ![skew6 ω i j, 1])
        (blockDiag2 (Matrix.diagonal ![skew6 ω i j, 1]) (Matrix.diagonal ![skew6 ω i j, 1])) *
      blockDiag2 J2 (blockDiag2 J2 J2) *
      (blockDiag2 (Matrix.diagonal ![skew6 ω i j, 1])
        (blockDiag2 (Matrix.diagonal ![skew6 ω i j, 1]) (Matrix.diagonal ![skew6 ω i j, 1])))ᵀ := by
    have hJ : skew6 ω i j • J2 =
        Matrix.diagonal ![skew6 ω i j, 1] * J2 * (Matrix.diagonal ![skew6 ω i j, 1])ᵀ := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [J2]
    simp only [blockDiag2, reindex_transpose_self, reindex_smul_self, ← reindex_mul_self,
      Matrix.fromBlocks_transpose, Matrix.transpose_zero,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      ← hJ, Matrix.fromBlocks_smul, smul_zero]
  conv_rhs => rw [hmul1, hS1eq, ← lift4to6_conj_blockDiag2]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.mul_smul, hscale]
  simp only [G6, P2, Matrix.transpose_mul, Matrix.mul_assoc]

end SkewAndCharts

/-! ## Section 3: Universal chart lifting lemma and Stratum 1 (`rank ω = 2`, `≤ 69`) -/

section Stratum1

theorem krullDim_act90_chart_le {d : ℕ} (S : Set (Point 90)) (hS : S.Nonempty)
    (gH : ∀ {R : Type} [CommRing R], (Fin d → R) → Matrix (Fin 4) (Fin 4) R)
    (gV : ∀ {R : Type} [CommRing R], (Fin d → R) → Matrix (Fin 6) (Fin 6) R)
    (hgH : ∀ {R S' : Type} [CommRing R] [CommRing S'] (φ : R →+* S') t,
      (gH t).map φ = gH (φ ∘ t))
    (hgV : ∀ {R S' : Type} [CommRing R] [CommRing S'] (φ : R →+* S') t,
      (gV t).map φ = gV (φ ∘ t)) :
    krullDim 90 {x | ∃ x₀ ∈ S, ∃ t : Point d, x = act90 (gH t) (gV t) x₀} ≤ krullDim 90 S + d := by
  let f : Fin 90 → CCZ412KrullTools.Poly (90 + d) :=
    act90 (gH fun k => X (k.natAdd 90)) (gV fun k => X (k.natAdd 90)) (fun j => X (j.castAdd d))
  rw [← cylinder_dim hS d]
  apply le_trans _ (krullDim_poly_image_le (cylinder S d) f)
  apply krullDim_mono
  rintro x ⟨x₀, hx₀, t, rfl⟩
  refine ⟨Fin.append x₀ t, ⟨x₀, hx₀, t, rfl⟩, ?_⟩
  funext i
  change (aeval (Fin.append x₀ t)).toRingHom (f i) = _
  rw [act90_map, hgH, hgV]
  have h1 : (aeval (Fin.append x₀ t)).toRingHom ∘
      (fun k : Fin d => (X (k.natAdd 90) : CCZ412KrullTools.Poly (90 + d))) = t := by
    funext k; simp
  have h2 : (aeval (Fin.append x₀ t)).toRingHom ∘
      (fun j : Fin 90 => (X (j.castAdd d) : CCZ412KrullTools.Poly (90 + d))) = x₀ := by
    funext j; simp
  rw [h1, h2]

def z511GlobalHoleRank1VRank2Locus : Set (Point 90) :=
  {x ∈ z410ZeroSet | ∃ (h : Fin 4 → ℂ) (ω : Fin 15 → ℂ),
    h ≠ 0 ∧ (skew6 ω).rank = 2 ∧ z511FiberMatrix x *ᵥ kronVec h ω = 0}

private theorem kronVec_e0_omega2 :
    kronVec (Pi.single 0 1) omega2 = Pi.single 0 1 := by
  funext i
  simp only [kronVec, omega2, Pi.single_apply]
  by_cases hi : i = 0
  · subst hi; simp
  · have hne : (⟨i.val / 15, by omega⟩ : Fin 4) ≠ 0 ∨ (⟨i.val % 15, by omega⟩ : Fin 15) ≠ 0 := by
      by_contra hc; push Not at hc
      have h1 : i.val / 15 = 0 := congrArg Fin.val hc.1
      have h2 : i.val % 15 = 0 := congrArg Fin.val hc.2
      apply hi; ext; omega
    rcases hne with h1 | h2
    · simp [hi, h1]
    · simp [hi, h2]

private theorem zero_mem_z511HoleRank1VRank2Locus : (0 : Point 90) ∈ z511HoleRank1VRank2Locus := by
  refine ⟨?_, ?_⟩
  · have hz : z511FiberMatrix (0 : Point 90) = 0 := by
      ext i j; simp [fiber_entry_eq]
    rw [hz, Matrix.zero_mulVec]
  · intro r
    rw [pairIn4_eq_quad]
    simp [crossPf']

theorem z511_global_holeRank1_vRank2_krullDim_le :
    krullDim 90 z511GlobalHoleRank1VRank2Locus ≤ 69 := by
  let chart (ip : Fin 4 × Fin 15) : Set (Point 90) :=
    {x | ∃ x₀ ∈ z511HoleRank1VRank2Locus, ∃ t : Point 11,
      x = act90 (gHChart ip.1 fun k => t (k.castLE (by decide)))
                (gVChart2 ip.2 fun k => t ⟨3 + k.val, by omega⟩) x₀}
  apply krullDim_cover chart
  · rintro x ⟨hxZ, h, ω, hh, hrank, hker⟩
    obtain ⟨i₀, tH, cH, hcH, hH⟩ := gHChart_covers h hh
    obtain ⟨p, tV, cV, hcV, hV⟩ := skew6_rank2_chart_cover ω hrank
    let gH := gHChart i₀ tH
    let gV := gVChart2 p tV
    have hgH : gH.det ≠ 0 := gHChart_det_ne_zero i₀ tH
    have hgV : gV.det ≠ 0 := gVChart2_det_ne_zero p tV
    let x₀ := act90 gH⁻¹ gV⁻¹ x
    have hx₀_act : act90 gH gV x₀ = x := by
      rw [← act90_mul, Matrix.mul_nonsing_inv gH (isUnit_iff_ne_zero.mpr hgH),
        Matrix.mul_nonsing_inv gV (isUnit_iff_ne_zero.mpr hgV), act90_one]
    have hx₀_Z : x₀ ∈ z410ZeroSet := act90_mem_z410ZeroSet gH⁻¹ gV⁻¹ hxZ
    have hx₀_ker : z511FiberMatrix x₀ *ᵥ Pi.single 0 1 = 0 := by
      rw [← kronVec_e0_omega2, ← z511FiberMatrix_act90_ker_iff gH gV hgH hgV x₀ _, hx₀_act,
        act60Mat_mulVec_kronVec, hH, hV]
      have hsmul : kronVec (cH • h) (cV • ω) = (cH * cV) • kronVec h ω := by
        funext i; simp [kronVec]; ring
      rw [hsmul, Matrix.mulVec_smul, hker, smul_zero]
    let t : Point 11 := fun k =>
      if hk : k.val < 3 then tH ⟨k.val, hk⟩ else tV ⟨k.val - 3, by omega⟩
    have htH : (fun k : Fin 3 => t (k.castLE (by decide))) = tH := by
      funext k; simp [t, k.isLt]
    have htV : (fun k : Fin 8 => t ⟨3 + k.val, by omega⟩) = tV := by
      funext k; simp [t]
    exact ⟨(i₀, p), x₀, ⟨hx₀_ker, hx₀_Z⟩, t, by rw [htH, htV]; exact hx₀_act.symm⟩
  · intro ip
    have hle := krullDim_act90_chart_le (d := 11) z511HoleRank1VRank2Locus
      ⟨0, zero_mem_z511HoleRank1VRank2Locus⟩
      (fun {R} _ t => gHChart ip.1 fun k => t (k.castLE (by decide)))
      (fun {R} _ t => gVChart2 ip.2 fun k => t ⟨3 + k.val, by omega⟩)
      (fun φ t => by rw [gHChart_map]; rfl)
      (fun φ t => by rw [gVChart2_map]; rfl)
    exact hle.trans (by have := z511_holeRank1_vRank2_krullDim_le; omega)

end Stratum1

/-! ## Section 4: Stratum 2 (`rank ω = 4`, fiber `≤ 54`, global `≤ 70`) -/

section Stratum2

private def wedgeMat6 {R : Type*} [CommRing R] (ω : Fin 15 → R) : Matrix (Fin 15) (Fin 15) R :=
  .of fun u w => ∑ v : Fin 15, if vNumFin u v = w then (vSign u v : R) * ω v else 0

private theorem z511FiberMatrix_kron_e0_row (x : Point 90) (ω : Fin 15 → ℂ)
    (c : Fin 3) (u : Fin 15) :
    (z511FiberMatrix x *ᵥ kronVec (Pi.single 0 1) ω) (finProdFinEquiv (c.succ, u)) =
      (hSign c.succ 0 : ℂ) *
        (wedgeMat6 ω *ᵥ fun w => x (finProdFinEquiv ((⟨5 - c.val, by omega⟩ : Fin 6), w))) u := by
  have hnum_c : ∀ c : Fin 3, hNumFin c.succ 0 = ⟨5 - c.val, by omega⟩ := by decide +kernel
  simp only [Matrix.mulVec, dotProduct, wedgeMat6, of_apply]
  rw [← Equiv.sum_comp (finProdFinEquiv (m := 4) (n := 15)), Fintype.sum_prod_type]
  have hdiv : ∀ (a : Fin 4) (v : Fin 15),
      (finProdFinEquiv (m := 4) (n := 15) (a, v)).divNat (m := 4) (n := 15) = a := by
    intro a v; exact congrArg Prod.fst ((finProdFinEquiv (m := 4) (n := 15)).symm_apply_apply (a, v))
  have hmod : ∀ (a : Fin 4) (v : Fin 15),
      (finProdFinEquiv (m := 4) (n := 15) (a, v)).modNat (m := 4) (n := 15) = v := by
    intro a v; exact congrArg Prod.snd ((finProdFinEquiv (m := 4) (n := 15)).symm_apply_apply (a, v))
  rw [Finset.sum_eq_single (0 : Fin 4)]
  · simp_rw [fiber_entry_eq, hdiv, hmod, hnum_c, zsmul_eq_mul, Int.cast_mul]
    have hk (v : Fin 15) : kronVec (Pi.single 0 1) ω (finProdFinEquiv (m := 4) (n := 15) (0, v)) = ω v := by
      have h1 : (⟨(finProdFinEquiv (m := 4) (n := 15) (0, v)).val / 15, by omega⟩ : Fin 4) = 0 :=
        hdiv 0 v
      have h2 : (⟨(finProdFinEquiv (m := 4) (n := 15) (0, v)).val % 15, by omega⟩ : Fin 15) = v :=
        hmod 0 v
      simp [kronVec, h1, h2]
    simp_rw [hk, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.sum_eq_single (vNumFin u v)]
    · simp; ring
    · intro w _ hw; simp [hw.symm]
    · simp
  · intro a _ ha
    apply Finset.sum_eq_zero; intro v _
    have h1 : (⟨(finProdFinEquiv (m := 4) (n := 15) (a, v)).val / 15, by omega⟩ : Fin 4) = a :=
      hdiv a v
    simp [kronVec, h1, ha]
  · simp

private def w4Z : Matrix (Fin 15) (Fin 15) ℤ :=
  .of fun u w =>
    (if vNumFin u 0 = w then vSign u 0 else 0) +
    (if vNumFin u 9 = w then vSign u 9 else 0)

private theorem wedgeMat6_omega4 : wedgeMat6 omega4 = w4Z.map (Int.cast : ℤ → ℂ) := by
  ext u w
  simp only [wedgeMat6, w4Z, of_apply, Matrix.map_apply, Int.cast_add, Int.cast_ite, Int.cast_zero]
  rw [← Finset.sum_subset (s₁ := {0, 9}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair (by decide)]
    have h0 : omega4 0 = 1 := by simp [omega4]
    have h9 : omega4 9 = 1 := by simp [omega4]
    simp [h0, h9]
  · intro v _ hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    have hz : omega4 v = 0 := by simp [omega4, hv.1, hv.2]
    simp [hz]

private theorem ker_wedgeMat6_omega4 (vec : Fin 15 → ℂ) (h : wedgeMat6 omega4 *ᵥ vec = 0) :
    vec 3 = 0 ∧ vec 4 = 0 ∧ vec 7 = 0 ∧ vec 8 = 0 ∧
    vec 10 = 0 ∧ vec 11 = 0 ∧ vec 12 = 0 ∧ vec 13 = 0 ∧ vec 14 = 0 ∧
    vec 9 = -vec 0 := by
  have hrow (u : Fin 15) : (∑ w : Fin 15, (w4Z u w : ℂ) * vec w) = 0 := by
    have hu := congrFun h u
    simpa [wedgeMat6_omega4, Matrix.mulVec, dotProduct] using hu
  have h14 : (∀ w : Fin 15, w4Z 0 w = if w = 14 then 1 else 0) := by decide +kernel
  have h8 : (∀ w : Fin 15, w4Z 3 w = if w = 8 then -1 else 0) := by decide +kernel
  have h7 : (∀ w : Fin 15, w4Z 4 w = if w = 7 then 1 else 0) := by decide +kernel
  have h4 : (∀ w : Fin 15, w4Z 7 w = if w = 4 then 1 else 0) := by decide +kernel
  have h3 : (∀ w : Fin 15, w4Z 8 w = if w = 3 then -1 else 0) := by decide +kernel
  have h13 : (∀ w : Fin 15, w4Z 10 w = if w = 13 then -1 else 0) := by decide +kernel
  have h12 : (∀ w : Fin 15, w4Z 11 w = if w = 12 then 1 else 0) := by decide +kernel
  have h11 : (∀ w : Fin 15, w4Z 12 w = if w = 11 then 1 else 0) := by decide +kernel
  have h10 : (∀ w : Fin 15, w4Z 13 w = if w = 10 then -1 else 0) := by decide +kernel
  have h09 : (∀ w : Fin 15, w4Z 14 w = if w = 0 ∨ w = 9 then 1 else 0) := by decide +kernel
  have r0 := hrow 0; simp only [h14, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at r0
  have r3 := hrow 3; simp only [h8, Int.cast_ite, Int.cast_neg, Int.cast_one, Int.cast_zero,
    ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    neg_eq_zero] at r3
  have r4 := hrow 4; simp only [h7, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at r4
  have r7 := hrow 7; simp only [h4, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at r7
  have r8 := hrow 8; simp only [h3, Int.cast_ite, Int.cast_neg, Int.cast_one, Int.cast_zero,
    ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    neg_eq_zero] at r8
  have r10 := hrow 10; simp only [h13, Int.cast_ite, Int.cast_neg, Int.cast_one, Int.cast_zero,
    ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    neg_eq_zero] at r10
  have r11 := hrow 11; simp only [h12, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at r11
  have r12 := hrow 12; simp only [h11, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at r12
  have r13 := hrow 13; simp only [h10, Int.cast_ite, Int.cast_neg, Int.cast_one, Int.cast_zero,
    ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    neg_eq_zero] at r13
  have r14 := hrow 14
  simp only [h09, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul] at r14
  have hsum14 : (∑ w : Fin 15, if w = 0 ∨ w = 9 then vec w else 0) = vec 0 + vec 9 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hs : (Finset.univ.filter fun w : Fin 15 => w = 0 ∨ w = 9) = {0, 9} := by
      ext w; simp
    rw [hs, Finset.sum_pair (by decide)]
  rw [hsum14] at r14
  exact ⟨r8, r7, r4, r3, r13, r12, r11, r10, r0, eq_neg_of_add_eq_zero_right r14⟩

private def expandW4 {R : Type*} [CommRing R] (w : Fin 5 → R) (j : Fin 15) : R :=
  match j.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 5 => w 3
  | 6 => w 4
  | 9 => -w 0
  | _ => 0

private theorem expandW4_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (w : Fin 5 → R) (j : Fin 15) :
    φ (expandW4 w j) = expandW4 (φ ∘ w) j := by
  simp only [expandW4]
  split <;> simp

private def embed4PointAux {R : Type*} [CommRing R] (w : Fin 15 → R) (u : Fin 45 → R)
    (p1 : Fin 6) (p2 : Fin 15) : R :=
  if h : p1.val < 3 then
    u (finProdFinEquiv (⟨p1.val, h⟩, p2))
  else
    let c : Fin 3 := ⟨5 - p1.val, by omega⟩
    expandW4 (fun k : Fin 5 => w (finProdFinEquiv (c, k))) p2

private def embed4Point {R : Type*} [CommRing R] (w : Fin 15 → R) (u : Fin 45 → R) : Fin 90 → R :=
  fun i =>
    let p := (finProdFinEquiv (m := 6) (n := 15)).symm i
    embed4PointAux w u p.1 p.2

private theorem embed4Point_apply {R : Type*} [CommRing R] (w : Fin 15 → R) (u : Fin 45 → R)
    (p1 : Fin 6) (p2 : Fin 15) :
    embed4Point w u (finProdFinEquiv (m := 6) (n := 15) (p1, p2)) = embed4PointAux w u p1 p2 := by
  simp only [embed4Point, Equiv.symm_apply_apply]

private theorem embed4Point_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (w : Fin 15 → R) (u : Fin 45 → R) (i : Fin 90) :
    φ (embed4Point w u i) = embed4Point (φ ∘ w) (φ ∘ u) i := by
  simp only [embed4Point, embed4PointAux, Function.comp_apply]
  split_ifs with h
  · rfl
  · exact expandW4_map φ _ _

private def qSign (r : Fin 15) (pu pv : Fin 15) : ℤ :=
  (if pu = pairIn4 r 0 ∧ pv = pairIn4 r 5 then 1 else 0) +
  (if pu = pairIn4 r 5 ∧ pv = pairIn4 r 0 then 1 else 0) -
  (if pu = pairIn4 r 1 ∧ pv = pairIn4 r 4 then 1 else 0) -
  (if pu = pairIn4 r 4 ∧ pv = pairIn4 r 1 then 1 else 0) +
  (if pu = pairIn4 r 2 ∧ pv = pairIn4 r 3 then 1 else 0) +
  (if pu = pairIn4 r 3 ∧ pv = pairIn4 r 2 then 1 else 0)

private def m4BlockCoeff (r : Fin 15) (pu : Fin 15) (k : Fin 5) : ℤ :=
  match k.val with
  | 0 => qSign r pu 0 - qSign r pu 9
  | 1 => qSign r pu 1
  | 2 => qSign r pu 2
  | 3 => qSign r pu 5
  | _ => qSign r pu 6

private def m4Coeff (r : Fin 15) (col : Fin 45) (m : Fin 15) : ℤ :=
  let a := (finProdFinEquiv (m := 3) (n := 15)).symm col |>.1
  let pu := (finProdFinEquiv (m := 3) (n := 15)).symm col |>.2
  let c := (finProdFinEquiv (m := 3) (n := 5)).symm m |>.1
  let k := (finProdFinEquiv (m := 3) (n := 5)).symm m |>.2
  if a ≠ c then 0 else (if a = 1 then -1 else 1) * m4BlockCoeff r pu k

private def m4Mat (w : Point 15) : Matrix (Fin 15) (Fin 45) ℂ :=
  .of fun r col => ∑ m : Fin 15, (m4Coeff r col m : ℂ) * w m

private theorem z410Quadric_embed4Point (w : Point 15) (u : Point 45) (r : Fin 15) :
    z410Quadric (embed4Point w u) r = (m4Mat w *ᵥ u) r := by
  have hu (a : Fin 3) (v : Fin 15) :
      embed4Point w u (finProdFinEquiv (m := 6) (n := 15) ((⟨a.val, by omega⟩ : Fin 6), v)) =
        u (finProdFinEquiv (a, v)) := by
    rw [embed4Point_apply]
    simp [embed4PointAux, a.isLt]
  have hv (a : Fin 3) (v : Fin 15) :
      embed4Point w u (finProdFinEquiv (m := 6) (n := 15) ((⟨5 - a.val, by omega⟩ : Fin 6), v)) =
      expandW4 (fun k : Fin 5 => w (finProdFinEquiv (a, k))) v := by
    have hnot : ¬(5 - a.val < 3) := by omega
    have hsub : (⟨5 - (5 - a.val), by omega⟩ : Fin 3) = a := by ext; dsimp; omega
    rw [embed4Point_apply]
    simp [embed4PointAux, hnot, hsub]
  have hblock (a : Fin 3) :
      wedge22 (fun v => u (finProdFinEquiv (a, v)))
              (expandW4 fun k : Fin 5 => w (finProdFinEquiv (a, k))) r =
      ∑ pu : Fin 15, ∑ k : Fin 5,
        (m4BlockCoeff r pu k : ℂ) * w (finProdFinEquiv (a, k)) * u (finProdFinEquiv (a, pu)) := by
    have hwedge_q (α β : Fin 15 → ℂ) :
        wedge22 α β r = ∑ pu : Fin 15, ∑ pv : Fin 15, (qSign r pu pv : ℂ) * α pu * β pv := by
      simp only [qSign, Int.cast_add, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero,
        add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hterm (x y : Fin 15) :
          (∑ pu : Fin 15, ∑ pv : Fin 15,
            (if pu = x ∧ pv = y then (1 : ℂ) else 0) * α pu * β pv) = α x * β y := by
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single y]
          · simp
          · intro pv _ hpv; simp [hpv]
          · simp
        · intro pu _ hpu; apply Finset.sum_eq_zero; intro pv _; simp [hpu]
        · simp
      simp only [hterm, wedge22]
      ring
    rw [hwedge_q]
    apply Finset.sum_congr rfl; intro pu _
    have hsum15 (f : Fin 15 → ℂ)
        (hf : ∀ i : Fin 15, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 5 → i ≠ 6 → i ≠ 9 → f i = 0) :
        ∑ i : Fin 15, f i = f 0 + f 1 + f 2 + f 5 + f 6 + f 9 := by
      rw [← Finset.sum_subset (s₁ := {0, 1, 2, 5, 6, 9}) (Finset.subset_univ _)]
      · simp [Finset.sum_insert, Finset.sum_singleton]; ring
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        exact hf i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2
    rw [hsum15]
    · rw [Fin.sum_univ_five]
      let g5 : Fin 5 → ℂ := fun k => w (finProdFinEquiv (m := 3) (n := 5) (a, k))
      have h0 : expandW4 g5 0 = g5 0 := rfl
      have h1 : expandW4 g5 1 = g5 1 := rfl
      have h2 : expandW4 g5 2 = g5 2 := rfl
      have h5 : expandW4 g5 5 = g5 3 := rfl
      have h6 : expandW4 g5 6 = g5 4 := rfl
      have h9 : expandW4 g5 9 = -g5 0 := rfl
      have c0 : m4BlockCoeff r pu 0 = qSign r pu 0 - qSign r pu 9 := rfl
      have c1 : m4BlockCoeff r pu 1 = qSign r pu 1 := rfl
      have c2 : m4BlockCoeff r pu 2 = qSign r pu 2 := rfl
      have c3 : m4BlockCoeff r pu 3 = qSign r pu 5 := rfl
      have c4 : m4BlockCoeff r pu 4 = qSign r pu 6 := rfl
      change (qSign r pu 0 : ℂ) * u (finProdFinEquiv (a, pu)) * expandW4 g5 0 +
             (qSign r pu 1 : ℂ) * u (finProdFinEquiv (a, pu)) * expandW4 g5 1 +
             (qSign r pu 2 : ℂ) * u (finProdFinEquiv (a, pu)) * expandW4 g5 2 +
             (qSign r pu 5 : ℂ) * u (finProdFinEquiv (a, pu)) * expandW4 g5 5 +
             (qSign r pu 6 : ℂ) * u (finProdFinEquiv (a, pu)) * expandW4 g5 6 +
             (qSign r pu 9 : ℂ) * u (finProdFinEquiv (a, pu)) * expandW4 g5 9 =
             (m4BlockCoeff r pu 0 : ℂ) * g5 0 * u (finProdFinEquiv (a, pu)) +
             (m4BlockCoeff r pu 1 : ℂ) * g5 1 * u (finProdFinEquiv (a, pu)) +
             (m4BlockCoeff r pu 2 : ℂ) * g5 2 * u (finProdFinEquiv (a, pu)) +
             (m4BlockCoeff r pu 3 : ℂ) * g5 3 * u (finProdFinEquiv (a, pu)) +
             (m4BlockCoeff r pu 4 : ℂ) * g5 4 * u (finProdFinEquiv (a, pu))
      rw [h0, h1, h2, h5, h6, h9, c0, c1, c2, c3, c4]
      push_cast
      ring
    · intro i h0 h1 h2 h5 h6 h9
      have hexp : expandW4 (fun k : Fin 5 => w (finProdFinEquiv (a, k))) i = 0 := by
        simp only [expandW4]
        split
        · exact absurd (Fin.ext ‹_›) h0
        · exact absurd (Fin.ext ‹_›) h1
        · exact absurd (Fin.ext ‹_›) h2
        · exact absurd (Fin.ext ‹_›) h5
        · exact absurd (Fin.ext ‹_›) h6
        · exact absurd (Fin.ext ‹_›) h9
        · rfl
      rw [hexp, mul_zero]
  rw [z410Quadric_eq_wedge22]
  have e0 (v : Fin 15) : embed4Point w u (finProdFinEquiv (m := 6) (n := 15) (0, v)) =
      u (finProdFinEquiv (m := 3) (n := 15) (0, v)) := hu 0 v
  have e1 (v : Fin 15) : embed4Point w u (finProdFinEquiv (m := 6) (n := 15) (1, v)) =
      u (finProdFinEquiv (m := 3) (n := 15) (1, v)) := hu 1 v
  have e2 (v : Fin 15) : embed4Point w u (finProdFinEquiv (m := 6) (n := 15) (2, v)) =
      u (finProdFinEquiv (m := 3) (n := 15) (2, v)) := hu 2 v
  have f0 (v : Fin 15) : embed4Point w u (finProdFinEquiv (m := 6) (n := 15) (5, v)) =
      expandW4 (fun k : Fin 5 => w (finProdFinEquiv (m := 3) (n := 5) (0, k))) v := hv 0 v
  have f1 (v : Fin 15) : embed4Point w u (finProdFinEquiv (m := 6) (n := 15) (4, v)) =
      expandW4 (fun k : Fin 5 => w (finProdFinEquiv (m := 3) (n := 5) (1, k))) v := hv 1 v
  have f2 (v : Fin 15) : embed4Point w u (finProdFinEquiv (m := 6) (n := 15) (3, v)) =
      expandW4 (fun k : Fin 5 => w (finProdFinEquiv (m := 3) (n := 5) (2, k))) v := hv 2 v
  simp_rw [e0, e1, e2, f0, f1, f2, hblock]
  have hm4_rhs : (m4Mat w *ᵥ u) r =
      ∑ a : Fin 3, ∑ pu : Fin 15,
        (∑ c : Fin 3, ∑ k : Fin 5,
          (if a ≠ c then (0 : ℂ) else (if a = 1 then -1 else 1) * (m4BlockCoeff r pu k : ℂ)) *
          w (finProdFinEquiv (m := 3) (n := 5) (c, k))) *
        u (finProdFinEquiv (m := 3) (n := 15) (a, pu)) := by
    simp only [Matrix.mulVec, dotProduct, m4Mat, of_apply]
    rw [← Equiv.sum_comp (finProdFinEquiv (m := 3) (n := 15)), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro pu _
    congr 1
    rw [← Equiv.sum_comp (finProdFinEquiv (m := 3) (n := 5)), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro k _
    simp only [m4Coeff, Equiv.symm_apply_apply]
    split_ifs <;> simp
  rw [hm4_rhs, Fin.sum_univ_three, sub_eq_add_neg]
  congr 1
  · congr 1
    · apply Finset.sum_congr rfl; intro pu _
      rw [Fin.sum_univ_three]
      simp [Finset.sum_mul]
    · rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro pu _
      rw [Fin.sum_univ_three]
      simp only [ne_eq, Fin.reduceEq, not_false_eq_true, ↓reduceIte, not_true_eq_false,
        zero_mul, Finset.sum_const_zero, zero_add, add_zero, Finset.sum_mul,
        ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
  · apply Finset.sum_congr rfl; intro pu _
    rw [Fin.sum_univ_three]
    simp [Finset.sum_mul]

private def m4Row (k : Fin 5) (i : Fin 6) : Fin 15 :=
  match k.val, i.val with
  | 0, 0 => 5 | 0, 1 => 1 | 0, 2 => 3 | 0, 3 => 2 | 0, 4 => 4 | 0, _ => 0
  | 1, 0 => 8 | 1, 1 => 1 | 1, 2 => 6 | 1, 3 => 2 | 1, 4 => 7 | 1, _ => 0
  | 2, 0 => 9 | 2, 1 => 3 | 2, 2 => 6 | 2, 3 => 4 | 2, 4 => 7 | 2, _ => 0
  | 3, 0 => 12 | 3, 1 => 1 | 3, 2 => 10 | 3, 3 => 2 | 3, 4 => 11 | 3, _ => 0
  | _, 0 => 13 | _, 1 => 3 | _, 2 => 10 | _, 3 => 4 | _, 4 => 11 | _, _ => 0

private def m4Col (k : Fin 5) (j : Fin 6) : Fin 15 :=
  match k.val, j.val with
  | 0, 0 => 14 | 0, 1 => 10 | 0, 2 => 12 | 0, 3 => 11 | 0, 4 => 13 | 0, _ => 9
  | 1, 0 => 14 | 1, 1 => 7 | 1, 2 => 12 | 1, 3 => 8 | 1, 4 => 13 | 1, _ => 6
  | 2, 0 => 14 | 2, 1 => 7 | 2, 2 => 10 | 2, 3 => 8 | 2, 4 => 11 | 2, _ => 5
  | 3, 0 => 14 | 3, 1 => 3 | 3, 2 => 12 | 3, 3 => 4 | 3, 4 => 13 | 3, _ => 2
  | _, 0 => 14 | _, 1 => 3 | _, 2 => 10 | _, 3 => 4 | _, 4 => 11 | _, _ => 1

private theorem m4_block_minor_cert :
    ∀ (k k' : Fin 5) (i j : Fin 6),
      (m4BlockCoeff (m4Row k i) (m4Col k j) k').natAbs =
        if i = j ∧ k' = k then 1 else 0 := by
  decide +kernel

private theorem m4_diagonal_minor_cert
    (a : Fin 3) (k : Fin 5) (m : Fin 15) (i j : Fin 6) :
    (m4Coeff (m4Row k i) (finProdFinEquiv (a, m4Col k j)) m).natAbs =
      if i = j ∧ m = finProdFinEquiv (a, k) then 1 else 0 := by
  let c := (finProdFinEquiv (m := 3) (n := 5)).symm m |>.1
  let k' := (finProdFinEquiv (m := 3) (n := 5)).symm m |>.2
  have hm : m = finProdFinEquiv (c, k') := ((finProdFinEquiv (m := 3) (n := 5)).apply_symm_apply m).symm
  simp only [m4Coeff, Equiv.symm_apply_apply]
  change (if a ≠ c then (0 : ℤ) else (if a = 1 then -1 else 1) * m4BlockCoeff (m4Row k i) (m4Col k j) k').natAbs = _
  by_cases hac : a = c
  · have hmeq : (m = finProdFinEquiv (c, k)) ↔ k' = k := by
      rw [hm, Equiv.apply_eq_iff_eq, Prod.mk.injEq, eq_self, true_and]
    simp only [hac, ne_eq, not_true_eq_false, ↓reduceIte, Int.natAbs_mul, hmeq]
    have hs : (if c = (1 : Fin 3) then (-1 : ℤ) else 1).natAbs = 1 := by split_ifs <;> rfl
    rw [hs, one_mul]
    exact m4_block_minor_cert k k' i j
  · have hne : m ≠ finProdFinEquiv (a, k) := by
      rw [hm]; intro h; exact hac (congrArg Prod.fst ((finProdFinEquiv (m := 3) (n := 5)).injective h)).symm
    simp [hac, hne]

theorem m4Mat_rank_ge_six (w : Point 15) (hw : w ≠ 0) : 6 ≤ (m4Mat w).rank := by
  have hex : ∃ m : Fin 15, w m ≠ 0 := by
    by_contra hc; push Not at hc; exact hw (funext hc)
  obtain ⟨m, hm⟩ := hex
  let a := (finProdFinEquiv (m := 3) (n := 5)).symm m |>.1
  let k := (finProdFinEquiv (m := 3) (n := 5)).symm m |>.2
  have hm_eq : finProdFinEquiv (a, k) = m := (finProdFinEquiv (m := 3) (n := 5)).apply_symm_apply m
  let rSel : Fin 6 → Fin 15 := m4Row k
  let cSel : Fin 6 → Fin 45 := fun j => finProdFinEquiv (a, m4Col k j)
  let d : Fin 6 → ℂ := fun i => (m4Coeff (rSel i) (cSel i) m : ℂ) * w m
  have hd_ne (i : Fin 6) : d i ≠ 0 := by
    have hcert := m4_diagonal_minor_cert a k m i i
    rw [hm_eq, ite_eq_left ⟨rfl, rfl⟩] at hcert
    change (m4Coeff (rSel i) (cSel i) m).natAbs = 1 at hcert
    have hc : m4Coeff (rSel i) (cSel i) m = 1 ∨ m4Coeff (rSel i) (cSel i) m = -1 := by omega
    rcases hc with h | h <;> simp [d, h, hm]
  have hsub : (m4Mat w).submatrix rSel cSel = Matrix.diagonal d := by
    ext i j
    simp only [Matrix.submatrix_apply, m4Mat, of_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single m]
    · split_ifs with hij
      · subst hij; rfl
      · have hcert := m4_diagonal_minor_cert a k m i j
        rw [hm_eq, ite_eq_right (by simp [hij])] at hcert
        have hz : m4Coeff (rSel i) (cSel j) m = 0 := Int.natAbs_eq_zero.mp hcert
        simp [rSel, cSel, hz]
    · intro m' _ hm'
      have hcert := m4_diagonal_minor_cert a k m' i j
      rw [hm_eq, ite_eq_right (by simp [hm'])] at hcert
      have hz : m4Coeff (rSel i) (cSel j) m' = 0 := Int.natAbs_eq_zero.mp hcert
      simp [rSel, cSel, hz]
    · simp
  have hdet : ((m4Mat w).submatrix rSel cSel).det ≠ 0 := by
    rw [hsub, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd_ne i
  have hle := Matrix.rank_submatrix_le (m4Mat w) rSel cSel
  rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hle
  exact hle

def z511HoleRank1VRank4Locus : Set (Point 90) :=
  {x ∈ z410ZeroSet | z511FiberMatrix x *ᵥ kronVec (Pi.single 0 1) omega4 = 0}

private theorem zero_mem_z511HoleRank1VRank4Locus : (0 : Point 90) ∈ z511HoleRank1VRank4Locus := by
  refine ⟨fun r => by rw [pairIn4_eq_quad]; simp [crossPf'], ?_⟩
  have hz : z511FiberMatrix (0 : Point 90) = 0 := by ext i j; simp [fiber_entry_eq]
  rw [hz, Matrix.zero_mulVec]

theorem z511_holeRank1_vRank4_krullDim_le : krullDim 90 z511HoleRank1VRank4Locus ≤ 54 := by
  have hmem_embed (x : Point 90) (hx : x ∈ z511HoleRank1VRank4Locus) :
      ∃ (w : Point 15) (u : Point 45), m4Mat w *ᵥ u = 0 ∧ embed4Point w u = x := by
    have hv_ker (c : Fin 3) :
        wedgeMat6 omega4 *ᵥ (fun w => x (finProdFinEquiv ((⟨5 - c.val, by omega⟩ : Fin 6), w))) = 0 := by
      funext u
      have h0 := congrFun hx.2 (finProdFinEquiv (c.succ, u))
      rw [z511FiberMatrix_kron_e0_row] at h0
      have hs : (hSign c.succ 0 : ℂ) ≠ 0 := by
        have hnz : ∀ c : Fin 3, hSign c.succ 0 ≠ 0 := by decide +kernel
        exact Int.cast_ne_zero.mpr (hnz c)
      exact (mul_eq_zero.mp h0).resolve_left hs
    let u : Point 45 := fun j =>
      let p := (finProdFinEquiv (m := 3) (n := 15)).symm j
      x (finProdFinEquiv ((⟨p.1.val, by omega⟩ : Fin 6), p.2))
    let pick5 : Fin 5 → Fin 15 := ![0, 1, 2, 5, 6]
    let w : Point 15 := fun m =>
      let p := (finProdFinEquiv (m := 3) (n := 5)).symm m
      x (finProdFinEquiv ((⟨5 - p.1.val, by omega⟩ : Fin 6), pick5 p.2))
    have heq : embed4Point w u = x := by
      funext i
      rw [← (finProdFinEquiv (m := 6) (n := 15)).apply_symm_apply i]
      generalize (finProdFinEquiv (m := 6) (n := 15)).symm i = p
      rcases p with ⟨p1, p2⟩
      rw [embed4Point_apply]
      simp only [embed4PointAux]
      split_ifs with hlt
      · simp [u]
      · let c : Fin 3 := ⟨5 - p1.val, by omega⟩
        have h5 : (⟨5 - c.val, by omega⟩ : Fin 6) = p1 := by ext; dsimp [c]; omega
        have hspec := ker_wedgeMat6_omega4 _ (hv_ker c)
        rw [h5] at hspec
        fin_cases p2 <;>
          simp [expandW4, w, pick5, c, h5, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1,
            hspec.2.2.2.2.1, hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.1,
            hspec.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2]
    refine ⟨w, u, ?_, heq⟩
    funext r
    rw [← z410Quadric_embed4Point, heq]
    exact hx.1 r
  let S0 : Set (Point 90) := {x | ∃ u : Point 45, embed4Point 0 u = x}
  let S1 : Set (Point 90) :=
    {x | ∃ (w : Point 15) (u : Point 45), w ≠ 0 ∧ m4Mat w *ᵥ u = 0 ∧ embed4Point w u = x}
  have hsub : z511HoleRank1VRank4Locus ⊆ S0 ∪ S1 := by
    intro x hx
    obtain ⟨w, u, hker, heq⟩ := hmem_embed x hx
    by_cases hw : w = 0
    · exact Or.inl ⟨u, hw ▸ heq⟩
    · exact Or.inr ⟨w, u, hw, hker, heq⟩
  have hS0 : krullDim 90 S0 ≤ 54 := by
    let f0 : Fin 90 → CCZ412KrullTools.Poly 45 := embed4Point 0 X
    have himg : S0 ⊆ polyMap f0 '' Set.univ := by
      rintro x ⟨u, rfl⟩
      refine ⟨u, Set.mem_univ _, ?_⟩
      funext i
      change (aeval u).toRingHom (f0 i) = _
      rw [embed4Point_map]
      have h0 : (aeval u).toRingHom ∘ (0 : Fin 15 → CCZ412KrullTools.Poly 45) = 0 := by funext k; simp
      have hX : (aeval u).toRingHom ∘ (X : Fin 45 → CCZ412KrullTools.Poly 45) = u := by funext k; simp
      rw [h0, hX]
    exact ((krullDim_mono 90 himg).trans (krullDim_poly_image_le Set.univ f0)).trans
      ((krullDim_le_ambient 45 Set.univ).trans (by decide))
  have hS1 : krullDim 90 S1 ≤ 54 := by
    have hp (r : Fin 15) (col : Fin 45) :
        ∃ p : CCZ412KrullTools.Poly 15, ∀ w : Point 15, eval w p = m4Mat w r col := by
      refine ⟨∑ m : Fin 15, C (m4Coeff r col m : ℂ) * X m, fun w => ?_⟩
      simp [m4Mat]
    have hfib : krullDim (15 + 45) (linearFiber {w : Point 15 | w ≠ 0} m4Mat) ≤ 54 := by
      have hle := linear_fiber_krullDim_le (d := 39) {w : Point 15 | w ≠ 0} m4Mat hp (by decide)
        (fun w hw => by have := m4Mat_rank_ge_six w hw; omega)
      exact hle.trans (by have := krullDim_le_ambient 15 {w : Point 15 | w ≠ 0}; omega)
    let f1 : Fin 90 → CCZ412KrullTools.Poly (15 + 45) :=
      embed4Point (fun k => X (k.castAdd 45)) (fun j => X (j.natAdd 15))
    have himg : S1 ⊆ polyMap f1 '' linearFiber {w : Point 15 | w ≠ 0} m4Mat := by
      rintro x ⟨w, u, hw, hker, rfl⟩
      refine ⟨Fin.append w u, ⟨w, hw, u, hker, rfl⟩, ?_⟩
      funext i
      change (aeval (Fin.append w u)).toRingHom (f1 i) = _
      rw [embed4Point_map]
      have h1 : (aeval (Fin.append w u)).toRingHom ∘
          (fun k : Fin 15 => (X (k.castAdd 45) : CCZ412KrullTools.Poly (15 + 45))) = w := by
        funext k; simp
      have h2 : (aeval (Fin.append w u)).toRingHom ∘
          (fun j : Fin 45 => (X (j.natAdd 15) : CCZ412KrullTools.Poly (15 + 45))) = u := by
        funext j; simp
      rw [h1, h2]
    exact ((krullDim_mono 90 himg).trans (krullDim_poly_image_le _ f1)).trans hfib
  exact (krullDim_mono 90 hsub).trans (krullDim_union_le hS0 hS1)

def z511GlobalHoleRank1VRank4Locus : Set (Point 90) :=
  {x ∈ z410ZeroSet | ∃ (h : Fin 4 → ℂ) (ω : Fin 15 → ℂ),
    h ≠ 0 ∧ (skew6 ω).rank = 4 ∧ z511FiberMatrix x *ᵥ kronVec h ω = 0}

theorem z511_global_holeRank1_vRank4_krullDim_le :
    krullDim 90 z511GlobalHoleRank1VRank4Locus ≤ 70 := by
  let chart (ipq : Fin 4 × Fin 15 × Fin 6) : Set (Point 90) :=
    {x | ∃ x₀ ∈ z511HoleRank1VRank4Locus, ∃ t : Point 16,
      x = act90 (gHChart ipq.1 fun k => t (k.castLE (by decide)))
                (gVChart4 ipq.2.1 ipq.2.2 fun k => t ⟨3 + k.val, by omega⟩) x₀}
  apply krullDim_cover chart
  · rintro x ⟨hxZ, h, ω, hh, hrank, hker⟩
    obtain ⟨i₀, tH, cH, hcH, hH⟩ := gHChart_covers h hh
    obtain ⟨p, q, tV, cV, hcV, hgV, hV⟩ := skew6_rank4_chart_cover ω hrank
    let gH := gHChart i₀ tH
    let gV := gVChart4 p q tV
    have hgH : gH.det ≠ 0 := gHChart_det_ne_zero i₀ tH
    let x₀ := act90 gH⁻¹ gV⁻¹ x
    have hx₀_act : act90 gH gV x₀ = x := by
      rw [← act90_mul, Matrix.mul_nonsing_inv gH (isUnit_iff_ne_zero.mpr hgH),
        Matrix.mul_nonsing_inv gV (isUnit_iff_ne_zero.mpr hgV), act90_one]
    have hx₀_Z : x₀ ∈ z410ZeroSet := act90_mem_z410ZeroSet gH⁻¹ gV⁻¹ hxZ
    have hx₀_ker : z511FiberMatrix x₀ *ᵥ kronVec (Pi.single 0 1) omega4 = 0 := by
      rw [← z511FiberMatrix_act90_ker_iff gH gV hgH hgV x₀ _, hx₀_act,
        act60Mat_mulVec_kronVec, hH, hV]
      have hsmul : kronVec (cH • h) (cV • ω) = (cH * cV) • kronVec h ω := by
        funext i; simp [kronVec]; ring
      rw [hsmul, Matrix.mulVec_smul, hker, smul_zero]
    let t : Point 16 := fun k =>
      if hk : k.val < 3 then tH ⟨k.val, hk⟩ else tV ⟨k.val - 3, by omega⟩
    have htH : (fun k : Fin 3 => t (k.castLE (by decide))) = tH := by
      funext k; simp [t, k.isLt]
    have htV : (fun k : Fin 13 => t ⟨3 + k.val, by omega⟩) = tV := by
      funext k; simp [t]
    exact ⟨(i₀, p, q), x₀, ⟨hx₀_Z, hx₀_ker⟩, t, by rw [htH, htV]; exact hx₀_act.symm⟩
  · intro ipq
    have hle := krullDim_act90_chart_le (d := 16) z511HoleRank1VRank4Locus
      ⟨0, zero_mem_z511HoleRank1VRank4Locus⟩
      (fun {R} _ t => gHChart ipq.1 fun k => t (k.castLE (by decide)))
      (fun {R} _ t => gVChart4 ipq.2.1 ipq.2.2 fun k => t ⟨3 + k.val, by omega⟩)
      (fun φ t => by rw [gHChart_map]; rfl)
      (fun φ t => by rw [gVChart4_map]; rfl)
    exact hle.trans (by have := z511_holeRank1_vRank4_krullDim_le; omega)

end Stratum2

/-! ## Section 5: Stratum 3 (`rank ω = 6`, hole-star reduction, `≤ 48`) -/

section Stratum3

private def w6Z_fn (u w : Fin 15) : ℤ :=
  (if vNumFin u 0 = w then vSign u 0 else 0) +
  (if vNumFin u 9 = w then vSign u 9 else 0) +
  (if vNumFin u 14 = w then vSign u 14 else 0)

private def w6Z_lit_fn (i j : Fin 15) : ℤ :=
  match i.val, j.val with
  | 0, 9 | 0, 14 => 1
  | 1, 6 => -1 | 2, 5 => 1 | 3, 8 => -1 | 4, 7 => 1
  | 5, 2 => 1 | 6, 1 => -1 | 7, 4 => 1 | 8, 3 => -1
  | 9, 0 | 9, 14 => 1
  | 10, 13 => -1 | 11, 12 => 1 | 12, 11 => 1 | 13, 10 => -1
  | 14, 0 | 14, 9 => 1
  | _, _ => 0

private def w6Z : Matrix (Fin 15) (Fin 15) ℤ := .of w6Z_fn

private def w6Z_lit : Matrix (Fin 15) (Fin 15) ℤ := .of w6Z_lit_fn

private def b6Z : Matrix (Fin 15) (Fin 15) ℤ :=
  .of fun i j =>
    match i.val, j.val with
    | 0, 0 => -1 | 0, 9 | 0, 14 => 1
    | 1, 6 => -2 | 2, 5 => 2 | 3, 8 => -2 | 4, 7 => 2
    | 5, 2 => 2 | 6, 1 => -2 | 7, 4 => 2 | 8, 3 => -2
    | 9, 0 | 9, 14 => 1 | 9, 9 => -1
    | 10, 13 => -2 | 11, 12 => 2 | 12, 11 => 2 | 13, 10 => -2
    | 14, 0 | 14, 9 => 1 | 14, 14 => -1
    | _, _ => 0

private theorem w6Z_eq_lit : w6Z = w6Z_lit := by
  have h : ∀ u w : Fin 15, w6Z_fn u w = w6Z_lit_fn u w := by decide +kernel
  exact Matrix.ext h

private theorem b6Z_mul_w6Z : b6Z * w6Z = (2 : ℤ) • 1 := by
  rw [w6Z_eq_lit]
  have h : ∀ i j : Fin 15, (b6Z * w6Z_lit) i j = if i = j then 2 else 0 := by decide +kernel
  ext i j
  rw [h i j]
  simp [Matrix.one_apply]

private theorem wedgeMat6_omega6 : wedgeMat6 omega6 = w6Z.map (Int.cast : ℤ → ℂ) := by
  ext u w
  simp only [wedgeMat6, w6Z, w6Z_fn, of_apply, Matrix.map_apply, Int.cast_add, Int.cast_ite,
    Int.cast_zero]
  rw [← Finset.sum_subset (s₁ := {0, 9, 14}) (Finset.subset_univ _)]
  · simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
      not_false_eq_true, Finset.sum_singleton]
    have h0 : omega6 0 = 1 := by simp [omega6]
    have h9 : omega6 9 = 1 := by simp [omega6]
    have h14 : omega6 14 = 1 := by simp [omega6]
    simp [h0, h9, h14]; ring
  · intro v _ hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    have hz : omega6 v = 0 := by simp [omega6, hv.1, hv.2.1, hv.2.2]
    simp [hz]

private theorem ker_wedgeMat6_omega6 (vec : Fin 15 → ℂ) (h : wedgeMat6 omega6 *ᵥ vec = 0) :
    vec = 0 := by
  have hmul : (b6Z.map (Int.cast : ℤ → ℂ)) * (w6Z.map (Int.cast : ℤ → ℂ)) = (2 : ℂ) • 1 := by
    change (Int.castRingHom ℂ).mapMatrix b6Z * (Int.castRingHom ℂ).mapMatrix w6Z = _
    rw [← map_mul, b6Z_mul_w6Z]
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Int.cast_ite, Int.cast_ofNat, Int.cast_zero,
      eq_intCast]
  rw [wedgeMat6_omega6] at h
  have h2 := congrArg (b6Z.map (Int.cast : ℤ → ℂ) *ᵥ ·) h
  rw [Matrix.mulVec_mulVec, hmul, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private def holeStar0 : Set (Point 90) :=
  {x | ∀ (h : Fin 6) (v : Fin 15), 3 ≤ h.val → x (finProdFinEquiv (h, v)) = 0}

private theorem act90_V_preserves_holeStar0 (gV : Matrix (Fin 6) (Fin 6) ℂ)
    {x : Point 90} (hx : x ∈ holeStar0) : act90 1 gV x ∈ holeStar0 := by
  intro h v hh
  simp only [act90, Equiv.symm_apply_apply, wedge2_4_one, Matrix.one_apply]
  rw [Finset.sum_eq_single h]
  · apply Finset.sum_eq_zero; intro v' _
    rw [hx h v' hh, mul_zero]
  · intro h' _ hh'; apply Finset.sum_eq_zero; intro v' _; simp [hh'.symm]
  · simp

private theorem holeStar0_krullDim_le : krullDim 90 holeStar0 ≤ 45 := by
  let f : Fin 90 → CCZ412KrullTools.Poly 45 := embed4Point 0 X
  have himg : holeStar0 ⊆ polyMap f '' Set.univ := by
    intro x hx
    let u : Point 45 := fun j =>
      let p := (finProdFinEquiv (m := 3) (n := 15)).symm j
      x (finProdFinEquiv ((⟨p.1.val, by omega⟩ : Fin 6), p.2))
    refine ⟨u, Set.mem_univ _, ?_⟩
    funext i
    change (aeval u).toRingHom (f i) = x i
    rw [embed4Point_map]
    have h0 : (aeval u).toRingHom ∘ (0 : Fin 15 → CCZ412KrullTools.Poly 45) = 0 := by funext k; simp
    have hX : (aeval u).toRingHom ∘ (X : Fin 45 → CCZ412KrullTools.Poly 45) = u := by funext k; simp
    rw [h0, hX]
    rw [← (finProdFinEquiv (m := 6) (n := 15)).apply_symm_apply i]
    generalize (finProdFinEquiv (m := 6) (n := 15)).symm i = p
    rcases p with ⟨p1, p2⟩
    rw [embed4Point_apply]
    simp only [embed4PointAux]
    split_ifs with hlt
    · simp [u]
    · have hzero : expandW4 (0 : Fin 5 → ℂ) p2 = 0 := by
        simp only [expandW4]; split <;> simp
      rw [show (fun k : Fin 5 => (0 : Point 15) (finProdFinEquiv (m := 3) (n := 5)
            ((⟨5 - p1.val, by omega⟩ : Fin 3), k))) = 0 from rfl,
        hzero, hx p1 p2 (by omega)]
  exact ((krullDim_mono 90 himg).trans (krullDim_poly_image_le Set.univ f)).trans
    (krullDim_le_ambient 45 Set.univ)

def z511GlobalHoleRank1VRank6Locus : Set (Point 90) :=
  {x ∈ z410ZeroSet | ∃ (h : Fin 4 → ℂ) (ω : Fin 15 → ℂ),
    h ≠ 0 ∧ (skew6 ω).rank = 6 ∧ z511FiberMatrix x *ᵥ kronVec h ω = 0}

theorem z511_global_holeRank1_vRank6_krullDim_le :
    krullDim 90 z511GlobalHoleRank1VRank6Locus ≤ 48 := by
  let chart (i₀ : Fin 4) : Set (Point 90) :=
    {x | ∃ x₁ ∈ holeStar0, ∃ t : Point 3, x = act90 (gHChart i₀ t) 1 x₁}
  apply krullDim_cover chart
  · rintro x ⟨_, h, ω, hh, hrank, hker⟩
    obtain ⟨i₀, tH, cH, _, hH⟩ := gHChart_covers h hh
    obtain ⟨gV, hgV, hV⟩ := skew6_rank6_orbit ω hrank
    let gH := gHChart i₀ tH
    have hgH : gH.det ≠ 0 := gHChart_det_ne_zero i₀ tH
    let x₀ := act90 gH⁻¹ gV⁻¹ x
    have hx₀_act : act90 gH gV x₀ = x := by
      rw [← act90_mul, Matrix.mul_nonsing_inv gH (isUnit_iff_ne_zero.mpr hgH),
        Matrix.mul_nonsing_inv gV (isUnit_iff_ne_zero.mpr hgV), act90_one]
    have hx₀_ker : z511FiberMatrix x₀ *ᵥ kronVec (Pi.single 0 1) omega6 = 0 := by
      rw [← z511FiberMatrix_act90_ker_iff gH gV hgH hgV x₀ _, hx₀_act,
        act60Mat_mulVec_kronVec, hH, hV]
      have hsmul : kronVec (cH • h) ω = cH • kronVec h ω := by
        funext i; simp [kronVec]; ring
      rw [hsmul, Matrix.mulVec_smul, hker, smul_zero]
    have hx₀_star : x₀ ∈ holeStar0 := by
      intro p v hp
      let c : Fin 3 := ⟨5 - p.val, by omega⟩
      have hvec : wedgeMat6 omega6 *ᵥ
          (fun w => x₀ (finProdFinEquiv ((⟨5 - c.val, by omega⟩ : Fin 6), w))) = 0 := by
        funext u
        have h0 := congrFun hx₀_ker (finProdFinEquiv (c.succ, u))
        rw [z511FiberMatrix_kron_e0_row] at h0
        have hs : (hSign c.succ 0 : ℂ) ≠ 0 := by
          have hnz : ∀ c : Fin 3, hSign c.succ 0 ≠ 0 := by decide +kernel
          exact Int.cast_ne_zero.mpr (hnz c)
        exact (mul_eq_zero.mp h0).resolve_left hs
      have hzero := congrFun (ker_wedgeMat6_omega6 _ hvec) v
      have hp_eq : (⟨5 - c.val, by omega⟩ : Fin 6) = p := by ext; simp [c]; omega
      rwa [hp_eq] at hzero
    let x₁ := act90 1 gV x₀
    have hx₁_star : x₁ ∈ holeStar0 := act90_V_preserves_holeStar0 gV hx₀_star
    have hx₁_act : act90 gH 1 x₁ = x := by
      rw [← act90_mul, mul_one, one_mul, hx₀_act]
    exact ⟨i₀, x₁, hx₁_star, tH, hx₁_act.symm⟩
  · intro i₀
    have h0 : (0 : Point 90) ∈ holeStar0 := fun _ _ _ => rfl
    have hle := krullDim_act90_chart_le (d := 3) holeStar0 ⟨0, h0⟩
      (fun {R} _ t => gHChart i₀ t)
      (fun {R} _ _ => 1)
      (fun φ t => gHChart_map φ i₀ t)
      (fun φ _ => by simp)
    exact hle.trans (by have := holeStar0_krullDim_le; omega)

end Stratum3

/-! ## Section 6: Global variable-kernel hole-rank-1 exclusion bound (`≤ 70 < 75`) -/

section GlobalBound

def z511GlobalHoleRank1KernelLocus : Set (Point 90) :=
  {x ∈ z410ZeroSet | ∃ (h : Fin 4 → ℂ) (ω : Fin 15 → ℂ),
    h ≠ 0 ∧ ω ≠ 0 ∧ z511FiberMatrix x *ᵥ kronVec h ω = 0}

theorem z511_global_holeRank1_variable_kernel_krullDim_le :
    krullDim 90 z511GlobalHoleRank1KernelLocus ≤ 70 := by
  have hsub : z511GlobalHoleRank1KernelLocus ⊆
      z511GlobalHoleRank1VRank2Locus ∪
      (z511GlobalHoleRank1VRank4Locus ∪ z511GlobalHoleRank1VRank6Locus) := by
    rintro x ⟨hxZ, h, ω, hh, hω, hker⟩
    rcases skew6_rank_dichotomy ω hω with hr2 | hr4 | hr6
    · exact Or.inl ⟨hxZ, h, ω, hh, hr2, hker⟩
    · exact Or.inr (Or.inl ⟨hxZ, h, ω, hh, hr4, hker⟩)
    · exact Or.inr (Or.inr ⟨hxZ, h, ω, hh, hr6, hker⟩)
  exact (krullDim_mono 90 hsub).trans
    (krullDim_union_le
      (z511_global_holeRank1_vRank2_krullDim_le.trans (by decide))
      (krullDim_union_le
        z511_global_holeRank1_vRank4_krullDim_le
        (z511_global_holeRank1_vRank6_krullDim_le.trans (by decide))))

end GlobalBound

end W4_CoupledCluster.CCZ511GlobalVariableKernel
