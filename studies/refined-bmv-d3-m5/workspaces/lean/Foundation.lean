import Mathlib

/-! # Word and composition averages in the refined BMV inequality

Daniel Hägele, arXiv:2611.00129v1, Sections 2–4. Here `n` counts the letters
`A` and `m` counts the letters `B`. The lower comparison uses the real matrix
power given by the continuous functional calculus.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RefinedBMV

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix

noncomputable section

variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

def wordProd (A B : Mat) {p : ℕ} (S : Finset (Fin p)) : Mat :=
  ((List.finRange p).map (fun i => if i ∈ S then B else A)).prod

def wordSum (n m : ℕ) (A B : Mat) : Mat :=
  ∑ S ∈ (Finset.univ : Finset (Fin (n + m))).powersetCard m, wordProd A B S

def wordAvg (n m : ℕ) (A B : Mat) : ℂ :=
  (Nat.choose (n + m) m : ℂ)⁻¹ * (wordSum n m A B).trace

/-- Hägele's inequality (E), used for positive multiplicity `m`. -/
def ConjectureE (d n m : ℕ) : Prop :=
  ∀ A B : Matrix (Fin d) (Fin d) ℂ, A.PosSemidef → B.PosSemidef →
    (((A ^ ((n : ℝ) / m) * B) ^ m).trace).re ≤ (wordAvg n m A B).re

theorem wordAvg_symm (n m : ℕ) (A B : Mat) : wordAvg n m A B = wordAvg m n B A := by
  classical
  unfold wordAvg wordSum
  rw [Nat.add_comm m n, ← Nat.choose_symm_of_eq_add (show n + m = n + m from rfl)]
  congr 2
  apply Finset.sum_nbij' (fun S => Sᶜ) (fun S => Sᶜ)
  · intro S hS
    simp_all [Finset.mem_powersetCard, Finset.card_compl]
  · intro S hS
    simp_all [Finset.mem_powersetCard, Finset.card_compl]
  · simp
  · simp
  · intro S _
    simp [wordProd, ite_not]

private theorem trace_conj (U : Matrix.unitaryGroup (Fin d) ℂ) (X : Mat) :
    (Unitary.conjStarAlgAut ℂ _ U X).trace = X.trace := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]

theorem wordAvg_unitary (n m : ℕ) (A B : Mat) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    wordAvg n m ((U : Mat) * A * star (U : Mat)) ((U : Mat) * B * star (U : Mat)) =
      wordAvg n m A B := by
  let e := Unitary.conjStarAlgAut ℂ _ U
  change wordAvg n m (e A) (e B) = _
  have h (S : Finset (Fin (n + m))) : wordProd (e A) (e B) S = e (wordProd A B S) := by
    simp [wordProd, map_list_prod, List.map_map, Function.comp_def, apply_ite]
  simp only [wordAvg, wordSum, h, ← map_sum]
  rw [trace_conj]

theorem evenTrace_unitary (n m : ℕ) (A B : Mat) (hA : A.PosSemidef)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (((Unitary.conjStarAlgAut ℂ _ U A) ^ ((n : ℝ) / m) *
      (Unitary.conjStarAlgAut ℂ _ U B)) ^ m).trace =
      ((A ^ ((n : ℝ) / m) * B) ^ m).trace := by
  let e := Unitary.conjStarAlgAut ℂ _ U
  have hU : (e A).PosSemidef := hA.mul_mul_conjTranspose_same _
  have hpow : (e A) ^ ((n : ℝ) / m) = e (A ^ ((n : ℝ) / m)) := by
    rw [CFC.rpow_eq_cfc_real hU.nonneg, CFC.rpow_eq_cfc_real hA.nonneg]
    apply (StarAlgHomClass.map_cfc (S := ℂ) e _ _ ?_ ?_ hA.1 hU.1).symm
    · exact (Real.continuous_rpow_const (by positivity)).continuousOn
    · exact (e.toAlgEquiv.toLinearMap).continuous_of_finiteDimensional
  change (((e A) ^ ((n : ℝ) / m) * e B) ^ m).trace = _
  rw [hpow, ← map_mul, ← map_pow, trace_conj]

theorem conjectureE_of_diagonal (n m : ℕ)
    (h : ∀ (a : Fin d → ℝ) (B : Mat), (∀ i, 0 ≤ a i) → B.PosSemidef →
      ((((diagonal (Complex.ofReal ∘ a)) ^ ((n : ℝ) / m) * B) ^ m).trace).re ≤
        (wordAvg n m (diagonal (Complex.ofReal ∘ a)) B).re) : ConjectureE d n m := by
  intro A B hA hB
  let U := star hA.1.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℂ _ U
  have hD : e A = diagonal (Complex.ofReal ∘ hA.1.eigenvalues) :=
    hA.1.conjStarAlgAut_star_eigenvectorUnitary
  have h' := h hA.1.eigenvalues (e B) hA.eigenvalues_nonneg (hB.mul_mul_conjTranspose_same _)
  rw [← hD] at h'
  change (((Unitary.conjStarAlgAut ℂ _ U A) ^ ((n : ℝ) / m) *
    (Unitary.conjStarAlgAut ℂ _ U B)) ^ m).trace.re ≤ (wordAvg n m (e A) (e B)).re at h'
  rw [evenTrace_unitary n m A B hA U] at h'
  simpa only [e, Unitary.conjStarAlgAut_apply, wordAvg_unitary] using h'

def compositions (n m : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset (fun _ : Fin m => Finset.range (n + 1))).filter (fun c => ∑ j, c j = n)

@[simp] theorem mem_compositions {n m : ℕ} {c : Fin m → ℕ} :
    c ∈ compositions n m ↔ ∑ j, c j = n := by
  simp only [compositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  exact and_iff_right_of_imp fun h j => Nat.lt_succ_of_le (h ▸ Finset.single_le_sum
    (f := c) (fun i _ => Nat.zero_le (c i)) (Finset.mem_univ j))

theorem card_compositions (n m : ℕ) (hm : 1 ≤ m) :
    (compositions n m).card = Nat.choose (n + m - 1) (m - 1) := by
  classical
  have he : compositions n m = (Finset.univ : Finset (Fin m)).piAntidiag n := by
    ext c
    simp [Finset.mem_piAntidiag]
  rw [he, ← Finset.map_sym_eq_piAntidiag, Finset.card_map]
  rw [show (Finset.univ : Finset (Fin m)).sym n = Finset.univ by ext; simp]
  rw [Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_fin, Nat.add_comm m n]
  exact Nat.choose_symm_of_eq_add (by omega)

def kappaKernel (n m : ℕ) (x : Fin m → ℝ) : ℝ :=
  ((compositions n m).card : ℝ)⁻¹ * ∑ c ∈ compositions n m, ∏ j, x j ^ c j

def deltaKernel (n m : ℕ) (x : Fin m → ℝ) : ℝ :=
  kappaKernel n m x - (∏ j, x j) ^ ((n : ℝ) / m)

def pathWeight {m : ℕ} (B : Mat) (p : Fin m → Fin d) : ℂ :=
  ∏ j, B (p j) (p ⟨(j.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩)


private theorem conjTranspose_wordProd {p : ℕ} (A B : Mat) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (S : Finset (Fin p)) :
    (wordProd A B S)ᴴ = wordProd A B (S.map Fin.revPerm.toEmbedding) := by
  let f := fun i : Fin p => if i ∈ S then B else A
  have h (l : List (Fin p)) : (l.map f).prodᴴ = (l.reverse.map f).prod := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have hi : (f i)ᴴ = f i := by dsimp [f]; split <;> assumption
      simp [List.reverse_cons, ih, hi]
  rw [wordProd, h (List.finRange p), List.finRange_reverse, List.map_map]
  simp [wordProd, f, Function.comp_def, Finset.mem_map_equiv]

theorem wordSum_isHermitian (n m : ℕ) (A B : Mat) (hA : A.IsHermitian)
    (hB : B.IsHermitian) : (wordSum n m A B).IsHermitian := by
  classical
  change (wordSum n m A B)ᴴ = _
  simp only [wordSum, Matrix.conjTranspose_sum, conjTranspose_wordProd A B hA hB]
  let rev := fun S : Finset (Fin (n + m)) => S.map Fin.revPerm.toEmbedding
  apply Finset.sum_nbij' rev rev
  · simp [rev, Finset.mem_powersetCard]
  · simp [rev, Finset.mem_powersetCard]
  · intro S _; ext i; simp [rev, Finset.mem_map_equiv]
  · intro S _; ext i; simp [rev, Finset.mem_map_equiv]
  · intros; rfl

theorem wordAvg_im_eq_zero (n m : ℕ) (A B : Mat) (hA : A.PosSemidef)
    (hB : B.PosSemidef) : (wordAvg n m A B).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  have h := congrArg Matrix.trace (wordSum_isHermitian n m A B hA.1 hB.1).eq
  rw [Matrix.trace_conjTranspose] at h
  simpa [wordAvg, Complex.star_def] using congrArg
    (fun z : ℂ => (Nat.choose (n + m) m : ℂ)⁻¹ * z) h

theorem evenTrace_im_eq_zero (n m : ℕ) (A B : Mat) (hB : B.PosSemidef) :
    (((A ^ ((n : ℝ) / m) * B) ^ m).trace).im = 0 := by
  let X := A ^ ((n : ℝ) / m)
  have hX : X.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp CFC.rpow_nonneg).1
  apply Complex.conj_eq_iff_im.mp
  change star (((X * B) ^ m).trace) = _
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_pow, Matrix.conjTranspose_mul,
    hB.1.eq, hX.eq]
  change ((B * X) ^ m).trace = ((X * B) ^ m).trace
  cases m with
  | zero => simp
  | succ k =>
    rw [pow_succ, ← mul_assoc, mul_pow_mul, Matrix.trace_mul_comm, ← mul_assoc, ← pow_succ']

theorem conjectureE_iff_complexOrder (d n m : ℕ) : ConjectureE d n m ↔
    ∀ A B : Matrix (Fin d) (Fin d) ℂ, A.PosSemidef → B.PosSemidef →
      ((A ^ ((n : ℝ) / m) * B) ^ m).trace ≤ wordAvg n m A B := by
  constructor
  · intro h A B hA hB
    exact Complex.le_def.mpr ⟨h A B hA hB,
      (evenTrace_im_eq_zero n m A B hB).trans (wordAvg_im_eq_zero n m A B hA hB).symm⟩
  · intro h A B hA hB
    exact (Complex.le_def.mp (h A B hA hB)).1

private theorem sum_compositions_perm {M : Type*} [AddCommMonoid M] {n m : ℕ}
    (e : Equiv.Perm (Fin m)) (f : (Fin m → ℕ) → M) :
    ∑ c ∈ compositions n m, f (c ∘ e) = ∑ c ∈ compositions n m, f c := by
  apply Finset.sum_nbij' (fun c => c ∘ e) (fun c => c ∘ e.symm)
  · simp [Function.comp_def, e.sum_comp]
  · simp [Function.comp_def, e.symm.sum_comp]
  · intro c _; funext j; simp
  · intro c _; funext j; simp
  · intros; rfl

private theorem composition_geom_mean (n m : ℕ) (hm : 1 ≤ m) (x : Fin m → ℝ)
    (hx : ∀ j, 0 ≤ x j) :
    (∏ c ∈ compositions n m, (∏ j, x j ^ c j) ^ (((compositions n m).card : ℝ)⁻¹)) =
    (∏ j, x j) ^ ((n : ℝ) / m) := by
  classical
  let C := compositions n m
  have hC : 0 < C.card := by
    dsimp [C]; rw [card_compositions n m hm]; exact Nat.choose_pos (by omega)
  have hconst (j k : Fin m) : ∑ c ∈ C, c j = ∑ c ∈ C, c k := by
    simpa [Function.comp_def] using
      sum_compositions_perm (n := n) (Equiv.swap j k) (fun c => c k)
  have hsum (j : Fin m) : m * (∑ c ∈ C, c j) = C.card * n := by
    calc m * (∑ c ∈ C, c j) = ∑ _k : Fin m, ∑ c ∈ C, c j := by simp
         _ = ∑ k : Fin m, ∑ c ∈ C, c k := Finset.sum_congr rfl (fun k _ => hconst j k)
         _ = _ := by
           rw [Finset.sum_comm]
           simp [Finset.sum_congr rfl (fun c (hc : c ∈ C) => mem_compositions.mp hc)]
  have he (j : Fin m) : (x j ^ (∑ c ∈ C, c j)) ^ (C.card : ℝ)⁻¹ = x j ^ ((n : ℝ) / m) := by
    rw [← Real.rpow_natCast_mul (hx j)]
    congr 1
    have hh : (m : ℝ) * (∑ c ∈ C, c j : ℕ) = (C.card : ℝ) * n := by exact_mod_cast hsum j
    field_simp
    linarith
  rw [Real.finsetProd_rpow _ _ (fun c _ => Finset.prod_nonneg (fun j _ => pow_nonneg (hx j) _)),
    Finset.prod_comm]
  simp_rw [Finset.prod_pow_eq_pow_sum]
  rw [← Real.finsetProd_rpow _ _ (fun j _ => pow_nonneg (hx j) _) _]
  change (∏ j, (x j ^ (∑ c ∈ C, c j)) ^ (C.card : ℝ)⁻¹) = _
  simp_rw [he]
  exact Real.finsetProd_rpow _ _ (fun j _ => hx j) _

private theorem composition_weight_sum (n m : ℕ) (hm : 1 ≤ m) :
    (∑ _c ∈ compositions n m, ((compositions n m).card : ℝ)⁻¹) = 1 := by
  have hc : ((compositions n m).card : ℝ) ≠ 0 := by
    rw [card_compositions n m hm]; exact_mod_cast Nat.choose_ne_zero (by omega)
  simp [hc]

theorem deltaKernel_nonneg (n m : ℕ) (hm : 1 ≤ m) (x : Fin m → ℝ)
    (hx : ∀ j, 0 ≤ x j) : 0 ≤ deltaKernel n m x := by
  have h := Real.geom_mean_le_arith_mean_weighted (compositions n m)
    (fun _ => ((compositions n m).card : ℝ)⁻¹) (fun c => ∏ j, x j ^ c j)
    (fun _ _ => by positivity) (composition_weight_sum n m hm)
    (fun c _ => Finset.prod_nonneg fun j _ => pow_nonneg (hx j) _)
  rw [composition_geom_mean n m hm x hx, ← Finset.mul_sum] at h
  exact sub_nonneg.mpr h



/-- A composition encoded by the lengths of the A-runs after successive marked B's. -/
private def blocks (l : List ℕ) : List Bool :=
  l.flatMap fun k => true :: List.replicate k false

private theorem blocks_cons (k : ℕ) (l : List ℕ) :
    blocks (k :: l) = true :: (List.replicate k false ++ blocks l) := rfl

private theorem blocks_length (l : List ℕ) : (blocks l).length = l.sum + l.length := by
  induction l with
  | nil => rfl
  | cons k l ih => simp [blocks_cons, ih]; omega

private theorem blocks_count (l : List ℕ) : (blocks l).count true = l.length := by
  induction l with
  | nil => rfl
  | cons k l ih => simp [blocks_cons, ih, List.count_replicate]

private theorem blocks_injective : Function.Injective blocks := by
  intro l
  induction l with
  | nil =>
    intro t h; cases t <;> simp_all [blocks]
  | cons k l ih =>
    intro t h
    cases t with
    | nil => simp [blocks] at h
    | cons k' t =>
      have he : List.replicate k false ++ blocks l = List.replicate k' false ++ blocks t := by
        simpa [blocks] using h
      have hd (a : ℕ) (s : List ℕ) :
          ((List.replicate a false ++ blocks s).takeWhile (! ·)).length = a := by
        rw [List.takeWhile_append_of_pos (by simp)]
        cases s <;> simp [blocks]
      have hk := congrArg (fun s : List Bool => (s.takeWhile (! ·)).length) he
      simp only [hd] at hk
      subst k'
      rw [ih (List.append_cancel_left he)]

private theorem blocks_prod (l : List ℕ) (A B : Mat) :
    ((blocks l).map (fun b => if b then B else A)).prod =
      (l.map (fun k => B * A ^ k)).prod := by
  induction l with
  | nil => rfl
  | cons k l ih => simp [blocks_cons, ih, mul_assoc]

private theorem trace_rotate (l : List Mat) (k : ℕ) : (l.rotate k).prod.trace = l.prod.trace := by
  rw [List.rotate_eq_drop_append_take_mod, List.prod_append, Matrix.trace_mul_comm,
    ← List.prod_append, List.take_append_drop]

private def bitSet {p : ℕ} (l : List Bool) (hl : l.length = p) : Finset (Fin p) :=
  Finset.univ.filter fun j => l[j.val]'(hl.symm ▸ j.isLt) = true

private theorem bits_recover {p : ℕ} (l : List Bool) (hl : l.length = p) :
    List.ofFn (fun i : Fin p => decide (i ∈ bitSet l hl)) = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro i hi hi'; simp [bitSet]

private theorem bitSet_card {p : ℕ} (l : List Bool) (hl : l.length = p) :
    (bitSet l hl).card = l.count true := by
  have hc (j : ℕ) (f : Fin j → Bool) :
      (List.ofFn f).count true = ∑ i, if f i then 1 else 0 := by
    induction j with
    | zero => simp [List.ofFn_zero]
    | succ j ih =>
      rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih]
      cases f 0 <;> simp [add_comm]
  conv_rhs => rw [← bits_recover l hl, hc]
  simp

private theorem bitSet_prod {p : ℕ} (l : List Bool) (hl : l.length = p) (A B : Mat) :
    wordProd A B (bitSet l hl) = (l.map (fun b => if b then B else A)).prod := by
  conv_rhs => rw [← bits_recover l hl, List.ofFn_eq_map, List.map_map]
  simp [Function.comp_def, wordProd]

private theorem marked_count (n m : ℕ) (hm : 1 ≤ m) :
    (n + m) * (compositions n m).card = (n + m).choose m * m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simpa [card_compositions, Nat.add_assoc] using Nat.add_one_mul_choose_eq (n + k) k


private abbrev Words (n m : ℕ) := ((Finset.univ : Finset (Fin (n+m))).powersetCard m : Type)
private abbrev Marked (n m : ℕ) := (S : Words n m) × ↥S.val

private def rotateBlocks {n m : ℕ} (c : ↥(compositions n m)) (i : Fin (n+m)) : List Bool :=
  (blocks (List.ofFn c.val)).rotate (n + m - i.val)

private theorem rotateBlocks_length {n m : ℕ} (c : ↥(compositions n m)) (i : Fin (n+m)) :
    (rotateBlocks c i).length = n + m := by
  simp [rotateBlocks, blocks_length, List.sum_ofFn, mem_compositions.mp c.property]

private def markBlocks {n m : ℕ} (hm : 1 ≤ m)
    (z : Fin (n+m) × ↥(compositions n m)) : Marked n m := by
  let i := z.1
  let c := z.2
  let l := blocks (List.ofFn c.val)
  have hl : l.length = n + m := by
    simp [l, blocks_length, List.sum_ofFn, mem_compositions.mp c.property]
  let S := bitSet (rotateBlocks c i) (rotateBlocks_length c i)
  refine ⟨⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩⟩, ⟨i, ?_⟩⟩
  · dsimp [S]; rw [bitSet_card]
    exact ((List.rotate_perm _ _).count_eq true).trans (by simp [blocks_count])
  · change i ∈ Finset.univ.filter _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (l.rotate (n + m - i.val))[i.val]'(by simp [hl]) = true
    simp only [List.getElem_rotate]
    have hi : (i.val + (n + m - i.val)) % l.length = 0 := by
      rw [Nat.add_sub_of_le i.isLt.le, hl, Nat.mod_self]
    have hz : l[0]? = some true := by
      cases m with
      | zero => omega
      | succ k => simp [l, List.ofFn_succ, blocks_cons]
    have hzero : 0 < l.length := by omega
    rw [List.getElem?_eq_getElem hzero, Option.some.injEq] at hz
    simpa only [hi] using hz

private theorem markBlocks_injective {n m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (markBlocks (n := n) hm) := by
  rintro ⟨i,c⟩ ⟨j,b⟩ h
  have hij := congrArg (fun t : Marked n m => t.2.val) h
  change i = j at hij
  subst j
  have hs := congrArg (fun t : Marked n m => t.1.val) h
  change bitSet (rotateBlocks c i) (rotateBlocks_length c i) = bitSet (rotateBlocks b i) (rotateBlocks_length b i) at hs
  have hw := congrArg (fun S : Finset (Fin (n+m)) => List.ofFn fun j => decide (j ∈ S)) hs
  simp only [bits_recover] at hw
  have hcb := List.ofFn_injective (blocks_injective (List.rotate_injective _ hw))
  exact Prod.ext rfl (Subtype.ext hcb)

/-- Marking one occurrence of B remembers the initial position even for periodic words.
Injectivity plus the binomial cardinality identity gives the full correspondence. -/
private theorem markBlocks_bijective {n m : ℕ} (hm : 1 ≤ m) :
    Function.Bijective (markBlocks (n := n) hm) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨markBlocks_injective hm, ?_⟩
  have hs (S : Words n m) : S.val.card = m := (Finset.mem_powersetCard.mp S.property).2
  simp [Marked, Fintype.card_sigma, hs, Words, marked_count n m hm]

private def compTrace {m : ℕ} (A B : Mat) (c : Fin m → ℕ) : ℂ :=
  ((List.finRange m).map (fun j => B * A ^ c j)).prod.trace

/-- Double-count the sum of traces over marked words. Each word occurs `m` times
and each composition occurs `n + m` times, with equal traces by cyclicity. -/
theorem wordAvg_eq_compAvg (n m : ℕ) (hm : 1 ≤ m) (A B : Mat) :
    wordAvg n m A B = (Nat.choose (n + m - 1) (m - 1) : ℂ)⁻¹ *
      ∑ c ∈ compositions n m, ((List.finRange m).map (fun j => B * A ^ c j)).prod.trace := by
  classical
  let e := Equiv.ofBijective _ (markBlocks_bijective (n := n) hm)
  have hsum := Fintype.sum_equiv e
    (fun z : Fin (n+m) × ↥(compositions n m) => compTrace A B z.2.val)
    (fun t : Marked n m => (wordProd A B t.1.val).trace) (by
      rintro ⟨i,c⟩
      change _ = (wordProd A B (bitSet (rotateBlocks c i) (rotateBlocks_length c i))).trace
      rw [bitSet_prod, rotateBlocks, List.map_rotate, trace_rotate, blocks_prod]
      simp [compTrace, List.ofFn_eq_map, Function.comp_def])
  have hs (S : Words n m) : S.val.card = m := (Finset.mem_powersetCard.mp S.property).2
  rw [Fintype.sum_prod_type, Fintype.sum_sigma] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_coe, hs,
    nsmul_eq_mul, ← Finset.mul_sum] at hsum
  simp only [Words, Finset.sum_coe_sort] at hsum
  rw [Finset.sum_coe_sort ((Finset.univ : Finset (Fin (n+m))).powersetCard m)
    (fun S => (wordProd A B S).trace)] at hsum
  have hcard : ((n+m : ℕ) : ℂ) * ((compositions n m).card : ℂ) =
      ((n+m).choose m : ℂ) * m := by exact_mod_cast marked_count n m hm
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hc : ((compositions n m).card : ℂ) ≠ 0 := by
    rw [card_compositions n m hm]; exact_mod_cast Nat.choose_ne_zero (by omega)
  have hw : ((n+m).choose m : ℂ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero (by omega)
  rw [wordAvg, wordSum, Matrix.trace_sum, ← card_compositions n m hm]
  change _ = _ * ∑ c ∈ compositions n m, compTrace A B c
  field_simp
  apply mul_left_cancel₀ hm'
  linear_combination (-((compositions n m).card : ℂ)) * hsum +
    (∑ c ∈ compositions n m, compTrace A B c) * hcard


private theorem sum_cons {R V : Type*} [AddCommMonoid R] [Fintype V]
    {k : ℕ} (f : (Fin (k+1) → V) → R) :
    ∑ p, f p = ∑ i, ∑ q : Fin k → V, f (Fin.cons i q) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => V)).sum_comp f, Fintype.sum_prod_type]
  rfl

private theorem prod_entry (k : ℕ) (M : Fin (k+1) → Mat) (i j : Fin d) :
    (List.ofFn M).prod i j =
      ∑ p : Fin k → Fin d, ∏ t, M t (Fin.cons (α := fun _ => Fin d) i p t) (Fin.snoc (α := fun _ => Fin d) p j t) := by
  induction k generalizing i with
  | zero =>
    simp [List.ofFn_succ, Fin.snoc, Fin.cons]
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply, sum_cons]
    apply Finset.sum_congr rfl
    intro a _
    rw [ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [← Fin.cons_snoc_eq_snoc_cons]
    conv_rhs => rw [Fin.prod_univ_succ]
    simp

private theorem trace_prod_path {m : ℕ} (hm : 1 ≤ m) (M : Fin m → Mat) :
    (List.ofFn M).prod.trace =
      ∑ p : Fin m → Fin d, ∏ j, M j (p j) (p (finRotate m j)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Matrix.trace, sum_cons]
  apply Finset.sum_congr rfl
  intro i _
  simpa [Matrix.diag, Fin.snoc_eq_cons_rotate] using prod_entry k M i i

private theorem pathWeight_rotate {m : ℕ} (B : Mat) (p : Fin m → Fin d) :
    pathWeight B p = ∏ j, B (p j) (p (finRotate m j)) := by
  apply Finset.prod_congr rfl
  intro j _
  congr 2
  have := j.neZero
  rw [finRotate_apply]
  exact Fin.ext (by simp [Fin.val_add, Nat.add_mod])

/-- Interpolate the scalar power on the finite spectrum and diagonal entries.
Polynomial evaluation then commutes with the diagonal algebra homomorphism. -/
private theorem diagonal_rpow (a : Fin d → ℝ) (ha : ∀ i, 0 ≤ a i) (r : ℝ) :
    (diagonal (Complex.ofReal ∘ a)) ^ r = diagonal (fun i => ((a i ^ r : ℝ) : ℂ)) := by
  classical
  let v := Complex.ofReal ∘ a
  let A := diagonal v
  let s := (A.finite_real_spectrum.toFinset ∪ Finset.univ.image a)
  let P := Lagrange.interpolate s id (fun x : ℝ => x ^ r)
  have hp (x : ℝ) (hx : x ∈ s) : P.eval x = x ^ r :=
    Lagrange.eval_interpolate_at_node _ Function.injective_id.injOn hx
  have hD : A.PosSemidef := Matrix.PosSemidef.diagonal (fun i => by simpa [v] using ha i)
  rw [CFC.rpow_eq_cfc_real hD.nonneg, cfc_congr (g := P.eval)
    (fun x hx => (hp x (Finset.mem_union_left _ (by simpa using hx))).symm),
    cfc_polynomial (p := IsSelfAdjoint) P A hD.1]
  let D := Matrix.diagonalAlgHom (n := Fin d) (α := ℂ) ℝ
  change Polynomial.aeval (D v) P = _
  rw [Polynomial.aeval_algHom_apply]
  apply congrArg Matrix.diagonal
  funext i
  rw [Polynomial.aeval_pi_apply₂]
  change Polynomial.aeval (algebraMap ℝ ℂ (a i)) P = _
  rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, hp _ (Finset.mem_union_right _ (by simp))]; rfl


theorem kappaKernel_perm (n m : ℕ) (x : Fin m → ℝ) (e : Equiv.Perm (Fin m)) :
    kappaKernel n m (x ∘ e) = kappaKernel n m x := by
  unfold kappaKernel
  congr 1
  calc ∑ c ∈ compositions n m, ∏ j, (x ∘ e) j ^ c j =
      ∑ c ∈ compositions n m, ∏ j, x j ^ (c ∘ e.symm) j := by
        apply Finset.sum_congr rfl
        intro c _
        simpa [Function.comp_def] using Equiv.prod_comp e (fun j => x j ^ c (e.symm j))
    _ = _ := sum_compositions_perm e.symm (fun c => ∏ j, x j ^ c j)

theorem deltaKernel_perm (n m : ℕ) (x : Fin m → ℝ) (e : Equiv.Perm (Fin m)) :
    deltaKernel n m (x ∘ e) = deltaKernel n m x := by
  simp only [deltaKernel, kappaKernel_perm, Function.comp_apply, Equiv.prod_comp]

private theorem complex_path_re {m : ℕ} (B : Mat) (p : Fin m → Fin d) (v : Fin m → ℝ) :
    (∏ j, B (p j) (p (finRotate m j)) * (v j : ℂ)).re =
    (pathWeight B p).re * ∏ j, v j := by
  rw [Finset.prod_mul_distrib, ← pathWeight_rotate, ← Complex.ofReal_prod]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- The trace identity holds for arbitrary complex `B`. -/
theorem path_expansion_re (n m : ℕ) (hm : 1 ≤ m) (a : Fin d → ℝ) (ha : ∀ i, 0 ≤ a i)
    (B : Mat) :
    (wordAvg n m (diagonal (Complex.ofReal ∘ a)) B).re -
      (((diagonal (Complex.ofReal ∘ a) ^ ((n : ℝ) / m) * B) ^ m).trace).re =
    ∑ p : Fin m → Fin d, (pathWeight B p).re * deltaKernel n m (a ∘ p) := by
  let A := diagonal (Complex.ofReal ∘ a)
  let r := (n : ℝ) / m
  have hct (c : Fin m → ℕ) : (compTrace A B c).re =
      ∑ p : Fin m → Fin d, (pathWeight B p).re * ∏ j, a (p (finRotate m j)) ^ c j := by
    rw [compTrace, ← List.ofFn_eq_map, trace_prod_path hm, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro p _
    simpa [A, Matrix.diagonal_pow, Matrix.mul_diagonal, Function.comp_def] using
      complex_path_re B p (fun j => a (p (finRotate m j)) ^ c j)
  have hev : (((A ^ r * B) ^ m).trace).re =
      ∑ p : Fin m → Fin d, (pathWeight B p).re * (∏ j, a (p j)) ^ r := by
    rw [← List.prod_replicate, ← List.ofFn_const, trace_prod_path hm, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [← Real.finsetProd_rpow _ _ (fun j _ => ha (p j))]
    simpa [A, diagonal_rpow a ha r, Matrix.diagonal_mul, mul_comm] using
      complex_path_re B p (fun j => a (p j) ^ r)
  have hav : (wordAvg n m A B).re =
      ∑ p : Fin m → Fin d, (pathWeight B p).re * kappaKernel n m (a ∘ p) := by
    rw [wordAvg_eq_compAvg n m hm, ← card_compositions n m hm]
    change (((((compositions n m).card : ℂ)⁻¹) * ∑ c ∈ compositions n m, compTrace A B c)).re = _
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum, hct, Finset.sum_comm (s := compositions n m), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [← kappaKernel_perm n m (a ∘ p) (finRotate m)]
    simp only [kappaKernel, Function.comp_apply, ← Finset.mul_sum]
    ring
  change (wordAvg n m A B).re - (((A ^ r * B) ^ m).trace).re = _
  rw [hav, hev, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  simp [deltaKernel, r, mul_sub]

private theorem conjectureE_of_weights (d n m : ℕ) (hm : 1 ≤ m)
    (h : ∀ (B : Matrix (Fin d) (Fin d) ℂ), B.PosSemidef →
      ∀ p : Fin m → Fin d, 0 ≤ (pathWeight B p).re) : ConjectureE d n m := by
  apply conjectureE_of_diagonal
  intro a B ha hB
  apply sub_nonneg.mp
  rw [path_expansion_re n m hm a ha B]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (h B hB p)
    (deltaKernel_nonneg n m hm _ (fun j => ha (p j)))

theorem conjectureE_of_m_eq_one (d n : ℕ) : ConjectureE d n 1 := by
  apply conjectureE_of_weights _ _ _ (by decide)
  intro B hB p
  simpa [pathWeight_rotate, Fin.prod_univ_succ] using (Complex.nonneg_iff.mp
    (hB.diag_nonneg (i := p 0))).1

private theorem pair_norm (B : Mat) (hB : B.IsHermitian) (i j : Fin d) :
    B i j * B j i = ((‖B i j‖ ^ 2 : ℝ) : ℂ) := by
  rw [← hB.apply j i, Complex.sq_norm, ← Complex.mul_conj]; rfl

theorem conjectureE_of_m_eq_two (d n : ℕ) : ConjectureE d n 2 := by
  apply conjectureE_of_weights _ _ _ (by decide)
  intro B hB p
  simpa only [pathWeight_rotate, Fin.prod_univ_two, show finRotate 2 0 = 1 from rfl,
    show finRotate 2 1 = 0 from rfl, pair_norm B hB.1, Complex.ofReal_re] using
    sq_nonneg ‖B (p 0) (p 1)‖


private theorem binary_weight_nonneg {m : ℕ} (B : Matrix (Fin 2) (Fin 2) ℂ)
    (hB : B.PosSemidef) (p : Fin m → Fin 2) : 0 ≤ pathWeight B p := by
  classical
  have two (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  let q := p ∘ finRotate m
  let I := fun (a b : Fin 2) (j : Fin m) => if p j = a ∧ q j = b then 1 else (0 : ℕ)
  let N := fun a b : Fin 2 => ∑ j, I a b j
  have hr : N 0 0 + N 0 1 = ∑ j, if p j = 0 then 1 else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases two (q j) with h | h <;> by_cases h' : p j = 0 <;> simp [I, h, h']
  have hc : N 0 0 + N 1 0 = ∑ j, if q j = 0 then 1 else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases two (p j) with h | h <;> by_cases h' : q j = 0 <;> simp [I, h, h']
  have hq := Equiv.sum_comp (finRotate m) (fun j => if p j = 0 then 1 else (0 : ℕ))
  change (∑ j, if q j = 0 then 1 else 0) = _ at hq
  have hcount : N 1 0 = N 0 1 := by omega
  have he (j : Fin m) : B (p j) (q j) =
      B 0 0 ^ I 0 0 j * B 1 1 ^ I 1 1 j * (B 0 1 ^ I 0 1 j * B 1 0 ^ I 1 0 j) := by
    rcases two (p j) with h | h <;>
      rcases two (q j) with h' | h' <;> simp [I, h, h']
  rw [pathWeight_rotate]
  change 0 ≤ ∏ j, B (p j) (q j)
  simp only [he, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  change 0 ≤ B 0 0 ^ N 0 0 * B 1 1 ^ N 1 1 * (B 0 1 ^ N 0 1 * B 1 0 ^ N 1 0)
  rw [hcount, ← mul_pow, pair_norm B hB.1]
  exact mul_nonneg (mul_nonneg (pow_nonneg hB.diag_nonneg _) (pow_nonneg hB.diag_nonneg _))
    (pow_nonneg (by exact_mod_cast sq_nonneg ‖B 0 1‖) _)

theorem conjectureE_of_d_le_two (d n m : ℕ) (hd : d ≤ 2) (hm : 1 ≤ m) : ConjectureE d n m := by
  apply conjectureE_of_weights d n m hm
  intro B hB p
  apply Complex.nonneg_iff.mp _ |>.1
  interval_cases d
  · exact Fin.elim0 (p ⟨0, by omega⟩)
  · exact Finset.prod_nonneg fun j _ => by
      convert! hB.diag_nonneg (i := p j) using 1
      congr 1
      exact Subsingleton.elim _ _
  · exact binary_weight_nonneg B hB p

private theorem deltaKernel_const (n m : ℕ) (hm : 1 ≤ m) (x : ℝ) (hx : 0 ≤ x) :
    deltaKernel n m (fun _ => x) = 0 := by
  have hC : ((compositions n m).card : ℝ) ≠ 0 := by
    rw [card_compositions n m hm]; exact_mod_cast Nat.choose_ne_zero (by omega)
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  simp only [deltaKernel, kappaKernel, Finset.prod_pow_eq_pow_sum, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast_mul hx,
    Finset.sum_congr rfl (fun c (hc : c ∈ compositions n m) =>
      congrArg (fun k : ℕ => x ^ k) (mem_compositions.mp hc))]
  rw [show (m : ℝ) * ((n : ℝ) / m) = n by field_simp, Real.rpow_natCast]
  simp [hC]


private abbrev δ (n : ℕ) (x y z : ℝ) := deltaKernel n 3 ![x,y,z]

private theorem delta_swap12 (n : ℕ) (x y z : ℝ) : δ n y x z = δ n x y z := by
  have he : ![x,y,z] ∘ Equiv.swap (0 : Fin 3) 1 = ![y,x,z] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  simpa only [he] using deltaKernel_perm n 3 ![x,y,z] (Equiv.swap 0 1)

private theorem delta_swap23 (n : ℕ) (x y z : ℝ) : δ n x z y = δ n x y z := by
  have he : ![x,y,z] ∘ Equiv.swap (1 : Fin 3) 2 = ![x,z,y] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  simpa only [he] using deltaKernel_perm n 3 ![x,y,z] (Equiv.swap 1 2)

private theorem delta_const_three (n : ℕ) (x : ℝ) (hx : 0 ≤ x) : δ n x x x = 0 := by
  have he : ![x,x,x] = fun _ : Fin 3 => x := by funext i; fin_cases i <;> rfl
  simpa only [δ, he] using deltaKernel_const n 3 (by decide) x hx

private theorem sum_triples {R V : Type*} [AddCommMonoid R] [Fintype V]
    (f : (Fin 3 → V) → R) : ∑ p, f p = ∑ i, ∑ j, ∑ k, f ![i,j,k] := by
  simp [sum_cons, show (default : Fin 0 → V) = ![] from Subsingleton.elim _ _]

theorem path_expansion_d3_m3 (n : ℕ) (a : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i)
    (B : Matrix (Fin 3) (Fin 3) ℂ) (hB : B.IsHermitian) :
    (wordAvg n 3 (diagonal (Complex.ofReal ∘ a)) B).re -
      (((diagonal (Complex.ofReal ∘ a) ^ ((n : ℝ) / 3) * B) ^ 3).trace).re =
    3 * ∑ p : Fin 3, ∑ q : Fin 3, (if p ≠ q then
      (B p p).re * ‖B p q‖ ^ 2 * deltaKernel n 3 ![a p,a p,a q] else 0) +
    6 * (B 0 1 * B 1 2 * B 2 0).re * deltaKernel n 3 ![a 0,a 1,a 2] := by
  rw [← Nat.cast_ofNat (R := ℝ) (n := 3), path_expansion_re n 3 (by decide) a ha B, sum_triples]
  have hp (i j k : Fin 3) : pathWeight B ![i,j,k] = B i j * B j k * B k i := by
    rw [pathWeight_rotate, Fin.prod_univ_three]; rfl
  have hd (i j k : Fin 3) : deltaKernel n 3 (a ∘ ![i,j,k]) = δ n (a i) (a j) (a k) := by
    congr 1; funext t; fin_cases t <;> rfl
  have hdiag (i : Fin 3) : (B i i).im = 0 := Complex.conj_eq_iff_im.mp (hB.apply i i)
  have h10 := (hB.apply 1 0).symm
  have h20 := (hB.apply 2 0).symm
  have h21 := (hB.apply 2 1).symm
  simp only [Fin.sum_univ_three, hp, hd]
  change _ = 3 * _ + 6 * _ * δ n (a 0) (a 1) (a 2)
  simp only [ne_eq, Fin.isValue, not_true_eq_false, ite_false,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_true,
    not_false_eq_true, show ∀ x y z, deltaKernel n 3 ![x,y,z] = δ n x y z from fun _ _ _ => rfl, delta_swap12, delta_swap23, delta_const_three n _ (ha _),
    h10, h20, h21, Complex.star_def, Complex.sq_norm, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, hdiag]
  ring


/-- The scalar expression in Hägele's pairing lemma (equation G). -/
def G (n : ℕ) (a : Fin 3 → ℝ) : ℝ :=
  let D := fun i j : Fin 3 => δ n (a i) (a i) (a j)
  Real.sqrt (D 1 0 * D 2 0) + Real.sqrt (D 0 1 * D 2 1) +
    Real.sqrt (D 0 2 * D 1 2) - deltaKernel n 3 a

/-- The two-variable expression in Lemma 6, prior to clearing fractional powers. -/
def P (n : ℕ) (x y : ℝ) : ℝ :=
  let dx := δ n x x 1
  let dy := δ n y y 1
  let d0 := δ n x y 1
  let Q := δ n y y x * δ n 1 1 x + δ n x x y * δ n 1 1 y
  let D := d0 ^ 2 - dx * dy
  let T := d0 * (dx + dy) + 2 * dx * dy
  Q * T ^ 2 - D ^ 2 * (dx + dy) ^ 2

private theorem delta_three_nonneg (n : ℕ) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ δ n x y z :=
  deltaKernel_nonneg n 3 (by decide) _ (by intro i; fin_cases i <;> assumption)

theorem psd_entry_norm_sq_le (B : Mat) (hB : B.PosSemidef) (i j : Fin d) :
    ‖B i j‖ ^ 2 ≤ (B i i).re * (B j j).re := by
  have h := (Complex.nonneg_iff.mp (hB.submatrix ![i,j]).det_nonneg).1
  rw [Matrix.det_fin_two] at h
  change 0 ≤ (B i i * B j j - B i j * B j i).re at h
  rw [pair_norm B hB.1 i j, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    ← (Complex.nonneg_iff.mp (hB.diag_nonneg (i := i))).2] at h
  linarith

private theorem psd_pair_bound (B : Mat) (hB : B.PosSemidef) (i j k : Fin d)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * (‖B i j‖ * ‖B i k‖ * ‖B j k‖) * Real.sqrt (x*y) ≤
    (B i i).re * ‖B i k‖ ^ 2 * x + (B j j).re * ‖B j k‖ ^ 2 * y := by
  have hi := (Complex.nonneg_iff.mp (hB.diag_nonneg (i := i))).1
  have hj := (Complex.nonneg_iff.mp (hB.diag_nonneg (i := j))).1
  have he := Real.le_sqrt_of_sq_le (psd_entry_norm_sq_le B hB i j)
  rw [Real.sqrt_mul hi] at he
  let u := Real.sqrt (B i i).re * ‖B i k‖ * Real.sqrt x
  let v := Real.sqrt (B j j).re * ‖B j k‖ * Real.sqrt y
  calc _ ≤ 2 * (Real.sqrt (B i i).re * Real.sqrt (B j j).re * ‖B i k‖ * ‖B j k‖) *
              Real.sqrt (x*y) := by gcongr
       _ = 2*u*v := by rw [Real.sqrt_mul hx]; dsimp [u,v]; ring
       _ ≤ u^2 + v^2 := by nlinarith [sq_nonneg (u-v)]
       _ = _ := by simp [u,v,mul_pow,Real.sq_sqrt hi,Real.sq_sqrt hj,Real.sq_sqrt hx,Real.sq_sqrt hy]

private theorem norm_entry_symm (B : Mat) (hB : B.IsHermitian) (i j : Fin d) :
    ‖B j i‖ = ‖B i j‖ := by rw [← hB.apply j i, Complex.star_def, Complex.norm_conj]

theorem conjectureE_d3_m3_of_G_nonneg (n : ℕ) (hG : ∀ a : Fin 3 → ℝ, (∀ i, 0 ≤ a i) → 0 ≤ G n a) :
    ConjectureE 3 n 3 := by
  apply conjectureE_of_diagonal
  intro a B ha hB
  apply sub_nonneg.mp
  change 0 ≤ (wordAvg n 3 (diagonal (Complex.ofReal ∘ a)) B).re -
    (((diagonal (Complex.ofReal ∘ a) ^ ((n : ℝ) / 3) * B) ^ 3).trace).re
  rw [path_expansion_d3_m3 n a ha B hB.1]
  let D := fun i j : Fin 3 => δ n (a i) (a i) (a j)
  have hD (i j : Fin 3) : 0 ≤ D i j := delta_three_nonneg n (ha i) (ha i) (ha j)
  have bound (i j k : Fin 3) := psd_pair_bound B hB i j k (D i k) (D j k) (hD i k) (hD j k)
  have h0 := bound 1 2 0
  have h1 := bound 0 2 1
  have h2 := bound 0 1 2
  let T := B 0 1 * B 1 2 * B 2 0
  have ht : -‖T‖ ≤ T.re := (abs_le.mp (Complex.abs_re_le_norm T)).1
  have hK := deltaKernel_nonneg n 3 (by decide) a ha
  have hsum := mul_nonneg (norm_nonneg T) (hG a ha)
  have ht' := mul_le_mul_of_nonneg_right ht hK
  have ha' : ![a 0, a 1, a 2] = a := by funext i; fin_cases i <;> rfl
  simp only [Fin.sum_univ_three, ne_eq, Fin.isValue, not_true_eq_false, ite_false,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, not_false_eq_true,
    ite_true, ha']
  dsimp only [T] at ht' hsum
  simp only [G, norm_mul, norm_entry_symm B hB.1 0 1, norm_entry_symm B hB.1 0 2,
    norm_entry_symm B hB.1 1 2] at h0 h1 h2 ht' hsum ⊢
  dsimp only [D, δ] at h0 h1 h2 hsum ⊢
  linarith only [h0,h1,h2,hsum,ht']


private theorem delta_strict_two_equal (n : ℕ) (hn : 0 < n) {y : ℝ} (hy : 0 ≤ y) (hy' : y < 1) :
    0 < δ n y y 1 := by
  let x : Fin 3 → ℝ := ![y,y,1]
  have hx (j : Fin 3) : 0 ≤ x j := by fin_cases j <;> simp [x, hy]
  let C := compositions n 3
  have hc : (0 : ℝ) < C.card := by
    dsimp [C]; rw [card_compositions n 3 (by decide)]
    exact_mod_cast Nat.choose_pos (by omega)
  have h := (Real.geom_mean_lt_arith_mean_weighted_iff_of_pos C
    (fun _ => (C.card : ℝ)⁻¹) (fun c => ∏ j, x j ^ c j) (fun _ _ => inv_pos.mpr hc)
    (composition_weight_sum n 3 (by decide)) (fun c _ => Finset.prod_nonneg fun j _ => pow_nonneg (hx j) _)).2
    (show ∃ j ∈ C, ∃ k ∈ C, (∏ t, x t ^ j t) ≠ ∏ t, x t ^ k t from by
      refine ⟨![n,0,0], ?_, ![0,0,n], ?_, ?_⟩
      · simp [C, Fin.sum_univ_three]
      · simp [C, Fin.sum_univ_three]
      · simpa [x, Fin.prod_univ_three] using (pow_lt_one₀ hy hy' hn.ne').ne)
  dsimp only [C] at h
  rw [composition_geom_mean n 3 (by decide) x hx, ← Finset.mul_sum] at h
  exact sub_pos.mpr h

private theorem delta_scale (n : ℕ) {x : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i) {s : ℝ} (hs : 0 ≤ s) :
    deltaKernel n 3 (fun i => s * x i) = s ^ n * deltaKernel n 3 x := by
  have hmono (c : Fin 3 → ℕ) (hc : c ∈ compositions n 3) :
      (∏ j, (s * x j) ^ c j) = s ^ n * ∏ j, x j ^ c j := by
    simp [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mem_compositions.mp hc]
  unfold deltaKernel kappaKernel
  rw [Finset.sum_congr rfl hmono, ← Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Real.mul_rpow (pow_nonneg hs _) (Finset.prod_nonneg (fun j _ => hx j)),
    ← Real.rpow_natCast_mul hs]
  norm_num
  ring_nf
  rw [Real.rpow_natCast]

private theorem delta_scale_three (n : ℕ) {s x y z : ℝ}
    (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    δ n (s*x) (s*y) (s*z) = s^n * δ n x y z := by
  have he : (fun i : Fin 3 => s * ![x,y,z] i) = ![s*x,s*y,s*z] := by funext i; fin_cases i <;> rfl
  simpa only [he] using delta_scale n (x := ![x,y,z]) (by intro i; fin_cases i <;> assumption) hs

private def gTriple (n : ℕ) (x y z : ℝ) : ℝ :=
  Real.sqrt (δ n y y x * δ n z z x) + Real.sqrt (δ n x x y * δ n z z y) +
  Real.sqrt (δ n x x z * δ n y y z) - δ n x y z

private theorem G_eq_triple (n : ℕ) (a : Fin 3 → ℝ) : G n a = gTriple n (a 0) (a 1) (a 2) := by
  have he : ![a 0,a 1,a 2] = a := by funext i; fin_cases i <;> rfl
  simp [G, gTriple, δ, he]

private theorem gTriple_swap12 (n : ℕ) (x y z : ℝ) : gTriple n y x z = gTriple n x y z := by
  simp only [gTriple, delta_swap12, mul_comm]; ring

private theorem gTriple_swap23 (n : ℕ) (x y z : ℝ) : gTriple n x z y = gTriple n x y z := by
  simp only [gTriple, delta_swap23, mul_comm]; ring

private theorem gTriple_scale (n : ℕ) {s x y z : ℝ}
    (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    gTriple n (s*x) (s*y) (s*z) = s^n * gTriple n x y z := by
  have h (a b : ℝ) : Real.sqrt (s^n*a * (s^n*b)) = s^n * Real.sqrt (a*b) := by
    rw [show s^n*a * (s^n*b) = (s^n)^2 * (a*b) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (pow_nonneg hs _)]
  unfold gTriple
  simp only [delta_scale_three n hs hx hx hy, delta_scale_three n hs hx hx hz,
    delta_scale_three n hs hy hy hx, delta_scale_three n hs hy hy hz,
    delta_scale_three n hs hz hz hx, delta_scale_three n hs hz hz hy,
    delta_scale_three n hs hx hy hz, h]
  ring


private theorem polynomial_pairing {a b d u v : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hd : 0 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hP : 0 ≤ (u^2 + v^2) * (d*(a+b) + 2*a*b)^2 - (d^2-a*b)^2 * (a+b)^2) :
    0 ≤ u + v + Real.sqrt (a*b) - d := by
  let s := Real.sqrt (a*b)
  let T := d*(a+b) + 2*a*b
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = a*b := Real.sq_sqrt (mul_nonneg ha hb.le)
  have hab : 0 < a+b := add_pos_of_nonneg_of_pos ha hb
  have ham : 2*s ≤ a+b := by
    dsimp [s]; rw [Real.sqrt_mul ha]
    nlinarith only [sq_nonneg (Real.sqrt a - Real.sqrt b), Real.sq_sqrt ha, Real.sq_sqrt hb.le]
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hupper : T ≤ (d+s)*(a+b) := by
    dsimp [T]; nlinarith only [mul_le_mul_of_nonneg_left ham hs, hs2]
  by_contra! h
  change u + v + s - d < 0 at h
  have hgap : u+v < d-s := by linarith
  have hds : 0 < d+s := by linarith
  have hlt : (u+v)*T < (d^2-a*b)*(a+b) := calc
    _ ≤ (u+v)*((d+s)*(a+b)) := mul_le_mul_of_nonneg_left hupper (add_nonneg hu hv)
    _ < (d-s)*((d+s)*(a+b)) := mul_lt_mul_of_pos_right hgap (mul_pos hds hab)
    _ = _ := by rw [← hs2]; ring
  have hsq := mul_self_lt_mul_self (mul_nonneg (add_nonneg hu hv) hT) hlt
  have hsum : (u^2+v^2)*T^2 ≤ ((u+v)*T)^2 := by
    rw [mul_pow]; apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith only [mul_nonneg hu hv]
  change 0 ≤ (u^2+v^2)*T^2 - (d^2-a*b)^2*(a+b)^2 at hP
  nlinarith only [hP, hsum, hsq]

private theorem gTriple_normalized {n : ℕ} (hn : 0 < n) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) (hP : 0 ≤ P n x y) :
    0 ≤ gTriple n x y 1 := by
  have hy0 := hx.trans hxy
  let u := δ n y y x * δ n 1 1 x
  let v := δ n x x y * δ n 1 1 y
  have hu : 0 ≤ u := mul_nonneg (delta_three_nonneg n hy0 hy0 hx)
    (delta_three_nonneg n zero_le_one zero_le_one hx)
  have hv : 0 ≤ v := mul_nonneg (delta_three_nonneg n hx hx hy0)
    (delta_three_nonneg n zero_le_one zero_le_one hy0)
  apply polynomial_pairing (delta_three_nonneg n hx hx zero_le_one)
    (delta_strict_two_equal n hn hy0 hy) (delta_three_nonneg n hx hy0 zero_le_one)
    (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)
  rw [Real.sq_sqrt hu, Real.sq_sqrt hv]
  exact hP

private theorem gTriple_eq_zero_of_last_two_eq (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    gTriple n x y y = 0 := by
  unfold gTriple
  rw [delta_const_three n y hy, Real.sqrt_mul_self (delta_three_nonneg n hy hy hx)]
  simp only [mul_zero, Real.sqrt_zero, add_zero]
  simp only [delta_swap12, delta_swap23, sub_self]

private theorem delta_zero_degree (x : Fin 3 → ℝ) : deltaKernel 0 3 x = 0 := by
  have hc : compositions 0 3 = {fun _ => 0} := by
    ext c
    simp only [mem_compositions, Finset.mem_singleton]
    constructor
    · intro h; funext i
      exact Nat.eq_zero_of_le_zero (h ▸ Finset.single_le_sum (f := c) (fun j _ => Nat.zero_le (c j)) (Finset.mem_univ i))
    · rintro rfl; simp
  simp [deltaKernel, kappaKernel, hc]

private theorem gTriple_sorted {n : ℕ} (hn : 0 < n)
    (hP : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y < 1 → 0 ≤ P n x y)
    {x y z : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) : 0 ≤ gTriple n x y z := by
  rcases hyz.eq_or_lt with rfl | hyz'
  · rw [gTriple_eq_zero_of_last_two_eq n hx (hx.trans hxy)]
  have hy := hx.trans hxy
  have hz := lt_of_le_of_lt hy hyz'
  have h1 : 0 ≤ x/z := div_nonneg hx hz.le
  have h2 : x/z ≤ y/z := div_le_div_of_nonneg_right hxy hz.le
  have h3 : y/z < 1 := (div_lt_one hz).mpr hyz'
  have h := mul_nonneg (pow_nonneg hz.le n) (gTriple_normalized hn h1 h2 h3 (hP _ _ h1 h2 h3))
  rw [← gTriple_scale n hz.le h1 (div_nonneg hy hz.le) zero_le_one] at h
  simpa [mul_div_cancel₀, hz.ne', mul_comm z] using h

theorem G_nonneg_of_P_nonneg (n : ℕ)
    (hP : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y < 1 → 0 ≤ P n x y) :
    ∀ a : Fin 3 → ℝ, (∀ i, 0 ≤ a i) → 0 ≤ G n a := by
  intro a ha
  by_cases hn : n = 0
  · subst n; simp [G, δ, delta_zero_degree]
  have sorted := @gTriple_sorted n (Nat.pos_of_ne_zero hn) hP
  rw [G_eq_triple]
  let x := a 0
  let y := a 1
  let z := a 2
  change 0 ≤ gTriple n x y z
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact sorted (ha 0) hxy hyz
    · rw [gTriple_swap23 n x z y]
      rcases le_total x z with hxz | hzx
      · exact sorted (ha 0) hxz hzy
      · rw [gTriple_swap12 n z x y]; exact sorted (ha 2) hzx hxy
  · rw [gTriple_swap12 n y x z]
    rcases le_total x z with hxz | hzx
    · exact sorted (ha 1) hyx hxz
    · rw [gTriple_swap23 n y z x]
      rcases le_total y z with hyz | hzy
      · exact sorted (ha 1) hyz hzx
      · rw [gTriple_swap12 n z y x]; exact sorted (ha 2) hzy hyx

/-- The determinant bound retains the sign of the triangle term. -/
theorem psd_det_three_bound (B : Matrix (Fin 3) (Fin 3) ℂ) (hB : B.PosSemidef) :
    (B 0 0).re * ‖B 1 2‖^2 + (B 1 1).re * ‖B 2 0‖^2 + (B 2 2).re * ‖B 0 1‖^2 ≤
    (B 0 0).re * (B 1 1).re * (B 2 2).re + 2*(B 0 1 * B 1 2 * B 2 0).re := by
  have h := (Complex.nonneg_iff.mp hB.det_nonneg).1
  rw [Matrix.det_fin_three] at h
  have hdiag (i : Fin 3) : (B i i).im = 0 := Complex.conj_eq_iff_im.mp (hB.1.apply i i)
  simp only [(hB.1.apply 1 0).symm, (hB.1.apply 2 0).symm, (hB.1.apply 2 1).symm,
    Complex.star_def, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.sub_re,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, hdiag] at h ⊢
  linarith only [h]


end
end RefinedBMV
