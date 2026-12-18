import Conjectures.RefinedBMV.Phase6R1N1.Foundation

-- Marked-word double counting from RefinedBMV/lean/Foundation.lean.
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace RefinedBMV.Phase6R1N1
open Matrix
noncomputable section
variable {d : ℕ}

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

private theorem blocks_prod (l : List ℕ) (A B : Mat d) :
    ((blocks l).map (fun b => if b then B else A)).prod =
      (l.map (fun k => B * A ^ k)).prod := by
  induction l with
  | nil => rfl
  | cons k l ih => simp [blocks_cons, ih, mul_assoc]

private theorem trace_rotate (l : List (Mat d)) (k : ℕ) : (l.rotate k).prod.trace = l.prod.trace := by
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

private theorem bitSet_prod {p : ℕ} (l : List Bool) (hl : l.length = p) (A B : Mat d) :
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

private def compTrace {m : ℕ} (A B : Mat d) (c : Fin m → ℕ) : ℂ :=
  ((List.finRange m).map (fun j => B * A ^ c j)).prod.trace

/-- Double-count the sum of traces over marked words. Each word occurs `m` times
and each composition occurs `n + m` times, with equal traces by cyclicity. -/
theorem wordAvg_eq_compAvg (n m : ℕ) (hm : 1 ≤ m) (A B : Mat d) :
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


end
end RefinedBMV.Phase6R1N1
