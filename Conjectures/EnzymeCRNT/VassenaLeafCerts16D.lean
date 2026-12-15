import Conjectures.EnzymeCRNT.VassenaPolyEngine
import Std.Data.TreeMap.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Conjectures.EnzymeCRNT.VassenaLeafCerts16D

open VassenaGPlus16D VassenaReduction16D VassenaFaceCore16D VassenaPolyEngine

-- Grade by a, b10, c and e4. The other axes in the plan vanish on both faces.
private def gradingAxes : List ℕ := [2, 5, 7, 13]
-- Grading the larger determinant by v6 also keeps its largest convolutions small.
private def conditionalAxes : List ℕ := gradingAxes ++ [37]

private def zeros47917 : List ℕ := [3, 19, 47, 11, 31, 17]
private def zeros43885 : List ℕ := [3, 19, 47, 11, 31, 41]

private def faceVars (axes zeros : List ℕ) (q : ℕ) : Graded :=
  if q ∈ zeros then 0 else gradedParamsVars axes q

private theorem eval_faceVars (p : Params) (axes zeros : List ℕ)
    (hz : ∀ q ∈ zeros, paramsEnv p q = 0) (q : ℕ) :
    (faceVars axes zeros q).eval (paramsEnv p) (paramsEnv p) = paramsEnv p q := by
  unfold faceVars
  split
  · exact (hz q ‹q ∈ zeros›).symm
  · rw [eval_gradedParamsVars, eval_paramsVars]

private theorem eval_faceCoefficients (p : Params) (axes zeros : List ℕ)
    (hz : ∀ q ∈ zeros, paramsEnv p q = 0) :
    (coefficients (faceVars axes zeros)).map (Graded.eval (paramsEnv p) (paramsEnv p)) =
      ⟨c1 p, c2 p, c3 p, c4 p, P5 p, P6 p, N6 p⟩ := by
  rw [Graded.eval_coefficients]
  simp_rw [eval_faceVars p axes zeros hz]
  exact coefficients_params p

private def delta2 {α : Type} [Sub α] [Mul α] (k : Coefficients α) : α :=
  k.c1 * k.c2 - k.c3

private def d0FirstFactor {α : Type} [Add α] [Sub α] [Mul α] [Pow α ℕ]
    (k : Coefficients α) : α :=
  k.c3 * delta2 k - k.c1 ^ (2 : ℕ) * k.c4 + k.c1 * k.P5

private def d0SecondFactor {α : Type} [Add α] [Sub α] [Mul α] (k : Coefficients α) : α :=
  k.c2 * delta2 k - k.c1 * k.c4 + k.P5

private def d0Products (k : Coefficients Graded) : Products :=
  [(k.c4.blocks, (d0FirstFactor k).blocks), ((-k.P5).blocks, (d0SecondFactor k).blocks)]

private def conditionalProducts (k : Coefficients Graded) : Products :=
  let c₆ := k.P6 - k.N6
  [((k.P5 * k.c4 - c₆ * k.c3).blocks, (d0FirstFactor k).blocks),
    ((-(k.P5 ^ (2 : ℕ))).blocks, (d0SecondFactor k).blocks),
    ((k.c1 * c₆).blocks, (2 * k.P5 * delta2 k - k.c1 ^ (2 : ℕ) * c₆).blocks),
    ((k.P6 - 6 * k.N6).blocks, (-(k.c1 ^ (3 : ℕ) * k.N6)).blocks)]

private theorem evalBlocks_of_graded (env : Env) (k : Graded) :
    evalBlocks env env k.blocks = k.eval env env := rfl

private theorem eval_d0Products (env : Env) (k : Coefficients Graded) :
    evalProducts env env (d0Products k) = D0Formula (k.map (Graded.eval env env)) := by
  simp only [d0Products, evalProducts, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, evalBlocks_of_graded, D0Formula, d0FirstFactor, d0SecondFactor,
    delta2, Coefficients.map, Graded.eval_add, Graded.eval_sub, Graded.eval_mul,
    Graded.eval_neg, Graded.eval_pow]
  ring

private theorem eval_conditionalProducts (env : Env) (k : Coefficients Graded) :
    evalProducts env env (conditionalProducts k) =
      conditionalHFormula (k.map (Graded.eval env env)) := by
  simp only [conditionalProducts, evalProducts, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, evalBlocks_of_graded, conditionalHFormula, HFormula, D0Formula,
    d0FirstFactor, d0SecondFactor, delta2, Coefficients.map, Graded.eval_add, Graded.eval_sub,
    Graded.eval_mul, Graded.eval_neg, Graded.eval_pow, Graded.eval_two, Graded.eval_six]
  ring

open Lean in
run_cmd
  let origin := `Conjectures.EnzymeCRNT.VassenaPolyEngine
  let here ← getCurrNamespace
  for name in [`mergeRows, `cauchyRow] do
    modifyEnv fun env => addAlias env (here ++ name) (mkPrivateNameCore origin (origin ++ name))

-- A right factor can be reused at many grades. Index its rows once and keep
-- duplicate grades in list order so the existing sparse merges are unchanged.
private def gradeIndex : Blocks → Std.TreeMap ℕ (List Poly)
  | [] => ∅
  | (key, block) :: rest =>
    let index := gradeIndex rest
    index.insert key (block :: index.getD key [])

private theorem gradeIndex_getD (q : Blocks) (key : ℕ) :
    (gradeIndex q).getD key [] = q.filterMap (fun (k, c) => if k == key then some c else none) := by
  induction q with
  | nil => simp [gradeIndex]
  | cons row rest ih =>
    obtain ⟨k, c⟩ := row
    by_cases h : k = key
    · subst k
      simp [gradeIndex, Std.TreeMap.getD_insert_self, ih]
    · simp [gradeIndex, Std.TreeMap.getD_insert, h, ih]

private def indexedAt (key : ℕ) (p q : Blocks) : Poly :=
  let index := gradeIndex q
  mergeRows 32 (p.flatMap fun (a, u) =>
    if a = 0 then
      if key = 0 then q.map fun t => u * t.2 else []
    else if key % a = 0 then
      (index.getD (key / a) []).map (u * ·)
    else [])

private theorem indexedAt_eq (key : ℕ) (p q : Blocks) : indexedAt key p q = cauchyAt key p q := by
  simp only [indexedAt, cauchyAt]
  apply congrArg (mergeRows 32)
  apply congrArg (fun row => p.flatMap row)
  funext entry
  obtain ⟨a, u⟩ := entry
  by_cases ha : a = 0
  · simp [cauchyRow, ha]
  · by_cases hm : key % a = 0
    · simp only [cauchyRow, ha, hm, ite_false, ite_true, gradeIndex_getD, List.map_filterMap]
      congr 1
      funext ⟨b, v⟩
      by_cases h : b == key / a <;> simp [h]
    · simp [cauchyRow, ha, hm]

private def indexedSumAt (key : ℕ) (ps : Products) : Poly :=
  mergeRows 32 (ps.map fun (p, q) => indexedAt key p q)

private theorem indexedSumAt_eq (key : ℕ) (ps : Products) :
    indexedSumAt key ps = cauchySumAt key ps := by
  simp only [indexedSumAt, cauchySumAt, indexedAt_eq]

private def keyCheck (ps : Products) (keys : List ℕ) : Bool :=
  keys.all fun key => allNonneg (indexedSumAt key ps)

private def indexedCheck (ps : Products) : Bool := keyCheck ps (indexedCauchyKeys ps)

private theorem evalProducts_nonneg_of_check (env : Env) (henv : ∀ q, 0 ≤ env q) (ps : Products)
    (checked : indexedCheck ps = true) : 0 ≤ evalProducts env env ps := by
  apply evalProducts_nonneg_indexed _ _ henv henv
  simpa only [indexedCheck, keyCheck, indexedSumAt_eq] using checked

private theorem indexedCheck_of_keys (ps : Products) (keys : List ℕ)
    (hkeys : indexedCauchyKeys ps = keys) (checked : keyCheck ps keys = true) :
    indexedCheck ps = true :=
  show keyCheck ps (indexedCauchyKeys ps) = true from hkeys.symm ▸ checked

private def sortedSubset : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => true
  | _ + 1, _ :: _, [] => false
  | fuel + 1, a :: p, b :: q =>
    bif a == b then sortedSubset fuel p (b :: q)
    else bif Nat.blt b a then sortedSubset fuel (a :: p) q else false

private theorem sortedSubset_sound (fuel : ℕ) (p q : List ℕ)
    (checked : sortedSubset fuel p q = true) : p ⊆ q := by
  induction fuel generalizing p q with
  | zero => cases checked
  | succ fuel ih =>
    cases p with
    | nil => exact List.nil_subset _
    | cons a p =>
      cases q with
      | nil => cases checked
      | cons b q =>
        by_cases h : a = b
        · subst b
          simp only [sortedSubset, beq_self_eq_true, Bool.cond_true] at checked
          exact List.cons_subset.mpr ⟨List.mem_cons_self, ih p (a :: q) checked⟩
        · simp only [sortedSubset, beq_eq_false_iff_ne.mpr h, Bool.cond_false] at checked
          cases hlt : Nat.blt b a with
          | false => simp [hlt] at checked
          | true =>
            simp only [hlt, Bool.cond_true] at checked
            intro key hkey
            exact List.mem_cons_of_mem _ (ih (a :: p) q checked hkey)

private def mergeKeys : ℕ → List ℕ → List ℕ → List ℕ
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, p, [] => p
  | fuel + 1, a :: p, b :: q =>
    bif Nat.ble a b then a :: mergeKeys fuel p (b :: q)
    else b :: mergeKeys fuel (a :: p) q

private theorem mem_mergeKeys (key fuel : ℕ) (p q : List ℕ) :
    key ∈ mergeKeys fuel p q ↔ key ∈ p ∨ key ∈ q := by
  induction fuel generalizing p q with
  | zero => simp [mergeKeys]
  | succ fuel ih =>
    rcases p with _ | ⟨a, p⟩
    · simp [mergeKeys]
    rcases q with _ | ⟨b, q⟩
    · simp [mergeKeys]
    cases hp : Nat.ble a b <;> simp only [mergeKeys, hp, Bool.cond_false, Bool.cond_true,
      List.mem_cons, ih] <;> tauto

private def mergeKeyPairs : List (List ℕ) → List (List ℕ)
  | p :: q :: rest => mergeKeys (p.length + q.length) p q :: mergeKeyPairs rest
  | rest => rest

private theorem mem_mergeKeyPairs (key : ℕ) (rows : List (List ℕ)) :
    key ∈ (mergeKeyPairs rows).flatten ↔ key ∈ rows.flatten := by
  match rows with
  | [] | [_] => rfl
  | p :: q :: rest =>
    simp only [mergeKeyPairs, List.flatten_cons, List.mem_append, mem_mergeKeys,
      mem_mergeKeyPairs key rest, or_assoc]

private def sortKeyRows : ℕ → List (List ℕ) → List ℕ
  | 0, rows => rows.flatten
  | fuel + 1, rows => sortKeyRows fuel (mergeKeyPairs rows)

private theorem mem_sortKeyRows (key fuel : ℕ) (rows : List (List ℕ)) :
    key ∈ sortKeyRows fuel rows ↔ key ∈ rows.flatten := by
  induction fuel generalizing rows with
  | zero => rfl
  | succ fuel ih => simp only [sortKeyRows, ih, mem_mergeKeyPairs]

private def sortKeys (keys : List ℕ) : List ℕ :=
  sortKeyRows 24 (keys.map fun key => [key])

private theorem mem_sortKeys (key : ℕ) (keys : List ℕ) : key ∈ sortKeys keys ↔ key ∈ keys := by
  rw [sortKeys, mem_sortKeyRows]
  induction keys with
  | nil => simp
  | cons a keys ih => simp [ih]

private def supportCheck (keys : List ℕ) (p q : Blocks) : Bool :=
  let needed := sortKeys (p.flatMap fun a => q.map fun b => a.1 * b.1)
  sortedSubset (needed.length + keys.length + 1) needed keys

private def GradeCovered (keys : List ℕ) (p q : Blocks) : Prop :=
  ∀ a ∈ p, ∀ b ∈ q, a.1 * b.1 ∈ keys

private theorem supportCheck_sound (keys : List ℕ) (p q : Blocks)
    (checked : supportCheck keys p q = true) : GradeCovered keys p q := by
  intro a ha b hb
  apply sortedSubset_sound _ _ _ checked
  rw [mem_sortKeys]
  exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map_of_mem hb⟩

private theorem support_take_drop (keys : List ℕ) (p q : Blocks) (offset count : ℕ)
    (head : supportCheck keys ((p.drop offset).take count) q = true)
    (tail : GradeCovered keys (p.drop (offset + count)) q) : GradeCovered keys (p.drop offset) q := by
  intro a ha b hb
  have hm : a ∈ (p.drop offset).take count ++ (p.drop offset).drop count := by simpa using ha
  rcases List.mem_append.mp hm with hm | hm
  · exact supportCheck_sound _ _ _ head a hm b hb
  · rw [List.drop_drop] at hm
    exact tail a hm b hb

private def factorAt (ps : Products) (index : ℕ) : Blocks × Blocks :=
  ps[index]?.getD ([], [])

private theorem indexedCheck_of_support (ps : Products) (keys : List ℕ)
    (covers : ∀ i < ps.length, GradeCovered keys (factorAt ps i).1 (factorAt ps i).2)
    (checked : keyCheck ps keys = true) : indexedCheck ps = true := by
  apply List.all_eq_true.mpr
  intro key hkey
  have hc := (mem_indexedCauchyKeys key ps).mp hkey
  rw [cauchyKeys, List.mem_dedup] at hc
  obtain ⟨⟨p, q⟩, hpq, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
  obtain ⟨i, hi, hpairs⟩ := List.mem_iff_getElem.mp hpq
  have hs := covers i hi
  simp only [factorAt, List.getElem?_eq_getElem hi, hpairs, Option.getD_some] at hs
  exact List.all_eq_true.mp checked _ (hs a ha b hb)

private def checkRange (ps : Products) (keys : List ℕ) (offset count : ℕ) : Bool :=
  keyCheck ps ((keys.drop offset).take count)

private theorem check_take_drop (ps : Products) (keys : List ℕ) (offset count : ℕ)
    (head : checkRange ps keys offset count = true)
    (tail : keyCheck ps (keys.drop (offset + count)) = true) :
    keyCheck ps (keys.drop offset) = true := by
  have htail : keyCheck ps ((keys.drop offset).drop count) = true := by
    rwa [List.drop_drop]
  unfold checkRange at head
  unfold keyCheck at *
  conv_lhs => rw [← List.take_append_drop count (keys.drop offset)]
  simp only [List.all_append, head, htail, Bool.and_self]

private theorem optionalProduct_eq {x y : Option (Blocks × Blocks)}
    (left : x.map Prod.fst = y.map Prod.fst) (right : x.map Prod.snd = y.map Prod.snd) :
    x = y := by
  cases x <;> cases y <;> simp_all [Prod.ext_iff]

-- Compile candidate factors for reuse across the coefficient blocks. The
-- candidate is used only after the kernel checks its equality to the formula.
local macro "product_candidate% " t:term : term =>
  `(by_elab return Lean.toExpr ($t : Products))

open Lean in
private def quoteCoefficients (k : Coefficients Graded) : Expr :=
  let graded := Lean.mkConst ``Graded
  let quoteGraded (g : Graded) := mkApp (Lean.mkConst ``Graded.mk) (toExpr g.blocks)
  mkAppN (Lean.mkConst ``Coefficients.mk)
    #[graded, quoteGraded k.c1, quoteGraded k.c2, quoteGraded k.c3, quoteGraded k.c4,
      quoteGraded k.P5, quoteGraded k.P6, quoteGraded k.N6]

local macro "coefficient_candidate% " t:term : term =>
  `(by_elab return quoteCoefficients $t)

local macro "key_candidate% " t:term : term =>
  `(by_elab return Lean.toExpr ($t : List Nat))

-- Leave closed reduction to the kernel at declaration checking time.
open Lean Meta Elab Tactic in
local elab "replay_equality" : tactic => do
  let goal ← getMainGoal
  let some (_, _, rhs) := (← goal.getType).eq? | throwError "Expected a closed equation"
  goal.assign (← mkEqRefl rhs)

private def convolutionSizes (ps : Products) : Std.TreeMap ℕ ℕ :=
  ps.foldl (fun index (p, q) =>
    p.foldl (fun index a => q.foldl (fun index b =>
      let key := a.1 * b.1
      index.insert key (index.getD key 0 + a.2.length * b.2.length)) index) index) ∅

-- The size estimate only chooses where to cut the list of grades. The
-- returned triples give the offset, number of grades, and estimated work.
private def batchLayout (ps : Products) (keys : List ℕ) (width budget : ℕ) : List (ℕ × ℕ × ℕ) :=
  let sizes := convolutionSizes ps
  let (done, offset, count, work) := keys.foldl (fun (done, offset, count, work) key =>
    let cost := sizes.getD key 0
    if count > 0 ∧ (count = width ∨ work + cost > budget) then
      ((offset, count, work) :: done, offset + count, 1, cost)
    else
      (done, offset, count + 1, work + cost)) ([], 0, 0, 0)
  if count = 0 then done.reverse else ((offset, count, work) :: done).reverse

-- Each theorem is checked in the kernel. The continuation at the end of the
-- list covers any remaining grades, and the joins enforce consecutive cuts.
open Lean Elab Command Term Meta in
private def replayGradeBatches (name psName keysName : Name)
    (plan : List (Nat × Nat × Nat)) : CommandElabM Unit := do
  let result := mkIdent name
  let ps := mkIdent psName
  let keys := mkIdent keysName
  let partName (offset : Nat) := mkIdent (result.getId.appendAfter s!"_batch_{offset}")
  for (offset, count, _) in plan.mergeSort (fun x y => x.2.2 ≥ y.2.2) do
    let atOffset : TSyntax `term := ⟨Syntax.mkNumLit (toString offset)⟩
    let length : TSyntax `term := ⟨Syntax.mkNumLit (toString count)⟩
    let part := partName offset
    elabCommand (← `(private theorem $part :
      checkRange $ps $keys $atOffset $length = true := by replay_equality))
  let stop := (plan.getLast?.map fun (offset, count, _) => offset + count).getD 0
  let limit : TSyntax `term := ⟨Syntax.mkNumLit (toString stop)⟩
  let tailName := mkIdent (result.getId.appendAfter "_tail")
  elabCommand (← `(private theorem $tailName :
    keyCheck $ps (List.drop $limit $keys) = true := by replay_equality))
  let mut suffix := tailName
  for (offset, count, _) in plan.reverse do
    let atOffset : TSyntax `term := ⟨Syntax.mkNumLit (toString offset)⟩
    let length : TSyntax `term := ⟨Syntax.mkNumLit (toString count)⟩
    let part := partName offset
    let joined := mkIdent (result.getId.appendAfter s!"_suffix_{offset}")
    elabCommand (← `(private theorem $joined :
      keyCheck $ps (List.drop $atOffset $keys) = true :=
      check_take_drop $ps $keys $atOffset $length $part $suffix))
    suffix := joined
  elabCommand (← `(private theorem $result : keyCheck $ps $keys = true := $suffix))

open Lean Elab Command Term Meta in
private def replayGradeSupport (name psName keysName : Name)
    (i step length : Nat) : CommandElabM Unit := do
  let result := mkIdent name
  let ps := mkIdent psName
  let keys := mkIdent keysName
  let index : TSyntax `term := ⟨Syntax.mkNumLit (toString i)⟩
  let width : TSyntax `term := ⟨Syntax.mkNumLit (toString step)⟩
  let p ← `((factorAt $ps $index).1)
  let q ← `((factorAt $ps $index).2)
  if step = 0 then throwError "Expected a positive batch width"
  let limit : TSyntax `term := ⟨Syntax.mkNumLit (toString (length / step * step))⟩
  let tailCheck := mkIdent (result.getId.appendAfter "_tail_check")
  let tail := mkIdent (result.getId.appendAfter "_tail")
  elabCommand (← `(private theorem $tailCheck :
    supportCheck $keys (List.drop $limit $p) $q = true := by replay_equality))
  elabCommand (← `(private theorem $tail : GradeCovered $keys (List.drop $limit $p) $q :=
    supportCheck_sound $keys (List.drop $limit $p) $q $tailCheck))
  let mut suffix := tail
  for batch in (List.range (length / step)).reverse do
    let offset := batch * step
    let atOffset : TSyntax `term := ⟨Syntax.mkNumLit (toString offset)⟩
    let part := mkIdent (result.getId.appendAfter s!"_batch_{offset}")
    let joined := mkIdent (result.getId.appendAfter s!"_suffix_{offset}")
    elabCommand (← `(private theorem $part :
      supportCheck $keys (List.take $width (List.drop $atOffset $p)) $q = true :=
      by replay_equality))
    elabCommand (← `(private theorem $joined : GradeCovered $keys (List.drop $atOffset $p) $q :=
      support_take_drop $keys $p $q $atOffset $width $part $suffix))
    suffix := joined
  elabCommand (← `(private theorem $result : GradeCovered $keys $p $q := $suffix))

section KernelChecks

set_option Elab.async false
set_option maxRecDepth 120000
set_option maxHeartbeats 0

private def products47917 : Products :=
  product_candidate% (d0Products (coefficients (faceVars gradingAxes zeros47917)))

private theorem products47917_eq :
    d0Products (coefficients (faceVars gradingAxes zeros47917)) = products47917 := by
  replay_equality

private def keys47917 : List ℕ := key_candidate% (indexedCauchyKeys products47917)

private theorem keys47917_eq : indexedCauchyKeys products47917 = keys47917 := by
  replay_equality

run_cmd
  replayGradeBatches `checkedKeys47917 `products47917 `keys47917
    (batchLayout products47917 keys47917 32 60000)

private theorem checked47917 : indexedCheck products47917 = true :=
  indexedCheck_of_keys products47917 keys47917 keys47917_eq checkedKeys47917

private def coefficients43885 : Coefficients Graded :=
  coefficient_candidate% (coefficients (faceVars conditionalAxes zeros43885))

private theorem coefficients43885_eq :
    coefficients (faceVars conditionalAxes zeros43885) = coefficients43885 := by
  replay_equality

private def products43885Spec : Products := conditionalProducts coefficients43885

private def products43885 : Products := product_candidate% products43885Spec

-- Validate the factors separately to release the kernel's conversion cache
-- between the closed sparse calculations.
private theorem product43885_0_left :
    products43885Spec[0]?.map Prod.fst = products43885[0]?.map Prod.fst := by replay_equality
private theorem product43885_0_right :
    products43885Spec[0]?.map Prod.snd = products43885[0]?.map Prod.snd := by replay_equality
private theorem product43885_1_left :
    products43885Spec[1]?.map Prod.fst = products43885[1]?.map Prod.fst := by replay_equality
private theorem product43885_1_right :
    products43885Spec[1]?.map Prod.snd = products43885[1]?.map Prod.snd := by replay_equality
private theorem product43885_2_left :
    products43885Spec[2]?.map Prod.fst = products43885[2]?.map Prod.fst := by replay_equality
private theorem product43885_2_right :
    products43885Spec[2]?.map Prod.snd = products43885[2]?.map Prod.snd := by replay_equality
private theorem product43885_3_left :
    products43885Spec[3]?.map Prod.fst = products43885[3]?.map Prod.fst := by replay_equality
private theorem product43885_3_right :
    products43885Spec[3]?.map Prod.snd = products43885[3]?.map Prod.snd := by replay_equality

private theorem products43885Spec_eq : products43885Spec = products43885 := by
  apply List.ext_getElem (by rfl)
  intro i hi hi'
  have hbound : i < 4 := hi
  have he : products43885Spec[i]? = products43885[i]? := by
    interval_cases i
    · exact optionalProduct_eq product43885_0_left product43885_0_right
    · exact optionalProduct_eq product43885_1_left product43885_1_right
    · exact optionalProduct_eq product43885_2_left product43885_2_right
    · exact optionalProduct_eq product43885_3_left product43885_3_right
  exact Option.some.inj (by simpa only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] using he)

private theorem products43885_eq :
    conditionalProducts (coefficients (faceVars conditionalAxes zeros43885)) = products43885 :=
  (congrArg conditionalProducts coefficients43885_eq).trans products43885Spec_eq

private def keys43885 : List ℕ :=
  key_candidate% ((indexedCauchyKeys products43885).mergeSort (· ≤ ·))

run_cmd
  replayGradeSupport `support43885_0 `products43885 `keys43885 0 8
    (factorAt products43885 0).1.length
run_cmd
  replayGradeSupport `support43885_1 `products43885 `keys43885 1 8
    (factorAt products43885 1).1.length
run_cmd
  replayGradeSupport `support43885_2 `products43885 `keys43885 2 8
    (factorAt products43885 2).1.length
run_cmd
  replayGradeSupport `support43885_3 `products43885 `keys43885 3 8
    (factorAt products43885 3).1.length

private theorem support43885 (i : ℕ) (hi : i < products43885.length) :
    GradeCovered keys43885 (factorAt products43885 i).1 (factorAt products43885 i).2 := by
  have hbound : i < 4 := hi
  interval_cases i
  · exact support43885_0
  · exact support43885_1
  · exact support43885_2
  · exact support43885_3

run_cmd
  replayGradeBatches `checkedKeys43885 `products43885 `keys43885
    (batchLayout products43885 keys43885 32 45000)

private theorem checked43885 : indexedCheck products43885 = true :=
  indexedCheck_of_support products43885 keys43885 support43885 checkedKeys43885

end KernelChecks

theorem leaf47917_D0Plus_nonneg (p : Params) (hp : CorePositive p)
    (hz : p.b4 = 0 ∧ p.f10 = 0 ∧ p.y11 = 0 ∧ p.e1 = 0 ∧ p.v5 = 0 ∧ p.f7 = 0) :
    0 ≤ D0Plus p := by
  obtain ⟨hb4, hf10, hy11, he1, hv5, hf7⟩ := hz
  have hzero : ∀ q ∈ zeros47917, paramsEnv p q = 0 := by
    intro q hq
    simp only [zeros47917, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have cert : indexedCheck (d0Products (coefficients (faceVars gradingAxes zeros47917))) = true :=
    products47917_eq.symm ▸ checked47917
  have h := evalProducts_nonneg_of_check (paramsEnv p) (paramsEnv_nonneg hp) _ cert
  rw [eval_d0Products, eval_faceCoefficients p gradingAxes zeros47917 hzero] at h
  exact h

theorem leaf47917_R_uPlus_ge_N6 (p : Params) (hp : CorePositive p)
    (hz : p.b4 = 0 ∧ p.f10 = 0 ∧ p.y11 = 0 ∧ p.e1 = 0 ∧ p.v5 = 0 ∧ p.f7 = 0) :
    N6 p ≤ P6 p → N6 p ≤ R p (uPlus p) := fun h =>
  h.trans (R_uPlus_ge_of_D0Plus_nonneg_corePositive p hp (leaf47917_D0Plus_nonneg p hp hz))

theorem leaf47661_D0Plus_nonneg (p : Params) (hp : CorePositive p)
    (hz : p.b4 = 0 ∧ p.f10 = 0 ∧ p.y11 = 0 ∧ p.u2 = 0 ∧ p.v5 = 0 ∧ p.e1 = 0 ∧ p.f7 = 0) :
    0 ≤ D0Plus p := by
  obtain ⟨hb4, hf10, hy11, _, hv5, he1, hf7⟩ := hz
  exact leaf47917_D0Plus_nonneg p hp ⟨hb4, hf10, hy11, he1, hv5, hf7⟩

theorem leaf47661_R_uPlus_ge_N6 (p : Params) (hp : CorePositive p)
    (hz : p.b4 = 0 ∧ p.f10 = 0 ∧ p.y11 = 0 ∧ p.u2 = 0 ∧ p.v5 = 0 ∧ p.e1 = 0 ∧ p.f7 = 0) :
    N6 p ≤ P6 p → N6 p ≤ R p (uPlus p) := fun h =>
  h.trans (R_uPlus_ge_of_D0Plus_nonneg_corePositive p hp (leaf47661_D0Plus_nonneg p hp hz))

theorem leaf43885_conditionalH_nonneg (p : Params) (hp : CorePositive p)
    (hz : p.b4 = 0 ∧ p.f10 = 0 ∧ p.y11 = 0 ∧ p.e1 = 0 ∧ p.v5 = 0 ∧ p.x8 = 0) :
    0 ≤ conditionalH p := by
  obtain ⟨hb4, hf10, hy11, he1, hv5, hx8⟩ := hz
  have hzero : ∀ q ∈ zeros43885, paramsEnv p q = 0 := by
    intro q hq
    simp only [zeros43885, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have cert : indexedCheck (conditionalProducts (coefficients (faceVars conditionalAxes zeros43885))) =
      true :=
    products43885_eq.symm ▸ checked43885
  have h := evalProducts_nonneg_of_check (paramsEnv p) (paramsEnv_nonneg hp) _ cert
  rw [eval_conditionalProducts, eval_faceCoefficients p conditionalAxes zeros43885 hzero] at h
  exact h

theorem leaf43885_R_uPlus_ge_N6 (p : Params) (hp : CorePositive p)
    (hz : p.b4 = 0 ∧ p.f10 = 0 ∧ p.y11 = 0 ∧ p.e1 = 0 ∧ p.v5 = 0 ∧ p.x8 = 0) :
    6 * N6 p ≤ P6 p → N6 p ≤ R p (uPlus p) := fun h =>
  R_uPlus_ge_N6_of_conditionalH_nonneg_corePositive p hp h (leaf43885_conditionalH_nonneg p hp hz)

theorem leaf43629_conditionalH_nonneg (p : Params) (hp : CorePositive p)
    (hz : p.b4 = 0 ∧ p.f10 = 0 ∧ p.y11 = 0 ∧ p.u2 = 0 ∧ p.v5 = 0 ∧ p.e1 = 0 ∧ p.x8 = 0) :
    0 ≤ conditionalH p := by
  obtain ⟨hb4, hf10, hy11, _, hv5, he1, hx8⟩ := hz
  exact leaf43885_conditionalH_nonneg p hp ⟨hb4, hf10, hy11, he1, hv5, hx8⟩

theorem leaf43629_R_uPlus_ge_N6 (p : Params) (hp : CorePositive p)
    (hz : p.b4 = 0 ∧ p.f10 = 0 ∧ p.y11 = 0 ∧ p.u2 = 0 ∧ p.v5 = 0 ∧ p.e1 = 0 ∧ p.x8 = 0) :
    6 * N6 p ≤ P6 p → N6 p ≤ R p (uPlus p) := fun h =>
  R_uPlus_ge_N6_of_conditionalH_nonneg_corePositive p hp h (leaf43629_conditionalH_nonneg p hp hz)

end Conjectures.EnzymeCRNT.VassenaLeafCerts16D
