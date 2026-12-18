import Mathlib.Tactic.NormNum.Prime
import Conjectures.EnzymeCRNT.VassenaFaceCore16D

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Conjectures.EnzymeCRNT.VassenaPolyEngine

open VassenaBoundary15D VassenaGPlus16D VassenaReduction16D VassenaFaceCore16D

/-- A sparse polynomial. A variable is indexed by a prime, and a monomial key is
the product of its variable indices with multiplicity. Multiplying keys uses
one exact natural multiplication, and does not require an exponent bound. -/
abbrev Poly := List (ℕ × ℤ)

abbrev Env := ℕ → ℝ

/-- A zero key evaluates to zero. The empty product has key one. -/
noncomputable def monomial (env : Env) (key : ℕ) : ℝ :=
  if key = 0 then 0 else (key.primeFactorsList.map env).prod

@[simp] theorem monomial_one (env : Env) : monomial env 1 = 1 := by
  simp [monomial]

theorem monomial_prime (env : Env) {q : ℕ} (hq : q.Prime) : monomial env q = env q := by
  simp [monomial, hq.ne_zero, Nat.primeFactorsList_prime hq]

@[simp] theorem monomial_mul (env : Env) (a b : ℕ) :
    monomial env (a * b) = monomial env a * monomial env b := by
  by_cases ha : a = 0
  · simp [ha, monomial]
  by_cases hb : b = 0
  · simp [hb, monomial]
  simp only [monomial, ha, hb, mul_ne_zero ha hb, ite_false]
  rw [← List.prod_append, ← List.map_append]
  exact ((Nat.perm_primeFactorsList_mul ha hb).map env).prod_eq

theorem monomial_nonneg (env : Env) (h : ∀ q, 0 ≤ env q) (key : ℕ) :
    0 ≤ monomial env key := by
  simp only [monomial]
  split
  · exact le_rfl
  · apply List.prod_nonneg
    intro x hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
    exact h q

noncomputable def eval (env : Env) (p : Poly) : ℝ :=
  (p.map fun t => (t.2 : ℝ) * monomial env t.1).sum

def ofInt (c : ℤ) : Poly := if c == 0 then [] else [(1, c)]
def ofNat (c : ℕ) : Poly := ofInt c
def var (q : ℕ) : Poly := [(q, 1)]
def scale (c : ℤ) (p : Poly) : Poly := p.map fun (q, d) => (q, c * d)
def neg (p : Poly) : Poly := p.map fun (q, c) => (q, -c)

/-- Merge lists ordered by monomial key. The fallback preserves evaluation and
allows a fixed recursion budget without imposing a size limit on the inputs. -/
private def mergeWith {α : Type} (plus : α → α → α) (isZero : α → Bool) :
    ℕ → List (ℕ × α) → List (ℕ × α) → List (ℕ × α) :=
  Nat.rec (· ++ ·) (fun _ recur p q =>
    match p, q with
    | [], q => q
    | p, [] => p
    | (a, c) :: as, (b, d) :: bs =>
      bif a == b then
        let e := plus c d
        bif isZero e then recur as bs else (a, e) :: recur as bs
      else bif Nat.blt a b then
        (a, c) :: recur as q
      else
        (b, d) :: recur p bs)

private def mergeRev {α : Type} (plus : α → α → α) (isZero : α → Bool)
    (fuel : ℕ) (p q acc : List (ℕ × α)) : List (ℕ × α) :=
  match fuel with
  | 0 => acc.reverseAux (p ++ q)
  | n + 1 =>
    match p, q with
    | [], q => acc.reverseAux q
    | p, [] => acc.reverseAux p
    | (a, c) :: as, (b, d) :: bs =>
      bif a == b then
        let e := plus c d
        bif isZero e then mergeRev plus isZero n as bs acc
        else mergeRev plus isZero n as bs ((a, e) :: acc)
      else bif Nat.blt a b then
        mergeRev plus isZero n as q ((a, c) :: acc)
      else
        mergeRev plus isZero n p bs ((b, d) :: acc)
termination_by structural fuel

private theorem mergeRev_eq {α : Type} (plus : α → α → α) (isZero : α → Bool)
    (fuel : ℕ) (p q acc : List (ℕ × α)) :
    mergeRev plus isZero fuel p q acc = acc.reverse ++ mergeWith plus isZero fuel p q := by
  induction fuel generalizing p q acc with
  | zero => exact List.reverseAux_eq_append
  | succ n ih =>
    rcases p with _ | ⟨⟨a, c⟩, p⟩
    · exact List.reverseAux_eq_append
    rcases q with _ | ⟨⟨b, d⟩, q⟩
    · exact List.reverseAux_eq_append
    change (bif a == b then
        bif isZero (plus c d) then mergeRev plus isZero n p q acc
        else mergeRev plus isZero n p q ((a, plus c d) :: acc)
      else bif Nat.blt a b then mergeRev plus isZero n p ((b, d) :: q) ((a, c) :: acc)
      else mergeRev plus isZero n ((a, c) :: p) q ((b, d) :: acc)) =
      acc.reverse ++ (bif a == b then
        bif isZero (plus c d) then mergeWith plus isZero n p q
        else (a, plus c d) :: mergeWith plus isZero n p q
      else bif Nat.blt a b then (a, c) :: mergeWith plus isZero n p ((b, d) :: q)
      else (b, d) :: mergeWith plus isZero n ((a, c) :: p) q)
    simp only [ih, List.reverse_cons, List.append_assoc, List.singleton_append]
    cases a == b <;> cases isZero (plus c d) <;> cases Nat.blt a b <;> rfl

private def intZero : ℤ → Bool
  | .ofNat 0 => true
  | _ => false

private def merge (fuel : ℕ) (p q : Poly) := mergeRev Int.add intZero fuel p q []

def add (p q : Poly) : Poly := merge (p.length + q.length) p q
def sub (p q : Poly) : Poly := add p (neg q)

private def row (q : ℕ) (c : ℤ) (p : Poly) : Poly :=
  p.map fun (r, d) => (q * r, c * d)

private def mergePairs : List Poly → List Poly
  | p :: q :: rest => add p q :: mergePairs rest
  | rest => rest

/-- Merge translated multiplication rows in a balanced tree. -/
private def mergeRows : ℕ → List Poly → Poly :=
  Nat.rec List.flatten (fun _ recur rows =>
    match rows with
    | [] => []
    | [p] => p
    | p :: q :: rest => recur (add p q :: mergePairs rest))

def mul (p q : Poly) : Poly := mergeRows 32 (p.map fun (a, c) => row a c q)

def pow (p : Poly) (n : ℕ) : Poly :=
  n.rec (ofNat 1) fun _ acc => mul p acc

instance : Zero Poly := ⟨[]⟩
instance : One Poly := ⟨ofNat 1⟩
instance (n : ℕ) : OfNat Poly n := ⟨ofNat n⟩
instance : Add Poly := ⟨add⟩
instance : Sub Poly := ⟨sub⟩
instance : Mul Poly := ⟨mul⟩
instance : Neg Poly := ⟨neg⟩
instance : Pow Poly ℕ := ⟨pow⟩

@[simp] theorem eval_nil (env : Env) : eval env [] = 0 := rfl

@[simp] theorem eval_cons (env : Env) (key : ℕ) (c : ℤ) (p : Poly) :
    eval env ((key, c) :: p) = (c : ℝ) * monomial env key + eval env p := rfl

@[simp] theorem eval_append (env : Env) (p q : Poly) :
    eval env (p ++ q) = eval env p + eval env q := by
  simp [eval]

@[simp] theorem eval_ofInt (env : Env) (c : ℤ) : eval env (ofInt c) = c := by
  by_cases h : c = 0 <;> simp [ofInt, h]

@[simp] theorem eval_ofNat (env : Env) (c : ℕ) : eval env (ofNat c) = c := by
  simp [ofNat]

@[simp] theorem eval_natCast (env : Env) (c : ℕ) : eval env (OfNat.ofNat c) = c :=
  eval_ofNat env c

theorem eval_var (env : Env) {q : ℕ} (hq : q.Prime) : eval env (var q) = env q := by
  simp [var, monomial_prime env hq]

@[simp] theorem eval_scale (env : Env) (c : ℤ) (p : Poly) :
    eval env (scale c p) = (c : ℝ) * eval env p := by
  induction p with
  | nil => simp [scale]
  | cons t p ih =>
    rcases t with ⟨k, d⟩
    simp only [scale, List.map_cons, eval_cons, Int.cast_mul] at *
    rw [ih]
    ring

@[simp] theorem eval_neg (env : Env) (p : Poly) : eval env (-p) = -eval env p := by
  induction p with
  | nil => exact (neg_zero).symm
  | cons t p ih =>
    rcases t with ⟨k, c⟩
    change eval env ((k, -c) :: -p) = -eval env ((k, c) :: p)
    simp [ih, add_comm]

private theorem sum_mergeWith {α : Type} (plus : α → α → α) (isZero : α → Bool)
    (value : ℕ → α → ℝ)
    (hplus : ∀ k c d, value k (plus c d) = value k c + value k d)
    (hzero : ∀ k c, isZero c = true → value k c = 0)
    (fuel : ℕ) (p q : List (ℕ × α)) :
    ((mergeWith plus isZero fuel p q).map fun t => value t.1 t.2).sum =
      (p.map fun t => value t.1 t.2).sum + (q.map fun t => value t.1 t.2).sum := by
  induction fuel generalizing p q with
  | zero => simp [mergeWith]
  | succ n ih =>
    cases p with
    | nil => simp [mergeWith]
    | cons a p =>
      cases q with
      | nil => simp [mergeWith]
      | cons b q =>
        obtain ⟨k, c⟩ := a
        obtain ⟨l, d⟩ := b
        let s := fun (xs : List (ℕ × α)) => (xs.map fun t => value t.1 t.2).sum
        change s
          (bif k == l then
            bif isZero (plus c d) then mergeWith plus isZero n p q
            else (k, plus c d) :: mergeWith plus isZero n p q
          else bif Nat.blt k l then
            (k, c) :: mergeWith plus isZero n p ((l, d) :: q)
          else
            (l, d) :: mergeWith plus isZero n ((k, c) :: p) q) =
          value k c + s p + (value l d + s q)
        by_cases h : k = l
        · subst l
          simp only [beq_self_eq_true, Bool.cond_true]
          cases hz : isZero (plus c d)
          · simp only [Bool.cond_false, s, List.map_cons, List.sum_cons, hplus, ih]
            ring
          · have hz' := (hplus k c d).symm.trans (hzero k (plus c d) hz)
            simp only [Bool.cond_true, s, ih]
            linear_combination -hz'
        · simp only [beq_eq_false_iff_ne.mpr h, Bool.cond_false]
          cases hl : Nat.blt k l
          · simp only [Bool.cond_false, s, List.map_cons, List.sum_cons, ih]
            ring
          · simp only [Bool.cond_true, s, List.map_cons, List.sum_cons, ih]
            ring

private theorem eval_merge (env : Env) (fuel : ℕ) (p q : Poly) :
    eval env (merge fuel p q) = eval env p + eval env q := by
  rw [merge, mergeRev_eq, List.reverse_nil, List.nil_append]
  apply sum_mergeWith Int.add intZero (fun k c => (c : ℝ) * monomial env k)
  · intro k c d
    change ((c + d : ℤ) : ℝ) * monomial env k = _
    push_cast
    ring
  · intro k c hc
    cases c with
    | ofNat c =>
      cases c with
      | zero =>
        change ((0 : ℤ) : ℝ) * monomial env k = 0
        rw [Int.cast_zero, zero_mul]
      | succ c => cases hc
    | negSucc c => cases hc

@[simp] theorem eval_add (env : Env) (p q : Poly) : eval env (p + q) = eval env p + eval env q :=
  eval_merge env (p.length + q.length) p q

@[simp] theorem eval_sub (env : Env) (p q : Poly) : eval env (p - q) = eval env p - eval env q := by
  change eval env (p + -q) = _
  simp [sub_eq_add_neg]

private theorem eval_row (env : Env) (key : ℕ) (c : ℤ) (p : Poly) :
    eval env (row key c p) = ((c : ℝ) * monomial env key) * eval env p := by
  induction p with
  | nil => simp [row]
  | cons t p ih =>
    obtain ⟨k, d⟩ := t
    simp only [row, List.map_cons, eval_cons, Int.cast_mul, monomial_mul] at *
    rw [ih]
    ring

private theorem eval_mergePairs (env : Env) (rows : List Poly) :
    ((mergePairs rows).map (eval env)).sum = (rows.map (eval env)).sum := by
  match rows with
  | [] => rfl
  | [_] => rfl
  | p :: q :: rest =>
    change eval env (p + q) + ((mergePairs rest).map (eval env)).sum =
      eval env p + (eval env q + (rest.map (eval env)).sum)
    rw [eval_add, eval_mergePairs, add_assoc]

private theorem eval_mergeRows (env : Env) (fuel : ℕ) (rows : List Poly) :
    eval env (mergeRows fuel rows) = (rows.map (eval env)).sum := by
  induction fuel generalizing rows with
  | zero =>
    change eval env rows.flatten = _
    induction rows with
    | nil => rfl
    | cons row rest ih => simp [ih]
  | succ n ih =>
    rcases rows with _ | ⟨p, _ | ⟨q, rest⟩⟩
    · rfl
    · simp [mergeRows]
    · change eval env (mergeRows n ((p + q) :: mergePairs rest)) = _
      rw [ih]
      exact eval_mergePairs env (p :: q :: rest)

@[simp] theorem eval_mul (env : Env) (p q : Poly) : eval env (p * q) = eval env p * eval env q := by
  change eval env (mul p q) = _
  rw [mul, eval_mergeRows]
  induction p with
  | nil => simp
  | cons t p ih =>
    obtain ⟨k, c⟩ := t
    simp only [List.map_cons, List.sum_cons, eval_cons, eval_row, ih, add_mul]

@[simp] theorem eval_pow (env : Env) (p : Poly) (n : ℕ) : eval env (p ^ n) = eval env p ^ n := by
  induction n with
  | zero =>
    change eval env (ofNat 1) = _
    rw [eval_ofNat, pow_zero, Nat.cast_one]
  | succ n ih =>
    change eval env (p * p ^ n) = _
    rw [eval_mul, ih, pow_succ']

/-- This check uses only the integer signs and never decodes a monomial. -/
def allNonneg : Poly → Bool
  | [] => true
  | (_, .ofNat _) :: rest => allNonneg rest
  | (_, .negSucc _) :: _ => false

theorem eval_nonneg (env : Env) (henv : ∀ q, 0 ≤ env q) (p : Poly)
    (hp : allNonneg p = true) : 0 ≤ eval env p := by
  induction p with
  | nil => exact le_rfl
  | cons t p ih =>
    obtain ⟨key, c | c⟩ := t
    · exact add_nonneg (mul_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ Int.ofNat c from Int.natCast_nonneg c))
        (monomial_nonneg env henv key)) (ih hp)
    · cases hp

/-- A list of multigrade blocks. The outer key encodes only the grading axes,
and the inner polynomial retains the complementary variables. -/
abbrev Blocks := List (ℕ × Poly)

noncomputable def evalBlocks (gradeEnv coeffEnv : Env) (p : Blocks) : ℝ :=
  (p.map fun t => monomial gradeEnv t.1 * eval coeffEnv t.2).sum

/-- Cauchy convolution as contributions to output blocks. Each contribution is
labelled by the product of its input grade keys. -/
def convolve (p q : Blocks) : Blocks :=
  p.flatMap fun (a, u) => q.map fun (b, v) => (a * b, u * v)

theorem evalBlocks_convolve (gradeEnv coeffEnv : Env) (p q : Blocks) :
    evalBlocks gradeEnv coeffEnv (convolve p q) =
      evalBlocks gradeEnv coeffEnv p * evalBlocks gradeEnv coeffEnv q := by
  induction p with
  | nil => simp [convolve, evalBlocks]
  | cons t p ih =>
    obtain ⟨a, u⟩ := t
    have rowEval :
        evalBlocks gradeEnv coeffEnv (q.map fun (b, v) => (a * b, u * v)) =
          monomial gradeEnv a * eval coeffEnv u * evalBlocks gradeEnv coeffEnv q := by
      clear ih p
      induction q with
      | nil => simp [evalBlocks]
      | cons t q ih =>
        obtain ⟨b, v⟩ := t
        change monomial gradeEnv (a * b) * eval coeffEnv (u * v) +
          evalBlocks gradeEnv coeffEnv (q.map fun (b, v) => (a * b, u * v)) =
          _ * (monomial gradeEnv b * eval coeffEnv v + evalBlocks gradeEnv coeffEnv q)
        rw [monomial_mul, eval_mul, ih]
        ring
    change evalBlocks gradeEnv coeffEnv
      ((q.map fun (b, v) => (a * b, u * v)) ++ convolve p q) =
        (monomial gradeEnv a * eval coeffEnv u + evalBlocks gradeEnv coeffEnv p) *
          evalBlocks gradeEnv coeffEnv q
    rw [show ∀ r s : Blocks, evalBlocks gradeEnv coeffEnv (r ++ s) =
        evalBlocks gradeEnv coeffEnv r + evalBlocks gradeEnv coeffEnv s from
      fun r s => by simp [evalBlocks], rowEval, ih, add_mul]

theorem evalBlocks_congr (gradeEnv coeffEnv : Env) (p : Blocks) (f : ℕ → Poly)
    (h : ∀ key block, (key, block) ∈ p → eval coeffEnv block = eval coeffEnv (f key)) :
    evalBlocks gradeEnv coeffEnv p =
      evalBlocks gradeEnv coeffEnv (p.map fun (k, _) => (k, f k)) := by
  unfold evalBlocks
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨key, block⟩ hmem
  simp [h key block hmem]

theorem evalBlocks_nonneg (gradeEnv coeffEnv : Env)
    (hg : ∀ i, 0 ≤ gradeEnv i) (hc : ∀ i, 0 ≤ coeffEnv i) (p : Blocks)
    (h : ∀ key block, (key, block) ∈ p → allNonneg block = true) :
    0 ≤ evalBlocks gradeEnv coeffEnv p := by
  unfold evalBlocks
  apply List.sum_nonneg
  intro value hv
  obtain ⟨⟨key, block⟩, hmem, rfl⟩ := List.mem_map.mp hv
  exact mul_nonneg (monomial_nonneg gradeEnv hg key) (eval_nonneg coeffEnv hc block (h key block hmem))

/-- The sum of the coefficient contributions at one multidegree. -/
def collectAt (key : ℕ) (p : Blocks) : Poly :=
  mergeRows 32 (p.filterMap fun (k, c) => if k == key then some c else none)

private def cauchyRow (key a : ℕ) (u : Poly) (q : Blocks) : List Poly :=
  if a = 0 then
    if key = 0 then q.map fun t => u * t.2 else []
  else if key % a = 0 then
    let b := key / a
    q.filterMap fun (j, v) => if j == b then some (u * v) else none
  else []

/-- Contributions to one Cauchy coefficient. The divisibility test skips a
row before inspecting its factor polynomials or scanning the other grades. -/
def cauchyAt (key : ℕ) (p q : Blocks) : Poly :=
  mergeRows 32 (p.flatMap fun (a, u) => cauchyRow key a u q)

private theorem cauchyRow_eq (key a : ℕ) (u : Poly) (q : Blocks) :
    cauchyRow key a u q = q.filterMap fun (b, v) =>
      if a * b == key then some (u * v) else none := by
  by_cases ha : a = 0
  · subst a
    by_cases hk : key = 0
    · subst key
      simp [cauchyRow]
    · have hkn : 0 ≠ key := Ne.symm hk
      simp [cauchyRow, hk, hkn]
  have division (b : ℕ) : a * b = key ↔ key % a = 0 ∧ b = key / a := by
    constructor
    · rintro rfl
      simp [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ha)]
    · rintro ⟨hm, rfl⟩
      simpa [hm] using Nat.mod_add_div key a
  by_cases hm : key % a = 0
  · simp only [cauchyRow, ha, hm, ite_false, ite_true, beq_iff_eq]
    congr 1
    ext x
    obtain ⟨b, v⟩ := x
    simp [division, hm]
  · simp only [cauchyRow, ha, hm, ite_false]
    symm
    apply List.filterMap_eq_nil_iff.mpr
    rintro ⟨b, v⟩ _
    simp [division, hm]

theorem cauchyAt_eq (key : ℕ) (p q : Blocks) :
    cauchyAt key p q = collectAt key (convolve p q) := by
  unfold cauchyAt collectAt convolve
  congr 1
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨a, u⟩ := t
    simp only [List.flatMap_cons, List.filterMap_append, ← ih, List.filterMap_map, cauchyRow_eq]
    rfl

theorem eval_collectAt (env : Env) (key : ℕ) (p : Blocks) :
    eval env (collectAt key p) =
      (p.map fun (k, c) => if k == key then eval env c else 0).sum := by
  rw [collectAt, eval_mergeRows]
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨k, c⟩ := t
    simp only [beq_iff_eq] at ih
    by_cases h : k = key <;> simp [h, ih]

private theorem gradeIndicator_sum (g : Env) (keys : List ℕ) (hn : keys.Nodup)
    (k : ℕ) (x : ℝ) :
    (keys.map fun j => if k = j then monomial g j * x else 0).sum =
      if k ∈ keys then monomial g k * x else 0 := by
  induction keys with
  | nil => simp
  | cons j keys ih =>
    obtain ⟨hj, htail⟩ := List.nodup_cons.mp hn
    by_cases h : k = j
    · subst j
      simp [hj, ih htail]
    · simp [h, ih htail]

/-- Reassemble the polynomial from independently computed coefficient slices.
The key list can include extra slices, whose coefficients evaluate to zero. -/
theorem evalBlocks_collect (g e : Env) (keys : List ℕ) (hn : keys.Nodup) (p : Blocks)
    (hc : ∀ t ∈ p, t.1 ∈ keys) :
    evalBlocks g e (keys.map fun k => (k, collectAt k p)) = evalBlocks g e p := by
  unfold evalBlocks
  rw [List.map_map]
  change (keys.map fun k => monomial g k * eval e (collectAt k p)).sum = _
  simp_rw [eval_collectAt]
  induction p with
  | nil => simp
  | cons t p ih =>
    obtain ⟨k, block⟩ := t
    have hkey : k ∈ keys := hc (k, block) (by simp)
    have htail : ∀ t ∈ p, t.1 ∈ keys := fun t ht => hc t (List.mem_cons_of_mem _ ht)
    simp only [List.map_cons, List.sum_cons, mul_add, List.sum_map_add]
    rw [ih htail]
    simp only [mul_ite, mul_zero, beq_iff_eq, gradeIndicator_sum g keys hn, hkey, ite_true]

/-- A Cauchy product is nonnegative if all its coefficient blocks are
nonnegative. Each premise can be checked separately at its grade. -/
theorem evalBlocks_mul_nonneg_of_slices (g e : Env) (hg : ∀ q, 0 ≤ g q)
    (he : ∀ q, 0 ≤ e q) (p q : Blocks) (keys : List ℕ) (hn : keys.Nodup)
    (hc : ∀ t ∈ convolve p q, t.1 ∈ keys)
    (hs : ∀ k ∈ keys, allNonneg (cauchyAt k p q) = true) :
    0 ≤ evalBlocks g e p * evalBlocks g e q := by
  rw [← evalBlocks_convolve, ← evalBlocks_collect g e keys hn _ hc]
  apply evalBlocks_nonneg g e hg he
  intro k block hb
  obtain ⟨j, hj, hab⟩ := List.mem_map.mp hb
  cases hab
  rw [← cauchyAt_eq]
  exact hs k hj

/-- Multigraded sparse integer polynomials, kept in grade order. -/
structure Graded where
  blocks : Blocks

private def Graded.addBlocks (p q : Blocks) : Blocks :=
  mergeRev add List.isEmpty (p.length + q.length) p q []

private def addPairs (combine : Blocks → Blocks → Blocks) : List Blocks → List Blocks
  | p :: q :: rest => combine p q :: addPairs combine rest
  | rest => rest

private def addRows (combine : Blocks → Blocks → Blocks) : ℕ → List Blocks → Blocks :=
  Nat.rec List.flatten (fun _ recur rows =>
    match rows with
    | [] => []
    | [p] => p
    | p :: q :: rest => recur (combine p q :: addPairs combine rest))

def Graded.ofNat (n : ℕ) : Graded := ⟨if n == 0 then [] else [(1, VassenaPolyEngine.ofNat n)]⟩

def Graded.var (q : ℕ) (isGrade : Bool) : Graded :=
  if isGrade then ⟨[(q, 1)]⟩ else ⟨[(1, VassenaPolyEngine.var q)]⟩

protected def Graded.add (p q : Graded) : Graded := ⟨Graded.addBlocks p.blocks q.blocks⟩

protected def Graded.neg (p : Graded) : Graded := ⟨p.blocks.map fun (key, block) => (key, -block)⟩

protected def Graded.sub (p q : Graded) : Graded := p.add q.neg

protected def Graded.mul (p q : Graded) : Graded :=
  ⟨addRows Graded.addBlocks 32
    (p.blocks.map fun (a, u) => q.blocks.map fun (b, v) => (a * b, u * v))⟩

protected def Graded.pow (p : Graded) (n : ℕ) : Graded :=
  n.rec (Graded.ofNat 1) fun _ acc => p.mul acc

instance (n : ℕ) : OfNat Graded n := ⟨Graded.ofNat n⟩
instance : Add Graded := ⟨Graded.add⟩
instance : Sub Graded := ⟨Graded.sub⟩
instance : Neg Graded := ⟨Graded.neg⟩
instance : Mul Graded := ⟨Graded.mul⟩
instance : Pow Graded ℕ := ⟨Graded.pow⟩

noncomputable def Graded.eval (gradeEnv coeffEnv : Env) (p : Graded) : ℝ :=
  evalBlocks gradeEnv coeffEnv p.blocks

private theorem evalBlocks_append (gradeEnv coeffEnv : Env) (p q : Blocks) :
    evalBlocks gradeEnv coeffEnv (p ++ q) =
      evalBlocks gradeEnv coeffEnv p + evalBlocks gradeEnv coeffEnv q := by
  simp [evalBlocks]

private theorem evalBlocks_addBlocks (gradeEnv coeffEnv : Env) (p q : Blocks) :
    evalBlocks gradeEnv coeffEnv (Graded.addBlocks p q) =
      evalBlocks gradeEnv coeffEnv p + evalBlocks gradeEnv coeffEnv q := by
  rw [Graded.addBlocks, mergeRev_eq, List.reverse_nil, List.nil_append]
  apply sum_mergeWith add List.isEmpty (fun k c => monomial gradeEnv k * eval coeffEnv c)
  · intro k c d
    change monomial gradeEnv k * eval coeffEnv (c + d) = _
    rw [eval_add, mul_add]
  · intro k c h
    cases c <;> simp_all [List.isEmpty]

private theorem evalBlocks_addPairs (gradeEnv coeffEnv : Env) (rows : List Blocks) :
    ((addPairs Graded.addBlocks rows).map (evalBlocks gradeEnv coeffEnv)).sum =
      (rows.map (evalBlocks gradeEnv coeffEnv)).sum := by
  match rows with
  | [] => rfl
  | [_] => rfl
  | p :: q :: rest =>
    change evalBlocks gradeEnv coeffEnv (Graded.addBlocks p q) +
        ((addPairs Graded.addBlocks rest).map (evalBlocks gradeEnv coeffEnv)).sum =
      evalBlocks gradeEnv coeffEnv p +
        (evalBlocks gradeEnv coeffEnv q + (rest.map (evalBlocks gradeEnv coeffEnv)).sum)
    rw [evalBlocks_addBlocks, evalBlocks_addPairs, add_assoc]

private theorem evalBlocks_addRows (gradeEnv coeffEnv : Env) (fuel : ℕ) (rows : List Blocks) :
    evalBlocks gradeEnv coeffEnv (addRows Graded.addBlocks fuel rows) =
      (rows.map (evalBlocks gradeEnv coeffEnv)).sum := by
  induction fuel generalizing rows with
  | zero =>
    change evalBlocks gradeEnv coeffEnv rows.flatten = _
    induction rows with
    | nil => rfl
    | cons row rest ih =>
      change evalBlocks gradeEnv coeffEnv (row ++ rest.flatten) = _
      simp [evalBlocks_append, ih]
  | succ n ih =>
    rcases rows with _ | ⟨p, _ | ⟨q, rest⟩⟩
    · rfl
    · change _ = _ + 0
      exact (add_zero _).symm
    · change evalBlocks gradeEnv coeffEnv
        (addRows Graded.addBlocks n (Graded.addBlocks p q :: addPairs Graded.addBlocks rest)) = _
      rw [ih]
      exact evalBlocks_addPairs gradeEnv coeffEnv (p :: q :: rest)

@[simp] theorem Graded.eval_add (g e : Env) (p q : Graded) :
    eval g e (p + q) = eval g e p + eval g e q :=
  evalBlocks_addBlocks g e p.blocks q.blocks

@[simp] theorem Graded.eval_neg (g e : Env) (p : Graded) : eval g e (-p) = -eval g e p := by
  rcases p with ⟨p⟩
  change evalBlocks g e (p.map fun (k, q) => (k, -q)) = -evalBlocks g e p
  induction p with
  | nil => exact neg_zero.symm
  | cons a p ih =>
    obtain ⟨k, q⟩ := a
    change monomial g k * VassenaPolyEngine.eval e (-q) + _ =
      -(monomial g k * VassenaPolyEngine.eval e q + evalBlocks g e p)
    rw [VassenaPolyEngine.eval_neg]
    change _ + evalBlocks g e (p.map fun (k, q) => (k, -q)) = _
    rw [ih]
    ring

@[simp] theorem Graded.eval_sub (g e : Env) (p q : Graded) :
    eval g e (p - q) = eval g e p - eval g e q := by
  change eval g e (p + -q) = _
  rw [Graded.eval_add, Graded.eval_neg, sub_eq_add_neg]

@[simp] theorem Graded.eval_mul (g e : Env) (p q : Graded) :
    eval g e (p * q) = eval g e p * eval g e q := by
  have h (rows : List Blocks) :
      (rows.map (evalBlocks g e)).sum = evalBlocks g e rows.flatten := by
    exact (evalBlocks_addRows g e 0 rows).symm
  change evalBlocks g e (addRows Graded.addBlocks 32 _) = _
  rw [evalBlocks_addRows, h]
  exact evalBlocks_convolve g e p.blocks q.blocks

@[simp] theorem Graded.eval_ofNat (g e : Env) (n : ℕ) :
    eval g e (Graded.ofNat n) = n := by
  by_cases h : n = 0 <;>
    simp [Graded.eval, Graded.ofNat, h, evalBlocks, VassenaPolyEngine.eval_ofNat]

@[simp] theorem Graded.eval_pow (g e : Env) (p : Graded) (n : ℕ) :
    eval g e (p ^ n) = eval g e p ^ n := by
  induction n with
  | zero =>
    change eval g e (Graded.ofNat 1) = _
    rw [Graded.eval_ofNat, pow_zero, Nat.cast_one]
  | succ n ih =>
    change eval g e (p * p ^ n) = _
    rw [Graded.eval_mul, ih, pow_succ']

theorem Graded.eval_var (g e : Env) {q : ℕ} (hq : q.Prime) (isGrade : Bool) :
    eval g e (Graded.var q isGrade) = if isGrade then g q else e q := by
  cases isGrade
  · simp [Graded.var, Graded.eval, evalBlocks, VassenaPolyEngine.eval_var _ hq]
  · have hone : VassenaPolyEngine.eval e (1 : Poly) = 1 :=
      (VassenaPolyEngine.eval_ofNat e 1).trans (by norm_num)
    simp [Graded.var, Graded.eval, evalBlocks, monomial_prime _ hq, hone]

def Graded.allNonneg (p : Graded) : Bool :=
  p.blocks.all fun (_, c) => VassenaPolyEngine.allNonneg c

theorem Graded.eval_nonneg (g e : Env) (hg : ∀ q, 0 ≤ g q) (he : ∀ q, 0 ≤ e q)
    (p : Graded) (hp : p.allNonneg = true) : 0 ≤ p.eval g e := by
  apply evalBlocks_nonneg g e hg he p.blocks
  intro k c hc
  exact List.all_eq_true.mp hp (k, c) hc

/-- A sum of graded products. Negative summands are represented by negating
one of their input factors. -/
abbrev Products := List (Blocks × Blocks)

private def entries (ps : Products) : Blocks :=
  ps.flatMap fun (p, q) => convolve p q

/-- The finite support of the Cauchy sum. This calculation only uses keys. -/
def cauchyKeys (ps : Products) : List ℕ :=
  (ps.flatMap fun (p, q) => p.flatMap fun a => q.map fun b => a.1 * b.1).dedup

/-- Compute a single coefficient of a signed sum of Cauchy products. -/
def cauchySumAt (k : ℕ) (ps : Products) : Poly :=
  mergeRows 32 (ps.map fun (p, q) => cauchyAt k p q)

private theorem keys_eq (ps : Products) :
    cauchyKeys ps = ((entries ps).map Prod.fst).dedup := by
  have h (p q : Blocks) :
      (convolve p q).map Prod.fst = p.flatMap fun u => q.map fun v => u.1 * v.1 := by
    induction p with
    | nil => rfl
    | cons t p ih =>
      obtain ⟨a, u⟩ := t
      simp only [convolve, List.flatMap_cons, List.map_append] at ih ⊢
      rw [ih, List.map_map]
      rfl
  unfold cauchyKeys entries
  congr 1
  induction ps with
  | nil => rfl
  | cons t ps ih =>
    obtain ⟨p, q⟩ := t
    simp only [List.flatMap_cons, List.map_append, ← ih, h]

private theorem eval_collectAt_append (e : Env) (k : ℕ) (a b : Blocks) :
    eval e (collectAt k (a ++ b)) = eval e (collectAt k a) + eval e (collectAt k b) := by
  simp only [eval_collectAt, List.map_append, List.sum_append]

private theorem eval_cauchySumAt (e : Env) (k : ℕ) (ps : Products) :
    eval e (cauchySumAt k ps) = eval e (collectAt k (entries ps)) := by
  rw [cauchySumAt, eval_mergeRows]
  induction ps with
  | nil => rfl
  | cons t ps ih =>
    obtain ⟨p, q⟩ := t
    change eval e (cauchyAt k p q) + _ = eval e (collectAt k (convolve p q ++ entries ps))
    rw [eval_collectAt_append, ← ih, cauchyAt_eq]
    rfl

noncomputable def evalProducts (g e : Env) (ps : Products) : ℝ :=
  (ps.map fun (p, q) => evalBlocks g e p * evalBlocks g e q).sum

private theorem evalProducts_entries (g e : Env) (ps : Products) :
    evalProducts g e ps = evalBlocks g e (entries ps) := by
  induction ps with
  | nil => rfl
  | cons t ps ih =>
    obtain ⟨p, q⟩ := t
    change evalBlocks g e p * evalBlocks g e q + evalProducts g e ps =
      evalBlocks g e (convolve p q ++ entries ps)
    rw [evalBlocks_append, evalBlocks_convolve, ih]

/-- Certify the sign of a signed sum of products from independent small
coefficient calculations, with a computationally generated grade support. -/
theorem evalProducts_nonneg (g e : Env) (hg : ∀ q, 0 ≤ g q) (he : ∀ q, 0 ≤ e q) (ps : Products)
    (cert : (cauchyKeys ps).all (fun k => allNonneg (cauchySumAt k ps)) = true) :
    0 ≤ evalProducts g e ps := by
  let keys := cauchyKeys ps
  have hkeys : keys = ((entries ps).map Prod.fst).dedup := keys_eq ps
  have hnd : keys.Nodup := hkeys ▸ List.nodup_dedup _
  have hc : ∀ t ∈ entries ps, t.1 ∈ keys := fun t ht => by
    rw [hkeys, List.mem_dedup]
    exact List.mem_map_of_mem ht
  have hb (k : ℕ) (hk : k ∈ keys) : 0 ≤ eval e (collectAt k (entries ps)) := by
    rw [← eval_cauchySumAt]
    exact eval_nonneg e he _ (List.all_eq_true.mp cert k hk)
  rw [evalProducts_entries, ← evalBlocks_collect g e keys hnd _ hc]
  unfold evalBlocks
  apply List.sum_nonneg
  intro x hx
  obtain ⟨⟨k, block⟩, ht, rfl⟩ := List.mem_map.mp hx
  obtain ⟨j, hj, ht⟩ := List.mem_map.mp ht
  cases ht
  exact mul_nonneg (monomial_nonneg g hg k) (hb k hj)



private inductive GradeTrie
  | leaf (keys : List Nat)
  | branch (left right : GradeTrie)

private def emptyTrie : Nat → GradeTrie
  | 0 => .leaf []
  | n + 1 => let t := emptyTrie n; .branch t t

private def putGrade (key bits : Nat) : GradeTrie → GradeTrie
  | .leaf keys => .leaf (if key ∈ keys then keys else key :: keys)
  | .branch left right =>
    if bits % 2 = 0 then .branch (putGrade key (bits / 2) left) right
    else .branch left (putGrade key (bits / 2) right)

private def gradeList : GradeTrie → List Nat
  | .leaf keys => keys
  | .branch left right => gradeList left ++ gradeList right

private theorem mem_putGrade (x k bits : Nat) (t : GradeTrie) :
    x ∈ gradeList (putGrade k bits t) ↔ x = k ∨ x ∈ gradeList t := by
  induction t generalizing bits with
  | leaf keys =>
    by_cases h : k ∈ keys
    · simp only [putGrade, h, ite_true, gradeList]
      exact ⟨Or.inr, fun hh => hh.elim (fun e => e ▸ h) id⟩
    · simp [putGrade, h, gradeList]
  | branch left right ihl ihr =>
    by_cases h : bits % 2 = 0 <;>
      simp only [putGrade, h, ite_true, ite_false, gradeList, List.mem_append, ihl, ihr] <;>
      tauto

private theorem mem_foldGrade (x : Nat) (xs : List Nat) (t : GradeTrie) :
    x ∈ gradeList (xs.foldl (fun t k => putGrade k k t) t) ↔ x ∈ xs ∨ x ∈ gradeList t := by
  induction xs generalizing t with
  | nil => simp
  | cons k xs ih =>
    rw [List.foldl_cons, ih, mem_putGrade, List.mem_cons]
    tauto

private theorem gradeList_emptyTrie (n : Nat) : gradeList (emptyTrie n) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [emptyTrie, gradeList, ih]

private def uniqueKeys (xs : List Nat) : List Nat :=
  gradeList (xs.foldl (fun t k => putGrade k k t) (emptyTrie 8))

private theorem mem_uniqueKeys (x : Nat) (xs : List Nat) : x ∈ uniqueKeys xs ↔ x ∈ xs := by
  simp [uniqueKeys, mem_foldGrade, gradeList_emptyTrie]

/-- Cauchy support enumerated by radix buckets using exact natural-key
comparison. This avoids a linear duplicate search through the whole support. -/
def indexedCauchyKeys (ps : Products) : List ℕ :=
  uniqueKeys (ps.flatMap fun (p, q) => p.flatMap fun a => q.map fun b => a.1 * b.1)

theorem mem_indexedCauchyKeys (key : ℕ) (ps : Products) :
    key ∈ indexedCauchyKeys ps ↔ key ∈ cauchyKeys ps := by
  rw [indexedCauchyKeys, mem_uniqueKeys, cauchyKeys, List.mem_dedup]

theorem evalProducts_nonneg_indexed (g e : Env) (hg : ∀ q, 0 ≤ g q)
    (he : ∀ q, 0 ≤ e q) (ps : Products)
    (cert : (indexedCauchyKeys ps).all (fun k => allNonneg (cauchySumAt k ps)) = true) :
    0 ≤ evalProducts g e ps := by
  apply evalProducts_nonneg g e hg he ps
  apply List.all_eq_true.mpr
  intro k hk
  exact List.all_eq_true.mp cert k ((mem_indexedCauchyKeys k ps).mpr hk)

/-- The arithmetic ingredients shared by the determinant and rate formulas. -/
structure Coefficients (α : Type) where
  c1 : α
  c2 : α
  c3 : α
  c4 : α
  P5 : α
  P6 : α
  N6 : α

/-- Variables are assigned consecutive primes in the parameter order of the model. -/
def paramsEnv (p : Params) : Env
  | 2 => p.a
  | 3 => p.b4
  | 5 => p.b10
  | 7 => p.c
  | 11 => p.e1
  | 13 => p.e4
  | 17 => p.f7
  | 19 => p.f10
  | 23 => p.u2
  | 29 => p.u3
  | 31 => p.v5
  | 37 => p.v6
  | 41 => p.x8
  | 43 => p.x9
  | 47 => p.y11
  | 53 => p.y12
  | _ => 0

theorem paramsEnv_nonneg {p : Params} (hp : CorePositive p) (q : ℕ) : 0 ≤ paramsEnv p q := by
  unfold paramsEnv
  split <;> first
    | exact hp.a.le | exact hp.b4 | exact hp.b10 | exact hp.c.le
    | exact hp.e1 | exact hp.e4 | exact hp.f7 | exact hp.f10
    | exact hp.u2 | exact hp.u3.le | exact hp.v5 | exact hp.v6.le
    | exact hp.x8 | exact hp.x9.le | exact hp.y11 | exact hp.y12.le | exact le_rfl

/-- The seven coefficients, computed over any type with addition and multiplication. -/
def coefficients {α : Type} [Add α] [Mul α] (r : ℕ → α) : Coefficients α :=
  let a := r 2
  let b := r 3
  let g := r 5
  let c := r 7
  let e := r 11
  let E := r 13
  let f := r 17
  let F := r 19
  let u := r 29
  let v := r 37
  let x := r 43
  let y := r 53
  let U := r 23 + u
  let V := r 31 + v
  let X := r 41 + x
  let Y := r 47 + y
  let l := a + e + U
  let m := c + f + X
  let h₂ := l + V + E
  let j₂ := m + Y + F
  let h₁ := a * u + V * l + E * (a + U)
  let j₁ := c * x + Y * m + F * (c + X)
  let h₀ := (V + E) * (a * u)
  let j₀ := (Y + F) * (c * x)
  let k := a * u + e * u
  let k' := c * x + f * x
  let t := V * l + E * U
  let t' := Y * m + F * X
  ⟨h₂ + j₂ + b + g,
    h₁ + h₂ * j₂ + j₁ + b * (l + j₂) + g * (m + h₂) + b * v + g * y,
    h₀ + h₁ * j₂ + h₂ * j₁ + j₀ + b * (k + l * j₂ + j₁) +
      g * (k' + m * h₂ + h₁) + b * v * (l + j₂) + g * y * (m + h₂),
    h₀ * j₂ + h₁ * j₁ + h₂ * j₀ + b * (k * j₂ + l * j₁ + j₀) +
      g * (k' * h₂ + m * h₁ + h₀) + b * v * (a * u + l * j₂ + t') +
      g * y * (c * x + m * h₂ + t),
    h₀ * j₁ + h₁ * j₀ + b * (k * j₁ + l * j₀) + g * (k' * h₁ + m * h₀) +
      b * v * (a * u * j₂ + l * t') + g * y * (c * x * h₂ + m * t),
    h₀ * j₀ + b * k * j₀ + g * h₀ * k' + b * v * (a * u * t') +
      g * y * (c * x * t),
    v * y * (l * b * c * F + m * a * g * E + a * c * E * F)⟩

def Coefficients.map {α β : Type} (f : α → β) (p : Coefficients α) : Coefficients β :=
  ⟨f p.c1, f p.c2, f p.c3, f p.c4, f p.P5, f p.P6, f p.N6⟩

theorem eval_coefficients (env : Env) (r : ℕ → Poly) :
    (coefficients r).map (eval env) = coefficients (fun q => eval env (r q)) := by
  simp only [Coefficients.map, coefficients, eval_add, eval_mul]

open VassenaFaceCore16D.Imported VassenaGPlus16D.BoundaryCalculations
open VassenaReduction16D.BranchCoefficients

theorem coefficients_params (p : Params) :
    coefficients (paramsEnv p) = ⟨c1 p, c2 p, c3 p, c4 p, P5 p, P6 p, N6 p⟩ := by
  simp only [coefficients, paramsEnv, c1, c2, c3, c4, P5, P6, N6, leftBranch, rightBranch,
    H₂, H₁, H₀, K₀, T₀, Branch.l, Coefficients.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

theorem Graded.eval_coefficients (g e : Env) (r : ℕ → Graded) :
    (coefficients r).map (eval g e) = coefficients (fun q => eval g e (r q)) := by
  simp only [Coefficients.map, coefficients, Graded.eval_add, Graded.eval_mul]

def D0Formula {α : Type} [Add α] [Sub α] [Mul α] [OfNat α 2] [Pow α ℕ]
    (k : Coefficients α) : α :=
  let d₂ := k.c1 * k.c2 - k.c3
  k.c4 * (k.c3 * d₂ - k.c1 ^ (2 : ℕ) * k.c4) -
    k.P5 * (k.c2 * d₂ - 2 * k.c1 * k.c4) - k.P5 ^ (2 : ℕ)

def HFormula {α : Type} [Add α] [Sub α] [Mul α] [OfNat α 2] [Pow α ℕ]
    (k : Coefficients α) : α :=
  let d₂ := k.c1 * k.c2 - k.c3
  let c₆ := k.P6 - k.N6
  k.P5 * (D0Formula k + k.c1 * c₆ * d₂) -
    c₆ * (k.c3 * (k.c3 * d₂ - k.c1 ^ (2 : ℕ) * k.c4 + k.c1 * k.P5) -
      k.c1 * k.P5 * d₂ + k.c1 ^ (3 : ℕ) * c₆)

def conditionalHFormula {α : Type} [Add α] [Sub α] [Mul α] [OfNat α 2] [OfNat α 6]
    [Pow α ℕ] (k : Coefficients α) : α :=
  HFormula k - k.c1 ^ (3 : ℕ) * k.N6 * (k.P6 - 6 * k.N6)

def W0Formula {α : Type} [Add α] [Mul α] [OfNat α 2] [Pow α ℕ] (r : ℕ → α) : α :=
  let u := r 23 + r 29
  let l := r 11 + u
  let m := r 17 + r 41 + r 43
  l ^ (3 : ℕ) * (r 7 + r 19 + r 47 + r 53 + m) +
    m ^ (3 : ℕ) * (r 2 + r 13 + r 31 + r 37 + l) +
    2 * r 11 ^ (2 : ℕ) * m ^ (2 : ℕ) + 2 * r 17 ^ (2 : ℕ) * u * (l + r 11) +
    r 5 * r 11 ^ (3 : ℕ) + r 3 * r 17 ^ (3 : ℕ)

/-- The compact band multiplier. -/
noncomputable def W0 (p : Params) : ℝ := W0Formula (paramsEnv p)

@[simp] theorem eval_two (env : Env) : eval env (2 : Poly) = 2 := by
  exact (eval_ofNat env 2).trans (by norm_num)

@[simp] theorem eval_six (env : Env) : eval env (6 : Poly) = 6 := by
  exact (eval_ofNat env 6).trans (by norm_num)

@[simp] theorem eval_D0Formula (env : Env) (k : Coefficients Poly) :
    eval env (D0Formula k) = D0Formula (k.map (eval env)) := by
  simp only [D0Formula, Coefficients.map, eval_sub, eval_mul, eval_pow, eval_two]

@[simp] theorem eval_HFormula (env : Env) (k : Coefficients Poly) :
    eval env (HFormula k) = HFormula (k.map (eval env)) := by
  simp only [HFormula, Coefficients.map, eval_D0Formula, eval_add, eval_sub, eval_mul, eval_pow]

@[simp] theorem eval_conditionalHFormula (env : Env) (k : Coefficients Poly) :
    eval env (conditionalHFormula k) = conditionalHFormula (k.map (eval env)) := by
  simp only [conditionalHFormula, Coefficients.map, eval_HFormula, eval_sub, eval_mul,
    eval_pow, eval_six]

theorem eval_W0Formula (env : Env) (r : ℕ → Poly) :
    eval env (W0Formula r) = W0Formula (fun q => eval env (r q)) := by
  simp only [W0Formula, eval_add, eval_mul, eval_pow, eval_two]

def paramsVars : ℕ → Poly
  | 2 => var 2
  | 3 => var 3
  | 5 => var 5
  | 7 => var 7
  | 11 => var 11
  | 13 => var 13
  | 17 => var 17
  | 19 => var 19
  | 23 => var 23
  | 29 => var 29
  | 31 => var 31
  | 37 => var 37
  | 41 => var 41
  | 43 => var 43
  | 47 => var 47
  | 53 => var 53
  | _ => 0

/-- The sixteen parameter variables, with the selected primes as grading axes. -/
def gradedParamsVars (axes : List ℕ) (q : ℕ) : Graded :=
  if (paramsVars q).isEmpty then 0 else Graded.var q (axes.contains q)

theorem eval_gradedParamsVars (env : Env) (axes : List ℕ) (q : ℕ) :
    (gradedParamsVars axes q).eval env env = eval env (paramsVars q) := by
  unfold gradedParamsVars paramsVars
  split <;> first
    | rfl
    | rw [ite_eq_right (by decide), Graded.eval_var _ _ (by norm_num), eval_var _ (by norm_num)]
      split <;> rfl

theorem eval_paramsVars (p : Params) (q : ℕ) :
    eval (paramsEnv p) (paramsVars q) = paramsEnv p q := by
  unfold paramsVars
  split <;> first
    | exact eval_var _ (by norm_num)
    | simp_all [paramsEnv, OfNat.ofNat, ofNat, ofInt]

@[simp] theorem Graded.eval_two (g e : Env) : eval g e (2 : Graded) = 2 :=
  (Graded.eval_ofNat g e 2).trans (by norm_num)

@[simp] theorem Graded.eval_six (g e : Env) : eval g e (6 : Graded) = 6 :=
  (Graded.eval_ofNat g e 6).trans (by norm_num)

@[simp] theorem Graded.eval_D0Formula (g e : Env) (k : Coefficients Graded) :
    eval g e (D0Formula k) = D0Formula (k.map (eval g e)) := by
  simp only [D0Formula, Coefficients.map, Graded.eval_sub, Graded.eval_mul,
    Graded.eval_pow, Graded.eval_two]

@[simp] theorem Graded.eval_HFormula (g e : Env) (k : Coefficients Graded) :
    eval g e (HFormula k) = HFormula (k.map (eval g e)) := by
  simp only [HFormula, Coefficients.map, Graded.eval_D0Formula, Graded.eval_add, Graded.eval_sub,
    Graded.eval_mul, Graded.eval_pow]

@[simp] theorem Graded.eval_conditionalHFormula (g e : Env) (k : Coefficients Graded) :
    eval g e (conditionalHFormula k) = conditionalHFormula (k.map (eval g e)) := by
  simp only [conditionalHFormula, Coefficients.map, Graded.eval_HFormula, Graded.eval_sub,
    Graded.eval_mul, Graded.eval_pow, Graded.eval_six]

theorem Graded.eval_W0Formula (g e : Env) (r : ℕ → Graded) :
    eval g e (W0Formula r) = W0Formula (fun q => eval g e (r q)) := by
  simp only [W0Formula, Graded.eval_add, Graded.eval_mul, Graded.eval_pow, Graded.eval_two]

theorem eval_paramsCoefficients (p : Params) :
    (coefficients paramsVars).map (eval (paramsEnv p)) =
      ⟨c1 p, c2 p, c3 p, c4 p, P5 p, P6 p, N6 p⟩ := by
  rw [eval_coefficients]
  simp_rw [eval_paramsVars]
  exact coefficients_params p

@[simp] theorem eval_D0Plus (p : Params) :
    eval (paramsEnv p) (D0Formula (coefficients paramsVars)) = D0Plus p := by
  rw [eval_D0Formula, eval_paramsCoefficients]
  rfl

@[simp] theorem eval_H (p : Params) :
    eval (paramsEnv p) (HFormula (coefficients paramsVars)) = H p := by
  rw [eval_HFormula, eval_paramsCoefficients]
  rfl

@[simp] theorem eval_conditionalH (p : Params) :
    eval (paramsEnv p) (conditionalHFormula (coefficients paramsVars)) = conditionalH p := by
  rw [eval_conditionalHFormula, eval_paramsCoefficients]
  rfl

@[simp] theorem eval_W0 (p : Params) : eval (paramsEnv p) (W0Formula paramsVars) = W0 p := by
  rw [eval_W0Formula]
  simp_rw [eval_paramsVars]
  rfl

theorem eval_gradedParamsCoefficients (p : Params) (axes : List ℕ) :
    (coefficients (gradedParamsVars axes)).map (Graded.eval (paramsEnv p) (paramsEnv p)) =
      ⟨c1 p, c2 p, c3 p, c4 p, P5 p, P6 p, N6 p⟩ := by
  rw [Graded.eval_coefficients]
  simp_rw [eval_gradedParamsVars, eval_paramsVars]
  exact coefficients_params p

end Conjectures.EnzymeCRNT.VassenaPolyEngine
