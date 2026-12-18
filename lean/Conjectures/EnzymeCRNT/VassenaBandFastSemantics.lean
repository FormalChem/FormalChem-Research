import Conjectures.EnzymeCRNT.VassenaBandFastCore
import Conjectures.EnzymeCRNT.VassenaPolyEngine

namespace Conjectures.EnzymeCRNT.VassenaBandFastSemantics

open VassenaBandFastCore VassenaReduction16D VassenaGPlus16D VassenaFaceCore16D
open scoped BigOperators

noncomputable section

/-! ## Packed keys -/

private def digit (i k : Nat) : Nat := k / 16 ^ i % 16

private theorem digit_lt (i k : Nat) : digit i k < 16 := Nat.mod_lt _ (by decide)

private theorem digit_succ (i k : Nat) : digit (i + 1) k = digit i (k / 16) := by
  simp [digit, Nat.div_div_eq_div_mul, pow_succ']

private theorem nib_eq_digit (i k : Nat) (hi : i < 8) : nib i k = digit i k := by
  have hp : pw16 i = 16 ^ i := by interval_cases i <;> rfl
  simp [nib, digit, hp]

private def pack : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f 0 + 16 * pack n (fun i => f (i + 1))

private theorem pack_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ i < n, f i = g i) : pack n f = pack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pack, pack, h 0 (by omega), ih (fun i hi => h (i + 1) (by omega))]

private theorem pack_lt {n : Nat} {f : Nat → Nat} (h : ∀ i < n, f i < 16) :
    pack n f < 16 ^ n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have hh := h 0 (by omega)
    have ht := ih (f := fun i => f (i + 1)) (fun i hi => h (i + 1) (by omega))
    rw [pack, pow_succ']
    omega

private theorem digit_pack {n i : Nat} {f : Nat → Nat} (hi : i < n)
    (h : ∀ j < n, f j < 16) : digit i (pack n f) = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    have hh := h 0 (by omega)
    cases i with
    | zero =>
      simp [digit, pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hh]
    | succ i =>
      rw [digit_succ, pack, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt hh, zero_add]
      exact ih (by omega) (fun j hj => h (j + 1) (by omega))

private theorem pack_digits {n k : Nat} (hk : k < 16 ^ n) :
    pack n (fun i => digit i k) = k := by
  induction n generalizing k with
  | zero =>
    simp only [pow_zero] at hk
    change 0 = k
    omega
  | succ n ih =>
    have hd : k / 16 < 16 ^ n := by rw [pow_succ'] at hk; omega
    rw [pack, pack_congr (g := fun i => digit i (k / 16)) (fun i _ => digit_succ i k), ih hd]
    simpa [digit] using Nat.mod_add_div k 16

private theorem pack_add (n : Nat) (f g : Nat → Nat) :
    pack n (fun i => f i + g i) = pack n f + pack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [pack, ih]; omega

private theorem pack_zeros (n : Nat) : pack n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pack, ih]

private theorem pack_single (n j x : Nat) (hj : j < n) :
    pack n (fun i => if i = j then x else 0) = x * 16 ^ j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      simp [pack, pack_zeros]
    | succ j =>
      simp only [pack, Nat.zero_ne_add_one, ite_false, Nat.add_right_cancel_iff, zero_add]
      rw [ih j (by omega), pow_succ']
      ac_rfl

private theorem nibMax_iff (n m k : Nat) :
    nibMax n m k = true ↔ ∀ i < n, digit i k ≤ m := by
  induction n generalizing k with
  | zero => simp [nibMax]
  | succ n ih =>
    rw [nibMax, Bool.and_eq_true, Nat.ble_eq, ih]
    constructor
    · rintro ⟨hh, ht⟩ (i | i) hi
      · simpa [digit] using hh
      · exact (digit_succ i k).symm ▸ ht i (by omega)
    · intro h
      exact ⟨by simpa [digit] using h 0 (by omega),
        fun i hi => digit_succ i k ▸ h (i + 1) (by omega)⟩

private theorem nibLe_iff (n b k : Nat) :
    nibLe n b k = true ↔ ∀ i < n, digit i b ≤ digit i k := by
  induction n generalizing b k with
  | zero => simp [nibLe]
  | succ n ih =>
    rw [nibLe, Bool.and_eq_true, Nat.ble_eq, ih]
    constructor
    · rintro ⟨hh, ht⟩ (i | i) hi
      · simpa [digit] using hh
      · simpa only [digit_succ] using ht i (by omega)
    · intro h
      refine ⟨?_, fun i hi => ?_⟩
      · simpa [digit] using h 0 (by omega)
      · simpa only [digit_succ] using h (i + 1) (by omega)

theorem maxNib8_iff {m k : Nat} :
    maxNib8 m k = true ↔ k < 16 ^ 8 ∧ ∀ i < 8, nib i k ≤ m := by
  simp only [maxNib8, Bool.and_eq_true, Nat.blt_eq, nibMax_iff]
  exact and_congr Iff.rfl ⟨fun h i hi => nib_eq_digit i k hi ▸ h i hi,
    fun h i hi => nib_eq_digit i k hi ▸ h i hi⟩

theorem fits8_iff {b k : Nat} :
    fits8 b k = true ↔ b ≤ k ∧ ∀ i < 8, nib i b ≤ nib i k := by
  simp only [fits8, Bool.and_eq_true, Nat.ble_eq, nibLe_iff]
  exact and_congr Iff.rfl ⟨fun h i hi => by simpa only [nib_eq_digit i _ hi] using h i hi,
    fun h i hi => by simpa only [nib_eq_digit i _ hi] using h i hi⟩

theorem maxNib8_mono {m n k : Nat} (hmn : m ≤ n) (hk : maxNib8 m k = true) :
    maxNib8 n k = true :=
  maxNib8_iff.mpr ⟨(maxNib8_iff.mp hk).1, fun i hi => ((maxNib8_iff.mp hk).2 i hi).trans hmn⟩

private theorem packed_add {a b : Nat} (ha : a < 16 ^ 8) (hb : b < 16 ^ 8)
    (hc : ∀ i < 8, nib i a + nib i b < 16) :
    a + b < 16 ^ 8 ∧ ∀ i < 8, nib i (a + b) = nib i a + nib i b := by
  have hd : ∀ i < 8, digit i a + digit i b < 16 := by
    intro i hi
    simpa only [nib_eq_digit i _ hi] using hc i hi
  have he : pack 8 (fun i => digit i a + digit i b) = a + b := by
    rw [pack_add, pack_digits ha, pack_digits hb]
  refine ⟨he ▸ pack_lt hd, fun i hi => ?_⟩
  simpa only [nib_eq_digit i _ hi, he] using digit_pack hi hd

theorem nib_add_and_bound {m n a b : Nat} (ha : maxNib8 m a = true)
    (hb : maxNib8 n b = true) (hmn : m + n < 16) :
    (∀ i < 8, nib i (a + b) = nib i a + nib i b) ∧ maxNib8 (m + n) (a + b) = true := by
  obtain ⟨har, ha⟩ := maxNib8_iff.mp ha
  obtain ⟨hbr, hb⟩ := maxNib8_iff.mp hb
  obtain ⟨hr, h⟩ := packed_add har hbr fun i hi =>
    (Nat.add_le_add (ha i hi) (hb i hi)).trans_lt hmn
  exact ⟨h, maxNib8_iff.mpr ⟨hr, fun i hi => (h i hi).symm ▸ Nat.add_le_add (ha i hi) (hb i hi)⟩⟩

theorem fits8_add {m n a b : Nat} (ha : maxNib8 m a = true)
    (hb : maxNib8 n b = true) (hmn : m + n < 16) : fits8 b (a + b) = true := by
  refine fits8_iff.mpr ⟨by omega, fun i hi => ?_⟩
  rw [(nib_add_and_bound ha hb hmn).1 i hi]
  omega

theorem add_eq_iff_fits8 {m n a b k : Nat} (ha : maxNib8 m a = true)
    (hb : maxNib8 n b = true) (hmn : m + n < 16) :
    a + b = k ↔ fits8 b k = true ∧ a = k - b := by
  constructor
  · rintro rfl
    exact ⟨fits8_add ha hb hmn, by omega⟩
  · rintro ⟨hf, h⟩
    have := (fits8_iff.mp hf).1
    omega

theorem nib_sub_of_fits8 {b k : Nat} (hk : maxNib8 15 k = true) (hf : fits8 b k = true) :
    (∀ i < 8, nib i (k - b) + nib i b = nib i k) ∧ b + (k - b) = k := by
  obtain ⟨hkr, _⟩ := maxNib8_iff.mp hk
  obtain ⟨hbk, hf⟩ := fits8_iff.mp hf
  have hbr : b < 16 ^ 8 := hbk.trans_lt hkr
  have hle : ∀ i < 8, digit i b ≤ digit i k := by
    intro i hi
    simpa only [nib_eq_digit i _ hi] using hf i hi
  let f := fun i => digit i k - digit i b
  have hfd : ∀ i < 8, f i < 16 := fun i _ => (Nat.sub_le ..).trans_lt (digit_lt i k)
  have hsum : pack 8 f + b = k := calc
    pack 8 f + b = pack 8 (fun i => f i + digit i b) := by
      rw [pack_add, pack_digits hbr]
    _ = pack 8 (fun i => digit i k) := pack_congr fun i hi => Nat.sub_add_cancel (hle i hi)
    _ = k := pack_digits hkr
  have he : pack 8 f = k - b := by omega
  refine ⟨fun i hi => ?_, by omega⟩
  have hd := digit_pack hi hfd
  rw [he] at hd
  simp only [nib_eq_digit i _ hi, hd, f, Nat.sub_add_cancel (hle i hi)]

def evalPack8 (v : Fin 8 → ℝ) (k : Nat) : ℝ := ∏ i, v i ^ nib i.val k

theorem evalPack8_nonneg (v : Fin 8 → ℝ) (k : Nat) (hv : ∀ i, 0 ≤ v i) :
    0 ≤ evalPack8 v k := Finset.prod_nonneg fun i _ => pow_nonneg (hv i) _

@[simp] theorem evalPack8_zero (v : Fin 8 → ℝ) : evalPack8 v 0 = 1 := by
  simp [evalPack8, nib]

@[simp] theorem evalPack8_pw16 (v : Fin 8 → ℝ) (i : Fin 8) :
    evalPack8 v (pw16 i.val) = v i := by
  have h : ∀ j : Fin 8, nib j.val (pw16 i.val) = if j = i then 1 else 0 := by
    intro j
    fin_cases i <;> fin_cases j <;> decide
  simp [evalPack8, h]

private theorem evalPack8_of_nib_add (v : Fin 8 → ℝ) {a b k : Nat}
    (h : ∀ i < 8, nib i k = nib i a + nib i b) :
    evalPack8 v k = evalPack8 v a * evalPack8 v b := by
  simp only [evalPack8, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => by rw [h i.val i.isLt, pow_add])

theorem evalPack8_add (v : Fin 8 → ℝ) {m n a b : Nat}
    (ha : maxNib8 m a = true) (hb : maxNib8 n b = true) (hmn : m + n < 16) :
    evalPack8 v (a + b) = evalPack8 v a * evalPack8 v b ∧ maxNib8 (m + n) (a + b) = true :=
  ⟨evalPack8_of_nib_add v (nib_add_and_bound ha hb hmn).1, (nib_add_and_bound ha hb hmn).2⟩

theorem evalPack8_sub (v : Fin 8 → ℝ) {b k : Nat} (hk : maxNib8 15 k = true)
    (hf : fits8 b k = true) :
    evalPack8 v (k - b) * evalPack8 v b = evalPack8 v k ∧ b + (k - b) = k := by
  obtain ⟨hd, he⟩ := nib_sub_of_fits8 hk hf
  exact ⟨(evalPack8_of_nib_add v fun i hi => (hd i hi).symm).symm, he⟩

/-! ## Inner polynomials -/

def evalPoly8 (v : Fin 8 → ℝ) (p : Poly8) : ℝ :=
  (p.map fun (k, c) => (c : ℝ) * evalPack8 v k).sum

@[simp] theorem evalPoly8_nil (v : Fin 8 → ℝ) : evalPoly8 v [] = 0 := rfl

@[simp] theorem evalPoly8_cons (v : Fin 8 → ℝ) (k : Nat) (c : Int) (p : Poly8) :
    evalPoly8 v ((k, c) :: p) = (c : ℝ) * evalPack8 v k + evalPoly8 v p := rfl

@[simp] theorem evalPoly8_append (v : Fin 8 → ℝ) (p q : Poly8) :
    evalPoly8 v (p ++ q) = evalPoly8 v p + evalPoly8 v q := by
  simp [evalPoly8]

@[simp] theorem evalPoly8_constPoly (v : Fin 8 → ℝ) (c : Int) :
    evalPoly8 v (constPoly c) = c := by
  by_cases h : c = 0 <;> simp [constPoly, h]

theorem evalPoly8_addFuel (v : Fin 8 → ℝ) (fuel : Nat) (p q : Poly8) :
    evalPoly8 v (addFuel fuel p q) = evalPoly8 v p + evalPoly8 v q := by
  induction fuel generalizing p q with
  | zero => simp [addFuel]
  | succ n ih =>
    rcases p with _ | ⟨⟨a, c⟩, p⟩
    · simp [addFuel]
    rcases q with _ | ⟨⟨b, d⟩, q⟩
    · simp [addFuel]
    by_cases hab : a = b
    · subst b
      by_cases hcd : c + d = 0
      · simp only [addFuel, beq_self_eq_true, ite_true, hcd, ih, evalPoly8_cons]
        have h : (c : ℝ) + (d : ℝ) = 0 := by exact_mod_cast hcd
        linear_combination -evalPack8 v a * h
      · simp [addFuel, hcd, ih]
        ring
    · by_cases hlt : a < b <;> simp [addFuel, hab, hlt, ih] <;> ring

@[simp] theorem evalPoly8_add8 (v : Fin 8 → ℝ) (p q : Poly8) :
    evalPoly8 v (add8 p q) = evalPoly8 v p + evalPoly8 v q := evalPoly8_addFuel v _ p q

@[simp] theorem evalPoly8_neg8 (v : Fin 8 → ℝ) (p : Poly8) :
    evalPoly8 v (neg8 p) = -evalPoly8 v p := by
  induction p with
  | nil => simp [neg8]
  | cons x p ih =>
    rcases x with ⟨k, c⟩
    simp only [neg8, List.map_cons] at ih ⊢
    simp only [evalPoly8_cons, Int.cast_neg, ih]
    ring

@[simp] theorem evalPoly8_sub8 (v : Fin 8 → ℝ) (p q : Poly8) :
    evalPoly8 v (sub8 p q) = evalPoly8 v p - evalPoly8 v q := by
  simp [sub8, sub_eq_add_neg]

@[simp] theorem evalPoly8_scale8 (v : Fin 8 → ℝ) (c : Int) (p : Poly8) :
    evalPoly8 v (scale8 c p) = (c : ℝ) * evalPoly8 v p := by
  by_cases hc : c = 0
  · simp [scale8, hc]
  simp only [scale8, beq_iff_eq, hc, ite_false]
  induction p with
  | nil => simp
  | cons x p ih =>
    rcases x with ⟨k, d⟩
    simp only [List.map_cons, evalPoly8_cons, ih, Int.cast_mul]
    ring

private def PolyKeys (ok : Nat → Prop) (p : Poly8) : Prop := ∀ x ∈ p, ok x.1

theorem polyBounded8_iff {m : Nat} {p : Poly8} :
    polyBounded8 m p = true ↔ ∀ x ∈ p, maxNib8 m x.1 = true := by
  simp [polyBounded8, List.all_eq_true]

theorem polyBounded8_mono {m n : Nat} {p : Poly8} (h : m ≤ n)
    (hp : polyBounded8 m p = true) : polyBounded8 n p = true :=
  polyBounded8_iff.mpr fun x hx => maxNib8_mono h (polyBounded8_iff.mp hp x hx)

private theorem polyKeys_addFuel {ok : Nat → Prop} (fuel : Nat) {p q : Poly8}
    (hp : PolyKeys ok p) (hq : PolyKeys ok q) : PolyKeys ok (addFuel fuel p q) := by
  induction fuel generalizing p q with
  | zero => simpa [addFuel, PolyKeys, or_imp, forall_and] using And.intro hp hq
  | succ n ih =>
    rcases p with _ | ⟨⟨a, c⟩, p⟩
    · simpa [addFuel] using hq
    rcases q with _ | ⟨⟨b, d⟩, q⟩
    · simpa [addFuel] using hp
    have hp' : PolyKeys ok p := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    have hq' : PolyKeys ok q := fun x hx => hq x (List.mem_cons_of_mem _ hx)
    have ha : ok a := hp (a, c) (by simp)
    have hb : ok b := hq (b, d) (by simp)
    by_cases hab : a = b
    · by_cases hz : c + d = 0
      · simpa [addFuel, hab, hz] using ih hp' hq'
      · simpa [addFuel, PolyKeys, hab, hz, or_imp, forall_and] using And.intro (hab ▸ ha) (ih hp' hq')
    · by_cases hlt : a < b
      · simpa [addFuel, PolyKeys, hab, hlt, or_imp, forall_and] using And.intro ha (ih hp' hq)
      · simpa [addFuel, PolyKeys, hab, hlt, or_imp, forall_and] using And.intro hb (ih hp hq')

theorem polyBounded8_addFuel {m : Nat} (fuel : Nat) {p q : Poly8}
    (hp : polyBounded8 m p = true) (hq : polyBounded8 m q = true) :
    polyBounded8 m (addFuel fuel p q) = true :=
  polyBounded8_iff.mpr (polyKeys_addFuel (ok := fun k => maxNib8 m k = true) fuel (polyBounded8_iff.mp hp) (polyBounded8_iff.mp hq))

theorem polyBounded8_add8 {m : Nat} {p q : Poly8}
    (hp : polyBounded8 m p = true) (hq : polyBounded8 m q = true) :
    polyBounded8 m (add8 p q) = true := polyBounded8_addFuel _ hp hq

theorem polyBounded8_neg8 {m : Nat} {p : Poly8} (hp : polyBounded8 m p = true) :
    polyBounded8 m (neg8 p) = true := by
  apply polyBounded8_iff.mpr
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact polyBounded8_iff.mp hp y hy

theorem polyBounded8_sub8 {m : Nat} {p q : Poly8}
    (hp : polyBounded8 m p = true) (hq : polyBounded8 m q = true) :
    polyBounded8 m (sub8 p q) = true := polyBounded8_add8 hp (polyBounded8_neg8 hq)

theorem polyBounded8_scale8 {m : Nat} (c : Int) {p : Poly8}
    (hp : polyBounded8 m p = true) : polyBounded8 m (scale8 c p) = true := by
  by_cases hc : c = 0
  · simp [scale8, hc, polyBounded8]
  simp only [scale8, beq_iff_eq, hc, ite_false]
  apply polyBounded8_iff.mpr
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact polyBounded8_iff.mp hp y hy

theorem evalPoly8_mergePairs8 (v : Fin 8 → ℝ) (rows : List Poly8) :
    ((mergePairs8 rows).map (evalPoly8 v)).sum = (rows.map (evalPoly8 v)).sum := by
  match rows with
  | [] | [_] => rfl
  | p :: q :: rest =>
    simp [mergePairs8, evalPoly8_mergePairs8 v rest, add_assoc]

private theorem polyKeys_mergePairs8 {ok : Nat → Prop} (rows : List Poly8)
    (h : ∀ p ∈ rows, PolyKeys ok p) : ∀ p ∈ mergePairs8 rows, PolyKeys ok p := by
  match rows with
  | [] | [_] => exact h
  | p :: q :: rest =>
    intro x hx
    simp only [mergePairs8, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact polyKeys_addFuel _ (h p (by simp)) (h q (by simp))
    · exact polyKeys_mergePairs8 rest (fun r hr => h r (by simp [hr])) x hx

theorem polyBounded8_mergePairs8 {m : Nat} {rows : List Poly8}
    (h : ∀ p ∈ rows, polyBounded8 m p = true) :
    ∀ p ∈ mergePairs8 rows, polyBounded8 m p = true :=
  fun p hp => polyBounded8_iff.mpr (polyKeys_mergePairs8 (ok := fun k => maxNib8 m k = true) rows (fun r hr => polyBounded8_iff.mp (h r hr)) p hp)

theorem evalPoly8_mergeRows8 (v : Fin 8 → ℝ) (fuel : Nat) (rows : List Poly8) :
    evalPoly8 v (mergeRows8 fuel rows) = (rows.map (evalPoly8 v)).sum := by
  induction fuel generalizing rows with
  | zero =>
    induction rows with
    | nil => rfl
    | cons p rows ih => simp [mergeRows8] at ih ⊢; rw [ih]
  | succ n ih =>
    rcases rows with _ | ⟨p, _ | ⟨q, rest⟩⟩
    · rfl
    · simp [mergeRows8]
    · simp [mergeRows8, ih, evalPoly8_mergePairs8, add_assoc]

private theorem polyKeys_mergeRows8 {ok : Nat → Prop} (fuel : Nat) (rows : List Poly8)
    (h : ∀ p ∈ rows, PolyKeys ok p) : PolyKeys ok (mergeRows8 fuel rows) := by
  induction fuel generalizing rows with
  | zero =>
    intro x hx
    obtain ⟨p, hp, hx⟩ := List.mem_flatten.mp hx
    exact h p hp x hx
  | succ n ih =>
    rcases rows with _ | ⟨p, _ | ⟨q, rest⟩⟩
    · exact fun _ hx => False.elim (List.not_mem_nil hx)
    · exact h p (by simp)
    · apply ih
      intro x hx
      change x ∈ add8 p q :: mergePairs8 rest at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact polyKeys_addFuel _ (h p (by simp)) (h q (by simp))
      · exact polyKeys_mergePairs8 rest (fun r hr => h r (by simp [hr])) x hx

theorem polyBounded8_mergeRows8 {m : Nat} (fuel : Nat) (rows : List Poly8)
    (h : ∀ p ∈ rows, polyBounded8 m p = true) : polyBounded8 m (mergeRows8 fuel rows) = true :=
  polyBounded8_iff.mpr (polyKeys_mergeRows8 (ok := fun k => maxNib8 m k = true) fuel rows (fun p hp => polyBounded8_iff.mp (h p hp)))

private theorem rowMul8_sound (v : Fin 8 → ℝ) {m n k : Nat} (c : Int) {q : Poly8}
    (hk : maxNib8 m k = true) (hq : polyBounded8 n q = true) (hmn : m + n < 16) :
    evalPoly8 v (rowMul8 k c q) = ((c : ℝ) * evalPack8 v k) * evalPoly8 v q ∧
    polyBounded8 (m + n) (rowMul8 k c q) = true := by
  have hc := fun x hx => evalPack8_add v hk (polyBounded8_iff.mp hq x hx) hmn
  constructor
  · simp only [rowMul8, evalPoly8, List.map_map, ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    rintro ⟨j, d⟩ hj
    have he := (hc (j, d) hj).1
    change (↑(c * d) : ℝ) * evalPack8 v (k + j) =
      ((c : ℝ) * evalPack8 v k) * ((d : ℝ) * evalPack8 v j)
    rw [he, Int.cast_mul]
    ring
  · apply polyBounded8_iff.mpr
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (hc y hy).2

theorem mul8_sound (v : Fin 8 → ℝ) {m n : Nat} {p q : Poly8}
    (hp : polyBounded8 m p = true) (hq : polyBounded8 n q = true) (hmn : m + n < 16) :
    evalPoly8 v (mul8 p q) = evalPoly8 v p * evalPoly8 v q ∧
    polyBounded8 (m + n) (mul8 p q) = true := by
  have hr := fun x hx => rowMul8_sound v x.2 (polyBounded8_iff.mp hp x hx) hq hmn
  constructor
  · simp only [mul8, evalPoly8_mergeRows8, List.map_map]
    conv_rhs =>
      change (p.map fun (k, c) => (c : ℝ) * evalPack8 v k).sum * evalPoly8 v q
      rw [← List.sum_map_mul_right]
    congr 1
    exact List.map_congr_left fun x hx => (hr x hx).1
  · apply polyBounded8_mergeRows8
    intro r hr'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr'
    exact (hr x hx).2

theorem evalPoly8_mul8 (v : Fin 8 → ℝ) {m n : Nat} {p q : Poly8}
    (hp : polyBounded8 m p = true) (hq : polyBounded8 n q = true) (hmn : m + n < 16) :
    evalPoly8 v (mul8 p q) = evalPoly8 v p * evalPoly8 v q := (mul8_sound v hp hq hmn).1

theorem evalPoly8_nonneg (v : Fin 8 → ℝ) (hv : ∀ i, 0 ≤ v i) {p : Poly8}
    (hp : allNonneg8 p = true) : 0 ≤ evalPoly8 v p := by
  induction p with
  | nil => simp
  | cons x p ih =>
    rcases x with ⟨k, c⟩
    change (intNonneg c && allNonneg8 p) = true at hp
    rw [Bool.and_eq_true] at hp
    obtain ⟨hc, hp⟩ := hp
    have hc' : 0 ≤ (c : ℝ) := by cases c <;> simp_all [intNonneg]
    exact add_nonneg (mul_nonneg hc' (evalPack8_nonneg v k hv)) (ih hp)

/-! ## Blocks and Cauchy products -/

def evalBlocks8 (g e : Fin 8 → ℝ) (bs : Blocks8) : ℝ :=
  (bs.map fun (k, u) => evalPack8 g k * evalPoly8 e u).sum

@[simp] theorem evalBlocks8_nil (g e : Fin 8 → ℝ) : evalBlocks8 g e [] = 0 := rfl

@[simp] theorem evalBlocks8_cons (g e : Fin 8 → ℝ) (k : Nat) (u : Poly8) (bs : Blocks8) :
    evalBlocks8 g e ((k, u) :: bs) = evalPack8 g k * evalPoly8 e u + evalBlocks8 g e bs := rfl

@[simp] theorem evalBlocks8_append (g e : Fin 8 → ℝ) (p q : Blocks8) :
    evalBlocks8 g e (p ++ q) = evalBlocks8 g e p + evalBlocks8 g e q := by
  simp [evalBlocks8]

theorem blocksBounded8_iff {mo mi : Nat} {p : Blocks8} :
    blocksBounded8 mo mi p = true ↔
      ∀ x ∈ p, maxNib8 mo x.1 = true ∧ polyBounded8 mi x.2 = true := by
  induction p with
  | nil => simp [blocksBounded8]
  | cons x p ih =>
    rcases x with ⟨k, u⟩
    simp [blocksBounded8, ih, or_imp, forall_and, and_assoc, and_left_comm]

theorem blocksBounded8_mono {mo mi no ni : Nat} {p : Blocks8} (ho : mo ≤ no)
    (hi : mi ≤ ni) (hp : blocksBounded8 mo mi p = true) : blocksBounded8 no ni p = true :=
  blocksBounded8_iff.mpr fun x hx =>
    let h := blocksBounded8_iff.mp hp x hx
    ⟨maxNib8_mono ho h.1, polyBounded8_mono hi h.2⟩

private theorem bstAux_sound {lo hi : Option Nat} {t : BlockMap}
    (ht : t.bstAux lo hi = true) :
    t.toList.Pairwise (fun a b => a.1 < b.1) ∧
      ∀ x ∈ t.toList, (∀ b, lo = some b → b < x.1) ∧ (∀ b, hi = some b → x.1 < b) := by
  induction t generalizing lo hi with
  | empty => simp [BlockMap.toList]
  | node k v l r il ir =>
    simp only [BlockMap.bstAux, Bool.and_eq_true] at ht
    obtain ⟨⟨⟨hl, hh⟩, hleft⟩, hright⟩ := ht
    obtain ⟨hls, hlb⟩ := il hleft
    obtain ⟨hrs, hrb⟩ := ir hright
    have hklo : ∀ b, lo = some b → b < k := by
      rintro b rfl
      exact Nat.blt_eq.mp hl
    have hkhi : ∀ b, hi = some b → k < b := by
      rintro b rfl
      exact Nat.blt_eq.mp hh
    simp only [BlockMap.toList, List.pairwise_append, List.pairwise_cons, List.mem_append, List.mem_cons]
    refine ⟨⟨hls, ⟨fun x hx => (hrb x hx).1 k rfl, hrs⟩, ?_⟩, ?_⟩
    · rintro a ha b (rfl | hb)
      · exact (hlb a ha).2 k rfl
      · exact ((hlb a ha).2 k rfl).trans ((hrb b hb).1 k rfl)
    · rintro a (ha | rfl | ha)
      · obtain ⟨hlo, hhi⟩ := hlb a ha
        exact ⟨hlo, fun b hb => (hhi k rfl).trans (hkhi b hb)⟩
      · exact ⟨hklo, hkhi⟩
      · obtain ⟨hlo, hhi⟩ := hrb a ha
        exact ⟨fun b hb => (hklo b hb).trans (hlo k rfl), hhi⟩

theorem blockMap_toList_pairwise {t : BlockMap} (ht : t.bstOrdered = true) :
    (t.toList.map Prod.fst).Pairwise (· < ·) :=
  List.pairwise_map.mpr (bstAux_sound ht).1

theorem blockMap_toList_nodup {t : BlockMap} (ht : t.bstOrdered = true) :
    (t.toList.map Prod.fst).Nodup :=
  (blockMap_toList_pairwise ht).imp fun h => Nat.ne_of_lt h

private theorem lookup_eq_some_iff_of_bstAux {t : BlockMap} {lo hi : Option Nat}
    (ht : t.bstAux lo hi = true) (k : Nat) (v : Poly8) :
    t.lookup k = some v ↔ (k, v) ∈ t.toList := by
  induction t generalizing lo hi with
  | empty => simp [BlockMap.lookup, BlockMap.toList]
  | node key val l r il ir =>
    simp only [BlockMap.bstAux, Bool.and_eq_true] at ht
    obtain ⟨⟨_, hl⟩, hr⟩ := ht
    have hlo := (bstAux_sound hl).2 (k, v)
    have hhi := (bstAux_sound hr).2 (k, v)
    simp only [BlockMap.lookup, BlockMap.toList, List.mem_append, List.mem_cons, Prod.mk.injEq,
      beq_iff_eq, Nat.blt_eq]
    by_cases h : k = key
    · subst k
      have hnleft : (key, v) ∉ l.toList := fun hm => (Nat.lt_irrefl _) ((hlo hm).2 key rfl)
      have hnright : (key, v) ∉ r.toList := fun hm => (Nat.lt_irrefl _) ((hhi hm).1 key rfl)
      simp [hnleft, hnright, eq_comm]
    · by_cases hlt : k < key
      · have hn : (k, v) ∉ r.toList := fun hm => (Nat.lt_asymm hlt) ((hhi hm).1 key rfl)
        simp [h, hlt, hn, il hl]
      · have hn : (k, v) ∉ l.toList := fun hm => hlt ((hlo hm).2 key rfl)
        simp [h, hlt, hn, ir hr]

theorem blockMap_lookup_eq_some_iff {t : BlockMap} (ht : t.bstOrdered = true)
    {k : Nat} {v : Poly8} : t.lookup k = some v ↔ (k, v) ∈ t.toList :=
  lookup_eq_some_iff_of_bstAux ht k v

theorem blockMap_lookup_eq_none_iff {t : BlockMap} (ht : t.bstOrdered = true) {k : Nat} :
    t.lookup k = none ↔ ∀ v, (k, v) ∉ t.toList := by
  constructor
  · intro hn v hm
    have hs := (blockMap_lookup_eq_some_iff ht).mpr hm
    simp [hn] at hs
  · intro hn
    cases h : t.lookup k with
    | none => rfl
    | some v => exact False.elim (hn v ((blockMap_lookup_eq_some_iff ht).mp h))

theorem increasing_pairwise {keys : List Nat} (h : increasing keys = true) :
    keys.Pairwise (· < ·) := by
  match keys with
  | [] | [_] => simp
  | a :: b :: rest =>
    simp only [increasing, Bool.and_eq_true, Nat.blt_eq] at h
    have hp := increasing_pairwise h.2
    refine List.pairwise_cons.mpr ⟨fun c hc => ?_, hp⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp hp).1 c hc)

theorem increasing_nodup {keys : List Nat} (h : increasing keys = true) : keys.Nodup :=
  (increasing_pairwise h).imp fun hlt => Nat.ne_of_lt hlt

theorem coversMap_comm {t : KeyTree} {p q : Blocks8} :
    coversMap t p q = true ↔ coversMap t q p = true := by
  simp only [coversMap, List.all_eq_true]
  exact ⟨fun h a ha b hb => Nat.add_comm b.1 a.1 ▸ h b hb a ha,
    fun h a ha b hb => Nat.add_comm b.1 a.1 ▸ h b hb a ha⟩

def convolve8 (small large : Blocks8) : Blocks8 :=
  small.flatMap fun (b, u) => large.map fun (a, v) => (a + b, mul8 v u)

private theorem sum_map_flatMap {α β : Type} (l : List α) (f : α → List β) (w : β → ℝ) :
    ((l.flatMap f).map w).sum = (l.map fun x => ((f x).map w).sum).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.flatMap_cons, ih]

private theorem evalBlocks8_convolve (g e : Fin 8 → ℝ) {s l : Blocks8} {mo no mi ni : Nat}
    (hs : blocksBounded8 mo mi s = true) (hl : blocksBounded8 no ni l = true)
    (ho : mo + no < 16) (hi : mi + ni < 16) :
    evalBlocks8 g e (convolve8 s l) = evalBlocks8 g e s * evalBlocks8 g e l := by
  rw [evalBlocks8, convolve8, sum_map_flatMap]
  conv_rhs =>
    change (s.map fun (b, u) => evalPack8 g b * evalPoly8 e u).sum * evalBlocks8 g e l
    rw [← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  rintro ⟨b, u⟩ hb
  simp only [List.map_map]
  rw [evalBlocks8, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  rintro ⟨a, v⟩ ha
  have hsb := blocksBounded8_iff.mp hs (b, u) hb
  have hla := blocksBounded8_iff.mp hl (a, v) ha
  change evalPack8 g (a + b) * evalPoly8 e (mul8 v u) =
    (evalPack8 g b * evalPoly8 e u) * (evalPack8 g a * evalPoly8 e v)
  rw [(evalPack8_add g hla.1 hsb.1 (by omega)).1,
    evalPoly8_mul8 e hla.2 hsb.2 (by omega)]
  ring

private def slice8 (e : Fin 8 → ℝ) (k : Nat) (bs : Blocks8) : ℝ :=
  (bs.map fun (j, w) => if j = k then evalPoly8 e w else 0).sum

private theorem sum_map_filterMap_eq {α β : Type} (l : List α) (f : α → Option β) (w : β → ℝ) :
    ((l.filterMap f).map w).sum = (l.map fun x => (f x).elim 0 w).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases h : f x <;> simp [h, ih]

private theorem slice8_eq_filterMap (e : Fin 8 → ℝ) (k : Nat) (bs : Blocks8) :
    slice8 e k bs = (bs.filterMap (fun (j, w) => if j == k then some (evalPoly8 e w) else none)).sum := by
  rw [slice8, ← List.map_id (l := bs.filterMap _), sum_map_filterMap_eq]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨j, w⟩ _
  by_cases h : j = k <;> simp [h]

private theorem sum_map_key_of_absent {bs : Blocks8} {k : Nat} (w : Poly8 → ℝ)
    (h : ∀ u, (k, u) ∉ bs) :
    (bs.map fun (a, u) => if a = k then w u else 0).sum = 0 := by
  induction bs with
  | nil => rfl
  | cons x bs ih =>
    rcases x with ⟨a, u⟩
    have hn : a ≠ k := fun he => h u (by simp [he])
    simp [hn, ih (fun v hv => h v (List.mem_cons_of_mem _ hv))]

private theorem sum_map_key_of_mem {bs : Blocks8} {k : Nat} {u : Poly8} (w : Poly8 → ℝ)
    (hd : (bs.map Prod.fst).Nodup) (hm : (k, u) ∈ bs) :
    (bs.map fun (a, v) => if a = k then w v else 0).sum = w u := by
  induction bs with
  | nil => simp at hm
  | cons x bs ih =>
    rcases x with ⟨a, v⟩
    obtain ⟨hna, hd'⟩ := List.nodup_cons.mp hd
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      have hn : ∀ t, (k, t) ∉ bs := fun t ht => hna (List.mem_map.mpr ⟨(k, t), ht, rfl⟩)
      simp [sum_map_key_of_absent w hn]
    · have hn : a ≠ k := by
        rintro rfl
        exact hna (List.mem_map.mpr ⟨(a, u), hm, rfl⟩)
      simp [hn, ih hd' hm]

private theorem cauchy_row_eq (e : Fin 8 → ℝ) (k b : Nat) (u : Poly8)
    (l : BlockMap) {mo no ni : Nat} (hb : maxNib8 mo b = true)
    (hl : blocksBounded8 no ni l.toList = true) (ho : mo + no < 16) (ht : l.bstOrdered = true) :
    (if fits8 b k then (l.lookup (k - b)).elim 0 (fun v => evalPoly8 e (mul8 v u)) else 0) =
      slice8 e k (l.toList.map fun (a, v) => (a + b, mul8 v u)) := by
  change _ = ((l.toList.map _).map _).sum
  simp only [List.map_map]
  have he : ∀ x ∈ l.toList, x.1 + b = k ↔ fits8 b k = true ∧ x.1 = k - b := fun x hx =>
    add_eq_iff_fits8 (blocksBounded8_iff.mp hl x hx).1 hb (by omega)
  by_cases hf : fits8 b k = true
  · have hr : (l.toList.map ((fun (j, w) => if j = k then evalPoly8 e w else 0) ∘
          fun (a, v) => (a + b, mul8 v u))).sum =
        (l.toList.map fun (a, v) => if a = k - b then evalPoly8 e (mul8 v u) else 0).sum := by
      congr 1
      apply List.map_congr_left
      rintro ⟨a, v⟩ hx
      have h := he (a, v) hx
      simp only [hf, true_and] at h
      simp [h]
    rw [hr, ite_eq_left hf]
    cases h : l.lookup (k - b) with
    | none => exact (sum_map_key_of_absent (fun v => evalPoly8 e (mul8 v u)) ((blockMap_lookup_eq_none_iff ht).mp h)).symm
    | some v =>
      exact (sum_map_key_of_mem (fun v => evalPoly8 e (mul8 v u)) (blockMap_toList_nodup ht) ((blockMap_lookup_eq_some_iff ht).mp h)).symm
  · rw [ite_eq_right hf]
    symm
    calc
      _ = (l.toList.map fun _ => (0 : ℝ)).sum := by
        congr 1
        apply List.map_congr_left
        rintro ⟨a, v⟩ hx
        have hn : a + b ≠ k := fun h => hf ((he (a, v) hx).mp h).1
        simp [hn]
      _ = 0 := by simp

private theorem eval_cauchyMapAt8 (e : Fin 8 → ℝ) (k : Nat) {s : Blocks8} {l : BlockMap}
    {mo no mi ni : Nat} (hs : blocksBounded8 mo mi s = true)
    (hl : blocksBounded8 no ni l.toList = true) (ho : mo + no < 16) (ht : l.bstOrdered = true) :
    evalPoly8 e (cauchyMapAt8 k s l) = slice8 e k (convolve8 s l.toList) := by
  rw [cauchyMapAt8, evalPoly8_mergeRows8, sum_map_filterMap_eq, slice8, convolve8, sum_map_flatMap]
  congr 1
  apply List.map_congr_left
  rintro ⟨b, u⟩ hb
  have h := cauchy_row_eq e k b u l (blocksBounded8_iff.mp hs (b, u) hb).1 hl ho ht
  by_cases hf : fits8 b k = true
  · cases hlk : l.lookup (k - b) <;> simpa [hf, hlk, slice8] using h
  · simpa [hf, slice8] using h

theorem polyBounded8_cauchyMapAt8 (k : Nat) {s : Blocks8} {l : BlockMap} {mo no mi ni : Nat}
    (hs : blocksBounded8 mo mi s = true) (hl : blocksBounded8 no ni l.toList = true)
    (hi : mi + ni < 16) (ht : l.bstOrdered = true) :
    polyBounded8 (mi + ni) (cauchyMapAt8 k s l) = true := by
  apply polyBounded8_mergeRows8
  intro r hr
  obtain ⟨⟨b,u⟩, hb, hr⟩ := List.mem_filterMap.mp hr
  by_cases hf : fits8 b k = true
  · cases h : l.lookup (k - b) with
    | none => simp [hf, h] at hr
    | some v =>
      simp only [hf, ite_true, h, Option.some.injEq] at hr
      subst r
      have hv := (blockMap_lookup_eq_some_iff ht).mp h
      rw [Nat.add_comm]
      exact (mul8_sound (fun _ => 0) (blocksBounded8_iff.mp hl _ hv).2
        (blocksBounded8_iff.mp hs _ hb).2 (by omega)).2
  · simp [hf] at hr

theorem evalBlocks8_convolve_eq_cauchyMapAt8 (e : Fin 8 → ℝ) (k : Nat)
    {s : Blocks8} {l : BlockMap} {mo no mi ni : Nat} (hs : blocksBounded8 mo mi s = true)
    (hl : blocksBounded8 no ni l.toList = true) (ho : mo + no < 16) (hi : mi + ni < 16)
    (ht : l.bstOrdered = true) :
    evalPoly8 e (cauchyMapAt8 k s l) =
      ((convolve8 s l.toList).filterMap
        (fun (j, w) => if j == k then some (evalPoly8 e w) else none)).sum ∧
    polyBounded8 (mi + ni) (cauchyMapAt8 k s l) = true :=
  ⟨(eval_cauchyMapAt8 e k hs hl ho ht).trans (slice8_eq_filterMap e k _),
    polyBounded8_cauchyMapAt8 k hs hl hi ht⟩

private theorem evalBlocks8_reassemble (g e : Fin 8 → ℝ) (bs : Blocks8) (keys : List Nat)
    (hd : keys.Nodup) (hc : ∀ x ∈ bs, x.1 ∈ keys) :
    evalBlocks8 g e bs = (keys.map fun k => evalPack8 g k * slice8 e k bs).sum := by
  rw [← List.sum_toFinset _ hd]
  induction bs with
  | nil => simp [slice8]
  | cons x bs ih =>
    rcases x with ⟨k, u⟩
    have hk : k ∈ keys.toFinset := List.mem_toFinset.mpr (hc (k, u) (by simp))
    conv_rhs =>
      change ∑ j ∈ keys.toFinset, evalPack8 g j * ((if k = j then evalPoly8 e u else 0) + slice8 e j bs)
      simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
    rw [Finset.sum_eq_single k]
    · simp [ih (fun x hx => hc x (by simp [hx]))]
    · intro j _ hj
      simp [Ne.symm hj]
    · exact fun hn => (hn hk).elim

/-- The per-product checks for a Cauchy sum, with a common bound on output inner degrees. -/
def CauchyPairCheck8 (cap : Nat) (kt : KeyTree) (s : Blocks8) (l : BlockMap) : Prop :=
  l.bstOrdered = true ∧ coversMap kt s l.toList = true ∧
    ∃ mo no mi ni, blocksBounded8 mo mi s = true ∧ blocksBounded8 no ni l.toList = true ∧
      mo + no < 16 ∧ mi + ni ≤ cap

theorem eval_cauchyMapAt8_reassemble (g e : Fin 8 → ℝ) {keys : List Nat} {kt : KeyTree}
    {cap : Nat} {s : Blocks8} {l : BlockMap} (hcap : cap < 16)
    (hk : keys.Nodup) (hkt : ∀ k, kt.mem k = true → k ∈ keys)
    (hc : CauchyPairCheck8 cap kt s l) :
    evalBlocks8 g e s * evalBlocks8 g e l.toList =
      (keys.map fun k => evalPack8 g k * evalPoly8 e (cauchyMapAt8 k s l)).sum := by
  obtain ⟨ht, hc, mo, no, mi, ni, hs, hl, ho, hi⟩ := hc
  rw [← evalBlocks8_convolve g e hs hl ho (hi.trans_lt hcap)]
  rw [evalBlocks8_reassemble g e _ keys hk]
  · congr 1
    apply List.map_congr_left
    intro k _
    rw [eval_cauchyMapAt8 e k hs hl ho ht]
  · intro x hx
    obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    change b.1 + a.1 ∈ keys
    rw [Nat.add_comm]
    exact hkt _ (List.all_eq_true.mp (List.all_eq_true.mp hc a ha) b hb)

theorem eval_cauchySumMapAt8_reassemble (g e : Fin 8 → ℝ) {keys : List Nat} {kt : KeyTree}
    {cap : Nat} {pairs : List (Blocks8 × BlockMap)} (hcap : cap < 16)
    (hk : keys.Nodup) (hkt : ∀ k, kt.mem k = true → k ∈ keys)
    (hc : ∀ x ∈ pairs, CauchyPairCheck8 cap kt x.1 x.2) :
    (pairs.map fun (s, l) => evalBlocks8 g e s * evalBlocks8 g e l.toList).sum =
      (keys.map fun k => evalPack8 g k * evalPoly8 e (cauchySumMapAt8 k pairs)).sum ∧
    ∀ k, polyBounded8 cap (cauchySumMapAt8 k pairs) = true := by
  constructor
  · simp only [cauchySumMapAt8, evalPoly8_mergeRows8, List.map_map]
    induction pairs with
    | nil => simp
    | cons x pairs ih =>
      rcases x with ⟨s, l⟩
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, mul_add, List.sum_map_add]
      rw [eval_cauchyMapAt8_reassemble g e hcap hk hkt (hc (s, l) (by simp))]
      rw [ih (fun x hx => hc x (List.mem_cons_of_mem _ hx))]
  · intro k
    apply polyBounded8_mergeRows8
    intro r hr
    obtain ⟨⟨s, l⟩, hx, rfl⟩ := List.mem_map.mp hr
    obtain ⟨ht, _, mo, no, mi, ni, hs, hl, _, hi⟩ := hc (s, l) hx
    exact polyBounded8_mono hi (polyBounded8_cauchyMapAt8 k hs hl (hi.trans_lt hcap) ht)

theorem evalBlocks8_of_cauchyMapAt8 (g e : Fin 8 → ℝ) {kt : KeyTree} {cap : Nat}
    {s out : Blocks8} {l : BlockMap} (hcap : cap < 16)
    (hk : (out.map Prod.fst).Nodup) (hkt : ∀ k, kt.mem k = true → k ∈ out.map Prod.fst)
    (hc : CauchyPairCheck8 cap kt s l)
    (hout : ∀ x ∈ out, x.2 = cauchyMapAt8 x.1 s l) :
    evalBlocks8 g e out = evalBlocks8 g e s * evalBlocks8 g e l.toList := by
  rw [eval_cauchyMapAt8_reassemble g e hcap hk hkt hc, evalBlocks8, List.map_map]
  congr 1
  exact List.map_congr_left fun x hx => by simp [hout x hx]

/-! ## Re-expansion in the individual rates -/

def outerEnv (p : Params) : Fin 8 → ℝ :=
  ![p.a, p.b4, p.b10, p.c, p.e4, p.f10, p.e1, p.f7]

def bandInnerEnv (p : Params) : Fin 8 → ℝ :=
  ![p.u2 + p.u3, p.u3, p.v5 + p.v6, p.v6, p.x8 + p.x9, p.x9, p.y11 + p.y12, p.y12]

private def afterUEnv (p : Params) : Fin 8 → ℝ :=
  ![p.u2, p.u3, p.v5 + p.v6, p.v6, p.x8 + p.x9, p.x9, p.y11 + p.y12, p.y12]

def midInnerEnv (p : Params) : Fin 8 → ℝ :=
  ![p.u2, p.u3, p.v5 + p.v6, p.v6, p.x8, p.x9, p.y11 + p.y12, p.y12]

private def afterVEnv (p : Params) : Fin 8 → ℝ :=
  ![p.u2, p.u3, p.v5, p.v6, p.x8, p.x9, p.y11 + p.y12, p.y12]

def rawInnerEnv (p : Params) : Fin 8 → ℝ :=
  ![p.u2, p.u3, p.v5, p.v6, p.x8, p.x9, p.y11, p.y12]

private theorem choose_eq_natChoose (n i : Nat) : choose n i = n.choose i := by
  induction n generalizing i with
  | zero => cases i <;> simp [choose]
  | succ n ih =>
    cases i with
    | zero => simp [choose]
    | succ i => simp [choose, Nat.choose_succ_succ, ih]

private theorem pack_replace_two (pos : Nat) (hp : pos + 1 < 8) (f : Nat → Nat) (x y : Nat) :
    pack 8 (fun j => if j = pos then x else if j = pos + 1 then y else f j) =
      pack 8 (fun j => if j = pos ∨ j = pos + 1 then 0 else f j) +
        x * 16 ^ pos + y * 16 ^ (pos + 1) := by
  rw [← pack_single 8 pos x (by omega), ← pack_single 8 (pos + 1) y hp, ← pack_add, ← pack_add]
  apply pack_congr
  intro j _
  by_cases h : j = pos
  · simp [h]
  · by_cases h' : j = pos + 1 <;> simp [h, h']

private theorem expand_key_digits (pos key i : Nat) (hp : pos + 1 < 8) (hk : key < 16 ^ 8)
    (hi : i ≤ digit pos key) (hd : digit pos key + digit (pos + 1) key < 16) :
    let x := digit pos key
    let y := digit (pos + 1) key
    let base := key - x * 16 ^ pos - y * 16 ^ (pos + 1)
    let k := base + i * 16 ^ pos + (y + x - i) * 16 ^ (pos + 1)
    k < 16 ^ 8 ∧ ∀ j < 8,
      nib j k = if j = pos then i else if j = pos + 1 then y + x - i else nib j key := by
  dsimp only
  let x := digit pos key
  let y := digit (pos + 1) key
  let f := fun j => if j = pos ∨ j = pos + 1 then 0 else digit j key
  have hh := pack_replace_two pos hp (fun j => digit j key) x y
  have hEq : pack 8 (fun j => if j = pos then x else if j = pos + 1 then y else digit j key) = key := by
    refine Eq.trans (pack_congr (g := fun j => digit j key) ?_) (pack_digits hk)
    intro j _
    by_cases h : j = pos
    · simp [h, x]
    · by_cases h' : j = pos + 1 <;> simp [h, h', y]
  have hbase : key - x * 16 ^ pos - y * 16 ^ (pos + 1) = pack 8 f := by
    rw [hEq] at hh
    change key = pack 8 f + x * 16 ^ pos + y * 16 ^ (pos + 1) at hh
    omega
  have hnew := pack_replace_two pos hp (fun j => digit j key) i (y + x - i)
  have hbounded : ∀ j < 8,
      (if j = pos then i else if j = pos + 1 then y + x - i else digit j key) < 16 := by
    intro j _
    by_cases h : j = pos
    · simp [h]; omega
    · by_cases h' : j = pos + 1
      · simp [h']; omega
      · simp [h, h', digit_lt]
  change _ < 16 ^ 8 ∧ _
  rw [hbase, ← hnew]
  refine ⟨pack_lt hbounded, fun j hj => ?_⟩
  rw [nib_eq_digit j _ hj, digit_pack hj hbounded, nib_eq_digit j _ hj]

private theorem expandTerm8_map (pos key : Nat) (c : Int) (hp : pos + 1 < 8) :
    expandTerm8 pos key c =
      (List.range (digit pos key + 1)).map fun i =>
        let x := digit pos key
        let y := digit (pos + 1) key
        (key - x * 16 ^ pos - y * 16 ^ (pos + 1) +
          i * 16 ^ pos + (y + x - i) * 16 ^ (pos + 1), c * Int.ofNat (choose x i)) := by
  have hb : pos < 8 := by omega
  have he : pw16 pos = 16 ^ pos := by interval_cases pos <;> rfl
  simp [expandTerm8, he, digit, pow_succ]

/-- Replace the first variable of an adjacent pair by the sum of the two variables. -/
def sumEnv (v : Fin 8 → ℝ) (a b : Fin 8) : Fin 8 → ℝ :=
  fun j => if j = a then v a + v b else v j

private theorem evalPack8_split (v : Fin 8 → ℝ) (k : Nat) {a b : Fin 8} (hab : a ≠ b) :
    evalPack8 v k =
      (∏ j ∈ (Finset.univ.erase a).erase b, v j ^ nib j.val k) *
        v a ^ nib a.val k * v b ^ nib b.val k := by
  rw [mul_right_comm, Finset.prod_erase_mul _ _ (by simp [hab.symm]),
    Finset.prod_erase_mul _ _ (Finset.mem_univ a)]
  rfl

theorem evalPoly8_expandTerm8 (v : Fin 8 → ℝ) (pos key : Nat) (c : Int)
    (hp : pos + 1 < 8) (hk : key < 16 ^ 8)
    (hd : nib pos key + nib (pos + 1) key < 16) :
    evalPoly8 v (expandTerm8 pos key c) =
      (c : ℝ) * evalPack8 (sumEnv v ⟨pos, by omega⟩ ⟨pos + 1, hp⟩) key := by
  let a : Fin 8 := ⟨pos, by omega⟩
  let b : Fin 8 := ⟨pos + 1, hp⟩
  have hab : a ≠ b := fun h => by have := congrArg Fin.val h; change pos = pos + 1 at this; omega
  let x := digit pos key
  let y := digit (pos + 1) key
  have hd' : x + y < 16 := by
    simpa only [nib_eq_digit pos key (by omega), nib_eq_digit (pos + 1) key hp] using hd
  let C := ∏ j ∈ (Finset.univ.erase a).erase b, v j ^ nib j.val key
  have hmain : evalPack8 (sumEnv v a b) key = C * (v a + v b) ^ x * v b ^ y := by
    rw [evalPack8_split (sumEnv v a b) key hab]
    have hC : (∏ j ∈ (Finset.univ.erase a).erase b, sumEnv v a b j ^ nib j.val key) = C := by
      apply Finset.prod_congr rfl
      intro j hj
      have hn : j ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
      simp [sumEnv, hn]
    rw [hC]
    change _ = _
    simp only [sumEnv, ite_true, hab.symm, ite_false]
    rw [show nib a.val key = x from nib_eq_digit _ _ a.isLt,
      show nib b.val key = y from nib_eq_digit _ _ b.isLt]
  rw [hmain, expandTerm8_map pos key c hp]
  simp only [evalPoly8, List.map_map]
  let term := fun i : Nat => v a ^ i * v b ^ (x - i) * ((x.choose i : Nat) : ℝ)
  have hterms :
      (List.range (x + 1)).map ((fun (k, c) => (c : ℝ) * evalPack8 v k) ∘ fun i =>
        (key - x * 16 ^ pos - y * 16 ^ (pos + 1) +
          i * 16 ^ pos + (y+x-i) * 16 ^ (pos + 1), c * Int.ofNat (choose x i))) =
      (List.range (x + 1)).map fun i => ((c : ℝ) * C * v b ^ y) * term i := by
    apply List.map_congr_left
    intro i hi
    have hil : i ≤ x := by have := List.mem_range.mp hi; omega
    let k := key - x * 16 ^ pos - y * 16 ^ (pos + 1) +
      i * 16 ^ pos + (y+x-i) * 16 ^ (pos + 1)
    have h := (expand_key_digits pos key i hp hk hil hd').2
    change (↑(c * Int.ofNat (choose x i)) : ℝ) * evalPack8 v k = _
    have hC : (∏ j ∈ (Finset.univ.erase a).erase b, v j ^ nib j.val k) = C := by
      apply Finset.prod_congr rfl
      intro j hj
      have h1 : j.val ≠ pos := fun he =>
        Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj) (Fin.ext he)
      have h2 : j.val ≠ pos + 1 := fun he => Finset.ne_of_mem_erase hj (Fin.ext he)
      rw [h j.val j.isLt]
      simp only [h1, h2, ite_false]
    have ha : nib a.val k = i := by simpa [a, k] using h a.val a.isLt
    have hb : nib b.val k = y + x - i := by simpa [b, k, x, y] using h b.val b.isLt
    rw [evalPack8_split v k hab, hC, ha, hb, show y + x - i = y + (x-i) by omega, pow_add]
    simp only [Int.cast_mul, choose_eq_natChoose, term]
    change (c : ℝ) * ((↑(x.choose i) : Int) : ℝ) *
      (C * v a ^ i * (v b ^ y * v b ^ (x-i))) = _
    rw [Int.cast_natCast]
    ring
  change (_ : List ℝ).sum = _
  rw [hterms, List.sum_map_mul_left, ← List.sum_toFinset term (List.nodup_range), List.toFinset_range]
  change ((c : ℝ) * C * v b ^ y) * (∑ i ∈ Finset.range (x+1), term i) = _
  rw [← show (v a + v b) ^ x = _ from add_pow (v a) (v b) x]
  ring

/-- Conditions for an adjacent expansion, allowing higher degrees at previously expanded positions. -/
def Expandable8 (pos : Nat) (p : Poly8) : Prop :=
  ∀ x ∈ p, x.1 < 16 ^ 8 ∧ nib pos x.1 + nib (pos + 1) x.1 < 16

theorem expandable8_of_polyBounded8 {pos m : Nat} {p : Poly8} (hp : pos + 1 < 8)
    (hm : m + m < 16) (hb : polyBounded8 m p = true) : Expandable8 pos p := by
  intro x hx
  obtain ⟨hr, h⟩ := maxNib8_iff.mp (polyBounded8_iff.mp hb x hx)
  exact ⟨hr, (Nat.add_le_add (h pos (by omega)) (h (pos + 1) hp)).trans_lt hm⟩

theorem evalPoly8_expandPair8 (v : Fin 8 → ℝ) (pos : Nat) (p : Poly8)
    (hp : pos + 1 < 8) (hb : Expandable8 pos p) :
    evalPoly8 v (expandPair8 pos p) =
      evalPoly8 (sumEnv v ⟨pos, by omega⟩ ⟨pos + 1, hp⟩) p := by
  rw [expandPair8, evalPoly8_mergeRows8, List.map_map, evalPoly8]
  congr 1
  apply List.map_congr_left
  rintro ⟨k, c⟩ hk
  exact evalPoly8_expandTerm8 v pos k c hp (hb _ hk).1 (hb _ hk).2

theorem expandPair8_preserves {pos : Nat} {p : Poly8} (hp : pos + 1 < 8)
    (hb : Expandable8 pos p) {P : Nat → Prop}
    (hP : ∀ k k', k' < 16 ^ 8 → (∀ j < 8, j ≠ pos → j ≠ pos + 1 → nib j k' = nib j k) →
      P k → P k')
    (h : ∀ x ∈ p, P x.1) : ∀ x ∈ expandPair8 pos p, P x.1 := by
  apply polyKeys_mergeRows8 (ok := P)
  intro row hr
  obtain ⟨⟨k, c⟩, hk, rfl⟩ := List.mem_map.mp hr
  have hB : k < 16 ^ 8 ∧ nib pos k + nib (pos + 1) k < 16 := hb (k, c) hk
  change PolyKeys P (expandTerm8 pos k c)
  rw [expandTerm8_map pos k c hp]
  intro z hz
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
  have hi' := List.mem_range.mp hi
  have hd : digit pos k + digit (pos + 1) k < 16 := by
    simpa only [nib_eq_digit pos k (by omega), nib_eq_digit (pos + 1) k hp] using hB.2
  obtain ⟨hrange, hdigit⟩ := expand_key_digits pos k i hp hB.1 (by omega) hd
  exact hP k _ hrange (fun j hj h1 h2 => by
    simpa only [h1, h2, ite_false] using hdigit j hj) (h _ hk)

theorem nib_bound_expandPair8 {pos j m : Nat} {p : Poly8} (hp : pos + 1 < 8)
    (hb : Expandable8 pos p) (hj : j < 8) (h1 : j ≠ pos) (h2 : j ≠ pos + 1)
    (h : ∀ x ∈ p, nib j x.1 ≤ m) :
    ∀ x ∈ expandPair8 pos p, nib j x.1 ≤ m :=
  expandPair8_preserves hp hb (P := fun k => nib j k ≤ m)
    (fun _ _ _ he hk => by rwa [he j hj h1 h2]) h

private theorem expandable8_expandPair8 {pos next : Nat} {p : Poly8}
    (hp : pos + 1 < 8) (hn : next + 1 < 8) (hb : Expandable8 pos p) (hx : Expandable8 next p)
    (h1 : next ≠ pos) (h2 : next ≠ pos + 1)
    (h3 : next + 1 ≠ pos) (h4 : next + 1 ≠ pos + 1) : Expandable8 next (expandPair8 pos p) :=
  expandPair8_preserves hp hb (P := fun k => k < 16 ^ 8 ∧ nib next k + nib (next + 1) k < 16)
    (fun _ _ hr he hk => ⟨hr, by simpa only [he next (by omega) h1 h2, he (next + 1) hn h3 h4] using hk.2⟩) hx

theorem outerEnv_nonneg {p : Params} (hp : CorePositive p) (i : Fin 8) :
    0 ≤ outerEnv p i := by
  fin_cases i
  · exact hp.a.le
  · exact hp.b4
  · exact hp.b10
  · exact hp.c.le
  · exact hp.e4
  · exact hp.f10
  · exact hp.e1
  · exact hp.f7

private theorem rawInnerEnv_nonneg {p : Params} (hp : CorePositive p) (i : Fin 8) :
    0 ≤ rawInnerEnv p i := by
  fin_cases i
  · exact hp.u2
  · exact hp.u3.le
  · exact hp.v5
  · exact hp.v6.le
  · exact hp.x8
  · exact hp.x9.le
  · exact hp.y11
  · exact hp.y12.le

private theorem sumEnv_nonneg {v : Fin 8 → ℝ} (h : ∀ j, 0 ≤ v j) (a b j : Fin 8) :
    0 ≤ sumEnv v a b j := by
  unfold sumEnv
  split
  · exact add_nonneg (h a) (h b)
  · exact h j

private theorem sumEnv_U (p : Params) : sumEnv (afterUEnv p) 0 1 = bandInnerEnv p := by
  funext i
  fin_cases i <;> rfl

private theorem sumEnv_X (p : Params) : sumEnv (midInnerEnv p) 4 5 = afterUEnv p := by
  funext i
  fin_cases i <;> rfl

private theorem sumEnv_V (p : Params) : sumEnv (afterVEnv p) 2 3 = midInnerEnv p := by
  funext i
  fin_cases i <;> rfl

private theorem sumEnv_Y (p : Params) : sumEnv (rawInnerEnv p) 6 7 = afterVEnv p := by
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 2500000 in
theorem evalPoly8_nonneg_of_coefficientCheck8 (p : Params) (hp : CorePositive p) (poly : Poly8)
    (hb : polyBounded8 7 poly = true) (hc : coefficientCheck8 poly = true) :
    0 ≤ evalPoly8 (bandInnerEnv p) poly := by
  have hraw := rawInnerEnv_nonneg hp
  have hV : ∀ i, 0 ≤ afterVEnv p i := sumEnv_Y p ▸ sumEnv_nonneg hraw 6 7
  have hmid : ∀ i, 0 ≤ midInnerEnv p i := sumEnv_V p ▸ sumEnv_nonneg hV 2 3
  have hU : ∀ i, 0 ≤ afterUEnv p i := sumEnv_X p ▸ sumEnv_nonneg hmid 4 5
  have hband : ∀ i, 0 ≤ bandInnerEnv p i := sumEnv_U p ▸ sumEnv_nonneg hU 0 1
  let q := expandPair8 0 poly
  let r := expandPair8 4 q
  let s := expandPair8 2 r
  have hex (j : Nat) (hj : j + 1 < 8) := expandable8_of_polyBounded8 hj (by decide) hb
  have h0 := hex 0 (by decide)
  have hq (j : Nat) (hj : j + 1 < 8) (hlo : 2 ≤ j) : Expandable8 j q :=
    expandable8_expandPair8 (by decide) hj h0 (hex j hj) (by omega) (by omega) (by omega) (by omega)
  have h4 := hq 4 (by decide) (by decide)
  have h2 : Expandable8 2 r := expandable8_expandPair8 (by decide) (by decide) h4
    (hq 2 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
  have h6r : Expandable8 6 r := expandable8_expandPair8 (by decide) (by decide) h4
    (hq 6 (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
  have h6 : Expandable8 6 s := expandable8_expandPair8 (by decide) (by decide) h2 h6r
    (by decide) (by decide) (by decide) (by decide)
  have e0 : evalPoly8 (afterUEnv p) q = evalPoly8 (bandInnerEnv p) poly := by
    rw [← sumEnv_U p]
    exact evalPoly8_expandPair8 (afterUEnv p) 0 poly (by decide) h0
  have e4 : evalPoly8 (midInnerEnv p) r = evalPoly8 (afterUEnv p) q := by
    rw [← sumEnv_X p]
    exact evalPoly8_expandPair8 (midInnerEnv p) 4 q (by decide) h4
  have e2 : evalPoly8 (afterVEnv p) s = evalPoly8 (midInnerEnv p) r := by
    rw [← sumEnv_V p]
    exact evalPoly8_expandPair8 (afterVEnv p) 2 r (by decide) h2
  have e6 : evalPoly8 (rawInnerEnv p) (expandPair8 6 s) = evalPoly8 (afterVEnv p) s := by
    rw [← sumEnv_Y p]
    exact evalPoly8_expandPair8 (rawInnerEnv p) 6 s (by decide) h6
  change (allNonneg8 poly || (allNonneg8 r || allNonneg8 (expandPair8 6 s))) = true at hc
  simp only [Bool.or_eq_true] at hc
  rcases hc with h | h | h
  · exact evalPoly8_nonneg _ hband h
  · rw [← e0, ← e4]
    exact evalPoly8_nonneg _ hmid h
  · rw [← e0, ← e4, ← e2, ← e6]
    exact evalPoly8_nonneg _ hraw h

/-! ## Symbolic multigraded formulas -/

private theorem evalBlocks8_blockAddFuel (g e : Fin 8 → ℝ) (fuel : Nat) (p q : Blocks8) :
    evalBlocks8 g e (blockAddFuel fuel p q) = evalBlocks8 g e p + evalBlocks8 g e q := by
  induction fuel generalizing p q with
  | zero => simp [blockAddFuel]
  | succ n ih =>
    rcases p with _ | ⟨⟨a, u⟩, p⟩
    · simp [blockAddFuel]
    rcases q with _ | ⟨⟨b, v⟩, q⟩
    · simp [blockAddFuel]
    by_cases hab : a = b
    · subst b
      by_cases hz : (add8 u v).isEmpty = true
      · have hnil : add8 u v = [] := List.isEmpty_iff.mp hz
        have h : evalPoly8 e u + evalPoly8 e v = 0 := by
          rw [← evalPoly8_add8, hnil, evalPoly8_nil]
        simp [blockAddFuel, hz, ih]
        linear_combination -evalPack8 g a * h
      · simp [blockAddFuel, hz, ih]
        ring
    · by_cases hlt : a < b <;> simp [blockAddFuel, hab, hlt, ih] <;> ring

@[simp] theorem evalBlocks8_blockAdd (g e : Fin 8 → ℝ) (p q : Blocks8) :
    evalBlocks8 g e (blockAdd p q) = evalBlocks8 g e p + evalBlocks8 g e q :=
  evalBlocks8_blockAddFuel g e _ p q

@[simp] theorem evalBlocks8_neg8 (g e : Fin 8 → ℝ) (p : Blocks8) :
    evalBlocks8 g e (p.map fun (k, u) => (k, neg8 u)) = -evalBlocks8 g e p := by
  induction p with
  | nil => simp
  | cons x p ih =>
    rcases x with ⟨a, u⟩
    simp only [List.map_cons, evalBlocks8_cons, evalPoly8_neg8, ih]
    ring

private theorem evalBlocks8_blockPairs (g e : Fin 8 → ℝ) (rows : List Blocks8) :
    ((blockPairs rows).map (evalBlocks8 g e)).sum = (rows.map (evalBlocks8 g e)).sum := by
  match rows with
  | [] | [_] => rfl
  | p :: q :: rest => simp [blockPairs, evalBlocks8_blockPairs g e rest, add_assoc]

private theorem evalBlocks8_blockRows (g e : Fin 8 → ℝ) (fuel : Nat) (rows : List Blocks8) :
    evalBlocks8 g e (blockRows fuel rows) = (rows.map (evalBlocks8 g e)).sum := by
  induction fuel generalizing rows with
  | zero =>
    induction rows with
    | nil => rfl
    | cons p rows ih => simp [blockRows] at ih ⊢; rw [ih]
  | succ n ih =>
    rcases rows with _ | ⟨p, _ | ⟨q, rest⟩⟩
    · rfl
    · simp [blockRows]
    · simp [blockRows, ih, evalBlocks8_blockPairs, add_assoc]

def _root_.Conjectures.EnzymeCRNT.VassenaBandFastCore.Graded8.eval
    (g e : Fin 8 → ℝ) (p : VassenaBandFastCore.Graded8) : ℝ :=
  evalBlocks8 g e p.blocks

namespace Graded8

open VassenaBandFastCore.Graded8 (eval)

@[simp] theorem eval_add (g e : Fin 8 → ℝ) (p q : VassenaBandFastCore.Graded8) :
    eval g e (p + q) = eval g e p + eval g e q := evalBlocks8_blockAdd g e _ _

@[simp] theorem eval_neg (g e : Fin 8 → ℝ) (p : VassenaBandFastCore.Graded8) :
    eval g e (-p) = -eval g e p := evalBlocks8_neg8 g e _

@[simp] theorem eval_sub (g e : Fin 8 → ℝ) (p q : VassenaBandFastCore.Graded8) :
    eval g e (p - q) = eval g e p - eval g e q := by
  change eval g e (p + -q) = _
  simp [sub_eq_add_neg]

theorem eval_ofNat (g e : Fin 8 → ℝ) (n : Nat) :
    eval g e (VassenaBandFastCore.Graded8.ofNat n) = n := by
  by_cases h : n = 0 <;> simp [eval, VassenaBandFastCore.Graded8.ofNat, h]

@[simp] theorem eval_gradeVar (g e : Fin 8 → ℝ) (i : Fin 8) :
    eval g e (VassenaBandFastCore.Graded8.gradeVar i.val) = g i := by
  simp [eval, VassenaBandFastCore.Graded8.gradeVar]

@[simp] theorem eval_innerVar (g e : Fin 8 → ℝ) (i : Fin 8) :
    eval g e (VassenaBandFastCore.Graded8.innerVar i.val) = e i := by
  simp [eval, VassenaBandFastCore.Graded8.innerVar]

theorem eval_mul (g e : Fin 8 → ℝ) {p q : VassenaBandFastCore.Graded8} {mo no mi ni : Nat}
    (hp : blocksBounded8 mo mi p.blocks = true) (hq : blocksBounded8 no ni q.blocks = true)
    (ho : mo + no < 16) (hi : mi + ni < 16) :
    eval g e (p * q) = eval g e p * eval g e q := by
  change evalBlocks8 g e (blockRows 32
    (p.blocks.map fun (a, u) => q.blocks.map fun (b, v) => (a + b, mul8 u v))) = _
  rw [evalBlocks8_blockRows, List.map_map]
  conv_rhs =>
    change (p.blocks.map fun (a, u) => evalPack8 g a * evalPoly8 e u).sum * eval g e q
    rw [← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  rintro ⟨a, u⟩ ha
  rw [Function.comp_apply, evalBlocks8, eval, evalBlocks8, List.map_map, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  rintro ⟨b, v⟩ hb
  have hp' := blocksBounded8_iff.mp hp (a, u) ha
  have hq' := blocksBounded8_iff.mp hq (b, v) hb
  change evalPack8 g (a + b) * evalPoly8 e (mul8 u v) =
    (evalPack8 g a * evalPoly8 e u) * (evalPack8 g b * evalPoly8 e v)
  rw [(evalPack8_add g hp'.1 hq'.1 ho).1, evalPoly8_mul8 e hp'.2 hq'.2 hi]
  ring

private theorem eval_mul_at_seven (g e : Fin 8 → ℝ) {p q : VassenaBandFastCore.Graded8}
    (hp : blocksBounded8 7 7 p.blocks = true) (hq : blocksBounded8 7 7 q.blocks = true) :
    eval g e (p * q) = eval g e p * eval g e q :=
  eval_mul g e hp hq (by decide) (by decide)

theorem eval_pow (g e : Fin 8 → ℝ) (p : VassenaBandFastCore.Graded8) (n : Nat)
    (hp : blocksBounded8 7 7 p.blocks = true)
    (hb : ∀ k < n, blocksBounded8 7 7 (p ^ k).blocks = true) :
    eval g e (p ^ n) = eval g e p ^ n := by
  induction n with
  | zero =>
    change eval g e (VassenaBandFastCore.Graded8.ofNat 1) = _
    rw [pow_zero, eval_ofNat, Nat.cast_one]
  | succ n ih =>
    change eval g e (p * p ^ n) = (eval g e p) ^ (n+1)
    rw [eval_mul_at_seven g e hp (hb n (by omega)), ih (fun k hk => hb k (by omega)), pow_succ']

private theorem eval_pow_two (g e : Fin 8 → ℝ) (p : VassenaBandFastCore.Graded8)
    (hp : blocksBounded8 7 7 p.blocks = true)
    (h1 : blocksBounded8 7 7 (p ^ (1 : Nat)).blocks = true) :
    eval g e (p ^ (2 : Nat)) = eval g e p ^ 2 :=
  eval_pow g e p 2 hp (fun k hk => by interval_cases k <;> first | exact h1 | (change blocksBounded8 7 7 (VassenaBandFastCore.Graded8.ofNat 1).blocks = true; decide))

private theorem eval_pow_three (g e : Fin 8 → ℝ) (p : VassenaBandFastCore.Graded8)
    (hp : blocksBounded8 7 7 p.blocks = true)
    (h1 : blocksBounded8 7 7 (p ^ (1 : Nat)).blocks = true)
    (h2 : blocksBounded8 7 7 (p ^ (2 : Nat)).blocks = true) :
    eval g e (p ^ (3 : Nat)) = eval g e p ^ 3 :=
  eval_pow g e p 3 hp (fun k hk => by interval_cases k <;> first | exact h1 | exact h2 | (change blocksBounded8 7 7 (VassenaBandFastCore.Graded8.ofNat 1).blocks = true; decide))

private theorem eval_two (g e : Fin 8 → ℝ) :
    eval g e (2 : VassenaBandFastCore.Graded8) = 2 := by
  exact eval_ofNat g e 2

private theorem eval_six (g e : Fin 8 → ℝ) :
    eval g e (6 : VassenaBandFastCore.Graded8) = 6 := by
  exact eval_ofNat g e 6

end Graded8

local notation "bandEval" => fun p => VassenaBandFastCore.Graded8.eval (outerEnv p) (bandInnerEnv p)

set_option maxHeartbeats 1500000 in
private theorem eval_r8 (p : Params) (q : Nat) :
    bandEval p (r8 q) = VassenaPolyEngine.paramsEnv p q := by
  let g := outerEnv p
  let e := bandInnerEnv p
  change VassenaBandFastCore.Graded8.eval g e (r8 q) = _
  have hg0 : VassenaBandFastCore.Graded8.eval g e (VassenaBandFastCore.Graded8.gradeVar 0) = p.a :=
    Graded8.eval_gradeVar g e (0 : Fin 8)
  have hg1 : VassenaBandFastCore.Graded8.eval g e (VassenaBandFastCore.Graded8.gradeVar 1) = p.b4 :=
    Graded8.eval_gradeVar g e (1 : Fin 8)
  have hg2 : VassenaBandFastCore.Graded8.eval g e (VassenaBandFastCore.Graded8.gradeVar 2) = p.b10 :=
    Graded8.eval_gradeVar g e (2 : Fin 8)
  have hg3 : VassenaBandFastCore.Graded8.eval g e (VassenaBandFastCore.Graded8.gradeVar 3) = p.c :=
    Graded8.eval_gradeVar g e (3 : Fin 8)
  have hg4 : VassenaBandFastCore.Graded8.eval g e (VassenaBandFastCore.Graded8.gradeVar 4) = p.e4 :=
    Graded8.eval_gradeVar g e (4 : Fin 8)
  have hg5 : VassenaBandFastCore.Graded8.eval g e (VassenaBandFastCore.Graded8.gradeVar 5) = p.f10 :=
    Graded8.eval_gradeVar g e (5 : Fin 8)
  have hg6 : VassenaBandFastCore.Graded8.eval g e (VassenaBandFastCore.Graded8.gradeVar 6) = p.e1 :=
    Graded8.eval_gradeVar g e (6 : Fin 8)
  have hg7 : VassenaBandFastCore.Graded8.eval g e (VassenaBandFastCore.Graded8.gradeVar 7) = p.f7 :=
    Graded8.eval_gradeVar g e (7 : Fin 8)
  have he0 : VassenaBandFastCore.Graded8.eval g e (VassenaBandFastCore.Graded8.innerVar 0) = p.u2 + p.u3 :=
    Graded8.eval_innerVar g e (0 : Fin 8)
  have he1 : VassenaBandFastCore.Graded8.eval g e (VassenaBandFastCore.Graded8.innerVar 1) = p.u3 :=
    Graded8.eval_innerVar g e (1 : Fin 8)
  have he2 : VassenaBandFastCore.Graded8.eval g e (VassenaBandFastCore.Graded8.innerVar 2) = p.v5 + p.v6 :=
    Graded8.eval_innerVar g e (2 : Fin 8)
  have he3 : VassenaBandFastCore.Graded8.eval g e (VassenaBandFastCore.Graded8.innerVar 3) = p.v6 :=
    Graded8.eval_innerVar g e (3 : Fin 8)
  have he4 : VassenaBandFastCore.Graded8.eval g e (VassenaBandFastCore.Graded8.innerVar 4) = p.x8 + p.x9 :=
    Graded8.eval_innerVar g e (4 : Fin 8)
  have he5 : VassenaBandFastCore.Graded8.eval g e (VassenaBandFastCore.Graded8.innerVar 5) = p.x9 :=
    Graded8.eval_innerVar g e (5 : Fin 8)
  have he6 : VassenaBandFastCore.Graded8.eval g e (VassenaBandFastCore.Graded8.innerVar 6) = p.y11 + p.y12 :=
    Graded8.eval_innerVar g e (6 : Fin 8)
  have he7 : VassenaBandFastCore.Graded8.eval g e (VassenaBandFastCore.Graded8.innerVar 7) = p.y12 :=
    Graded8.eval_innerVar g e (7 : Fin 8)
  have hz : VassenaBandFastCore.Graded8.eval g e (0 : VassenaBandFastCore.Graded8) = 0 := by
    change VassenaBandFastCore.Graded8.eval g e (VassenaBandFastCore.Graded8.ofNat 0) = 0
    rw [Graded8.eval_ofNat, Nat.cast_zero]
  fun_cases r8 q <;>
    simp only [VassenaPolyEngine.paramsEnv, Graded8.eval_sub, hg0, hg1, hg2, hg3, hg4,
      hg5, hg6, hg7, he0, he1, he2, he3, he4, he5, he6, he7, hz, add_sub_cancel_right]

private def mappedCoefficients8 (p : Params) : VassenaPolyEngine.Coefficients ℝ :=
  ⟨bandEval p coefficients8.c1, bandEval p coefficients8.c2, bandEval p coefficients8.c3,
    bandEval p coefficients8.c4, bandEval p coefficients8.P5, bandEval p coefficients8.P6,
    bandEval p coefficients8.N6⟩

set_option maxHeartbeats 4000000 in
private theorem eval_coefficients8_formula (p : Params) :
    mappedCoefficients8 p = VassenaPolyEngine.coefficients (VassenaPolyEngine.paramsEnv p) := by
  simp (disch := decide +kernel) only [mappedCoefficients8, coefficients8,
    VassenaPolyEngine.coefficients, Graded8.eval_add, Graded8.eval_mul_at_seven, eval_r8]

theorem eval_coefficients8 (p : Params) :
    (bandEval p coefficients8.c1, bandEval p coefficients8.c2, bandEval p coefficients8.c3,
      bandEval p coefficients8.c4, bandEval p coefficients8.P5, bandEval p coefficients8.P6,
      bandEval p coefficients8.N6) = (c1 p, c2 p, c3 p, c4 p, P5 p, P6 p, N6 p) := by
  have h := (eval_coefficients8_formula p).trans (VassenaPolyEngine.coefficients_params p)
  exact congrArg (fun c : VassenaPolyEngine.Coefficients ℝ =>
    (c.c1, c.c2, c.c3, c.c4, c.P5, c.P6, c.N6)) h

set_option maxHeartbeats 4000000 in
theorem eval_W0_8 (p : Params) : bandEval p W0_8 = VassenaPolyEngine.W0 p := by
  simp (disch := decide +kernel) only [W0_8, VassenaPolyEngine.W0, VassenaPolyEngine.W0Formula,
    Graded8.eval_add, Graded8.eval_mul_at_seven, Graded8.eval_pow_two, Graded8.eval_pow_three,
    Graded8.eval_two, eval_r8]

set_option maxHeartbeats 4000000 in
theorem eval_deltaTwo8 (p : Params) : bandEval p deltaTwo8 = Δ2 p := by
  have h := (eval_coefficients8_formula p).trans (VassenaPolyEngine.coefficients_params p)
  have h1 := congrArg VassenaPolyEngine.Coefficients.c1 h
  have h2 := congrArg VassenaPolyEngine.Coefficients.c2 h
  have h3 := congrArg VassenaPolyEngine.Coefficients.c3 h
  change bandEval p coefficients8.c1 = _ at h1
  change bandEval p coefficients8.c2 = _ at h2
  change bandEval p coefficients8.c3 = _ at h3
  simp (disch := decide +kernel) only [deltaTwo8, Δ2, Graded8.eval_sub,
    Graded8.eval_mul_at_seven, h1, h2, h3]

set_option maxHeartbeats 4000000 in
theorem eval_l5_8 (p : Params) : bandEval p l5_8 = c1 p * c4 p - P5 p := by
  have h := (eval_coefficients8_formula p).trans (VassenaPolyEngine.coefficients_params p)
  have h1 := congrArg VassenaPolyEngine.Coefficients.c1 h
  have h4 := congrArg VassenaPolyEngine.Coefficients.c4 h
  have h5 := congrArg VassenaPolyEngine.Coefficients.P5 h
  change bandEval p coefficients8.c1 = _ at h1
  change bandEval p coefficients8.c4 = _ at h4
  change bandEval p coefficients8.P5 = _ at h5
  simp (disch := decide +kernel) only [l5_8, Graded8.eval_sub,
    Graded8.eval_mul_at_seven, h1, h4, h5]

set_option maxHeartbeats 4000000 in
theorem eval_P6m6N6_8 (p : Params) : bandEval p P6m6N6_8 = P6 p - 6 * N6 p := by
  have h := (eval_coefficients8_formula p).trans (VassenaPolyEngine.coefficients_params p)
  have hP := congrArg VassenaPolyEngine.Coefficients.P6 h
  have hN := congrArg VassenaPolyEngine.Coefficients.N6 h
  change bandEval p coefficients8.P6 = _ at hP
  change bandEval p coefficients8.N6 = _ at hN
  simp (disch := decide +kernel) only [P6m6N6_8, Graded8.eval_sub,
    Graded8.eval_mul_at_seven, Graded8.eval_six, hP, hN]

theorem eval_band_expression (p : Params) :
    bandEval p coefficients8.c4 * (bandEval p deltaTwo8 * bandEval p coefficients8.c3) +
      bandEval p coefficients8.P5 * (-bandEval p deltaTwo8 * bandEval p coefficients8.c2) +
      bandEval p l5_8 * (-bandEval p l5_8) + bandEval p P6m6N6_8 * bandEval p W0_8 =
    D0Plus p + VassenaPolyEngine.W0 p * (P6 p - 6 * N6 p) := by
  have h := (eval_coefficients8_formula p).trans (VassenaPolyEngine.coefficients_params p)
  have h2 := congrArg VassenaPolyEngine.Coefficients.c2 h
  have h3 := congrArg VassenaPolyEngine.Coefficients.c3 h
  have h4 := congrArg VassenaPolyEngine.Coefficients.c4 h
  have h5 := congrArg VassenaPolyEngine.Coefficients.P5 h
  change bandEval p coefficients8.c2 = _ at h2
  change bandEval p coefficients8.c3 = _ at h3
  change bandEval p coefficients8.c4 = _ at h4
  change bandEval p coefficients8.P5 = _ at h5
  rw [h2, h3, h4, h5, eval_deltaTwo8, eval_l5_8, eval_W0_8, eval_P6m6N6_8, D0Plus]
  ring

/-! ## Certificate assembly -/

def keyTreeKeys : KeyTree → List Nat
  | .leaf => []
  | .node k l r => keyTreeKeys l ++ k :: keyTreeKeys r

theorem keyTree_mem_sound {t : KeyTree} {k : Nat} (h : t.mem k = true) : k ∈ keyTreeKeys t := by
  induction t with
  | leaf => simp [KeyTree.mem] at h
  | node j l r il ir =>
    by_cases hj : k = j
    · simp [keyTreeKeys, hj]
    · by_cases hlt : k < j
      · have hl : l.mem k = true := by simpa [KeyTree.mem, hj, hlt] using h
        simp [keyTreeKeys, il hl]
      · have hr : r.mem k = true := by simpa [KeyTree.mem, hj, hlt] using h
        simp [keyTreeKeys, ir hr]

/-- Checks for an intermediate map made by slicing one product. -/
structure CauchyMapCertificate8 (s : Blocks8) (l out : BlockMap) where
  tree : KeyTree
  cap : Nat
  cap_lt : cap < 16
  ordered : out.bstOrdered = true
  keysCover : ∀ k, tree.mem k = true → k ∈ out.toList.map Prod.fst
  pairCheck : CauchyPairCheck8 cap tree s l
  slices : ∀ k v, out.lookup k = some v → v = cauchyMapAt8 k s l

theorem eval_cauchyMapCertificate8 (g e : Fin 8 → ℝ) {s : Blocks8} {l out : BlockMap}
    (h : CauchyMapCertificate8 s l out) :
    evalBlocks8 g e out.toList = evalBlocks8 g e s * evalBlocks8 g e l.toList :=
  evalBlocks8_of_cauchyMapAt8 g e h.cap_lt (blockMap_toList_nodup h.ordered) h.keysCover h.pairCheck
    (fun x hx => h.slices x.1 x.2 ((blockMap_lookup_eq_some_iff h.ordered).mpr (by simpa using hx)))

/-- Blocks and maps of the four signed products and their two intermediate products. -/
structure BandFactors8 where
  c2 : Blocks8
  c3 : Blocks8
  c4 : Blocks8
  P5 : Blocks8
  l5 : Blocks8
  remainder : Blocks8
  d2 : BlockMap
  negD2 : BlockMap
  d2c3 : BlockMap
  negD2c2 : BlockMap
  negL5 : BlockMap
  W0 : BlockMap

def BandFactors8.pairs (f : BandFactors8) : List (Blocks8 × BlockMap) :=
  [(f.c4, f.d2c3), (f.P5, f.negD2c2), (f.l5, f.negL5), (f.remainder, f.W0)]

/-- The literal factor checks and the checked identities for the intermediate products. -/
structure BandFactorsChecked8 (f : BandFactors8) where
  c2 : f.c2 = coefficients8.c2.blocks
  c3 : f.c3 = coefficients8.c3.blocks
  c4 : f.c4 = coefficients8.c4.blocks
  P5 : f.P5 = coefficients8.P5.blocks
  l5 : f.l5 = l5_8.blocks
  remainder : f.remainder = P6m6N6_8.blocks
  d2 : f.d2.toList = deltaTwo8.blocks
  negD2 : f.negD2.toList = (-deltaTwo8).blocks
  negL5 : f.negL5.toList = (-l5_8).blocks
  W0 : f.W0.toList = W0_8.blocks
  d2c3 : CauchyMapCertificate8 f.c3 f.d2 f.d2c3
  negD2c2 : CauchyMapCertificate8 f.c2 f.negD2 f.negD2c2

private theorem eval_bandFactors8 (p : Params) {f : BandFactors8} (hf : BandFactorsChecked8 f) :
    (f.pairs.map fun (s, l) => evalBlocks8 (outerEnv p) (bandInnerEnv p) s *
      evalBlocks8 (outerEnv p) (bandInnerEnv p) l.toList).sum =
    D0Plus p + VassenaPolyEngine.W0 p * (P6 p - 6 * N6 p) := by
  let g := outerEnv p
  let e := bandInnerEnv p
  rw [BandFactors8.pairs]
  change evalBlocks8 g e f.c4 * evalBlocks8 g e f.d2c3.toList +
    (evalBlocks8 g e f.P5 * evalBlocks8 g e f.negD2c2.toList +
    (evalBlocks8 g e f.l5 * evalBlocks8 g e f.negL5.toList +
    (evalBlocks8 g e f.remainder * evalBlocks8 g e f.W0.toList + 0))) = _
  rw [eval_cauchyMapCertificate8 g e hf.d2c3, eval_cauchyMapCertificate8 g e hf.negD2c2,
    hf.c2, hf.c3, hf.c4, hf.P5, hf.l5, hf.remainder, hf.d2, hf.negD2, hf.negL5, hf.W0, add_zero]
  change bandEval p coefficients8.c4 * (bandEval p coefficients8.c3 * bandEval p deltaTwo8) +
    (bandEval p coefficients8.P5 * (bandEval p coefficients8.c2 * bandEval p (-deltaTwo8)) +
    (bandEval p l5_8 * bandEval p (-l5_8) + bandEval p P6m6N6_8 * bandEval p W0_8)) = _
  rw [← eval_band_expression p]
  have regroup (a b c d l r w z nz nl : ℝ) (hz : nz = -z) (hl : nl = -l) :
      a * (b * z) + (c * (d * nz) + (l * nl + r * w)) =
        a * (z * b) + c * (-z * d) + l * (-l) + r * w := by
    rw [hz, hl]
    ring
  exact regroup (bandEval p coefficients8.c4) (bandEval p coefficients8.c3)
    (bandEval p coefficients8.P5) (bandEval p coefficients8.c2) (bandEval p l5_8)
    (bandEval p P6m6N6_8) (bandEval p W0_8) (bandEval p deltaTwo8)
    (bandEval p (-deltaTwo8)) (bandEval p (-l5_8))
    (Graded8.eval_neg g e deltaTwo8) (Graded8.eval_neg g e l5_8)

/-- Soundness of the checked band certificate, independent of the shape and partition of its data. -/
theorem band_poly_nonneg_of_certificate (p : Params) (hp : CorePositive p)
    {f : BandFactors8} {kt : KeyTree} {keys : List Nat}
    (hf : BandFactorsChecked8 f) (hkeys : increasing keys = true)
    (hkt : ∀ k, kt.mem k = true → k ∈ keys)
    (hpair : ∀ x ∈ f.pairs, CauchyPairCheck8 7 kt x.1 x.2)
    (hcoeff : (keys.all fun k => coefficientCheck8 (cauchySumMapAt8 k f.pairs)) = true) :
    0 ≤ D0Plus p + VassenaPolyEngine.W0 p * (P6 p - 6 * N6 p) := by
  have hr := eval_cauchySumMapAt8_reassemble (outerEnv p) (bandInnerEnv p)
    (by decide) (increasing_nodup hkeys) hkt hpair
  rw [← eval_bandFactors8 p hf, hr.1]
  apply List.sum_nonneg
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
  exact mul_nonneg (evalPack8_nonneg _ k (outerEnv_nonneg hp))
    (evalPoly8_nonneg_of_coefficientCheck8 p hp _ (hr.2 k) (List.all_eq_true.mp hcoeff k hk))

theorem band_boundary_D0Plus_nonneg_of_poly (p : Params) (hboundary : P6 p = 6 * N6 p)
    (hpoly : 0 ≤ D0Plus p + VassenaPolyEngine.W0 p * (P6 p - 6 * N6 p)) :
    0 ≤ D0Plus p := by simpa [hboundary] using hpoly

private theorem W0_nonneg (p : Params) (hp : CorePositive p) : 0 ≤ VassenaPolyEngine.W0 p := by
  have h := VassenaPolyEngine.paramsEnv_nonneg hp
  have h2 := h 2
  have h3 := h 3
  have h5 := h 5
  have h7 := h 7
  have h11 := h 11
  have h13 := h 13
  have h17 := h 17
  have h19 := h 19
  have h23 := h 23
  have h29 := h 29
  have h31 := h 31
  have h37 := h 37
  have h41 := h 41
  have h43 := h 43
  have h47 := h 47
  have h53 := h 53
  unfold VassenaPolyEngine.W0 VassenaPolyEngine.W0Formula
  dsimp only
  positivity

theorem nonband_D0Plus_nonneg_of_poly (p : Params) (hp : CorePositive p)
    (hnonband : P6 p ≤ 6 * N6 p)
    (hpoly : 0 ≤ D0Plus p + VassenaPolyEngine.W0 p * (P6 p - 6 * N6 p)) :
    0 ≤ D0Plus p := by
  have h := mul_nonpos_of_nonneg_of_nonpos (W0_nonneg p hp) (sub_nonpos.mpr hnonband)
  linarith

theorem nonband_R_uPlus_ge_N6_of_poly (p : Params) (hp : CorePositive p)
    (hN : N6 p ≤ P6 p) (hnonband : P6 p ≤ 6 * N6 p)
    (hpoly : 0 ≤ D0Plus p + VassenaPolyEngine.W0 p * (P6 p - 6 * N6 p)) :
    N6 p ≤ R p (uPlus p) :=
  hN.trans (R_uPlus_ge_of_D0Plus_nonneg_corePositive p hp
    (nonband_D0Plus_nonneg_of_poly p hp hnonband hpoly))

end
end Conjectures.EnzymeCRNT.VassenaBandFastSemantics
