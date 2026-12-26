module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.LJ8SoundnessKernel
public import FormalChemResearch.LJ8GlobalMin.Unconditional.LJ8UpperAndSeparation

@[expose] public section
set_option warningAsError false

open scoped BigOperators
open LJ8SoundnessKernel
namespace LJ8SparseGraphExclusion
/-- Rational endpoints of the strong and weak squared-distance boxes. -/
def strongLo : ℚ := (9013 / 10000) ^ 2
def strongHi : ℚ := 4400705370155879 / 2251799813685248
def weakLo : ℚ := 2200352685077939 / 1125899906842624
def diameterSq : ℚ := (24827 / 10000) ^ 2
def witnessUpper : ℚ := -1982148919215 / 100000000000
/-- A traceless tensor PSD direction. -/
structure TracelessCut (n : ℕ) where
  direction : Edge n → ℚ
/-- A centered Gram PSD direction. -/
structure GramCut (n : ℕ) where
  direction : Fin n → ℚ
/-- The product of two signed slacks at the endpoints of distance intervals. -/
structure RLTCut (ι : Type*) where
  left : ι
  right : ι
  leftUpper : Bool
  rightUpper : Bool
theorem TracelessCut.sound {n : ℕ} (cut : TracelessCut n) (X : Config n) :
    0 ≤ ∑ e, ∑ f, (cut.direction e : ℝ) * (cut.direction f : ℝ) *
      liftedTensorEntry (fun g h => edgeSqDist X g * edgeSqDist X h) e f :=
  traceless_tensor_lifted_cut_nonneg X _
theorem GramCut.sound {n : ℕ} (cut : GramCut n) (X : Config n) :
    0 ≤ ∑ i, ∑ j, (cut.direction i : ℝ) * (cut.direction j : ℝ) * centeredGram X i j :=
  centered_gram_psd X _
def RLTCut.slack (upper : Bool) (lo hi x : ℝ) : ℝ :=
  if upper then hi - x else x - lo
theorem RLTCut.sound {ι : Type*} (cut : RLTCut ι) (lo hi z : ι → ℝ)
    (hbox : ∀ i, lo i ≤ z i ∧ z i ≤ hi i) :
    0 ≤ RLTCut.slack cut.leftUpper (lo cut.left) (hi cut.left) (z cut.left) *
      RLTCut.slack cut.rightUpper (lo cut.right) (hi cut.right) (z cut.right) := by
  have hslack (i : ι) (upper : Bool) : 0 ≤ RLTCut.slack upper (lo i) (hi i) (z i) := by
    cases upper
    · exact sub_nonneg.mpr (hbox i).1
    · exact sub_nonneg.mpr (hbox i).2
  exact mul_nonneg (hslack _ _) (hslack _ _)
/-- Only rows with supplied multipliers need appear in a rational dual certificate. -/
structure DualLowerCertificate (ι κ : Type*) where
  rows : κ → ι → ℚ
  rhs : κ → ℚ
  weights : κ → ℚ
  lower : ι → ℚ
  upper : ι → ℚ
  cost : ι → ℚ
def DualLowerCertificate.bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (cert : DualLowerCertificate ι κ) : ℚ :=
  -(∑ k, cert.weights k * cert.rhs k) +
    ∑ i, let c := cert.cost i + ∑ k, cert.weights k * cert.rows k i
         min (c * cert.lower i) (c * cert.upper i)
theorem DualLowerCertificate.sound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (cert : DualLowerCertificate ι κ) (z : ι → ℝ)
    (hweights : ∀ k, 0 ≤ cert.weights k)
    (hrows : ∀ k, (∑ i, (cert.rows k i : ℝ) * z i) ≤ (cert.rhs k : ℝ))
    (hbox : ∀ i, (cert.lower i : ℝ) ≤ z i ∧ z i ≤ (cert.upper i : ℝ)) :
    (cert.bound : ℝ) ≤ ∑ i, (cert.cost i : ℝ) * z i := by
  have h := lp_dual_certificate_sound
    (fun k i => (cert.rows k i : ℝ)) (fun k => (cert.rhs k : ℝ))
    (fun i => (cert.lower i : ℝ)) (fun i => (cert.upper i : ℝ))
    (fun i => (cert.cost i : ℝ)) (fun k => (cert.weights k : ℝ)) z
    (fun k => by exact_mod_cast hweights k) hrows hbox
  simpa only [DualLowerCertificate.bound, Rat.cast_add, Rat.cast_neg, Rat.cast_sum,
    Rat.cast_mul, Rat.cast_min] using h
/-- A Farkas certificate is a box-constrained dual certificate of a positive lower
bound for the zero objective. -/
structure FarkasCertificate (ι κ : Type*) where
  dual : DualLowerCertificate ι κ
  zeroCost : ∀ i, dual.cost i = 0
theorem FarkasCertificate.sound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (cert : FarkasCertificate ι κ) (z : ι → ℝ) (hpositive : 0 < cert.dual.bound)
    (hweights : ∀ k, 0 ≤ cert.dual.weights k)
    (hrows : ∀ k, (∑ i, (cert.dual.rows k i : ℝ) * z i) ≤ (cert.dual.rhs k : ℝ))
    (hbox : ∀ i, (cert.dual.lower i : ℝ) ≤ z i ∧ z i ≤ (cert.dual.upper i : ℝ)) : False := by
  have h := cert.dual.sound z hweights hrows hbox
  have hp : (0 : ℝ) < (cert.dual.bound : ℝ) := by exact_mod_cast hpositive
  simp only [cert.zeroCost, Rat.cast_zero, zero_mul, Finset.sum_const_zero] at h
  exact (not_lt_of_ge h) hp
noncomputable section
theorem sqDist_swap {n : ℕ} (X : Config n) (i j : Fin n) :
    sqDist X i j = sqDist X j i := by
  apply Finset.sum_congr rfl
  intro k _
  ring
theorem support_of_mul {q a b c : ℝ} (hq : 0 < q)
    (h : 0 ≤ 1 - 2 * q ^ 3 - (a * q ^ 2 + b * q + c) * q ^ 6) :
    a * q ^ 2 + b * q + c ≤ ljPair q := by
  apply le_of_mul_le_mul_of_pos_right _ (pow_pos hq 6)
  unfold ljPair
  convert sub_nonneg.mp h using 1
  field_simp
def zeroA : ℝ := (10452152526564125498211929898170166015625 / 2171398419571597831272129253590362233702)
def zeroB : ℝ := (-913610078413086449982569560897453676171875 / 69484749426291130600708136114891591478464)
def zeroC : ℝ := (44605455426559953322615391571899866734375 / 6316795402390102781882557828626508316224)
def zeroFactor (q : ℝ) : ℝ :=
  (15625000 / 23647151) * q ^ 0 + (93527734375000 / 50835250037891) * q ^ 1 + (382616414265136718750 / 109282621251705836231) * q ^ 2 + (1021567195731725041335937500 / 234929331492263356085066171) * q ^ 3 + (4778352229656244830101977197265625 / 1010074432023019438747332471023422) * q ^ 4 + (10452152526564125498211929898170166015625 / 2171398419571597831272129253590362233702) * q ^ 5
theorem zeroSupport (q : ℝ) (hq : 0 < q) (hh : q ≤ 195431 / 100000) :
    zeroA * q ^ 2 + zeroB * q + zeroC ≤ ljPair q := by
  apply support_of_mul hq
  have hf : 1 - 2 * q ^ 3 - (zeroA * q ^ 2 + zeroB * q + zeroC) * q ^ 6 =
      (q - 22 / 25) ^ 2 * (195431 / 100000 - q) * zeroFactor q := by
    unfold zeroA zeroB zeroC zeroFactor
    ring
  rw [hf]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hh)) (by unfold zeroFactor; positivity)
theorem lj8_zero_weak_a_minus_energy_gt (X : Config 8)
    (box : ∀ p ∈ unorderedPairs 8,
      (strongLo : ℝ) ≤ sqDist X p.1 p.2 ∧ sqDist X p.1 p.2 ≤ (strongHi : ℝ)) :
    -(89 / 5 : ℝ) < ljEnergy X := by
  let S := ∑ p ∈ unorderedPairs 8, sqDist X p.1 p.2
  let T := ∑ p ∈ unorderedPairs 8, sqDist X p.1 p.2 ^ 2
  have hmoment : S ^ 2 ≤ 24 * T := rank3_distance_moment_ineq_eight X
  have hcard : (unorderedPairs 8).card = 28 := by decide
  have hcoeff : 0 < zeroA := by norm_num [zeroA]
  have hsum : zeroA * T + zeroB * S + 28 * zeroC ≤ ljEnergy X := by
    have h := Finset.sum_le_sum (s := unorderedPairs 8) fun p hp =>
      zeroSupport (sqDist X p.1 p.2)
        (lt_of_lt_of_le (by norm_num [strongLo]) (box p hp).1)
        ((box p hp).2.trans (by norm_num [strongHi]))
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      hcard, nsmul_eq_mul, Nat.cast_ofNat, S, T, ljEnergy] using h
  have hnonneg : 0 ≤ zeroA / 24 * (S + 12 * zeroB / zeroA) ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have hcomplete : zeroA * (S ^ 2 / 24) + zeroB * S + 28 * zeroC =
      zeroA / 24 * (S + 12 * zeroB / zeroA) ^ 2 +
        (28 * zeroC - 6 * zeroB ^ 2 / zeroA) := by
    field_simp [hcoeff.ne']
    ring
  have hmul : zeroA * (S ^ 2 / 24) ≤ zeroA * T :=
    mul_le_mul_of_nonneg_left (by linarith) hcoeff.le
  have hbound : -(89 / 5 : ℝ) < 28 * zeroC - 6 * zeroB ^ 2 / zeroA := by
    norm_num [zeroA, zeroB, zeroC]
  linarith
theorem lj8_zero_weak_a_minus_excluded (X : Config 8)
    (box : ∀ p ∈ unorderedPairs 8,
      (strongLo : ℝ) ≤ sqDist X p.1 p.2 ∧ sqDist X p.1 p.2 ≤ (strongHi : ℝ)) :
    (witnessUpper : ℝ) < ljEnergy X :=
  (by norm_num [witnessUpper] : (witnessUpper : ℝ) < -(89 / 5 : ℝ)).trans
    (lj8_zero_weak_a_minus_energy_gt X box)
abbrev Pair := Fin 8 × Fin 8
def color (i : Fin 8) : Bool := decide (i < 2)
def relabelings : Subgroup (Equiv.Perm (Fin 8)) where
  carrier := {σ | ∀ i, color (σ i) = color i}
  one_mem' := fun _ => rfl
  mul_mem' {a b} ha hb := fun i => (ha (b i)).trans (hb i)
  inv_mem' {a} ha := by
    intro i
    simpa using (ha (a.symm i)).symm
def relabel (σ : Equiv.Perm (Fin 8)) (X : Config 8) : Config 8 :=
  fun i => X (σ i)
theorem relabel_extend (pairs : List Pair)
    (hc : ∀ p ∈ pairs, color p.1 = color p.2)
    (he : ∀ p ∈ pairs, ∀ r ∈ pairs, p.1 = r.1 ↔ p.2 = r.2) :
    ∃ σ : relabelings, ∀ p ∈ pairs, σ.val p.1 = p.2 := by
  induction pairs with
  | nil => exact ⟨1, by simp⟩
  | cons p ps ih =>
    obtain ⟨σ, hs⟩ := ih (fun r hr => hc r (List.mem_cons_of_mem _ hr))
      (fun r hr t ht => he r (List.mem_cons_of_mem _ hr) t (List.mem_cons_of_mem _ ht))
    let a := σ.val p.1
    let b := p.2
    have hab : color a = color b := (σ.property p.1).trans (hc p (by simp))
    have hswap : Equiv.swap a b ∈ relabelings := by
      intro i
      by_cases hia : i = a
      · subst i
        simpa using hab.symm
      by_cases hib : i = b
      · subst i
        simpa using hab
      rw [Equiv.swap_apply_of_ne_of_ne hia hib]
    refine ⟨⟨Equiv.swap a b * σ.val, relabelings.mul_mem hswap σ.property⟩, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact Equiv.swap_apply_left _ _
    change Equiv.swap a b (σ.val r.1) = r.2
    rw [hs r hr]
    by_cases h : p.1 = r.1
    · have h₂ := (he p (by simp) r (List.mem_cons_of_mem _ hr)).mp h
      have h₁ : a = r.2 := (congrArg σ.val h).trans (hs r hr)
      rw [h₁, show b = r.2 from h₂, Equiv.swap_self]
      rfl
    · apply Equiv.swap_apply_of_ne_of_ne
      · intro h₁
        exact h (σ.val.injective (h₁.symm.trans (hs r hr).symm))
      · intro h₂
        exact h ((he p (by simp) r (List.mem_cons_of_mem _ hr)).mpr h₂.symm)
inductive Variable
  | distance (p : Pair)
  | product (p r : Pair)
  | energy (p : Pair)
  | one
  deriving DecidableEq
def value (X : Config 8) : Variable → ℝ
  | .distance p => sqDist X p.1 p.2
  | .product p r => sqDist X p.1 p.2 * sqDist X r.1 r.2
  | .energy p => ljPair (sqDist X p.1 p.2)
  | .one => 1
def pairType (p : Pair) : Nat :=
  if color p.1 then (if color p.2 then 0 else 1) else if color p.2 then 1 else 2
def shares (p r : Pair) : Bool :=
  decide (p.1 = r.1 ∨ p.1 = r.2 ∨ p.2 = r.1 ∨ p.2 = r.2)
def flipPair (p : Pair) : Pair := (p.2, p.1)
def pairIndex (p r : Pair) : Nat :=
  match pairType p, pairType r with
  | 0, n => 3 + n
  | n, 0 => 3 + n
  | 1, 1 =>
    let p := if color p.1 then p else flipPair p
    let r := if color r.1 then r else flipPair r
    if p = r then 6 else if p.1 = r.1 then 7 else if p.2 = r.2 then 8 else 9
  | 1, 2 | 2, 1 => if shares p r then 10 else 11
  | _, _ => if p = r ∨ p = flipPair r then 12 else if shares p r then 13 else 14
def orbit (v : Variable) : Fin 20 :=
  match v with
  | .distance p => if p.1 = p.2 then 19 else Fin.ofNat _ (pairType p)
  | .product p r => if p.1 = p.2 ∨ r.1 = r.2 then 19 else Fin.ofNat _ (pairIndex p r)
  | .energy p => if p.1 = p.2 then 19 else Fin.ofNat _ (15 + pairType p)
  | .one => 18
def representative : Fin 20 → Variable := ![
  .distance (0,1), .distance (0,2), .distance (2,3),
  .product (0,1) (0,1), .product (0,1) (0,2), .product (0,1) (2,3),
  .product (0,2) (0,2), .product (0,2) (0,3), .product (0,2) (1,2),
  .product (0,2) (1,3), .product (0,2) (2,3), .product (0,2) (3,4),
  .product (2,3) (2,3), .product (2,3) (2,4), .product (2,3) (4,5),
  .energy (0,1), .energy (0,2), .energy (2,3), .one, .distance (0,0)]
def matching (ps : List Pair) : Bool :=
  ps.all fun p => color p.1 == color p.2 &&
    ps.all fun r => (p.1 == r.1) == (p.2 == r.2)
theorem matching_sound (ps : List Pair) (h : matching ps = true) :
    ∃ σ : relabelings, ∀ p ∈ ps, σ.val p.1 = p.2 := by
  apply relabel_extend
  · intro p hp
    have ha := (List.all_eq_true.mp h) p hp
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp ha).1
  · intro p hp r hr
    have ha := (List.all_eq_true.mp h) p hp
    have hb := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ha).2) r hr
    exact ⟨fun h => by simpa [h] using hb.symm, fun h => by simpa [h] using hb⟩
def oriented (p : Pair) : List Pair := [p, flipPair p]
def zipped (p r p' r' : Pair) : List Pair :=
  [(p.1,p'.1),(p.2,p'.2),(r.1,r'.1),(r.2,r'.2)]
def pairWitness (p r p' r' : Pair) : Bool :=
  (oriented p').any (fun u => (oriented r').any (fun v => matching (zipped p r u v))) ||
  (oriented r').any (fun u => (oriented p').any (fun v => matching (zipped p r u v)))
theorem pairWitness_sound (p r p' r' : Pair) (h : pairWitness p r p' r' = true) :
    ∃ σ : relabelings, ∀ X, value (relabel σ.val X) (.product p r) = value X (.product p' r') := by
  have haux (a b : Pair)
      (hh : (oriented a).any (fun u => (oriented b).any
        (fun v => matching (zipped p r u v))) = true) :
      ∃ σ : relabelings, ∀ X, value (relabel σ.val X) (.product p r) = value X (.product a b) := by
    obtain ⟨u, hu, hh⟩ := List.any_eq_true.mp hh
    obtain ⟨v, hv, hh⟩ := List.any_eq_true.mp hh
    obtain ⟨σ, hs⟩ := matching_sound _ hh
    refine ⟨σ, fun X => ?_⟩
    have h₁ := hs (p.1,u.1) (by simp [zipped])
    have h₂ := hs (p.2,u.2) (by simp [zipped])
    have h₃ := hs (r.1,v.1) (by simp [zipped])
    have h₄ := hs (r.2,v.2) (by simp [zipped])
    change sqDist X (σ.val p.1) (σ.val p.2) * sqDist X (σ.val r.1) (σ.val r.2) = _
    rw [h₁, h₂, h₃, h₄]
    simp only [oriented, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    have hu' : sqDist X u.1 u.2 = sqDist X a.1 a.2 := by
      rcases hu with h | h
      · rw [h]
      · rw [h]
        exact sqDist_swap X _ _
    have hv' : sqDist X v.1 v.2 = sqDist X b.1 b.2 := by
      rcases hv with h | h
      · rw [h]
      · rw [h]
        exact sqDist_swap X _ _
    exact congrArg₂ (· * ·) hu' hv' 
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact haux _ _ h
  · obtain ⟨σ, hs⟩ := haux _ _ h
    exact ⟨σ, fun X => (hs X).trans (mul_comm _ _)⟩
def pairTest (p r : Pair) : Bool :=
  match representative (orbit (.product p r)) with
  | .product u v => pairWitness p r u v
  | _ => false
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pairTest_all : ∀ p r : Pair, p.1 ≠ p.2 → r.1 ≠ r.2 → pairTest p r = true := by
  decide +kernel
noncomputable instance : Fintype relabelings := Fintype.ofFinite _
noncomputable def avg (X : Config 8) (f : Config 8 → ℝ) : ℝ :=
  (∑ σ : relabelings, f (relabel σ.val X)) / Fintype.card relabelings
theorem avg_congr_relabel (X : Config 8) (σ : relabelings)
    (f g : Config 8 → ℝ) (h : ∀ Y, f (relabel σ.val Y) = g Y) :
    avg X f = avg X g := by
  unfold avg
  congr 1
  calc
    _ = ∑ τ : relabelings, f (relabel (τ * σ).val X) :=
      (Equiv.sum_comp (Equiv.mulRight σ) (fun τ : relabelings => f (relabel τ.val X))).symm
    _ = _ := Finset.sum_congr rfl fun τ _ => h (relabel τ.val X)
theorem dist_zero (X : Config 8) (i : Fin 8) : sqDist X i i = 0 := by
  simp [sqDist]
theorem average_variable (X : Config 8) (v : Variable) :
    avg X (fun Y => value Y v) = avg X (fun Y => value Y (representative (orbit v))) := by
  cases v with
  | product p r =>
    by_cases h : p.1 = p.2 ∨ r.1 = r.2
    · apply avg_congr_relabel X 1
      intro Y
      have he : orbit (.product p r) = 19 := by simp [orbit, h]
      rw [he]
      rcases h with hp | hr
      · simp [representative, hp, value, dist_zero]
      · simp [representative, hr, value, dist_zero]
    · have ht := pairTest_all p r (fun hp => h (Or.inl hp)) (fun hr => h (Or.inr hr))
      generalize he : representative (orbit (.product p r)) = v at ht ⊢
      cases v <;> simp only [pairTest, he, Bool.false_eq_true] at ht
      rename_i u v
      obtain ⟨σ, hσ⟩ := pairWitness_sound p r u v ht
      exact avg_congr_relabel X σ _ _ hσ
  | one => rfl
  | distance p =>
    by_cases h : p.1 = p.2
    · apply avg_congr_relabel X 1
      intro Y
      simp [orbit, representative, h, value, dist_zero]
    · have hmatch (p : Pair) (h : p.1 ≠ p.2) : ∃ u : Pair, representative (orbit (.distance p)) = .distance u ∧
          ((oriented u).any fun t => matching [(p.1,t.1),(p.2,t.2)]) = true := by decide +revert
      obtain ⟨u, hu, hm⟩ := hmatch p h
      obtain ⟨t, ht, hm⟩ := List.any_eq_true.mp hm
      obtain ⟨σ, hs⟩ := matching_sound _ hm
      rw [hu]
      apply avg_congr_relabel X σ
      intro Y
      change sqDist Y (σ.val p.1) (σ.val p.2) = sqDist Y u.1 u.2
      rw [hs (p.1,t.1) (by simp), hs (p.2,t.2) (by simp)]
      simp only [oriented, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · rfl
      · exact sqDist_swap Y _ _
  | energy p =>
    by_cases h : p.1 = p.2
    · apply avg_congr_relabel X 1
      intro Y
      simp [orbit, representative, h, value, dist_zero, ljPair]
    · have hmatch (p : Pair) (h : p.1 ≠ p.2) :
          ∃ u : Pair, representative (orbit (.energy p)) = .energy u ∧
            ((oriented u).any fun t => matching [(p.1,t.1),(p.2,t.2)]) = true := by decide +revert
      obtain ⟨u, hu, hm⟩ := hmatch p h
      obtain ⟨t, ht, hm⟩ := List.any_eq_true.mp hm
      obtain ⟨σ, hs⟩ := matching_sound _ hm
      rw [hu]
      apply avg_congr_relabel X σ
      intro Y
      change ljPair (sqDist Y (σ.val p.1) (σ.val p.2)) = ljPair (sqDist Y u.1 u.2)
      rw [hs (p.1,t.1) (by simp), hs (p.2,t.2) (by simp)]
      simp only [oriented, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · rfl
      · exact congrArg ljPair (sqDist_swap Y _ _)
abbrev Form := List (ℚ × Variable)
def eval (z : Variable → ℝ) (f : Form) : ℝ :=
  (f.map fun (c, v) => (c : ℝ) * z v).sum
def atom (c : ℚ) (v : Variable) : Form := [(c,v)]
def scale (c : ℚ) (f : Form) : Form :=
  f.map fun (d,v) => (c*d,v)
theorem eval_append (z : Variable → ℝ) (f g : Form) :
    eval z (f ++ g) = eval z f + eval z g := by simp [eval]
theorem eval_atom (z : Variable → ℝ) (c : ℚ) (v : Variable) :
    eval z (atom c v) = (c : ℝ) * z v := by simp [eval, atom]
theorem eval_scale (z : Variable → ℝ) (c : ℚ) (f : Form) :
    eval z (scale c f) = (c : ℝ) * eval z f := by
  induction f with
  | nil => simp [eval, scale]
  | cons dv f ih =>
    rcases dv with ⟨d,v⟩
    simpa [scale, eval, Rat.cast_mul, mul_add, mul_assoc] using
      congrArg (fun t : ℝ => (c : ℝ) * ((d : ℝ) * z v) + t) ih
theorem eval_flatMap {α : Type*} (z : Variable → ℝ) (l : List α) (f : α → Form) :
    eval z (l.flatMap f) = (l.map fun x => eval z (f x)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.flatMap_cons, List.map_cons, List.sum_cons, eval_append, ih]
def orbitValue (X : Config 8) (i : Fin 20) : ℝ :=
  avg X fun Y => value Y (representative i)
theorem avg_eval (X : Config 8) (f : Form) :
    avg X (fun Y => eval (value Y) f) = eval (fun v => orbitValue X (orbit v)) f := by
  induction f with
  | nil => simp [avg, eval]
  | cons cv f ih =>
    rcases cv with ⟨c,v⟩
    change avg X (fun Y => (c : ℝ) * value Y v + eval (value Y) f) =
      (c : ℝ) * orbitValue X (orbit v) + eval (fun x => orbitValue X (orbit x)) f
    rw [← ih, orbitValue, ← average_variable X v]
    simp only [avg, Finset.sum_add_distrib, ← Finset.mul_sum,
      add_div, mul_div_assoc]
def put (a : Vector ℚ 20) (t : ℚ × Variable) : Vector ℚ 20 :=
  let i := orbit t.2
  a.set i.val (a[i.val] + t.1)
def coefficients (f : Form) : Vector ℚ 20 :=
  f.foldl put (Vector.replicate 20 0)
def dot (a : Vector ℚ 20) (z : Fin 20 → ℝ) : ℝ :=
  ∑ i : Fin 20, (a[i.val] : ℝ) * z i
theorem dot_put (a : Vector ℚ 20) (t : ℚ × Variable) (z : Fin 20 → ℝ) :
    dot (put a t) z = dot a z + (t.1 : ℝ) * z (orbit t.2) := by
  let j := orbit t.2
  unfold dot
  calc
    _ = ∑ i : Fin 20, ((a[i.val] : ℝ) * z i +
        if i = j then (t.1 : ℝ) * z j else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = j
      · subst i
        simp [put, j, add_mul]
      · have hn : i.val ≠ j.val := fun he => h (Fin.ext he)
        simp [put, j, h, Ne.symm hn]
    _ = _ := by simp [Finset.sum_add_distrib, j]
theorem dot_fold (f : Form) (a : Vector ℚ 20) (z : Fin 20 → ℝ) :
    dot (f.foldl put a) z = dot a z + eval (fun v => z (orbit v)) f := by
  induction f generalizing a with
  | nil => simp [eval]
  | cons cv f ih =>
    rw [List.foldl_cons, ih, dot_put]
    rcases cv with ⟨c,v⟩
    simp [eval, add_assoc]
theorem dot_coefficients (f : Form) (z : Fin 20 → ℝ) :
    dot (coefficients f) z = eval (fun v => z (orbit v)) f := by
  rw [coefficients, dot_fold]
  simp [dot]
def edgeList : List Pair :=
  (List.finRange 8).flatMap fun i => ((List.finRange 8).filter (i < ·)).map fun j => (i,j)
theorem edgeList_eq : edgeList.toFinset = unorderedPairs 8 := by decide
theorem edgeList_nodup : edgeList.Nodup := by decide
theorem sum_edges (f : Pair → ℝ) :
    (edgeList.map f).sum = ∑ p ∈ unorderedPairs 8, f p := by
  rw [← edgeList_eq, List.sum_toFinset _ edgeList_nodup]
theorem sum_edge_subtype (f : Pair → ℝ) :
    (∑ e : Edge 8, f e.val) = ∑ p ∈ unorderedPairs 8, f p := by
  symm
  apply Finset.sum_subtype
  simp [unorderedPairs]
def dir (a : Array ℚ) (p : Pair) : ℚ :=
  a[edgeList.idxOf p]!
def distContrast (p r : Pair) : List (ℚ × Pair) :=
  [(1,(p.1,r.2)),(1,(p.2,r.1)),(-1,(p.1,r.1)),(-1,(p.2,r.2))]
def tensorPart (a : Array ℚ) (es : List Pair) : Form :=
  es.flatMap fun p => edgeList.flatMap fun r =>
    scale (dir a p * dir a r)
      ((distContrast p r).flatMap (fun (c,u) =>
        (distContrast p r).map (fun (d,v) => (3*c*d, .product u v))) ++
          atom (-4) (.product p r))
def tensor (a : Array ℚ) : Form := tensorPart a edgeList
def addCoefficients (a b : Vector ℚ 20) : Vector ℚ 20 :=
  Vector.ofFn fun i => a[i.val] + b[i.val]
theorem coefficients_append (f g : Form) :
    coefficients (f ++ g) = addCoefficients (coefficients f) (coefficients g) := by
  apply Vector.ext
  intro i hi
  let j : Fin 20 := ⟨i, hi⟩
  let z : Fin 20 → ℝ := fun k => if k = j then 1 else 0
  have he : dot (coefficients (f ++ g)) z =
      dot (coefficients f) z + dot (coefficients g) z := by
    simp only [dot_coefficients, eval_append]
  have hd (a : Vector ℚ 20) : dot a z = (a[i] : ℝ) := by
    simp [dot, z, j, mul_ite]
  rw [hd, hd, hd] at he
  simpa [addCoefficients] using (Rat.cast_injective (α := ℝ) (by simpa using he) :
    (coefficients (f ++ g))[i] = (coefficients f)[i] + (coefficients g)[i])
def tensorBlock (a : Array ℚ) (k : Nat) : Form :=
  tensorPart a ((edgeList.drop (4*k)).take 4)
theorem tensor_split (a : Array ℚ) :
    coefficients (tensor a) =
      addCoefficients (coefficients (tensorBlock a 0))
        (addCoefficients (coefficients (tensorBlock a 1))
          (addCoefficients (coefficients (tensorBlock a 2))
            (addCoefficients (coefficients (tensorBlock a 3))
              (addCoefficients (coefficients (tensorBlock a 4))
                (addCoefficients (coefficients (tensorBlock a 5))
                  (coefficients (tensorBlock a 6))))))) := by
  have he : edgeList = (edgeList.drop (4*0)).take 4 ++ (edgeList.drop (4*1)).take 4 ++
      (edgeList.drop (4*2)).take 4 ++ (edgeList.drop (4*3)).take 4 ++
      (edgeList.drop (4*4)).take 4 ++ (edgeList.drop (4*5)).take 4 ++
      (edgeList.drop (4*6)).take 4 := by decide
  unfold tensor
  refine (congrArg (fun es => coefficients (tensorPart a es)) he).trans ?_
  simp only [tensorBlock, tensorPart, List.flatMap_append, List.append_assoc, coefficients_append]
theorem tensorEntry (X : Config 8) (p r : Pair) :
    eval (value X) ((distContrast p r).flatMap (fun (c,u) =>
      (distContrast p r).map (fun (d,v) => (3*c*d, .product u v))) ++
          atom (-4) (.product p r)) =
    3 * (sqDist X p.1 r.2 + sqDist X p.2 r.1 -
      sqDist X p.1 r.1 - sqDist X p.2 r.2) ^ 2 -
        4 * sqDist X p.1 p.2 * sqDist X r.1 r.2 := by
  simp [distContrast, eval, atom, value]
  ring
theorem tensor_sound (a : Array ℚ) (X : Config 8) : 0 ≤ eval (value X) (tensor a) := by
  simp only [tensor, tensorPart, eval_flatMap, eval_scale, tensorEntry, Rat.cast_mul]
  simp only [sum_edges]
  have h := traceless_tensor_gram_psd X (fun e => (dir a e.val : ℝ))
  have he (e f : Edge 8) :
      12 * (coordDot (edgeVec X e) (edgeVec X f) ^ 2 - edgeSqDist X e * edgeSqDist X f / 3) =
      3 * (sqDist X e.val.1 f.val.2 + sqDist X e.val.2 f.val.1 -
        sqDist X e.val.1 f.val.1 - sqDist X e.val.2 f.val.2) ^ 2 -
        4 * sqDist X e.val.1 e.val.2 * sqDist X f.val.1 f.val.2 := by
    rw [edge_inner_eq_sqDist]
    unfold edgeSqDist
    ring
  have hh := mul_nonneg (show (0 : ℝ) ≤ 12 by norm_num) h
  simp only [Finset.mul_sum] at hh
  convert hh using 1
  symm
  calc
    _ = ∑ e : Edge 8, ∑ f : Edge 8, (dir a e.val : ℝ) * (dir a f.val : ℝ) *
        (3 * (sqDist X e.val.1 f.val.2 + sqDist X e.val.2 f.val.1 -
          sqDist X e.val.1 f.val.1 - sqDist X e.val.2 f.val.2) ^ 2 -
            4 * sqDist X e.val.1 e.val.2 * sqDist X f.val.1 f.val.2) := by
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro f _
      rw [← he]
      ring
    _ = _ := by
      rw [← sum_edge_subtype]
      apply Finset.sum_congr rfl
      intro e _
      exact sum_edge_subtype (fun p =>
        (dir a e.val : ℝ) * (dir a p : ℝ) *
          (3 * (sqDist X e.val.1 p.2 + sqDist X e.val.2 p.1 -
            sqDist X e.val.1 p.1 - sqDist X e.val.2 p.2) ^ 2 -
              4 * sqDist X e.val.1 e.val.2 * sqDist X p.1 p.2))
def square (c : ℚ) (a : Array ℚ) : Form :=
  atom (c*c) .one ++
    (edgeList.flatMap fun p => atom (2*c*dir a p) (.distance p)) ++
    (edgeList.flatMap fun p => edgeList.map fun r => (dir a p * dir a r, .product p r))
theorem square_sound (c : ℚ) (a : Array ℚ) (X : Config 8) :
    0 ≤ eval (value X) (square c a) := by
  let s := ∑ p ∈ unorderedPairs 8, (dir a p : ℝ) * sqDist X p.1 p.2
  have h : eval (value X) (square c a) = ((c : ℝ) + s) ^ 2 := by
    simp only [square, eval_append, eval_atom, eval_flatMap]
    simp only [eval, List.map_map, Function.comp_def, value, Rat.cast_mul, Rat.cast_ofNat,
      mul_one, sum_edges]
    have hh (p : Pair) :
        (∑ r ∈ unorderedPairs 8, (dir a p : ℝ) * (dir a r : ℝ) *
          (sqDist X p.1 p.2 * sqDist X r.1 r.2)) = (dir a p : ℝ) * sqDist X p.1 p.2 * s := by
      dsimp [s]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    simp_rw [hh, ← Finset.sum_mul]
    have hl : (∑ p ∈ unorderedPairs 8, 2 * (c : ℝ) * (dir a p : ℝ) *
        sqDist X p.1 p.2) = 2 * (c : ℝ) * s := by
      dsimp [s]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ring
    rw [hl]
    change (c : ℝ) * c + 2 * (c : ℝ) * s + s * s = _
    ring
  rw [h]
  exact sq_nonneg _
def envelope (p : Pair) (a b c : ℚ) : Form :=
  atom 1 (.energy p) ++ atom (-a) (.product p p) ++ atom (-b) (.distance p) ++ atom (-c) .one
theorem envelope_sound (X : Config 8) (p : Pair) (a b c : ℚ)
    (h : (a : ℝ) * sqDist X p.1 p.2 ^ 2 + (b : ℝ) * sqDist X p.1 p.2 + (c : ℝ)
      ≤ ljPair (sqDist X p.1 p.2)) :
    0 ≤ eval (value X) (envelope p a b c) := by
  simp [envelope, eval_append, eval_atom, value]
  linarith only [h, show sqDist X p.1 p.2 * sqDist X p.1 p.2 =
    sqDist X p.1 p.2 ^ 2 from (pow_two _).symm]
def rlt (p r : Pair) (a b sign : ℚ) : Form :=
  scale sign (atom 1 (.product p r) ++ atom (-b) (.distance p) ++
    atom (-a) (.distance r) ++ atom (a*b) .one)
theorem rlt_sound (X : Config 8) (p r : Pair) (a b sign : ℚ)
    (h : 0 ≤ (sign : ℝ) * ((sqDist X p.1 p.2 - (a : ℝ)) * (sqDist X r.1 r.2 - (b : ℝ)))) :
    0 ≤ eval (value X) (rlt p r a b sign) := by
  simp only [rlt, eval_scale, eval_append, eval_atom, value, Rat.cast_one, Rat.cast_neg,
    Rat.cast_mul, one_mul, mul_one]
  convert h using 1; ring
def lo (a : ℚ) (p : Pair) : ℚ := if pairType p = 0 then a else 8123 / 10000
def hi (b : ℚ) (p : Pair) : ℚ := if pairType p = 0 then b else 195431 / 100000
def InBox (a b : ℚ) (X : Config 8) : Prop :=
  ∀ p : Pair, p.1 ≠ p.2 →
    (lo a p : ℝ) ≤ sqDist X p.1 p.2 ∧ sqDist X p.1 p.2 ≤ (hi b p : ℝ)
theorem box_relabel {a b : ℚ} {X : Config 8} (h : InBox a b X) (σ : relabelings) :
    InBox a b (relabel σ.val X) := by
  intro p hp
  let r : Pair := (σ.val p.1, σ.val p.2)
  have hc : pairType r = pairType p := by
    have hσ : ∀ i, color (σ.val i) = color i := σ.property
    simp only [r, pairType, hσ]
  have hh := h r (fun hr => hp (σ.val.injective hr))
  change (lo a p : ℝ) ≤ sqDist X r.1 r.2 ∧ sqDist X r.1 r.2 ≤ (hi b p : ℝ)
  simpa only [lo, hi, hc] using hh
def low (a : ℚ) : Variable → ℚ
  | .distance p => if p.1 = p.2 then 0 else lo a p
  | .product p r => lo a p * lo a r
  | .energy _ => -1
  | .one => 1
def high (b : ℚ) : Variable → ℚ
  | .distance p => if p.1 = p.2 then 0 else hi b p
  | .product p r => hi b p * hi b r
  | .energy _ => 64
  | .one => 1
theorem energy_upper_box (q : ℝ) (h : (1 / 2 : ℝ) ≤ q) : ljPair q ≤ 64 := by
  have hp : 0 < q := by linarith
  have hi : q⁻¹ ≤ 2 := by
    apply le_of_mul_le_mul_of_pos_right _ hp
    rw [inv_mul_cancel₀ hp.ne']
    linarith
  have hz := inv_nonneg.mpr hp.le
  have hp₆ := pow_le_pow_left₀ hz hi 6
  have hp₃ := pow_nonneg hz 3
  unfold ljPair
  norm_num only [show (2 : ℝ) ^ 6 = 64 by norm_num] at hp₆
  linarith
theorem average_bounds (X : Config 8) (f : Config 8 → ℝ) (l u : ℝ)
    (h : ∀ σ : relabelings, l ≤ f (relabel σ.val X) ∧ f (relabel σ.val X) ≤ u) :
    l ≤ avg X f ∧ avg X f ≤ u := by
  have hc : (0 : ℝ) < Fintype.card relabelings := by
    exact_mod_cast Fintype.card_pos (α := ↥relabelings)
  unfold avg
  constructor
  · apply (le_div_iff₀ hc).mpr
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun σ _ => (h σ).1)
  · apply (div_le_iff₀ hc).mpr
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun σ _ => (h σ).2)
theorem orbit_bounds {a b : ℚ} (ha : 1 / 2 ≤ a) {X : Config 8}
    (box : InBox a b X) (i : Fin 20) :
    (low a (representative i) : ℝ) ≤ orbitValue X i ∧
      orbitValue X i ≤ (high b (representative i) : ℝ) := by
  have hq (p : Pair) : (1 / 2 : ℝ) ≤ (lo a p : ℝ) := by
    unfold lo
    split
    · have hh : ((1 / 2 : ℚ) : ℝ) ≤ (a : ℝ) := Rat.cast_le.mpr ha
      simpa using hh
    · norm_num
  have hp (p : Pair) (hn : p.1 ≠ p.2) (σ : relabelings) :=
    box_relabel box σ p hn
  have hdist (p : Pair) (hn : p.1 ≠ p.2) (σ : relabelings) :
      (low a (.distance p) : ℝ) ≤ value (relabel σ.val X) (.distance p) ∧
      value (relabel σ.val X) (.distance p) ≤ (high b (.distance p) : ℝ) := by
    simpa [low, high, value, hn] using hp p hn σ
  have hprod (p r : Pair) (hn : p.1 ≠ p.2) (hr : r.1 ≠ r.2) (σ : relabelings) :
      (low a (.product p r) : ℝ) ≤ value (relabel σ.val X) (.product p r) ∧
      value (relabel σ.val X) (.product p r) ≤ (high b (.product p r) : ℝ) := by
    have h1 := hp p hn σ
    have h2 := hp r hr σ
    have h0 : (0 : ℝ) ≤ (lo a p : ℝ) := by linarith [hq p]
    have h00 : (0 : ℝ) ≤ (lo a r : ℝ) := by linarith [hq r]
    exact ⟨by simpa [low, value] using mul_le_mul h1.1 h2.1 h00 (h0.trans h1.1),
      by simpa [high, value] using (mul_le_mul h1.2 h2.2 (h00.trans h2.1)
        (h0.trans (h1.1.trans h1.2)))⟩
  have henergy (p : Pair) (hn : p.1 ≠ p.2) (σ : relabelings) :
      (low a (.energy p) : ℝ) ≤ value (relabel σ.val X) (.energy p) ∧
      value (relabel σ.val X) (.energy p) ≤ (high b (.energy p) : ℝ) := by
    exact ⟨by simpa [low, value] using ljPair_ge_neg_one (sqDist (relabel σ.val X) p.1 p.2),
      by simpa [high, value] using energy_upper_box _ ((hq p).trans (hp p hn σ).1)⟩
  apply average_bounds
  intro σ
  have valid : ∀ j : Fin 20, (match representative j with
      | .product p r => decide (p.1 ≠ p.2 ∧ r.1 ≠ r.2)
      | .energy p => decide (p.1 ≠ p.2)
      | _ => true) = true := by decide
  have hi := valid i
  cases h : representative i with
  | distance p =>
    by_cases hn : p.1 = p.2
    · simp [low, high, value, hn, dist_zero]
    · exact hdist p hn σ
  | product p r =>
    rw [h] at hi
    have hn : p.1 ≠ p.2 ∧ r.1 ≠ r.2 := of_decide_eq_true hi
    exact hprod p r hn.1 hn.2 σ
  | energy p =>
    rw [h] at hi
    exact henergy p (of_decide_eq_true hi) σ
  | one => simp [low, high, value]
theorem energy_twice (X : Config 8) :
    2 * ljEnergy X = ∑ p : Pair, value X (.energy p) := by
  rw [ljEnergy, unorderedPairs, Finset.sum_filter]
  let s (p : Pair) := if p.1 < p.2 then value X (.energy p) else 0
  have h (p : Pair) : value X (.energy p) = s p + s p.swap := by
    rcases p with ⟨i,j⟩
    rcases lt_trichotomy i j with h | rfl | h
    · simp [s, h, not_lt_of_gt h]
    · simp [s, value, dist_zero, ljPair]
    · simp [s, h, not_lt_of_gt h, value, sqDist_swap X i j]
  change 2 * (∑ p, s p) = _
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  change _ = _ + ∑ p, s ((Equiv.prodComm (Fin 8) (Fin 8)) p)
  rw [Equiv.sum_comp]
  ring
theorem energy_relabel (X : Config 8) (σ : Equiv.Perm (Fin 8)) :
    ljEnergy (relabel σ X) = ljEnergy X := by
  have h := energy_twice (relabel σ X)
  change 2 * ljEnergy (relabel σ X) =
    ∑ p, value X (.energy ((Equiv.prodCongr σ σ) p)) at h
  have hs := Equiv.sum_comp (Equiv.prodCongr σ σ) (fun p => value X (.energy p))
  rw [hs] at h
  linarith only [h, energy_twice X]
def objective : Form := edgeList.map fun p => (1, .energy p)
theorem avg_objective (X : Config 8) :
    dot (coefficients objective) (orbitValue X) = ljEnergy X := by
  rw [dot_coefficients, ← avg_eval]
  unfold avg
  have h (Y : Config 8) : eval (value Y) objective = ljEnergy Y := by
    simpa [eval, objective, value, List.map_map, Function.comp_def, ljEnergy] using
      (sum_edges (fun p => ljPair (sqDist Y p.1 p.2)))
  simp only [h, energy_relabel, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card relabelings : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := ↥relabelings)
  field_simp
def replay {k : ℕ} (a b : ℚ) (rows : Fin k → Vector ℚ 20) (weights : Fin k → ℚ) :
    DualLowerCertificate (Fin 20) (Fin k) where
  rows j i := -(rows j)[i.val]
  rhs _ := 0
  weights := weights
  cost i := (coefficients objective)[i.val]
  lower i := low a (representative i)
  upper i := high b (representative i)
theorem replay_sound {k : ℕ} (a b : ℚ) (forms : Fin k → Form) (weights : Fin k → ℚ)
    {rows : Fin k → Vector ℚ 20}
    (ha : 1 / 2 ≤ a) (hw : ∀ j, 0 ≤ weights j)
    (hr : ∀ j, coefficients (forms j) = rows j)
    (hf : ∀ j Y, InBox a b Y → 0 ≤ eval (value Y) (forms j))
    (X : Config 8) (box : InBox a b X) :
    ((replay a b rows weights).bound : ℝ) ≤ ljEnergy X := by
  have hrows (j : Fin k) : (∑ i, ((replay a b rows weights).rows j i : ℝ) *
      orbitValue X i) ≤ ((replay a b rows weights).rhs j : ℝ) := by
    have hs : 0 ≤ avg X (fun Y => eval (value Y) (forms j)) := by
      apply div_nonneg _ (by positivity)
      exact Finset.sum_nonneg fun σ _ => hf j _ (box_relabel box σ)
    rw [avg_eval, ← dot_coefficients, hr] at hs
    simpa only [replay, Rat.cast_neg, Rat.cast_zero, neg_mul, Finset.sum_neg_distrib,
      neg_nonpos, dot] using hs
  exact ((replay a b rows weights).sound (orbitValue X) hw hrows (orbit_bounds ha box)).trans_eq
    (avg_objective X)
theorem support0_2 (q : ℝ) (hp : 0 < q) (hl : ((19543 / 10000) : ℝ) ≤ q) (hu : q ≤ (3 : ℝ)) :
    ((0 : ℚ) : ℝ) * q ^ 2 + ((211939 / 1250000 : ℚ) : ℝ) * q + ((-5813561 / 10000000 : ℚ) : ℝ) ≤ ljPair q := by
  have hexact : (0 : ℝ) * q ^ 2 + ((6886140366490031067049790000 / 40613921070640645171936211721) : ℝ) * q + ((-23611147871409673714335404597 / 40613921070640645171936211721) : ℝ) ≤ ljPair q := by
    apply support_of_mul hp
    let f : ℝ := (1416860202859629940294979 / 142468470000000000000000) * (q - (19543 / 10000)) ^ 0 + (1273787114339397793576979 / 55685226184200000000000) * (q - (19543 / 10000)) ^ 1 + (1097762813565919036858979 / 54412818765891030000000) * (q - (19543 / 10000)) ^ 2 + (934183423431493670140979 / 106338971714180839929000) * (q - (19543 / 10000)) ^ 3 + (3980595504142108467114895 / 2078182524210236154732447) * (q - (19543 / 10000)) ^ 4 + (6886140366490031067049790000 / 40613921070640645171936211721) * (q - (19543 / 10000)) ^ 5
    have hf : 1 - 2 * q ^ 3 - ((0 : ℝ) * q ^ 2 + ((6886140366490031067049790000 / 40613921070640645171936211721) : ℝ) * q + ((-23611147871409673714335404597 / 40613921070640645171936211721) : ℝ)) * q ^ 6 =
        (q - (19543 / 10000)) * (3 - q) * f := by dsimp [f]; ring
    rw [hf]
    have hx : 0 ≤ q - (19543 / 10000) := sub_nonneg.mpr hl
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)) (by dsimp [f]; positivity)
  refine le_trans ?_ hexact
  gcongr <;> norm_num
end
end LJ8SparseGraphExclusion

