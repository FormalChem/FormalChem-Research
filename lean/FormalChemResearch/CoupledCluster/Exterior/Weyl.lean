module

public import FormalChemResearch.CoupledCluster.Exterior.Roots

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Matrix
namespace FormalChemResearch.CoupledCluster.Exterior.Lie
open Cartan Chart Certificates Reduction Orbit Invariants

noncomputable section
/-- Integer expansion coefficients of any E7 root in the 7 simple roots. -/
def rootSimpleCoeff (r : E7RootIdx) (i : Fin 7) : ℤ :=
  sum8Z (fun a => rootVec2Z r a * coweight4Z i a) / 8

theorem root_eq_sum_simpleRoots (r : E7RootIdx) :
    rootVec r = ∑ i : Fin 7, (rootSimpleCoeff r i : ℚ) • simpleRoot i := by
  have hdiv : ∀ r : E7RootIdx, ∀ i : Fin 7,
      8 ∣ sum8Z (fun a => rootVec2Z r a * coweight4Z i a) := by
    intro r i
    cases r with
    | g0 a b hab =>
      have h : ∀ (a b : Fin 8) (hab : a ≠ b) (i : Fin 7),
          8 ∣ sum8Z (fun k => rootVec2Z (.g0 a b hab) k * coweight4Z i k) := by
        decide +kernel
      exact h a b hab i
    | g1 q =>
      have h : ∀ q : Fin 70, ∀ i : Fin 7,
          8 ∣ sum8Z (fun k => rootVec2Z (.g1 q) k * coweight4Z i k) := by decide +kernel
      exact h q i
  have hpair (i : Fin 7) : innerQ (rootVec r) (coweight i) = (rootSimpleCoeff r i : ℚ) := by
    unfold innerQ rootVec coweight rootSimpleCoeff
    obtain ⟨m, hm⟩ := hdiv r i
    have hm' : (∑ a : Fin 8, rootVec2Z r a * coweight4Z i a) = 8 * m := by
      rw [finset_sum8Z]; exact hm
    have hQ : (∑ a : Fin 8, (rootVec2Z r a : ℚ) * (coweight4Z i a : ℚ)) = 8 * (m : ℚ) := by
      exact_mod_cast hm'
    rw [hm, Int.mul_ediv_cancel_left m (by decide : (8 : ℤ) ≠ 0)]
    calc
      ∑ a : Fin 8, (rootVec2Z r a : ℚ) / 2 * ((coweight4Z i a : ℚ) / 4)
        = (∑ a : Fin 8, (rootVec2Z r a : ℚ) * (coweight4Z i a : ℚ)) / 8 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ => by ring
      _ = (m : ℚ) := by rw [hQ]; ring
  have hZ : ∀ a b : Fin 8,
      sum7Z (fun i => coweight4Z i b * rootVec2Z (simpleRootIdx i) a) =
        (if a = b then 8 else 0) - 1 := by decide +kernel
  funext a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hpair]
  calc
    rootVec r a = (8 * rootVec r a - ∑ b : Fin 8, rootVec r b) / 8 := by
      rw [rootVec_sum_zero, sub_zero]; ring
    _ = (∑ b : Fin 8, ((if a = b then (8 : ℚ) else 0) - 1) * rootVec r b) / 8 := by
      simp [sub_mul, Finset.sum_sub_distrib]
    _ = (∑ b : Fin 8, (∑ i : Fin 7,
          (coweight4Z i b : ℚ) * (rootVec2Z (simpleRootIdx i) a : ℚ)) * rootVec r b) / 8 := by
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      have h1 : (∑ i : Fin 7, coweight4Z i b * rootVec2Z (simpleRootIdx i) a) =
          (if a = b then 8 else 0) - 1 := by rw [finset_sum7Z]; exact hZ a b
      have hQ : (∑ i : Fin 7, (coweight4Z i b : ℚ) * (rootVec2Z (simpleRootIdx i) a : ℚ)) =
          (if a = b then (8 : ℚ) else 0) - 1 := by
        split_ifs at h1 ⊢ <;> exact_mod_cast h1
      rw [hQ]
    _ = ∑ i : Fin 7, innerQ (rootVec r) (coweight i) * simpleRoot i a := by
      simp_rw [Finset.sum_mul, Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold innerQ simpleRoot rootVec coweight
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => by ring

/-- Every E7 root has either all simple-root coefficients `≥ 0` or all `≤ 0`. -/
theorem rootSimpleCoeff_same_sign (r : E7RootIdx) :
    (∀ i : Fin 7, 0 ≤ rootSimpleCoeff r i) ∨ (∀ i : Fin 7, rootSimpleCoeff r i ≤ 0) := by
  cases r with
  | g0 a b hab =>
    have h : ∀ (a b : Fin 8) (hab : a ≠ b),
        (∀ i : Fin 7, 0 ≤ rootSimpleCoeff (.g0 a b hab) i) ∨
        (∀ i : Fin 7, rootSimpleCoeff (.g0 a b hab) i ≤ 0) := by
      decide +kernel
    exact h a b hab
  | g1 q =>
    have h : ∀ q : Fin 70,
        (∀ i : Fin 7, 0 ≤ rootSimpleCoeff (.g1 q) i) ∨
        (∀ i : Fin 7, rootSimpleCoeff (.g1 q) i ≤ 0) := by decide +kernel
    exact h q

theorem rootVec_injective : Function.Injective rootVec := by
  intro r1 r2 h
  have hZ : rootVec2Z r1 = rootVec2Z r2 := by
    funext a
    have ha := congrFun h a
    simp only [rootVec] at ha
    have h2 : (rootVec2Z r1 a : ℚ) = (rootVec2Z r2 a : ℚ) := by linarith
    exact_mod_cast h2
  cases r1 with
  | g0 a1 b1 h1 =>
    cases r2 with
    | g0 a2 b2 h2 =>
      have ha1 := congrFun hZ a1
      have hb1 := congrFun hZ b1
      simp only [rootVec2Z, ite_true, h1, h1.symm, ite_false, sub_zero, zero_sub] at ha1 hb1
      have ea : a1 = a2 := by by_contra hne; simp [hne] at ha1; split_ifs at ha1; omega
      subst ea
      have eb : b1 = b2 := by by_contra hne; simp [hne, h1.symm] at hb1
      subst eb; rfl
    | g1 q2 =>
      have ha1 := congrFun hZ a1
      simp only [rootVec2Z, ite_true, h1, ite_false, sub_zero] at ha1
      cases hhd : hasDigit q2 a1 <;> rw [hhd] at ha1 <;> norm_num at ha1
  | g1 q1 =>
    cases r2 with
    | g0 a2 b2 h2 =>
      have ha2 := congrFun hZ a2
      simp only [rootVec2Z, ite_true, h2, ite_false, sub_zero] at ha2
      cases hhd : hasDigit q1 a2 <;> rw [hhd] at ha2 <;> norm_num at ha2
    | g1 q2 =>
      have hq : ∀ q1 q2 : Fin 70, (∀ a : Fin 8, hasDigit q1 a = hasDigit q2 a) → q1 = q2 := by
        decide +kernel
      congr 1
      apply hq
      intro a
      have ha := congrFun hZ a
      simp only [rootVec2Z] at ha
      cases h1 : hasDigit q1 a <;> cases h2 : hasDigit q2 a <;> simp [h1, h2] at ha ⊢

theorem rootVec_ne_zero (r : E7RootIdx) : rootVec r ≠ 0 := by
  intro h
  have hn := rootVec_norm_sq r
  rw [h] at hn
  simp [innerQ] at hn

theorem neg_rootVec_mem (r : E7RootIdx) : ∃ r' : E7RootIdx, rootVec r' = -rootVec r := by
  cases r with
  | g0 a b hab =>
    refine ⟨.g0 b a hab.symm, ?_⟩
    funext i
    simp [rootVec, rootVec2Z]; ring
  | g1 q =>
    refine ⟨.g1 q.rev, ?_⟩
    have hcomp : ∀ q : Fin 70, ∀ a : Fin 8, hasDigit q.rev a = !hasDigit q a := by decide +kernel
    funext i
    simp only [rootVec, rootVec2Z, Pi.neg_apply, hcomp]
    cases hasDigit q i <;> simp <;> ring

/-! ### Simple reflections and the finite Weyl group `W(E_7)` -/

def simpleReflect (i : Fin 7) (v : Fin 8 → ℚ) : Fin 8 → ℚ :=
  v - innerQ v (simpleRoot i) • simpleRoot i

theorem simpleReflect_linear (i : Fin 7) :
    ∃ L : (Fin 8 → ℚ) →ₗ[ℚ] (Fin 8 → ℚ), ∀ v, L v = simpleReflect i v := by
  refine ⟨{
    toFun := simpleReflect i
    map_add' := fun u v => by
      funext a
      simp only [simpleReflect, innerQ_add_left, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    map_smul' := fun c v => by
      funext a
      simp only [simpleReflect, innerQ_smul_left, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        RingHom.id_apply]
      ring
  }, fun _ => rfl⟩

theorem simpleReflect_sum_zero (i : Fin 7) (v : Fin 8 → ℚ) (hv : ∑ a, v a = 0) :
    ∑ a, simpleReflect i v a = 0 := by
  simp only [simpleReflect, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hv, simpleRoot, rootVec_sum_zero, mul_zero, sub_self]

theorem simpleReflect_involutive (i : Fin 7) (v : Fin 8 → ℚ) :
    simpleReflect i (simpleReflect i v) = v := by
  have hn : innerQ (simpleRoot i) (simpleRoot i) = 2 := rootVec_norm_sq _
  funext a
  simp only [simpleReflect, innerQ_sub_left, innerQ_smul_left, hn, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

theorem simpleReflect_innerQ (i : Fin 7) (u v : Fin 8 → ℚ) :
    innerQ (simpleReflect i u) (simpleReflect i v) = innerQ u v := by
  have hn : innerQ (simpleRoot i) (simpleRoot i) = 2 := rootVec_norm_sq _
  simp only [simpleReflect, innerQ_sub_left, innerQ_sub_right, innerQ_smul_left, innerQ_smul_right,
    innerQ_comm (simpleRoot i), hn]
  ring

/-- O(1) reconstruction of an `E7RootIdx` from its `2`-scaled integer root vector. -/
def quadRank (a b c d : ℕ) : Fin 70 :=
  Fin.ofNat 70 ((70 - Nat.choose (8 - a) 4) +
    (Nat.choose (7 - a) 3 - Nat.choose (8 - b) 3) +
    (Nat.choose (7 - b) 2 - Nat.choose (8 - c) 2) + (d - c - 1))

def vec2ZToRoot (v : Fin 8 → ℤ) : E7RootIdx :=
  let pos2 := (List.finRange 8).filter fun a => v a == 2
  let neg2 := (List.finRange 8).filter fun a => v a == -2
  match pos2, neg2 with
  | [a], [b] => if h : a ≠ b then .g0 a b h else .g1 0
  | _, _ =>
    let ones := (List.finRange 8).filter fun a => v a == 1
    match ones with
    | [a, b, c, d] => .g1 (quadRank a.val b.val c.val d.val)
    | _ => .g1 0

def reflectRootVec2Z (i : Fin 7) (r : E7RootIdx) (a : Fin 8) : ℤ :=
  let m := sum8Z (fun k => rootVec2Z r k * rootVec2Z (simpleRootIdx i) k) / 4
  rootVec2Z r a - m * rootVec2Z (simpleRootIdx i) a

def reflectRootIdx (i : Fin 7) (r : E7RootIdx) : E7RootIdx :=
  vec2ZToRoot (reflectRootVec2Z i r)

theorem simpleReflect_root_mem (i : Fin 7) (r : E7RootIdx) :
    ∃ r' : E7RootIdx, simpleReflect i (rootVec r) = rootVec r' := by
  have hcheck_g0 : ∀ (i : Fin 7) (a b : Fin 8) (hab : a ≠ b),
      4 ∣ sum8Z (fun k => rootVec2Z (.g0 a b hab) k * rootVec2Z (simpleRootIdx i) k) ∧
      ∀ c : Fin 8, reflectRootVec2Z i (.g0 a b hab) c =
        rootVec2Z (reflectRootIdx i (.g0 a b hab)) c := by
    decide +kernel
  have hcheck_g1 : ∀ i : Fin 7, ∀ q : Fin 70,
      4 ∣ sum8Z (fun k => rootVec2Z (.g1 q) k * rootVec2Z (simpleRootIdx i) k) ∧
      ∀ c : Fin 8, reflectRootVec2Z i (.g1 q) c =
        rootVec2Z (reflectRootIdx i (.g1 q)) c := by decide +kernel
  have hboth : 4 ∣ sum8Z (fun k => rootVec2Z r k * rootVec2Z (simpleRootIdx i) k) ∧
      ∀ c : Fin 8, reflectRootVec2Z i r c = rootVec2Z (reflectRootIdx i r) c := by
    cases r with
    | g0 a b hab => exact hcheck_g0 i a b hab
    | g1 q => exact hcheck_g1 i q
  obtain ⟨⟨m, hm⟩, heq⟩ := hboth
  refine ⟨reflectRootIdx i r, ?_⟩
  have hm' : (∑ k : Fin 8, rootVec2Z r k * rootVec2Z (simpleRootIdx i) k) = 4 * m := by
    rw [finset_sum8Z]; exact hm
  have hmQ : (∑ k : Fin 8, (rootVec2Z r k : ℚ) * (rootVec2Z (simpleRootIdx i) k : ℚ)) = 4 * (m : ℚ) := by
    exact_mod_cast hm'
  funext c
  have hc := heq c
  simp only [reflectRootVec2Z, hm, Int.mul_ediv_cancel_left m (by decide : (4 : ℤ) ≠ 0)] at hc
  have hcQ : (rootVec2Z r c : ℚ) - (m : ℚ) * (rootVec2Z (simpleRootIdx i) c : ℚ) =
      (rootVec2Z (reflectRootIdx i r) c : ℚ) := by exact_mod_cast hc
  simp only [simpleReflect, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, simpleRoot, rootVec, innerQ]
  have hinner : (∑ k : Fin 8, (rootVec2Z r k : ℚ) / 2 * ((rootVec2Z (simpleRootIdx i) k : ℚ) / 2)) =
      (m : ℚ) := by
    calc
      ∑ k : Fin 8, (rootVec2Z r k : ℚ) / 2 * ((rootVec2Z (simpleRootIdx i) k : ℚ) / 2)
        = (∑ k : Fin 8, (rootVec2Z r k : ℚ) * (rootVec2Z (simpleRootIdx i) k : ℚ)) / 4 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = (4 * (m : ℚ)) / 4 := by rw [hmQ]
      _ = (m : ℚ) := by ring
  rw [hinner]
  linarith

/-- An element of `W(E_7)` as a word in the 7 simple reflections, acting on `Fin 8 → ℚ`. -/
def weylAct (w : List (Fin 7)) (v : Fin 8 → ℚ) : Fin 8 → ℚ :=
  w.foldr simpleReflect v

theorem weylAct_nil (v : Fin 8 → ℚ) : weylAct [] v = v := rfl

theorem weylAct_cons (i : Fin 7) (w : List (Fin 7)) (v : Fin 8 → ℚ) :
    weylAct (i :: w) v = simpleReflect i (weylAct w v) := rfl

theorem weylAct_append (w1 w2 : List (Fin 7)) (v : Fin 8 → ℚ) :
    weylAct (w1 ++ w2) v = weylAct w1 (weylAct w2 v) := by
  induction w1 with
  | nil => rfl
  | cons i w1 ih => simp [weylAct_cons, ih]

theorem weylAct_reverse_left (w : List (Fin 7)) (v : Fin 8 → ℚ) :
    weylAct w.reverse (weylAct w v) = v := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.reverse_cons, weylAct_append, weylAct_cons, weylAct_cons, weylAct_nil,
      simpleReflect_involutive, ih]

theorem weylAct_reverse_right (w : List (Fin 7)) (v : Fin 8 → ℚ) :
    weylAct w (weylAct w.reverse v) = v := by
  simpa using weylAct_reverse_left w.reverse v

theorem weylAct_sum_zero (w : List (Fin 7)) (v : Fin 8 → ℚ) (hv : ∑ a, v a = 0) :
    ∑ a, weylAct w v a = 0 := by
  induction w with
  | nil => exact hv
  | cons i w ih => exact simpleReflect_sum_zero i _ ih

theorem weylAct_innerQ (w : List (Fin 7)) (u v : Fin 8 → ℚ) :
    innerQ (weylAct w u) (weylAct w v) = innerQ u v := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [weylAct_cons, weylAct_cons, simpleReflect_innerQ, ih]

theorem weylAct_innerQ_adj (w : List (Fin 7)) (u v : Fin 8 → ℚ) :
    innerQ u (weylAct w v) = innerQ (weylAct w.reverse u) v := by
  rw [← weylAct_innerQ w.reverse, weylAct_reverse_left]

theorem weylAct_add (w : List (Fin 7)) (u v : Fin 8 → ℚ) :
    weylAct w (u + v) = weylAct w u + weylAct w v := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    obtain ⟨L, hL⟩ := simpleReflect_linear i
    rw [weylAct_cons, weylAct_cons, weylAct_cons, ih, ← hL, ← hL, ← hL, map_add]

theorem weylAct_neg (w : List (Fin 7)) (v : Fin 8 → ℚ) :
    weylAct w (-v) = -weylAct w v := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    obtain ⟨L, hL⟩ := simpleReflect_linear i
    rw [weylAct_cons, weylAct_cons, ih, ← hL, ← hL, map_neg]

theorem weylAct_root_mem (w : List (Fin 7)) (r : E7RootIdx) :
    ∃ r' : E7RootIdx, weylAct w (rootVec r) = rootVec r' := by
  induction w with
  | nil => exact ⟨r, rfl⟩
  | cons i w ih =>
    obtain ⟨r1, hr1⟩ := ih
    rw [weylAct_cons, hr1]
    exact simpleReflect_root_mem i r1

/-- Permutation induced by `weylAct w` on the 126 roots `E7RootIdx`. -/
def weylRootPerm (w : List (Fin 7)) (r : E7RootIdx) : E7RootIdx :=
  (weylAct_root_mem w r).choose

theorem rootVec_weylRootPerm (w : List (Fin 7)) (r : E7RootIdx) :
    rootVec (weylRootPerm w r) = weylAct w (rootVec r) :=
  (weylAct_root_mem w r).choose_spec.symm

/-- `W(E_7)` has finitely many distinct actions on traceless `Fin 8 → ℚ`, because
each action is uniquely determined by its permutation of the 7 simple roots inside the
finite 126-element set `E7RootIdx`. -/
theorem weyl_orbit_finite (h : Fin 8 → ℚ) (hh : ∑ a, h a = 0) :
    Set.Finite {v : Fin 8 → ℚ | ∃ w : List (Fin 7), weylAct w h = v} := by
  let φ : (Fin 7 → E7RootIdx) → (Fin 8 → ℚ) :=
    fun f => ∑ i : Fin 7, innerQ (rootVec (f i)) h • coweight i
  have hsub : {v : Fin 8 → ℚ | ∃ w : List (Fin 7), weylAct w h = v} ⊆ Set.range φ := by
    rintro v ⟨w, rfl⟩
    refine ⟨fun i => weylRootPerm w.reverse (simpleRootIdx i), ?_⟩
    rw [cartan_eq_sum_coweights (weylAct w h) (weylAct_sum_zero w h hh)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [rootVec_weylRootPerm, ← weylAct_innerQ_adj]
    rfl
  exact (Set.finite_range φ).subset hsub

/-- Weyl vector `ρ = ∑ i, ω_i^∨`, satisfying `⟨α_i, ρ⟩ = 1` for all `i : Fin 7`. -/
def weylRho : Fin 8 → ℚ := ∑ i : Fin 7, coweight i

theorem innerQ_simpleRoot_weylRho (i : Fin 7) : innerQ (simpleRoot i) weylRho = 1 := by
  have hlin (s : Finset (Fin 7)) :
      innerQ (simpleRoot i) (∑ j ∈ s, coweight j) =
        ∑ j ∈ s, innerQ (simpleRoot i) (coweight j) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [innerQ]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, innerQ_add_right, ih]
  rw [weylRho, hlin]
  simp [innerQ_simpleRoot_coweight]

/-- Every `h ∈ t` can be conjugated by `w ∈ W(E_7)` into the E7-dominant chamber
`∀ i : Fin 7, ⟨α_i, w(h)⟩ ≥ 0`. -/
theorem exists_weyl_dominant (h : Fin 8 → ℚ) (hh : ∑ a, h a = 0) :
    ∃ w : List (Fin 7), ∀ i : Fin 7, 0 ≤ innerQ (simpleRoot i) (weylAct w h) := by
  let Orb : Set (Fin 8 → ℚ) := {v | ∃ w : List (Fin 7), weylAct w h = v}
  have hfin : Orb.Finite := weyl_orbit_finite h hh
  have hne : (hfin.toFinset).Nonempty := ⟨h, hfin.mem_toFinset.mpr ⟨[], rfl⟩⟩
  obtain ⟨v, hv_mem, hv_max⟩ := Finset.exists_max_image hfin.toFinset (fun u => innerQ u weylRho) hne
  obtain ⟨w, rfl⟩ := hfin.mem_toFinset.mp hv_mem
  refine ⟨w, fun i => ?_⟩
  by_contra hlt
  push Not at hlt
  have hmem' : weylAct (i :: w) h ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨i :: w, rfl⟩
  have hle := hv_max (weylAct (i :: w) h) hmem'
  rw [weylAct_cons, simpleReflect, innerQ_sub_left, innerQ_smul_left, innerQ_comm _ weylRho,
    innerQ_comm (weylAct w h), innerQ_simpleRoot_weylRho, mul_one] at hle
  linarith

/-! ## Section 6: Diagonalizability transfer `sl8_diag_of_dWedge2_diag` -/

theorem wedge2Vec_add_left (x1 x2 y : Fin 8 → ℂ) :
    wedge2Vec (x1 + x2) y = wedge2Vec x1 y + wedge2Vec x2 y := by
  funext p; simp only [wedge2Vec, Pi.add_apply]; ring

theorem wedge2Vec_add_right (x y1 y2 : Fin 8 → ℂ) :
    wedge2Vec x (y1 + y2) = wedge2Vec x y1 + wedge2Vec x y2 := by
  funext p; simp only [wedge2Vec, Pi.add_apply]; ring

theorem wedge2Vec_sub_right (x y1 y2 : Fin 8 → ℂ) :
    wedge2Vec x (y1 - y2) = wedge2Vec x y1 - wedge2Vec x y2 := by
  funext p; simp only [wedge2Vec, Pi.sub_apply]; ring

theorem wedge2Vec_smul_left (c : ℂ) (x y : Fin 8 → ℂ) :
    wedge2Vec (c • x) y = c • wedge2Vec x y := by
  funext p; simp only [wedge2Vec, Pi.smul_apply, smul_eq_mul]; ring

theorem wedge2Vec_smul_right (c : ℂ) (x y : Fin 8 → ℂ) :
    wedge2Vec x (c • y) = c • wedge2Vec x y := by
  funext p; simp only [wedge2Vec, Pi.smul_apply, smul_eq_mul]; ring

theorem wedge2Vec_self (x : Fin 8 → ℂ) : wedge2Vec x x = 0 := by
  funext p; simp only [wedge2Vec, Pi.zero_apply]; ring

theorem wedge2Vec_swap (x y : Fin 8 → ℂ) : wedge2Vec y x = -wedge2Vec x y := by
  funext p; simp only [wedge2Vec, Pi.neg_apply]; ring

theorem wedge2Vec_ne_zero_of_not_mem_span {x y : Fin 8 → ℂ} (hx : x ≠ 0)
    (hy : ∀ c : ℂ, y ≠ c • x) : wedge2Vec x y ≠ 0 := by
  intro h0
  have hex : ∃ a : Fin 8, x a ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  obtain ⟨a, ha⟩ := hex
  apply hy (y a / x a)
  funext b
  simp only [Pi.smul_apply, smul_eq_mul]
  have hab : x a * y b - x b * y a = 0 := by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hexp : ∀ a b : Fin 8, a < b → ∃ p : Fin 28, lo p = a ∧ hi p = b := by decide +kernel
      obtain ⟨p, h1, h2⟩ := hexp a b hlt
      have hp := congrFun h0 p
      simpa [wedge2Vec, h1, h2] using hp
    · ring
    · have hexp : ∀ a b : Fin 8, a < b → ∃ p : Fin 28, lo p = a ∧ hi p = b := by decide +kernel
      obtain ⟨p, h1, h2⟩ := hexp b a hgt
      have hp := congrFun h0 p
      simp only [wedge2Vec, h1, h2, Pi.zero_apply] at hp
      linear_combination -hp
  field_simp [ha]
  linear_combination hab

/-- Over `ℂ`, an endomorphism of a finite-dimensional space is diagonalizable (eigenspaces span `⊤`)
if and only if it has no height-2 generalized eigenvectors (`ker((f - λ)^2) = ker(f - λ)`). -/
theorem iSup_eigenspace_eq_top_of_ker_sq_eq_ker {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (f : Module.End ℂ V)
    (h : ∀ μ : ℂ, ∀ v : V, ((f - μ • (1 : Module.End ℂ V)) ^ 2) v = 0 →
      (f - μ • (1 : Module.End ℂ V)) v = 0) :
    ⨆ μ : ℂ, f.eigenspace μ = ⊤ := by
  rw [← Module.End.iSup_maxGenEigenspace_eq_top f]
  apply le_antisymm
  · exact iSup_mono fun μ => Module.End.eigenspace_le_maxGenEigenspace (f := f)
  · refine iSup_le fun μ => ?_
    refine le_trans ?_ (le_iSup f.eigenspace μ)
    intro v hv
    rw [Module.End.mem_maxGenEigenspace] at hv
    obtain ⟨k, hk⟩ := hv
    have hred : ∀ n : ℕ, ((f - μ • (1 : Module.End ℂ V)) ^ n) v = 0 →
        (f - μ • (1 : Module.End ℂ V)) v = 0 := by
      intro n
      induction n with
      | zero =>
        intro h0
        simp only [pow_zero, one_apply_eq_self] at h0
        rw [h0, map_zero]
      | succ n ih =>
        cases n with
        | zero => simp
        | succ m =>
          intro hmn
          apply ih
          have h2 : ((f - μ • (1 : Module.End ℂ V)) ^ 2)
              (((f - μ • (1 : Module.End ℂ V)) ^ m) v) = 0 := by
            rw [← mul_apply_eq_comp, ← pow_add, show 2 + m = m + 1 + 1 by omega]
            exact hmn
          have h1 := h μ _ h2
          rw [← mul_apply_eq_comp, ← pow_succ'] at h1
          exact h1
    rw [Module.End.mem_eigenspace_iff]
    have h0 := hred k (by simpa [Algebra.algebraMap_eq_smul_one] using hk)
    simpa [LinearMap.sub_apply, sub_eq_zero] using h0


end
end FormalChemResearch.CoupledCluster.Exterior.Lie
