module

public import FormalChemResearch.CoupledCluster.Exterior.DensityMinor

public import FormalChemResearch.CoupledCluster.Exterior.Sieve

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Matrix
namespace FormalChemResearch.CoupledCluster.Exterior.Nullcone
open Cartan Chart Certificates Invariants
open Reduction hiding lo hi
open FormalChemResearch.CoupledCluster.Exterior.Lie
open FormalChemResearch.CoupledCluster.Exterior.Graded

noncomputable section
/- Signed coordinate lookup for the infinitesimal action. The slot reduction
   follows Orbit, here with the positive action convention. -/



abbrev index8 := Orbit.index8
open Reflection (infinitesimal)
abbrev basisDir (K : Type) [Field K] := Reflection.basisDir (R := K)

abbrev pairIdx := Reflection.pairIdx8

abbrev Slot := Option (Fin 70 × Bool)

def readSlot (n : ℕ) : Slot :=
  if n = 0 then none else some (Fin.ofNat 70 (n%128-1), decide (128 ≤ n))

def negSlot (c : Slot) : Slot := c.map fun p => (p.1, !p.2)

def slotVal {K : Type} [Field K] (x : Fin 70 → K) : Slot → K
  | none => 0
  | some (r,s) => if s then -x r else x r

def pairSlot (i j : Fin 8) (q : Fin 28) : Slot :=
  if i < j then readSlot (wedgeCode (pairIdx i j) q)
  else if j < i then negSlot (readSlot (wedgeCode (pairIdx j i) q)) else none

def halfSlot (a b : Fin 8) (p q : Fin 28) : Slot :=
  if b = lo p then pairSlot a (hi p) q
  else if b = hi p then pairSlot (lo p) a q else none

def bothSlot (a b : Fin 8) (r : Fin 70) : Slot :=
  let p := bridgeSlot r.rev 0
  let q := bridgeSlot r.rev 5
  let c := (halfSlot a b p q).or (halfSlot a b q p)
  if complementNegative r.rev then negSlot c else c

def actSlot (a b : Fin 8) (r : Fin 70) : Slot :=
  let c := bothSlot a b r
  let d := bothSlot 7 7 r
  if a = b then if d = c then none else d.or (negSlot c)
  else negSlot c

theorem half_disjoint : ∀ (a b : Fin 8) (r : Fin 70),
    let p := bridgeSlot r.rev 0
    let q := bridgeSlot r.rev 5
    halfSlot a b p q = none ∨ halfSlot a b q p = none := by decide +kernel

theorem diag_disjoint : ∀ (a : Fin 8) (r : Fin 70),
    bothSlot 7 7 r = bothSlot a a r ∨ bothSlot 7 7 r = none ∨
      bothSlot a a r = none := by decide +kernel

theorem action_slots : ∀ (a b : Fin 8) (r : Fin 70),
    actSlot a b r = readSlot (actionCode (index8 (b,a)) r) := by decide +kernel

section Slots

variable {K : Type} [Field K]

theorem slot_neg (x : Fin 70 → K) (c : Slot) :
    slotVal x (negSlot c) = -slotVal x c := by
  rcases c with _ | ⟨q,s⟩
  · simp [negSlot, slotVal]
  · cases s <;> simp [negSlot, slotVal]

theorem slot_or (x : Fin 70 → K) (c d : Slot) (h : c = none ∨ d = none) :
    slotVal x (c.or d) = slotVal x c + slotVal x d := by
  rcases h with rfl | rfl <;> simp [slotVal]

theorem slot_read (x : Fin 70 → K) (n : ℕ) :
    slotVal x (readSlot n) = Certificates.coefficient x n := by
  unfold readSlot Certificates.coefficient
  split_ifs <;> simp_all [slotVal]

theorem sum_pairIdx (f : Fin 28 → K) (i j : Fin 8) :
    (∑ s, if lo s = i ∧ hi s = j then f s else 0) =
      if i < j then f (pairIdx i j) else 0 := by
  have h : ∀ (s : Fin 28) (i j : Fin 8),
      (lo s = i ∧ hi s = j) ↔ i < j ∧ s = pairIdx i j := by decide +kernel
  simp only [h, ite_and]
  split <;> simp

def alt (i j : Fin 8) (s : Fin 28) : K :=
  (if lo s = i ∧ hi s = j then 1 else 0) - (if lo s = j ∧ hi s = i then 1 else 0)

theorem alt_sum (x : Fin 70 → K) (i j : Fin 8) (q : Fin 28) :
    (∑ s, alt i j s * wedgeMatrix48 x s q) = slotVal x (pairSlot i j q) := by
  simp only [alt, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, sum_pairIdx,
    wedgeMatrix48_eq_bridgeWedge, bridgeWedge, Matrix.of_apply, pairSlot]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h,h.not_gt,slot_read]
  · simp [slotVal]
  · simp [h,h.not_gt,slot_neg,slot_read]

theorem pair_single (a b : Fin 8) (s p : Fin 28) :
    dWedge2 (Matrix.single a b (1 : K)) s p =
    if b = lo p then alt a (hi p) s else if b = hi p then alt (lo p) a s else 0 := by
  have hlt : ∀ p : Fin 28, lo p < hi p := by decide +kernel
  have hn := (hlt p).ne
  simp only [dWedge2, Matrix.of_apply, Matrix.single_apply, Matrix.one_apply, alt]
  by_cases h : b = lo p
  · subst b
    simp [hn, eq_comm (a := a), and_comm, ite_and, mul_ite]
    split_ifs <;> rfl
  · by_cases h' : b = hi p
    · subst b
      simp [hn.symm, eq_comm (a := a), and_comm, ite_and, mul_ite]
      split_ifs <;> rfl
    · simp [h,h']

theorem half_entry (x : Fin 70 → K) (a b : Fin 8) (p q : Fin 28) :
    ((dWedge2 (Matrix.single a b (1 : K)))ᵀ * wedgeMatrix48 x) p q = slotVal x (halfSlot a b p q) := by
  rw [Matrix.mul_apply]
  simp only [transpose_apply, pair_single, halfSlot]
  split_ifs <;> simp [alt_sum, slotVal]

theorem single_entry (x : Fin 70 → K) (a b : Fin 8) (r : Fin 70) :
    infinitesimal (Matrix.single a b (1 : K)) x r = slotVal x (bothSlot a b r) := by
  let p := bridgeSlot r.rev 0
  let q := bridgeSlot r.rev 5
  have hr : (wedgeMatrix48 x * dWedge2 (Matrix.single a b (1 : K))) p q =
      slotVal x (halfSlot a b q p) := by
    rw [← half_entry]
    change _ = ((dWedge2 _ )ᵀ * wedgeMatrix48 x)ᵀ p q
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Orbit.wedge_symmK]
  rw [infinitesimal, Matrix.add_apply, half_entry, hr]
  simp only [bothSlot, epsilon]
  split <;> simp [slot_neg, slot_or x _ _ (half_disjoint a b r), p, q]

theorem infinitesimal_sub (A B : Mat8 K) (x : Fin 70 → K) (r : Fin 70) :
    infinitesimal (A-B) x r = infinitesimal A x r - infinitesimal B x r := by
  have he : dWedge2 (A-B) = dWedge2 A - dWedge2 B := by
    ext; simp only [dWedge2, Matrix.of_apply, Matrix.sub_apply]; ring
  simp only [infinitesimal, he, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.add_apply, Matrix.sub_apply]
  ring

theorem infinitesimal_basis (a b : Fin 8) (x : Fin 70 → K) (r : Fin 70) :
    infinitesimal (-basisDir K a b) x r = slotVal x (readSlot (actionCode (index8 (b,a)) r)) := by
  rw [← action_slots]
  dsimp only [basisDir, Reflection.basisDir]
  by_cases h : a = b
  · subst b
    rw [ite_eq_left rfl, neg_sub, infinitesimal_sub, single_entry, single_entry]
    simp only [actSlot, ite_true]
    rcases diag_disjoint a r with h | h | h
    · rw [h, ite_eq_left rfl, sub_self]; rfl
    · split
      · rename_i he
        rw [he, sub_self]; rfl
      · rw [h, slot_or _ _ _ (Or.inl rfl), slot_neg, sub_eq_add_neg]
    · rw [h]
      split
      · rename_i he
        rw [he]; simp [slotVal]
      · simp [negSlot, slotVal]
  · have hz : dWedge2 (0 : Mat8 K) = 0 := by ext; simp [dWedge2]
    rw [ite_eq_right h, ← zero_sub, infinitesimal_sub, single_entry]
    simp [actSlot, h, slot_neg, infinitesimal, hz]

end Slots

theorem basis_trace (a b : Fin 8) : (basisDir ℂ a b).trace = 0 := by
  by_cases h : a = b
  · subst b; simp [basisDir, Reflection.basisDir]
  · simp [basisDir, Reflection.basisDir, h, trace_single_eq_of_ne _ _ _ h]

theorem basis_action (a b : Fin 8) (x : Fin 70 → ℤ) (q : Fin 70) :
    sl8InfAct (basisDir ℂ a b) (fun i => (x i : ℂ)) q =
      ((Certificates.coefficient x (actionCode (8*b.val + a.val) q) : ℤ) : ℂ) := by
  let y : Z412Alpha := fun i => (x i : ℂ)
  have h : sl8InfAct (basisDir ℂ a b) y q = infinitesimal (-basisDir ℂ a b) y q := by
    simp only [sl8InfAct, basis_trace, zero_mul, infinitesimal, dWedge2_neg, Matrix.transpose_neg,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.add_apply, Matrix.neg_apply]
    ring
  rw [h, infinitesimal_basis, slot_read]
  have hi : (index8 (b,a)).val = 8*b.val + a.val := by
    change a.val + 8*b.val = _
    omega
  rw [hi]
  simp only [Certificates.coefficient, y]
  split_ifs <;> simp

theorem basis_mem (h : Fin 8 → ℚ) (a b : Fin 8) (hab : h a = h b) :
    basisDir ℂ a b ∈ g0Weight h 0 := by
  refine ⟨basis_trace a b, fun i j he => ?_⟩
  have h₁ : ¬ (a = i ∧ b = j) := by rintro ⟨rfl,rfl⟩; simp [hab] at he
  have h₂ : ¬ ((7 : Fin 8) = i ∧ 7 = j) := by rintro ⟨rfl,rfl⟩; simp at he
  simp only [basisDir, Reflection.basisDir]
  split <;> simp [h₁, h₂]

theorem basis_pairing (h : Fin 8 → ℚ) (a b : Fin 8) :
    (diagC h * basisDir ℂ a b).trace = if a = b then (h a : ℂ) - h 7 else 0 := by
  have aux (i j : Fin 8) : (diagC h * Matrix.single i j 1).trace =
      if i = j then (h i : ℂ) else 0 := by
    rw [Matrix.trace]
    by_cases he : i = j
    · subst j
      simp [Matrix.diag, diagC, Matrix.diagonal_mul, Matrix.single_apply]
    · have hne (k : Fin 8) : ¬(i = k ∧ j = k) := by rintro ⟨rfl, rfl⟩; contradiction
      simp [Matrix.diag, diagC, Matrix.diagonal_mul, hne, he]
  by_cases he : a = b <;> simp [basisDir, Reflection.basisDir, he, Matrix.mul_sub, aux]

def point (t : ℕ) : Z412Alpha := fun q => (minorVec (minorData t) q : ℂ)
def charQ (t : ℕ) := decode (finalWord t)
def col (t j : ℕ) := basisDir ℂ (colA (minorData t) j) (colB (minorData t) j)

theorem minor_facts (t : ℕ) (ht : t < 123) :
    0 < (minorData t).n ∧
    (∀ j : Fin (minorData t).n, col t j ∈ g0Weight (charQ t) 0) ∧
    point t ∈ g1Weight (charQ t) 2 ∧
    (∀ q : Fin 70, (∑ i, charQ t (bridgeRowDigit q i)) = 2 →
      ∃ i : Fin (minorData t).n, isTrace t i = false ∧ rowAt (minorData t) i = q) ∧
    (∀ h : t < 94, point t = z412Rep ⟨t,h⟩) := by
  have hc := minorChecked t ht
  simp only [minorOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hn,_⟩,hc⟩,hr⟩,hrp⟩,_⟩ := hc
  have he (q : Fin 70) : lane (eqBits 70 (word1 (finalWord t)) 1032) q = 2048 ↔
      (∑ i, charQ t (bridgeRowDigit q i)) = 2 := by
    rw [lane_eqBits (.inr rfl) _ _ (word1_lt _) (by decide)]
    have hx := weight1_iff (finalWord t) 2 q
    norm_num [charQ] at hx ⊢
    exact hx
  refine ⟨hn, ?_, ?_, ?_, ?_⟩
  · intro j
    have hij := Nat.eq_of_beq_eq_true (allBelow_iff.mp hc j j.isLt)
    apply basis_mem
    simp only [charQ, decode, valZ, hij]
  · intro q hq
    have hne : ¬(∑ i, charQ t (bridgeRowDigit q i)) = 2 := by simpa using hq
    have h := hr q
    rw [ite_eq_right (mt (he q).mp hne)] at h
    simp only [point, h, Int.cast_zero]
  · intro q hq
    have h := hr q
    rwa [ite_eq_left ((he q).mpr hq)] at h
  · intro h
    rw [dite_eq_left h] at hrp
    funext q
    exact congrArg (Int.cast : ℤ → ℂ) (of_decide_eq_true hrp q)

def measurement (t i : ℕ) : Mat8 ℂ →ₗ[ℂ] ℂ where
  toFun X := if isTrace t i then 4 * (diagC (charQ t) * X).trace
             else sl8InfAct X (point t) (rowAt (minorData t) i)
  map_add' X Y := by
    split <;> simp [Matrix.trace_add, mul_add, sl8InfAct_add_left]
  map_smul' c X := by
    split <;> simp [Matrix.trace_smul, sl8InfAct_smul_left, mul_left_comm]

theorem measurement_col (t i j : ℕ) :
    measurement t i (col t j) = (entry t i j : ℂ) := by
  simp only [measurement, LinearMap.coe_mk, AddHom.coe_mk, entry, col]
  split
  · rw [basis_pairing]
    split
    · simp only [charQ, decode, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat, Int.cast_sub, show (7 : Fin 8).val = 7 from rfl]
      ring
    · simp
  · exact basis_action _ _ _ _

theorem solve_minor (t : ℕ) (ht : t < 123) (v : Fin (minorData t).n → ℂ) :
    ∃ X ∈ g0Weight (charQ t) 0, ∀ i : Fin (minorData t).n, measurement t i X = v i := by
  have hc := minorChecked t ht
  simp only [minorOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨_,hn⟩,_⟩,_⟩,_⟩,hp⟩ := hc
  let A := Matrix.of (fun i j : Fin (minorData t).n => entry t i j)
  have hd : A.det ≠ 0 := by
    intro hzero
    have hc := congrArg Matrix.det (packed_right_inverse hn hp)
    rw [Matrix.det_mul, ← RingHom.map_det] at hc
    change (Int.castRingHom (ZMod 10007)) A.det * _ = _ at hc
    rw [hzero, map_zero, zero_mul, Matrix.det_one] at hc
    exact (by decide : (0 : ZMod 10007) ≠ 1) hc
  let B := (Int.castRingHom ℂ).mapMatrix A
  have hb : B.det ≠ 0 := by
    unfold B
    rw [← RingHom.map_det]
    change (A.det : ℂ) ≠ 0
    exact_mod_cast hd
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr (B.isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr hb))
  obtain ⟨c,he⟩ := hs v
  refine ⟨∑ j, c j • col t j, Submodule.sum_mem _ (fun j _ =>
    Submodule.smul_mem _ _ ((minor_facts t ht).2.1 j)), ?_⟩
  intro i
  rw [map_sum, ← he]
  simp only [map_smul, smul_eq_mul, measurement_col, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem minor_onto (t : ℕ) (ht : t < 123) (hh : ∑ i, charQ t i = 0)
    (β : Z412Alpha) (hβ : β ∈ g1Weight (charQ t) 2) (z : ℂ) :
    ∃ X ∈ g0Weight (charQ t) 0, sl8InfAct X (point t) = β ∧
      (94 ≤ t → 4 * (diagC (charQ t) * X).trace = z) := by
  obtain ⟨hn,_,hx,hr,_⟩ := minor_facts t ht
  obtain ⟨X,hX,he⟩ := solve_minor t ht
    (fun i => if isTrace t i then z else β (rowAt (minorData t) i))
  refine ⟨X,hX,?_,?_⟩
  · funext q
    by_cases hq : (∑ i, charQ t (bridgeRowDigit q i)) = 2
    · obtain ⟨i,hi,rfl⟩ := hr q hq
      simpa [measurement, hi] using he i
    · have hq' : (∑ i, charQ t (bridgeRowDigit q i)) ≠ ((2:ℤ) : ℚ) := by simpa using hq
      have hmem : sl8InfAct X (point t) ∈ g1Weight (charQ t) 2 :=
        (ad01 _ hh ⟨point t,hx⟩ ⟨X,hX⟩).2
      rw [hmem q hq', hβ q hq']
  · intro h
    let i : Fin (minorData t).n := ⟨(minorData t).n-1, by omega⟩
    have hi : isTrace t i = true := decide_eq_true ⟨h, by dsimp [i]; omega⟩
    simpa [measurement, hi] using he i

theorem conj_comm {n : ℕ} (g u A B : Matrix (Fin n) (Fin n) ℂ)
    (h : u * g = 1) (he : A * B = B * A) :
    (g * A * u) * (g * B * u) = (g * B * u) * (g * A * u) := by
  have hm (X Y : Matrix (Fin n) (Fin n) ℂ) :
      (g * X * u) * (g * Y * u) = g * (X * Y) * u := by
    calc
      _ = g * X * (u * g) * Y * u := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h, Matrix.mul_one, Matrix.mul_assoc g X Y]
  rw [hm, hm, he]

theorem transport_kernel (h : Fin 8 → ℚ) (x : Z412Alpha)
    (g X : Mat8 ℂ) (hg : g.det = 1) (hcomm : g * diagC h = diagC h * g)
    (hX : X ∈ g0Weight h 0) (he : sl8InfAct X x = 0) :
    g * X * g⁻¹ ∈ g0Weight h 0 ∧ sl8InfAct (g * X * g⁻¹) (sl8Wedge4Action g x) = 0 ∧
    (diagC h * (g * X * g⁻¹)).trace = (diagC h * X).trace := by
  have hi := Matrix.nonsing_inv_mul g (show IsUnit g.det from hg ▸ isUnit_one)
  have hx : g * X * g⁻¹ ∈ g0Weight h 0 := by
    rw [mem_g0Weight_iff_bracket, Int.cast_zero, zero_smul, sub_eq_zero]
    refine ⟨by rw [Matrix.trace_mul_cycle, hi, Matrix.one_mul, hX.1], ?_⟩
    have hc := ((mem_g0Weight_iff_bracket h 0 X).mp hX).2
    rw [Int.cast_zero, zero_smul, sub_eq_zero] at hc
    have e := conj_comm g g⁻¹ _ _ hi hc
    rwa [hcomm, Matrix.mul_assoc (diagC h), Matrix.mul_nonsing_inv g (hg ▸ isUnit_one),
      Matrix.mul_one] at e
  refine ⟨hx, ?_, ?_⟩
  · have hc := bracket_phi0_phi1 X hX.1 x
    rw [he, phi1_zero, sub_eq_zero] at hc
    have e := conj_comm _ _ _ _ (groupEmb56_inv_mul g hg) hc
    rw [groupEmb56_conj_phi0 g hg, groupEmb56_conj_phi1 g hg] at e
    apply phi1_injective
    rw [← bracket_phi0_phi1 _ hx.1, e, sub_self, phi1_zero]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hcomm, Matrix.trace_mul_cycle,
      ← Matrix.mul_assoc, hi, Matrix.one_mul]

theorem match_orbit (t : ℕ) (ht : t < 123) (hh : ∑ i, charQ t i = 0)
    (β : Z412Alpha) (hβ : β ∈ g1Weight (charQ t) 2)
    (hs : ∀ y ∈ g1Weight (charQ t) 2, ∃ X ∈ g0Weight (charQ t) 0, sl8InfAct X β = y)
    (ho : ∀ X ∈ g0Weight (charQ t) 0, sl8InfAct X β = 0 → (diagC (charQ t) * X).trace = 0) :
    ∃ i : Fin 94, β ∈ sl8Orbit i := by
  obtain ⟨_,_,hx,_,hr⟩ := minor_facts t ht
  have h1 : Function.Surjective (ad01 _ hh ⟨point t,hx⟩) := by
    intro y
    obtain ⟨X,hX,he,_⟩ := minor_onto t ht hh y y.2 0
    exact ⟨⟨X,hX⟩, Subtype.ext he⟩
  have h2 : Function.Surjective (ad01 _ hh ⟨β,hβ⟩) := by
    intro y
    obtain ⟨X,hX,he⟩ := hs y y.2
    exact ⟨⟨X,hX⟩, Subtype.ext he⟩
  obtain ⟨g,hg,hcomm,he⟩ := graded_open_orbit_unique _ hh _ _ hx hβ h1 h2
  by_cases h : t < 94
  · exact ⟨⟨t,h⟩,g,hg,by rw [← hr h]; exact he⟩
  · obtain ⟨X,hX,hk,hz⟩ := minor_onto t ht hh 0 (Submodule.zero_mem _) 1
    obtain ⟨hm,he',hp⟩ := transport_kernel _ _ g X hg hcomm hX hk
    rw [he] at he'
    have hu := hz (le_of_not_gt h)
    rw [← hp, ho _ hm he', mul_zero] at hu
    exact (zero_ne_one hu).elim

/- Connect the integer eliminations to the weight inequalities and the
   two trace identities of the graded triple. -/
theorem first_filter (n : ℕ) (hn : n < 2187) (hne : n ≠ 0)
    (x : Fin 8 → ℚ) (hw : decode (transform n 0) = x) (hx : ∑ i, x i = 0)
    (hm : ∀ k : ℤ, 0 ≤ k → e7WeightDim x (k+2) ≤ e7WeightDim x k)
    (ho : ∀ u : Fin 8 → ℚ, (∑ i, u i) = 0 →
      (∀ r : E7RootIdx, innerQ (rootVec r) x = 2 → innerQ (rootVec r) u = 0) →
      innerQ u x = 0) (j : Fin 72) :
    ∃ i < 2711, transform n (j.val+1) = s8CandTable i := by
  have hc : firstOK n = true := by
    obtain _ | n := n
    · contradiction
    exact firstChecked n (by omega)
  simp only [firstOK] at hc
  split at hc
  · have h := allBelow_iff.mp hc j j.isLt
    simp only [checkImage, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
    exact ⟨_,Nat.lt_succ_of_le h.1,h.2⟩
  split at hc
  · rename_i hlt
    let k := firstCode n - 131
    let w := transform n 0
    have hk : k + 2 < 128 := by unfold k; omega
    have he : count0 w k + count1 w k < count0 w (k+2) + count1 w (k+2) :=
      Nat.le_of_ble_eq_true hc
    rw [count0_eq w k (by omega), count1_eq w k (by omega), count0_eq _ _ hk, count1_eq _ _ hk,
      show decode w = x from hw, Nat.cast_add, Nat.cast_ofNat] at he
    exact (not_lt_of_ge (hm k (by omega)) he).elim
  · obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨u,hu,hp,hnz⟩ := ungraded_bad _ _ h1 h2 (hw.symm ▸ hx)
    rw [hw] at hp hnz
    exact (hnz (ho u hu hp)).elim

theorem graded_filter (i : ℕ) (hi : i < 2711)
    (h : Fin 8 → ℚ) (hw : decode (s8CandTable i) = h)
    (h01 : ∀ k : ℤ, 0 ≤ k → g1WeightDim h (k+2) ≤ g0WeightDim h k)
    (h10 : ∀ k : ℤ, 0 ≤ k → g0WeightDim h (k+2) ≤ g1WeightDim h k)
    (ho : ∀ u : Fin 8 → ℚ, (∑ a, u a) = 0 →
      (∀ q : Fin 70, (∑ a, h (bridgeRowDigit q a)) = 2 →
        ∑ a, u (bridgeRowDigit q a) = 0) → innerQ u h = 0) :
    ∃ t < 123, h = charQ t := by
  have hc := thirdChecked i hi
  let w := s8CandTable i
  simp only [thirdOK] at hc
  split at hc
  · rename_i ht
    exact ⟨thirdCode i, ht, hw.symm.trans (congrArg decode (Nat.eq_of_beq_eq_true hc))⟩
  split at hc
  · rename_i hlt
    let k := thirdCode i - 128
    have hk : k + 2 < 128 := by unfold k; omega
    have he : count0 w k < count1 w (k+2) := Nat.le_of_ble_eq_true hc
    rw [count0_eq w k (by omega), count1_eq _ _ hk, show decode w = h from hw,
      Nat.cast_add, Nat.cast_ofNat] at he
    exact (not_lt_of_ge (h01 k (by omega)) he).elim
  split at hc
  · rename_i hlt
    let k := thirdCode i - 192
    have hk : k + 2 < 128 := by unfold k; omega
    have he : count1 w k < count0 w (k+2) := Nat.le_of_ble_eq_true hc
    rw [count1_eq w k (by omega), count0_eq _ _ hk, show decode w = h from hw,
      Nat.cast_add, Nat.cast_ofNat] at he
    exact (not_lt_of_ge (h10 k (by omega)) he).elim
  · obtain ⟨hu,hnz,hp⟩ := diag_bad _ _ hc
    rw [hw] at hnz hp
    exact (hnz (ho _ hu hp)).elim

/-- Every nonzero four-vector whose two contraction products are nilpotent
belongs to one of the 94 specified special linear orbits. -/
theorem z412_nullcone_classification_of_nilpotent (α : Z412Alpha)
    (hWC : (wedgeMatrix48 α * contractMatrix48 α) ^ 28 = 0)
    (hCW : (contractMatrix48 α * wedgeMatrix48 α) ^ 28 = 0) :
    α = 0 ∨ ∃ i : Fin 94, α ∈ sl8Orbit i := by
  by_cases hα : α = 0
  · exact .inl hα
  right
  obtain ⟨_,_,_,_,_,_,g,h,hg,hh,hs,_,hβ⟩ :=
    e7_graded_jacobson_morozov α hα (phi1_nilpotent_of_wc_cw α hWC hCW)
  let β := sl8Wedge4Action g α
  obtain ⟨hne,h2,hint,hm,h01,h10,hsur,hker,ho,ht⟩ := hβ
  obtain ⟨w,hh',hd,_,_⟩ := e7_characteristic_in_012 h hh β h2 hint hker
  let x := weylAct w h
  obtain ⟨n,hn,hdn⟩ := diagram_exists x hd
  have hw : decode (transform n 0) = x :=
    (decode_transform n 0 x hdn).trans (acted_zero x hh')
  obtain ⟨j,hj⟩ := orbit_sorted w h hh (fun _ _ he => hs _ _ he) (by
    intro l
    rw [hdn l]
    positivity)
  have hn0 : n ≠ 0 := by
    intro he
    subst n
    have he0 : ∀ l : Fin 7, trit 0 l = 0 := by decide +kernel
    have hz : h = 0 := by
      change h = acted (j.val+1) x at hj
      rw [hj]
      funext a
      simp [acted, hdn, he0]
    apply hne
    funext q
    exact h2 q (by simp [hz])
  have hmx (k : ℤ) (hk : 0 ≤ k) : e7WeightDim x (k+2) ≤ e7WeightDim x k := by
    rw [e7WeightDim_weylAct w h hh, e7WeightDim_weylAct w h hh]
    exact hm k hk
  obtain ⟨i,hi,he⟩ := first_filter n hn hn0 x hw hh' hmx
    (e7_ungraded_trace_orth_dominant w h hh β h2 ht) j
  have hwi : decode (s8CandTable i) = h := by
    rw [← he]
    exact (decode_transform n j.succ x hdn).trans hj.symm
  obtain ⟨t,htt,rfl⟩ := graded_filter i hi h hwi h01 h10 (by
    intro u hu hu2
    apply ht u hu
    intro q hq
    exact hu2 q (by simpa using of_not_not (fun hne' => hq (h2 q hne'))))
  obtain ⟨r,k,hk,hact⟩ := match_orbit t htt hh β h2 hsur ho
  refine ⟨r, g⁻¹ * k, ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_nonsing_inv, hg, Ring.inverse_one, hk, mul_one]
  · rw [sl8Wedge4Action_mul, hact, show β = sl8Wedge4Action g α from rfl,
      ← sl8Wedge4Action_mul, Matrix.nonsing_inv_mul g (hg ▸ isUnit_one), sl8Wedge4Action_one]


end
end FormalChemResearch.CoupledCluster.Exterior.Nullcone
