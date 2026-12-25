module

public import FormalChemResearch.CoupledCluster.Exterior.Derivations

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Matrix MvPolynomial
open FormalChemResearch.CoupledCluster.Ordered
open FormalChemResearch.CoupledCluster.Ordered.Incidence
open FormalChemResearch.CCSD (krullDim krullDim_le_iff krullDim_mono ringKrullDim_eq_of_isIntegral_inj)
namespace FormalChemResearch.CoupledCluster.Exterior.Orbit
open Cartan Chart Certificates Cone Reduction
noncomputable section

/-! ## First-order matrix formulas -/

section Jets

open TrivSqZeroExt
variable {K : Type} [Field K]

private abbrev Dual (K : Type) := TrivSqZeroExt K K

private def jet {F : Type} [Field F] [Algebra F K] (D : Derivation F K K) : K →+* Dual K where
  toFun a := inl a + inr (D a)
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by ext <;> simp
  map_mul' a b := by ext <;> simp [snd_mul, mul_comm]

private def frame {ι : Type} [DecidableEq ι] (A : Matrix ι ι K) : Matrix ι ι (Dual K) :=
  1 + (inr 1 : Dual K) • (A.map (inlHom K K))

private theorem frame_val {ι : Type} [DecidableEq ι] (A : Matrix ι ι K) (i j : ι) :
    (frame A i j).fst = (1 : Matrix ι ι K) i j ∧ (frame A i j).snd = A i j := by
  simp [frame, Matrix.one_apply, apply_ite TrivSqZeroExt.fst, apply_ite TrivSqZeroExt.snd,
    smul_eq_mul, snd_mul, inlHom]

private theorem smul_left {ι S : Type} [Fintype ι] [CommRing S]
    (d : S) (A B : Matrix ι ι S) : (d • A) * B = d • (A * B) := Matrix.smul_mul _ _ _

private theorem smul_right {ι S : Type} [Fintype ι] [CommRing S]
    (d : S) (A B : Matrix ι ι S) : A * (d • B) = d • (A * B) := Matrix.mul_smul _ _ _

private theorem square_zero_mul {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S]
    (d : S) (hd : d * d = 0) (A : Matrix ι ι S) :
    (1 + d • A) * (1 + d • -A) = 1 := by
  rw [add_mul, one_mul, mul_add, Matrix.mul_one, smul_left, smul_right, smul_smul,
    hd, zero_smul, add_zero, smul_neg, add_assoc, neg_add_cancel, add_zero]

private theorem frame_mul {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K) :
    frame A * frame (-A) = 1 := by
  have he : (-A).map (inlHom K K) = -(A.map (inlHom K K)) :=
    Matrix.ext fun i j => map_neg (inlHom K K) (A i j)
  rw [frame, frame, he]
  exact square_zero_mul _ (inr_mul_inr K 1 1) _

private theorem det_frame (A : Mat8 K) :
    (frame A).det = 1 + (inr A.trace : Dual K) := by
  rw [frame, det_one_add_smul, sq, inr_mul_inr, mul_zero, add_zero]
  congr 1
  have he : (A.map (inlHom K K)).trace = inlHom K K A.trace := by simp [Matrix.trace, diag]
  rw [he]
  ext <;> simp [snd_mul, inlHom]

private theorem map_jet {F : Type} [Field F] [Algebra F K] (D : Derivation F K K)
    (T : Mat8 K) : T.map (jet D) =
      T.map (inlHom K K) + (inr 1 : Dual K) • (T.map D).map (inlHom K K) := by
  ext a b <;> simp [jet, inlHom, smul_eq_mul, snd_mul]

private theorem jet_right {F : Type} [Field F] [Algebra F K] (D : Derivation F K K)
    (T H : Mat8 K) (h : T.map D = T * H) :
    T.map (jet D) = T.map (inlHom K K) * frame H := by
  rw [map_jet, h, Matrix.map_mul, frame, mul_add, Matrix.mul_one, smul_right]

private theorem det_direction {F : Type} [Field F] [Algebra F K] (D : Derivation F K K)
    (T H : Mat8 K) (h : T.map D = T * H) : D T.det = T.det * H.trace := by
  have hd : jet D T.det = (inlHom K K T.det) * (1 + inr H.trace) := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, jet_right D T H h, det_mul,
      det_frame, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  simpa [jet, inlHom, snd_mul] using congrArg TrivSqZeroExt.snd hd

private theorem det_vertical {F : Type} [Field F] [Algebra F K] (D : Derivation F K K)
    (T H : Mat8 K) (h : T.map D = H * T) : D T.det = H.trace * T.det := by
  have he : T.map (jet D) = frame H * T.map (inlHom K K) := by
    rw [map_jet, h, Matrix.map_mul, frame, add_mul, one_mul, smul_left]
  have hd : jet D T.det = (1 + inr H.trace) * (inlHom K K T.det) := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, he, det_mul,
      det_frame, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  simpa [jet, inlHom, snd_mul, mul_comm] using congrArg TrivSqZeroExt.snd hd

private def dPair (H : Mat8 K) : Matrix (Fin 28) (Fin 28) K := .of fun p q =>
  H (lo p) (lo q) * (1 : Mat8 K) (hi p) (hi q) +
  H (hi p) (hi q) * (1 : Mat8 K) (lo p) (lo q) -
  H (lo p) (hi q) * (1 : Mat8 K) (hi p) (lo q) -
  H (hi p) (lo q) * (1 : Mat8 K) (lo p) (hi q)

private theorem wedge_frame (H : Mat8 K) : wedge2 (frame H) = frame (dPair H) := by
  ext i j
  · rw [wedge2_entry, fst_sub, fst_mul, fst_mul, (frame_val _ _ _).1, (frame_val _ _ _).1,
      (frame_val _ _ _).1, (frame_val _ _ _).1, (frame_val _ _ _).1]
    exact congrFun (congrFun (wedge2_oneK K) i) j
  · simp only [wedge2_entry, snd_sub, snd_mul, op_smul_eq_smul, smul_eq_mul,
      (frame_val _ _ _).1, (frame_val _ _ _).2, dPair, Matrix.of_apply]
    ring

private theorem dual_mul {ι : Type} [Fintype ι]
    (A B : Matrix ι ι (Dual K)) :
    (A * B).map TrivSqZeroExt.snd = A.map TrivSqZeroExt.fst * B.map TrivSqZeroExt.snd +
      A.map TrivSqZeroExt.snd * B.map TrivSqZeroExt.fst := by
  ext i j
  change sndHom K K ((A * B) i j) = _
  rw [Matrix.mul_apply, map_sum, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  change (A i k * B k j).snd = _
  rw [snd_mul, op_smul_eq_smul, smul_eq_mul, smul_eq_mul, mul_comm (B k j).fst]
  rfl

private theorem const_fst {ι : Type} (A : Matrix ι ι K) :
    (A.map (inlHom K K)).map TrivSqZeroExt.fst = A := rfl

private theorem const_snd {ι : Type} (A : Matrix ι ι K) :
    (A.map (inlHom K K)).map TrivSqZeroExt.snd = 0 := rfl

private theorem frame_fst {ι : Type} [DecidableEq ι] (A : Matrix ι ι K) :
    (frame A).map TrivSqZeroExt.fst = 1 := Matrix.ext fun i j => (frame_val A i j).1

private theorem frame_snd {ι : Type} [DecidableEq ι] (A : Matrix ι ι K) :
    (frame A).map TrivSqZeroExt.snd = A := Matrix.ext fun i j => (frame_val A i j).2

private theorem dual_fst_mul {ι : Type} [Fintype ι] (A B : Matrix ι ι (Dual K)) :
    (A * B).map TrivSqZeroExt.fst = A.map TrivSqZeroExt.fst * B.map TrivSqZeroExt.fst :=
  Matrix.map_mul (f := (fstHom K K K).toRingHom)

private theorem snd_wedge (x : Fin 70 → Dual K) :
    (wedgeMatrix48 x).map TrivSqZeroExt.snd = wedgeMatrix48 (TrivSqZeroExt.snd ∘ x) := by
  ext i j
  simp only [wedgeMatrix48, Matrix.of_apply, Matrix.map_apply, Certificates.coefficient]
  split_ifs <;> simp

private theorem snd_pull (g : Mat8 K) (x : Fin 70 → Dual K) :
    TrivSqZeroExt.snd ∘ pull4 (g.map (inlHom K K)) x = pull4 g (TrivSqZeroExt.snd ∘ x) := by
  have hg : wedge2 (g.map (inlHom K K)) = (wedge2 g).map (inlHom K K) := by
    apply Matrix.ext
    intro i j
    simp only [wedge2_entry, Matrix.map_apply, map_mul, map_sub]
  funext q
  rw [Function.comp_apply, pull4, pull4, hg]
  have he (a : Dual K) : (epsilon (Dual K) q.rev * a).snd = epsilon K q.rev * a.snd := by
    unfold epsilon
    split <;> simp
  rw [he]
  congr 1
  change (((_ : Matrix (Fin 28) (Fin 28) (Dual K)) * _ * _).map TrivSqZeroExt.snd) _ _ = _
  rw [dual_mul, const_snd, const_fst, Matrix.mul_zero, zero_add, dual_mul,
    transpose_map, transpose_map, const_snd, const_fst, transpose_zero, Matrix.zero_mul,
    add_zero, snd_wedge]

private def infinitesimal (H : Mat8 K) (x : Fin 70 → K) (r : Fin 70) :=
  epsilon K r.rev * ((dPair H)ᵀ * wedgeMatrix48 x + wedgeMatrix48 x * dPair H)
    (bridgeSlot r.rev 0) (bridgeSlot r.rev 5)

private theorem snd_frame (H : Mat8 K) (x : Fin 70 → K) :
    TrivSqZeroExt.snd ∘ pull4 (frame H) (inlHom K K ∘ x) = infinitesimal H x := by
  funext q
  rw [Function.comp_apply, pull4, wedge_frame, ← map_wedge, infinitesimal]
  have he (a : Dual K) : (epsilon (Dual K) q.rev * a).snd = epsilon K q.rev * a.snd := by
    unfold epsilon
    split <;> simp
  rw [he]
  congr 1
  change (((_ : Matrix (Fin 28) (Fin 28) (Dual K)) * _ * _).map TrivSqZeroExt.snd) _ _ = _
  rw [dual_mul, dual_fst_mul, dual_mul, frame_snd, frame_fst, const_fst, const_snd,
    transpose_map, transpose_map, frame_snd, frame_fst, transpose_one, Matrix.one_mul,
    Matrix.mul_zero, zero_add, Matrix.mul_one, add_comm]

private theorem action_derivative {F : Type} [Field F] [Algebra F K] [CharZero K]
    (D : Derivation F K K) (g H : Mat8 K) (hg : g.det = 1) (hd : g.map D = g * H)
    (i : Fin 94) :
    D ∘ pull4 g⁻¹ (rep K i) = pull4 g⁻¹ (infinitesimal (-H) (rep K i)) := by
  have hu : IsUnit g.det := hg ▸ isUnit_one
  have h2 : IsUnit (2 : Dual K) := by
    rw [isUnit_iff_isUnit_fst]
    rw [show (2 : Dual K).fst = 2 by rw [← one_add_one_eq_two, fst_add, fst_one, one_add_one_eq_two]]
    exact twoUnit K
  have hi : g⁻¹.map (jet D) = frame (-H) * g⁻¹.map (inlHom K K) := by
    have h1 : g⁻¹.map (jet D) * g.map (jet D) = 1 := by
      rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hu, Matrix.map_one _ (map_zero _) (map_one _)]
    have h2' : g.map (jet D) * (frame (-H) * g⁻¹.map (inlHom K K)) = 1 := by
      rw [jet_right _ _ _ hd, ← Matrix.mul_assoc, Matrix.mul_assoc _ (frame H), frame_mul,
        Matrix.mul_one, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hu,
        Matrix.map_one _ (map_zero _) (map_one _)]
    exact left_inv_eq_right_inv h1 h2'
  have hc : jet D ∘ rep K i = inlHom K K ∘ rep K i := by
    funext q
    simp [rep]
  have he : TrivSqZeroExt.snd ∘ jet D = D := by funext a; simp [jet]
  rw [← he, Function.comp_assoc, map_pull, hi, hc, pull4_mul h2, snd_pull, snd_frame]

end Jets

/-! ## Matching the infinitesimal action with the signed coordinate table -/

private def basisDir (K : Type) [Field K] (a b : Fin 8) : Mat8 K :=
  if a = b then Matrix.single a b 1 - Matrix.single 7 7 1 else Matrix.single a b 1

private def pairIdx (i j : Fin 8) : Fin 28 :=
  Fin.ofNat 28 (i.val * (15-i.val) / 2 + (j.val-i.val-1))

private abbrev Slot := Option (Fin 70 × Bool)

private def readSlot (n : ℕ) : Slot :=
  if n = 0 then none else some (Fin.ofNat 70 (n%128-1), decide (128 ≤ n))

private def negSlot (c : Slot) : Slot := c.map fun p => (p.1, !p.2)

private def slotVal {K : Type} [Field K] (x : Fin 70 → K) : Slot → K
  | none => 0
  | some (r,s) => if s then -x r else x r

private def pairSlot (i j : Fin 8) (q : Fin 28) : Slot :=
  if i < j then readSlot (wedgeCode (pairIdx i j) q)
  else if j < i then negSlot (readSlot (wedgeCode (pairIdx j i) q)) else none

private def halfSlot (a b : Fin 8) (p q : Fin 28) : Slot :=
  if b = lo p then pairSlot a (hi p) q
  else if b = hi p then pairSlot (lo p) a q else none

private def bothSlot (a b : Fin 8) (r : Fin 70) : Slot :=
  let p := bridgeSlot r.rev 0
  let q := bridgeSlot r.rev 5
  let c := (halfSlot a b p q).or (halfSlot a b q p)
  if complementNegative r.rev then negSlot c else c

private def actSlot (a b : Fin 8) (r : Fin 70) : Slot :=
  let c := bothSlot a b r
  let d := bothSlot 7 7 r
  if a = b then if d = c then none else d.or (negSlot c)
  else negSlot c

private theorem half_disjoint : ∀ (a b : Fin 8) (r : Fin 70),
    let p := bridgeSlot r.rev 0
    let q := bridgeSlot r.rev 5
    halfSlot a b p q = none ∨ halfSlot a b q p = none := by decide +kernel

private theorem diag_disjoint : ∀ (a : Fin 8) (r : Fin 70),
    bothSlot 7 7 r = bothSlot a a r ∨ bothSlot 7 7 r = none ∨
      bothSlot a a r = none := by decide +kernel

private theorem action_slots : ∀ (a b : Fin 8) (r : Fin 70),
    actSlot a b r = readSlot (actionCode (index8 (b,a)) r) := by decide +kernel

section Slots

variable {K : Type} [Field K]

private theorem slot_neg (x : Fin 70 → K) (c : Slot) :
    slotVal x (negSlot c) = -slotVal x c := by
  rcases c with _ | ⟨q,s⟩
  · simp [negSlot, slotVal]
  · cases s <;> simp [negSlot, slotVal]

private theorem slot_or (x : Fin 70 → K) (c d : Slot) (h : c = none ∨ d = none) :
    slotVal x (c.or d) = slotVal x c + slotVal x d := by
  rcases h with rfl | rfl <;> simp [slotVal]

private theorem slot_read (x : Fin 70 → K) (n : ℕ) :
    slotVal x (readSlot n) = Certificates.coefficient x n := by
  unfold readSlot Certificates.coefficient
  split_ifs <;> simp_all [slotVal]

private theorem sum_pairIdx (f : Fin 28 → K) (i j : Fin 8) :
    (∑ s, if lo s = i ∧ hi s = j then f s else 0) =
      if i < j then f (pairIdx i j) else 0 := by
  have h : ∀ (s : Fin 28) (i j : Fin 8),
      (lo s = i ∧ hi s = j) ↔ i < j ∧ s = pairIdx i j := by decide +kernel
  simp only [h, ite_and]
  split <;> simp

private def alt (i j : Fin 8) (s : Fin 28) : K :=
  (if lo s = i ∧ hi s = j then 1 else 0) - (if lo s = j ∧ hi s = i then 1 else 0)

private theorem alt_sum (x : Fin 70 → K) (i j : Fin 8) (q : Fin 28) :
    (∑ s, alt i j s * wedgeMatrix48 x s q) = slotVal x (pairSlot i j q) := by
  simp only [alt, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, sum_pairIdx,
    wedgeMatrix48_eq_bridgeWedge, bridgeWedge, Matrix.of_apply, pairSlot]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h,h.not_gt,slot_read]
  · simp [slotVal]
  · simp [h,h.not_gt,slot_neg,slot_read]

private theorem pair_single (a b : Fin 8) (s p : Fin 28) :
    dPair (Matrix.single a b (1 : K)) s p =
    if b = lo p then alt a (hi p) s else if b = hi p then alt (lo p) a s else 0 := by
  have hlt : ∀ p : Fin 28, lo p < hi p := by decide +kernel
  have hn := (hlt p).ne
  simp only [dPair, Matrix.of_apply, Matrix.single_apply, Matrix.one_apply, alt]
  by_cases h : b = lo p
  · subst b
    simp [hn, eq_comm (a := a), and_comm, ite_and, mul_ite]
    split_ifs <;> rfl
  · by_cases h' : b = hi p
    · subst b
      simp [hn.symm, eq_comm (a := a), and_comm, ite_and, mul_ite]
      split_ifs <;> rfl
    · simp [h,h']

private theorem half_entry (x : Fin 70 → K) (a b : Fin 8) (p q : Fin 28) :
    ((dPair (Matrix.single a b (1 : K)))ᵀ * wedgeMatrix48 x) p q = slotVal x (halfSlot a b p q) := by
  rw [Matrix.mul_apply]
  simp only [transpose_apply, pair_single, halfSlot]
  split_ifs <;> simp [alt_sum, slotVal]

private theorem single_entry (x : Fin 70 → K) (a b : Fin 8) (r : Fin 70) :
    infinitesimal (Matrix.single a b (1 : K)) x r = slotVal x (bothSlot a b r) := by
  let p := bridgeSlot r.rev 0
  let q := bridgeSlot r.rev 5
  have hr : (wedgeMatrix48 x * dPair (Matrix.single a b (1 : K))) p q =
      slotVal x (halfSlot a b q p) := by
    rw [← half_entry]
    change _ = ((dPair _ )ᵀ * wedgeMatrix48 x)ᵀ p q
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, wedge_symmK]
  rw [infinitesimal, Matrix.add_apply, half_entry, hr]
  simp only [bothSlot, epsilon]
  split <;> simp [slot_neg, slot_or x _ _ (half_disjoint a b r), p, q]

private theorem infinitesimal_sub (A B : Mat8 K) (x : Fin 70 → K) (r : Fin 70) :
    infinitesimal (A-B) x r = infinitesimal A x r - infinitesimal B x r := by
  have he : dPair (A-B) = dPair A - dPair B := by
    ext; simp only [dPair, Matrix.of_apply, Matrix.sub_apply]; ring
  simp only [infinitesimal, he, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.add_apply, Matrix.sub_apply]
  ring

private theorem infinitesimal_basis (a b : Fin 8) (x : Fin 70 → K) (r : Fin 70) :
    infinitesimal (-basisDir K a b) x r = slotVal x (readSlot (actionCode (index8 (b,a)) r)) := by
  rw [← action_slots, basisDir]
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
  · have hz : dPair (0 : Mat8 K) = 0 := by ext; simp [dPair]
    rw [ite_eq_right h, ← zero_sub, infinitesimal_sub, single_entry]
    simp [actSlot, h, slot_neg, infinitesimal, hz]

end Slots

private theorem code_matrix (xs : List (Fin 70)) (c : Fin 64 → Fin 70 → ℕ)
    (h : ∀ (g : Fin 64) (q : Fin 70), actionCode g q = c g q) :
    (Matrix.of fun r g => columnEntry (decodeAction xs (c g)) r) =
      (Matrix.of fun r (g : Fin 64) => columnEntry (decodeAction xs (fun q => actionCode g q)) r) := by
  rw [show c = fun (g : Fin 64) (q : Fin 70) => actionCode g q from
    funext fun g => funext fun q => (h g q).symm]

private def tableSlot (a b : Fin 8) (q : Fin 70) := readSlot (actionCode (index8 (a,b)) q)

private theorem table_inverse : ∀ (a b : Fin 8) (q : Fin 70),
    (match tableSlot a b q with
    | none => true
    | some (r,s) => decide (tableSlot b a r = some (q,s))) = true := by decide +kernel

private theorem table_iff (a b : Fin 8) (q r : Fin 70) (s : Bool) :
    tableSlot a b q = some (r,s) ↔ tableSlot b a r = some (q,s) := by
  constructor
  · intro h
    have he := table_inverse a b q
    rw [h] at he
    exact of_decide_eq_true he
  · intro h
    have he := table_inverse b a r
    rw [h] at he
    exact of_decide_eq_true he

private theorem table_decode : ∀ (a b : Fin 8) (q : Fin 70),
    let n := actionCode (index8 (a,b)) q
    tableSlot a b q =
      (if 0 < n && n < 128 then some (Fin.ofNat 70 (n-1), false)
       else if 128 < n then some (Fin.ofNat 70 (n-129), true) else none) := by decide +kernel

private def weight (c : Slot) (r : Fin 70) : ℤ :=
  (if c = some (r,false) then 1 else 0) - (if c = some (r,true) then 1 else 0)

private theorem decode_cons (a b : Fin 8) (q r : Fin 70) (xs : List (Fin 70)) :
    let f := fun j : Fin 70 => actionCode (index8 (a,b)) j
    columnEntry (decodeAction (q::xs) f) r =
      weight (tableSlot a b q) r + columnEntry (decodeAction xs f) r := by
  intro f
  let n := f q
  have he := table_decode a b q
  change tableSlot a b q =
    (if 0 < n && n < 128 then some (Fin.ofNat 70 (n-1), false)
     else if 128 < n then some (Fin.ofNat 70 (n-129), true) else none) at he
  simp only [columnEntry, decodeAction, List.map_cons, List.filter_cons, weight, he]
  by_cases hp : (0 < n && n < 128) = true
  · have hn : ¬ 128 < n := by simp at hp; omega
    simp [show f q = n from rfl, hp, hn, Certificates.multiplicity]
    ring
  · by_cases hn : 128 < n <;> simp [show f q = n from rfl, hp, hn, Certificates.multiplicity]
    ring

private theorem decode_list {K : Type} [Field K] (a b : Fin 8) (xs : List (Fin 70)) (r : Fin 70) :
    slotVal (fun q => (Certificates.multiplicity q xs : K)) (tableSlot b a r) =
      (columnEntry (decodeAction xs (fun q => actionCode (index8 (a,b)) q)) r : K) := by
  induction xs with
  | nil =>
    cases h : tableSlot b a r with
    | none => simp [slotVal, columnEntry, decodeAction, Certificates.multiplicity]
    | some p => simp [slotVal, columnEntry, decodeAction, Certificates.multiplicity]
  | cons q xs ih =>
    rw [decode_cons a b q r xs, Int.cast_add, ← ih]
    simp only [weight, table_iff a b q r]
    rcases h : tableSlot b a r with _ | ⟨j,s⟩
    · simp [slotVal]
    · cases s <;> simp [slotVal, Certificates.multiplicity, eq_comm (a := j), add_comm]

/-- Check the two halves separately to keep the reduction of the subset table small. -/
private theorem check_columns (P : Fin 64 → Prop)
    (l : ∀ j : Fin 32, P (Fin.castAdd 32 j)) (r : ∀ j : Fin 32, P (Fin.natAdd 32 j)) :
    ∀ j : Fin 64, P j := @Fin.addCases 32 32 P l r

private theorem matrix_column (K : Type) [Field K] (i : Fin 94) (a b : Fin 8) :
    infinitesimal (-basisDir K a b) (rep K i) =
      ((z412Sl8ActionMatrix i).map (Int.cast : ℤ → K)).col (index8 (a,b)) := by
  funext r
  rw [infinitesimal_basis]
  unfold z412Sl8ActionMatrix
  rw [code_matrix]
  · exact decode_list a b _ r
  · apply check_columns <;> decide +kernel

/-! ## The change of tangent coordinates -/

section Tangent

variable {K : Type} [Field K]

private def lastIndex : Fin 64 := index8 (7,7)
private def dir (K : Type) [Field K] (s : Fin 64) :=
  basisDir K (index8.symm s).1 (index8.symm s).2

private theorem dir_trace (K : Type) [Field K] (s : Fin 64) : (dir K s).trace = 0 := by
  unfold dir basisDir
  split
  · rename_i h
    rw [h, trace_sub, trace_single_eq_same, trace_single_eq_same, sub_self]
  · exact trace_single_eq_of_ne _ _ _ (by assumption)

private theorem dir_last (K : Type) [Field K] : dir K lastIndex = 0 := by
  simp [dir,lastIndex,basisDir]

private theorem dir_entry (K : Type) [Field K] (s j : Fin 64) (hj : j ≠ lastIndex) :
    vec (dir K s) j = if s = j then 1 else 0 := by
  have he : ∀ u v : Fin 64, ((index8.symm u).1 = (index8.symm v).1 ∧
      (index8.symm u).2 = (index8.symm v).2) ↔ u = v :=
    fun u v => Prod.ext_iff.symm.trans index8.symm.injective.eq_iff
  have hn : ¬(7 = (index8.symm j).1 ∧ 7 = (index8.symm j).2) := by
    intro h
    apply hj
    apply index8.symm.injective
    rw [lastIndex, Equiv.symm_apply_apply]
    exact Prod.ext h.1.symm h.2.symm
  unfold vec dir basisDir
  split <;> simp only [Matrix.sub_apply, Matrix.single_apply, he, ite_eq_right hn, sub_zero]

private def tangentDir (T : Mat8 K) (s : Fin 64) : Mat8 K :=
  if s = lastIndex then Matrix.single 7 7 1 * T else T * dir K s

private def tangent (T : Mat8 K) : Matrix (Fin 64) (Fin 64) K :=
  .of fun t s => vec (tangentDir T s) t

private theorem tangent_unit (T : Mat8 K) (ht : T.det ≠ 0) : IsUnit (tangent T) := by
  have hu := isUnit_iff_ne_zero.mpr ht
  have htrace (s : Fin 64) :
      (T⁻¹ * tangentDir T s).trace = if s = lastIndex then 1 else 0 := by
    unfold tangentDir
    split
    · rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv T hu,
        Matrix.one_mul, trace_single_eq_same]
    · rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul T hu, Matrix.one_mul, dir_trace]
  rw [← linearIndependent_col_iff_isUnit, Fintype.linearIndependent_iff]
  intro v hv
  have hs : ∑ s, v s • tangentDir T s = 0 := by
    ext a b
    have he := congrFun hv (index8 (a,b))
    simpa [tangent, vec, Matrix.col, Function.swap, Finset.sum_apply, Matrix.sum_apply] using he
  have hz : ∑ s, v s • (T⁻¹ * tangentDir T s) = 0 := by
    rw [← Matrix.mul_zero T⁻¹, ← hs, Matrix.mul_sum]
    simp only [Matrix.mul_smul]
  have hl : v lastIndex = 0 := by
    have he := congrArg Matrix.trace hz
    simpa [trace_sum, trace_smul, htrace, smul_ite] using he
  have he (s : Fin 64) : v s • (T⁻¹ * tangentDir T s) = v s • dir K s := by
    unfold tangentDir
    split
    · subst s
      rw [hl, zero_smul, zero_smul]
    · rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul T hu, Matrix.one_mul]
  simp_rw [he] at hz
  intro j
  by_cases hj : j = lastIndex
  · exact hj.symm ▸ hl
  have h := congrArg (fun M : Mat8 K => vec M j) hz
  have hentry (s : Fin 64) : dir K s (index8.symm j).1 (index8.symm j).2 =
      if s = j then 1 else 0 := dir_entry K s j hj
  simpa [vec, Matrix.sum_apply, hentry, smul_ite] using h

private theorem chart_direction {F : Type} [Field F] [Algebra F K] (D : Derivation F K K)
    (T : Mat8 K) (ht : T.det ≠ 0) (s : Fin 64) (hd : T.map D = tangentDir T s) :
    (chart T).map D = chart T * dir K s := by
  unfold tangentDir at hd
  by_cases hs : s = lastIndex
  · subst s
    rw [ite_eq_left rfl] at hd
    have he := det_vertical D T _ hd
    rw [trace_single_eq_same, one_mul] at he
    rw [dir_last, Matrix.mul_zero]
    ext a b
    have ha := congrFun (congrFun hd a) b
    rw [Matrix.map_apply] at ha
    rw [Matrix.map_apply, chart, scaleLast, diagonal_mul]
    by_cases h : a = 7
    · subst a
      rw [single_mul_apply_same, one_mul] at ha
      rw [ite_eq_left rfl, D.leibniz, ha, D.leibniz_inv, he, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, Matrix.zero_apply]
      field_simp
      ring
    · rw [single_mul_apply_of_ne _ _ _ _ _ h] at ha
      rw [ite_eq_right h, one_mul, ha, Matrix.zero_apply]
  · rw [ite_eq_right hs] at hd
    have he := det_direction D T _ hd
    rw [dir_trace, mul_zero] at he
    rw [chart, Matrix.mul_assoc]
    ext a b
    have ha := congrFun (congrFun hd a) b
    rw [Matrix.map_apply] at ha
    rw [Matrix.map_apply, scaleLast, diagonal_mul, diagonal_mul, D.leibniz, ha]
    split <;> simp [D.leibniz_inv, he]

private def pullLin (g : Mat8 K) : (Fin 70 → K) →ₗ[K] (Fin 70 → K) where
  toFun := pull4 g
  map_add' x y := by
    have he : wedgeMatrix48 (x+y) = wedgeMatrix48 x + wedgeMatrix48 y := (wedgeLinK K).map_add _ _
    funext q
    simp only [pull4, he, Matrix.add_mul, Matrix.add_apply, mul_add, Pi.add_apply]
  map_smul' a x := by
    have he : wedgeMatrix48 (a • x) = a • wedgeMatrix48 x := (wedgeLinK K).map_smul _ _
    funext q
    simp only [pull4, he, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem pull_unit [CharZero K] (g : Mat8 K) (hg : g.det = 1) :
    IsUnit (pullLin g⁻¹).toMatrix' := by
  rw [← mulVec_injective_iff_isUnit]
  intro x y h
  rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at h
  have he (z : Fin 70 → K) : pull4 g (pullLin g⁻¹ z) = z := by
    change pull4 g (pull4 g⁻¹ z) = _
    rw [← pull4_mul (twoUnit K), Matrix.nonsing_inv_mul _ (hg ▸ isUnit_one)]
    apply wedge_injective K
    rw [wedge_pull4K (twoUnit K), wedge2_oneK, transpose_one, Matrix.one_mul, Matrix.mul_one]
  exact (he x).symm.trans ((congrArg (pull4 g) h).trans (he y))

private theorem dir_column (K : Type) [Field K] (i : Fin 94) (s : Fin 64) :
    infinitesimal (-dir K s) (rep K i) =
      ((z412Sl8ActionMatrix i).map (Int.cast : ℤ → K)).col s := by
  obtain ⟨⟨a,b⟩,rfl⟩ := index8.surjective s
  rw [dir, Equiv.symm_apply_apply]
  exact matrix_column K i a b

private theorem factor_jacobian [CharZero K] [Algebra ℂ K] (z : Fin 64 → K)
    (D : Fin 64 → Derivation ℂ K K)
    (hd : ∀ s t, D s (z t) = if s = t then 1 else 0)
    (ht : (mat z).det ≠ 0) (i : Fin 94) :
    jacobian D (orbitMap i (mat z)) * tangent (mat z) =
      (pullLin (chart (mat z))⁻¹).toMatrix' * (z412Sl8ActionMatrix i).map (Int.cast : ℤ → K) := by
  let T := mat z
  ext r s
  let v := (tangent T).col s
  let d := along D v
  have hv : T.map d = tangentDir T s := by
    ext a b
    change along D v (z (index8 (a,b))) = _
    simp [along_apply, hd, v, tangent, Matrix.col, Function.swap, vec]
  have h := action_derivative d (chart T) (dir K s) (chart_det T ht)
    (chart_direction d T ht s hv) i
  rw [dir_column] at h
  have ha : (jacobian D (orbitMap i T) * tangent T) r s = d (orbitMap i T r) := by
    rw [Matrix.mul_apply, show d = along D v from rfl, along_apply]
    rfl
  rw [ha]
  change (d ∘ pull4 (chart T)⁻¹ (rep K i)) r =
    ((pullLin (chart T)⁻¹).toMatrix' *ᵥ ((z412Sl8ActionMatrix i).map (Int.cast : ℤ → K)).col s) r
  rw [h, LinearMap.toMatrix'_mulVec]
  rfl

end Tangent

theorem sl8Orbit_krullDim (i : Fin 94) :
    krullDim (sl8Orbit i) =
      ((z412Sl8ActionMatrix i).map (Int.cast : ℤ → ℂ)).rank := by
  let K := FractionRing Base
  let e := Algebra.algHom ℂ Base K
  let z : Fin 64 → K := fun t => e (X t)
  obtain ⟨D,hd⟩ := exists_coordinate_derivations (F := ℂ) (K := K) (σ := Fin 64)
  have hi : Function.Injective e := IsFractionRing.injective Base K
  have ht : (mat z).det ≠ 0 := by
    have he : (mat z).det = e discr := (e.map_det generic).symm
    exact he.trans_ne ((map_ne_zero_iff e hi).mpr discr_ne)
  have hdim : krullDim (sl8Orbit i) = (jacobian D (orbitMap i (mat z))).rank := by
    apply Nat.cast_injective (R := Cardinal.{0})
    rw [rational_jacobian_rank D hd]
    exact dim_of_ker _ _ (orbit_ker e hi i)
  have he : ((z412Sl8ActionMatrix i).map (Int.cast : ℤ → ℂ)).map (algebraMap ℂ K) =
      (z412Sl8ActionMatrix i).map (Int.cast : ℤ → K) := by ext a b; simp
  rw [hdim, ← rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp (tangent_unit _ ht)),
    factor_jacobian z D hd ht i, rank_mul_eq_right_of_isUnit_det _ _
      ((isUnit_iff_isUnit_det _).mp (pull_unit _ (chart_det _ ht))), ← he, rank_map_field]


end
end FormalChemResearch.CoupledCluster.Exterior.Orbit
