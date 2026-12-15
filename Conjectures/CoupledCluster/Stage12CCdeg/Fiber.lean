import Conjectures.CoupledCluster.Stage10Closure.Prerequisites.CCGlobalCIAndExcess
import Conjectures.CoupledCluster.Stage10Closure.Prerequisites.CCInfiniteFamiliesAndPfaffian

/-! The original CCZ511SupportAndP3 lives outside the root Lake library.
Port its exterior-coordinate calculation to the Stage 10 prerequisites. -/

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

open W4_CoupledCluster.CCResolventDegree W4_CoupledCluster.CCGlobalCIAndExcess
open W4_CoupledCluster.CCInfiniteFamiliesAndPfaffian

namespace W4_CoupledCluster.Stage12CCdeg

variable {R : Type*} [CommRing R]

/- Replay the subset enumeration in the fibre definition. Separating the two
signs lets the kernel check only 16 + 225 incidence coefficients. -/
private def subsets : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (subsets k xs).map (x :: ·) ++ subsets (k + 1) xs
private def basis (n k : ℕ) := (subsets k (List.range n)).toArray
private def inversions (xs : List ℕ) : ℕ :=
  match xs with
  | [] => 0
  | x :: ys => ys.countP (· < x) + inversions ys
private def permSign (xs : List ℕ) : ℤ := (-1) ^ inversions xs
private def remaining (n : ℕ) (xs : List ℕ) := (List.range n).filter (fun i => !xs.contains i)
private def vp (u : Fin 15) := (basis 6 2)[u.val]!
private def hSign (a b : Fin 4) :=
  if a = b then (0 : ℤ) else permSign (remaining 4 [a.val,b.val] ++ [a.val,b.val])
private def hNum (a b : Fin 4) :=
  (basis 4 2).toList.idxOf (remaining 4 [a.val,b.val])
def vNum (u v : Fin 15) :=
  (basis 6 2).toList.idxOf (remaining 6 (vp u ++ vp v))
def vSign (u v : Fin 15) : ℤ :=
  if (vp u).any (fun k => (vp v).contains k) then 0
  else permSign (remaining 6 (vp u ++ vp v) ++ vp u ++ vp v)

private def fiber (x : Fin 90 → R) (a b : Fin 4) (u v : Fin 15) :=
  (hSign a b * vSign u v) • x (Fin.ofNat 90 (15 * hNum a b + vNum u v))

private theorem fiber_eq (x : Fin 90 → R) (i j : Fin 60) :
    z511FiberMatrix x i j = fiber x (i.divNat (n := 15) (m := 4))
      (j.divNat (n := 15) (m := 4)) (i.modNat (m := 4) (n := 15))
      (j.modNat (m := 4) (n := 15)) := by
  classical
  let a := i.divNat (m := 4) (n := 15)
  let b := j.divNat (m := 4) (n := 15)
  let u := i.modNat (m := 4) (n := 15)
  let v := j.modNat (m := 4) (n := 15)
  change (if a.val = b.val ∨ ¬ List.Disjoint (vp u) (vp v) then 0 else _) = fiber x a b u v
  have hd : (vp u).any (fun k => (vp v).contains k) = true ↔
      ¬ List.Disjoint (vp u) (vp v) := by simp [List.disjoint_left]
  simp only [fiber, hSign, vSign, hd, Fin.val_inj, Nat.mul_comm 15 (hNum a b)]
  by_cases he : a = b
  · simp [he]
  by_cases hn : List.Disjoint (vp u) (vp v)
  · rw [ite_eq_right (by tauto), ite_eq_right he, ite_eq_right (not_not.mpr hn)]
    congr 2
    · rw [show i.val / 15 = a.val from rfl, show j.val / 15 = b.val from rfl]
      clear he
      clear_value a b
      revert a b
      decide +kernel
    · rw [show i.val % 15 = u.val from rfl, show j.val % 15 = v.val from rfl]
      clear hn hd
      clear_value u v
      revert u v
      decide +kernel
  · simp [hn]
private def fourSet {n : ℕ} (e : Fin 4 ↪o Fin n) : Quad4 n :=
  ⟨Finset.univ.map e.toEmbedding, by simp⟩

private def fourOrder {n : ℕ} (q : Quad4 n) := q.val.orderEmbOfFin q.property

private theorem fourOrder_fourSet {n : ℕ} (e : Fin 4 ↪o Fin n) :
    fourOrder (fourSet e) = e :=
  (Finset.orderEmbOfFin_unique' _ (fun i => Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)).symm

private def sum18 {R : Type*} [AddCommGroup R] (f : Fin 3 → Fin 3 → Bool → R) : R :=
  let s := fun i j => f i j false + f i j true
  (s 0 0 + -s 0 1 + s 0 2) + (-s 1 0 + s 1 1 + -s 1 2) + (s 2 0 + -s 2 1 + s 2 2)

private theorem transfer18 {R S : Type*} [AddCommGroup R] [AddCommGroup S] (φ : R →+ S)
    (f : Fin 3 → Fin 3 → Bool → R) : φ (sum18 f) = sum18 (fun i j b => φ (f i j b)) := by
  simp only [sum18, map_add, map_neg]

private def factors {d : ℕ} (H : Fin 4 ↪o Fin d) (V : Fin 4 ↪o Fin 6)
    {R : Type*} (f : DoubleExc d 6 → DoubleExc d 6 → R)
    (i j : Fin 3) (b : Bool) : R :=
  let u := quadFactors H V i j b
  f u.1 u.2

private theorem decomposition {d : ℕ} (R : Type*) [CommRing R]
    (H : Fin 4 ↪o Fin d) (V : Fin 4 ↪o Fin 6) :
    ccdQuad R d 6 (fourSet H, fourSet V) =
    sum18 (factors H V (fun a b => MvPolynomial.X a * MvPolynomial.X b)) := by
  rw [ccdQuad_eq_quadSum]
  change sum18 (factors (fourOrder (fourSet H)) (fourOrder (fourSet V))
    (fun a b => (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial _ R))) = _
  rw [fourOrder_fourSet, fourOrder_fourSet]

private def fourVirtual : Fin 15 → (Fin 4 ↪o Fin 6) :=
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

private def holeId := (RelEmbedding.refl _ : Fin 4 ↪o Fin 4)

def z410Label (j : Fin 15) : QuadExc 4 6 := (fourSet holeId, fourSet (fourVirtual j))

theorem allLabels : Function.Surjective z410Label := by
  apply ((Fintype.bijective_iff_injective_and_card _).mpr _).2
  refine ⟨fun i j e => ?_, by rw [card_quadExc, Fintype.card_fin]; decide⟩
  have h : ∀ i j, fourSet (fourVirtual i) = fourSet (fourVirtual j) → i = j := by decide +kernel
  exact h _ _ (congrArg Prod.snd e)

def pairAt (r : Fin 15) (k : Fin 6) : Fin 15 :=
  let a := Fin.ofNat 3 (if k.val < 3 then k.val else 5-k.val)
  Fin.ofNat 15 (excIndex (quadFactors holeId (fourVirtual r) 0 a (k.val ≥ 3)).1)

def coord (x : Fin 90 → R) (v : Fin 15) (h : Fin 6) :=
  x (Fin.ofNat 90 (15*h.val + v.val))

def z410Amplitude (x : Fin 90 → R) (e : DoubleExc 4 6) : R :=
  x (Fin.ofNat 90 (excIndex e))

def skew (w : Fin 6 → R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, -w 0, -w 1, -w 2;
     w 0, 0, -w 3, -w 4;
     w 1, w 3, 0, -w 5;
     w 2, w 4, w 5, 0]

def dualSkew (w : Fin 6 → R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, w 5, -w 4, w 3;
    -w 5, 0, w 2, -w 1;
     w 4, -w 2, 0, w 0;
    -w 3, w 1, -w 0, 0]

def crossPf (u v : Fin 6 → R) : R :=
  u 0 * v 5 + v 0 * u 5 - (u 1 * v 4 + v 1 * u 4) + (u 2 * v 3 + v 2 * u 3)

private def productAt (u v : Fin 6 → R) (a c : Fin 4) :=
  ∑ b, dualSkew u a b * skew v b c

private theorem complementary (u v : Fin 6 → R) (a c : Fin 4) :
    productAt u v a c + productAt v u a c = if a = c then crossPf u v else 0 := by
  fin_cases a <;> fin_cases c <;>
    simp [productAt, Fin.sum_univ_four, dualSkew, skew, crossPf] <;> ring

def localCoords (x : Fin 90 → R) (r : Fin 15) (k : Fin 6) :=
  coord x (pairAt r k)

def z410Quadric (x : Fin 90 → R) (r : Fin 15) :=
  let y := localCoords x r
  crossPf (y 0) (y 5) - crossPf (y 1) (y 4) + crossPf (y 2) (y 3)

private def lcIndex (r : Fin 15) (v h : Fin 6) := Fin.ofNat 90 (15*h.val + (pairAt r v).val)
private def bisection (a : Fin 3) := a.castLE (show 3 ≤ 6 by decide)

private theorem local_indices : ∀ (r : Fin 15) (a b : Fin 3) (d : Bool),
    let e := quadFactors holeId (fourVirtual r) a b d
    let k := if d then Fin.rev (bisection b) else bisection b
    Fin.ofNat 90 (excIndex e.1) = lcIndex r k (bisection a) ∧
      Fin.ofNat 90 (excIndex e.2) = lcIndex r (Fin.rev k) (Fin.rev (bisection a)) := by
  decide +kernel

private theorem expansion (x : Fin 90 → R) (r : Fin 15) :
    sum18 (factors holeId (fourVirtual r) (fun a b => z410Amplitude x a * z410Amplitude x b)) =
      z410Quadric x r := by
  let y := localCoords x r
  have e : factors holeId (fourVirtual r) (fun a b => z410Amplitude x a * z410Amplitude x b) =
      fun a b d =>
        let k := if d then Fin.rev (bisection b) else bisection b
        y k (bisection a) * y (Fin.rev k) (Fin.rev (bisection a)) := by
    funext a b d
    simp only [factors, z410Amplitude]
    rw [(local_indices r a b d).1, (local_indices r a b d).2]
    rfl
  rw [e]
  change (y 0 0 * y 5 5 + y 5 0 * y 0 5 + -(y 1 0 * y 4 5 + y 4 0 * y 1 5) +
          (y 2 0 * y 3 5 + y 3 0 * y 2 5)) +
      (-(y 0 1 * y 5 4 + y 5 1 * y 0 4) + (y 1 1 * y 4 4 + y 4 1 * y 1 4) +
          -(y 2 1 * y 3 4 + y 3 1 * y 2 4)) +
      (y 0 2 * y 5 3 + y 5 2 * y 0 3 + -(y 1 2 * y 4 3 + y 4 2 * y 1 3) +
          (y 2 2 * y 3 3 + y 3 2 * y 2 3)) =
      crossPf (y 0) (y 5) - crossPf (y 1) (y 4) + crossPf (y 2) (y 3)
  unfold crossPf
  ring

theorem z410Quadric_eq_ccdQuad (x : Fin 90 → R) (r : Fin 15) :
    z410Quadric x r = MvPolynomial.eval (z410Amplitude x) (ccdQuad R 4 6 (z410Label r)) := by
  rw [← expansion, z410Label, decomposition]
  let ev := MvPolynomial.eval (z410Amplitude x)
  change _ = ev.toAddMonoidHom _
  rw [transfer18]
  simp [ev, factors]
  rfl

def z511CanonicalK (x : Fin 90 → R) : Matrix (Fin 60) (Fin 4) R :=
  .of fun i => skew (coord x (i.modNat (m := 4) (n := 15))) (i.divNat (m := 4) (n := 15))

private def rowEquiv : Fin 4 × Fin 15 ≃ Fin 60 := finProdFinEquiv

private def epsilon (u : Fin 15) := permSign (remaining 6 (vp u) ++ vp u)

private theorem vIncidence :
    (∀ u k, vNum u (pairAt (Fin.rev u) k) = (pairAt (Fin.rev u) (Fin.rev k)).val ∧
      vSign u (pairAt (Fin.rev u) k) = epsilon u * (![1,-1,1,1,-1,1] k : ℤ)) ∧
    (∀ (u : Fin 15) k l, pairAt u k = pairAt u l → k = l) ∧
    (∀ u v, vSign u v ≠ 0 → ∃ k, pairAt (Fin.rev u) k = v) ∧
    (∀ u, epsilon u = 1 ∨ epsilon u = -1) := by
  decide +kernel

private theorem dual_apply (w : Fin 6 → R) (a b : Fin 4) :
    dualSkew w a b = hSign a b • w (Fin.ofNat 6 (hNum a b)) := by
  let hs : Matrix (Fin 4) (Fin 4) ℤ := !![0,1,-1,1; -1,0,1,-1; 1,-1,0,1; -1,1,-1,0]
  let hi : Matrix (Fin 4) (Fin 4) ℕ := !![6,5,4,3; 5,6,2,1; 4,2,6,0; 3,1,0,6]
  have e : ∀ (i j : Fin 4), hSign i j = hs i j ∧ hNum i j = hi i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> exact ⟨rfl,rfl⟩
  rw [(e a b).1, (e a b).2]
  fin_cases a <;> fin_cases b <;> simp [dualSkew, hs, hi, Fin.ofNat]

private theorem hEntry (x : Fin 90 → R) (a b : Fin 4) (v : Fin 15) :
    hSign a b • x (Fin.ofNat 90 (15 * hNum a b + v.val)) = dualSkew (coord x v) a b := by
  rw [dual_apply]
  have h : ∀ i j, hSign i j = 0 ∨ hNum i j < 6 := by decide +kernel
  rcases h a b with h|h
  · simp [h]
  · simp only [coord, Fin.ofNat, Nat.mod_eq_of_lt h]

private theorem fiber_row (x : Fin 90 → R) (a b : Fin 4) (u v : Fin 15) :
    z511FiberMatrix x (rowEquiv (a,u)) (rowEquiv (b,v)) = fiber x a b u v := by
  rw [fiber_eq]
  change fiber x (rowEquiv.symm (rowEquiv (a,u))).1 (rowEquiv.symm (rowEquiv (b,v))).1
    (rowEquiv.symm (rowEquiv (a,u))).2 (rowEquiv.symm (rowEquiv (b,v))).2 = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private theorem BK_local (x : Fin 90 → R) (a : Fin 4) (u : Fin 15) (c : Fin 4) :
    (z511FiberMatrix x * z511CanonicalK x) (rowEquiv (a,u)) c =
      epsilon u • (if a = c then z410Quadric x (Fin.rev u) else 0) := by
  let y := localCoords x (Fin.rev u)
  let f := fun v : Fin 15 => ∑ b, fiber x a b u v * skew (coord x v) b c
  have h (b : Fin 4) (v : Fin 15) :
      z511CanonicalK x (rowEquiv (b,v)) c = skew (coord x v) b c := by
    change skew (coord x (rowEquiv.symm (rowEquiv (b,v))).2)
      (rowEquiv.symm (rowEquiv (b,v))).1 c = _
    rw [Equiv.symm_apply_apply]
  have hsum : (z511FiberMatrix x * z511CanonicalK x) (rowEquiv (a,u)) c =
      ∑ v, f v := by
    rw [Matrix.mul_apply, ← Equiv.sum_comp rowEquiv, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [fiber_row, h, f]
  let p := pairAt (Fin.rev u)
  have hsub : ∑ v, f v = ∑ k : Fin 6, f (p k) := by
    rw [← Finset.sum_image (f := f) (fun k _ l _ e => vIncidence.2.1 (Fin.rev u) k l e)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hn
    have hz : vSign u v = 0 := by
      by_contra ne
      obtain ⟨k,hk⟩ := vIncidence.2.2.1 _ _ ne
      exact hn (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)
    simp [f, fiber, hz]
  have hf (k : Fin 6) : f (p k) =
      epsilon u • ((![1,-1,1,1,-1,1] k : ℤ) • productAt (y (Fin.rev k)) (y k) a c) := by
    unfold f productAt
    rw [Finset.smul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro b _
    simp only [p, fiber, (vIncidence.1 u k).1, (vIncidence.1 u k).2]
    rw [mul_comm (hSign a b), mul_smul, hEntry, mul_smul, smul_mul_assoc, smul_mul_assoc]
    rfl
  rw [hsum, hsub]
  simp_rw [hf]
  rw [← Finset.smul_sum]
  apply congrArg (epsilon u • ·)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_four]
  change (1 : ℤ) • productAt (y 5) (y 0) a c +
    ((-1 : ℤ) • productAt (y 4) (y 1) a c +
    ((1 : ℤ) • productAt (y 3) (y 2) a c + (1 : ℤ) • productAt (y 2) (y 3) a c +
    (-1 : ℤ) • productAt (y 1) (y 4) a c + (1 : ℤ) • productAt (y 0) (y 5) a c)) =
    if a = c then crossPf (y 0) (y 5) - crossPf (y 1) (y 4) + crossPf (y 2) (y 3) else 0
  simp only [one_smul, neg_smul]
  calc
    _ = (productAt (y 0) (y 5) a c + productAt (y 5) (y 0) a c) -
        (productAt (y 1) (y 4) a c + productAt (y 4) (y 1) a c) +
        (productAt (y 2) (y 3) a c + productAt (y 3) (y 2) a c) := by abel
    _ = _ := by rw [complementary, complementary, complementary]; split <;> simp

theorem z511_BK_entry (x : Fin 90 → R) (a : Fin 4) (u : Fin 15) (c : Fin 4) :
    (z511FiberMatrix x * z511CanonicalK x) (finProdFinEquiv (a,u)) c =
      if a = c then (if epsilon u = 1 then z410Quadric x (Fin.rev u)
        else -z410Quadric x (Fin.rev u)) else 0 := by
  rw [← show rowEquiv = finProdFinEquiv from rfl, BK_local]
  rcases vIncidence.2.2.2 u with e | e <;> by_cases h : a = c <;> simp [e,h]

theorem z511_BK_eq_zero (x : Fin 90 → R) (h : ∀ j, z410Quadric x j = 0) :
    z511FiberMatrix x * z511CanonicalK x = 0 := by
  ext i c
  obtain ⟨⟨a,u⟩,rfl⟩ := rowEquiv.surjective i
  rw [BK_local]
  simp [h]

theorem block_entry (x : Fin 90 → R) (a b : Fin 4) (u v : Fin 15) :
    z511FiberMatrix x (finProdFinEquiv (a,u)) (finProdFinEquiv (b,v)) =
      vSign u v • dualSkew (coord x (Fin.ofNat 15 (vNum u v))) a b := by
  rw [← show rowEquiv = finProdFinEquiv from rfl, fiber_row, fiber, mul_comm, mul_smul, ← hEntry]
  have hv : ∀ i j, vSign i j = 0 ∨ vNum i j < 15 := by decide +kernel
  rcases hv u v with h|h
  · simp [h]
  · simp only [Fin.ofNat, Nat.mod_eq_of_lt h]

end W4_CoupledCluster.Stage12CCdeg
