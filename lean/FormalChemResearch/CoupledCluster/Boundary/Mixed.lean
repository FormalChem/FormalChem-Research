module

public import FormalChemResearch.CoupledCluster.Boundary.Split

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster.Fibre
open CCSD

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def rowHole (i : Fin 60) : Fin 5 := ⟨i.val / 15, by omega⟩
def rowPair (i : Fin 60) : Fin 15 := ⟨i.val % 15, by omega⟩
def mixed (i : Fin 60) := missing (rowHole i) (rowPair i)
def parity (i : Fin 60) :=
  let p := pairs (rowPair i)
  i.val / 15 + (p.1 + p.2 - 1)

theorem mixedCode : ∀ i j : Fin 60,
    let h := hole (i.val/15) (j.val/15)
    let v := virtual (rowPair i) (rowPair j)
    if e : inside (col 0 j) (mixed i) then
      let b := rest (q:=2) (col 0 j) (mixed i) e rfl
      4 ∉ b.1.val ∧ numH b.1 = h.2 ∧ numV b.2 = v.2 ∧
      (-1:ℤ)^crossings (col 0 j) b = (-1:ℤ)^parity i * (h.1 * v.1)
    else h.1 * v.1 = 0 := by
  have hh : ∀ a b : Fin 4,
      let p := selected 0 b
      let q := (missing a.castSucc 0).1
      let h := hole a.val b.val
      if e : p.val ⊆ q.val then
        let t := CCSD.complement (q:=2) p q e rfl
        4 ∉ t.val ∧ numH t = h.2 ∧ (-1:ℤ)^invCount p.val t.val = (-1:ℤ)^a.val * h.1
      else h.1 = 0 := by decide +kernel
  have hv : ∀ w u : Fin 15,
      let p := particles u
      let q := (missing 0 w).2
      let v := virtual w u
      let s := pairs w
      if e : p.val ⊆ q.val then
        let t := CCSD.complement (q:=2) p q e rfl
        numV t = v.2 ∧ (-1:ℤ)^invCount p.val t.val = (-1:ℤ)^(s.1+s.2-1) * v.1
      else v.1 = 0 := by decide +kernel
  intro i j
  let a : Fin 4 := ⟨i.val/15, by omega⟩
  let b : Fin 4 := ⟨j.val/15, by omega⟩
  specialize hh a b
  specialize hv (rowPair i) (rowPair j)
  dsimp only at hh hv ⊢
  split
  · next e =>
      erw [dite_eq_left e.1] at hh
      erw [dite_eq_left e.2] at hv
      refine ⟨hh.1,hh.2.1,hv.1,?_⟩
      rw [crossings, pow_add, parity]; rw [pow_add]
      exact (congrArg₂ (· * ·) hh.2.2 hv.2).trans (mul_mul_mul_comm _ _ _ _)
  · next e =>
      split at hh
      · next h =>
          erw [dite_eq_right (fun hv => e ⟨h,hv⟩)] at hv
          exact mul_eq_zero_of_right _ hv
      · exact mul_eq_zero_of_left hh _

theorem mixed_term {K : Type*} [CommRing K] (x : Base) (y : Fin 60 → K) (i j : Fin 60) :
    summand (splitD x y) (mixed i) (col 0 j) =
      (-1:K)^parity i * ((z511FiberMatrix x i j : K) * y j) := by
  have hj : splitD x y (col 0 j) = y j := by
    have h : ∀ j, 4 ∈ (col 0 j).1.val ∧ number 0 (col 0 j) = j := by decide +kernel
    rw [splitD, ite_eq_left (h j).1, (h j).2]
  have h := mixedCode i j
  dsimp only at h
  rw [summand, z511FiberMatrix, Matrix.of_apply]
  split
  · next he =>
      rw [dite_eq_left he] at h
      obtain ⟨hn,hh,hv,hs⟩ := h
      have hc := congrArg (Int.castRingHom K) hs
      simp only [Int.coe_castRingHom, Int.cast_pow, Int.cast_mul, Int.cast_neg, Int.cast_one] at hc
      rw [hj, hc, splitD, ite_eq_right hn, hh, hv]
      simp only [Int.cast_mul, rowPair]
      ring
  · next he =>
      rw [dite_eq_right he] at h
      unfold rowPair at h
      dsimp only
      rw [h, zero_mul, Int.cast_zero, zero_mul, mul_zero]

theorem mixed_row {K : Type*} [CommRing K] (x : Base) (y : Fin 60 → K) (i : Fin 60) :
    CCSD.wedge rfl (splitD x y) (splitD x y) (mixed i) =
      2 * ((-1:K)^parity i * (((z511FiberMatrix x).map (Int.castRingHom K)).mulVec y i)) := by
  have hc : ∀ i j, col (rowHole i) j = col 0 j := by
    intro i j
    have h : pivot (rowHole i) = pivot 0 := by revert i; decide +kernel
    simp only [col, selected, h]
  unfold mixed
  rw [half_columns, Matrix.mulVec, dotProduct]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hc]
  exact mixed_term x y i j

end FormalChemResearch.CoupledCluster.Fibre
