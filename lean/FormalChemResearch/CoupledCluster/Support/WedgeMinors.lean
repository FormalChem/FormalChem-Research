module

public import FormalChemResearch.CoupledCluster.Support.WedgeCoordinates

@[expose] public section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open Matrix

namespace FormalChemResearch.CoupledCluster.Trivectors.Coords

noncomputable section

variable {K : Type*} [Field K] (a : Coords K)

/-- After choosing an active contraction as the third one, split a
symplectic pair 01 from its radical complement in the four-plane. -/
def Pivot : Prop :=
  a.b 2 = Two.mk 1 0 0 0 0 (a.b 2).u ∧ (a.b 0).p = 0 ∧ (a.b 1).p = 0

def simple (K : Type*) [Field K] : Coords K :=
  Coords.mk (fun _ => Two.mk 0 0 0 0 0 0) 0

def five (K : Type*) [Field K] : Coords K :=
  Coords.mk ![Two.mk 0 0 0 0 0 0, Two.mk 0 0 0 0 0 0, Two.mk 1 0 0 0 0 0] 0

theorem tail_nonzero (l : Fin 4) (hl : a.d l ≠ 0) : 6 ≤ a.supportDim := by
  let f := l.succAbove
  let g : Fin 3 → Mixed ⊕ Fin 4 × Fin 4 := fun i => Sum.inr (f i, l)
  have he : a.tailMatrix.submatrix f g = a.d l • (1 : Matrix (Fin 3) (Fin 3) K) := by
    ext i j
    simp [tailMatrix, g, f, Fin.succAbove_ne]
    erw [Matrix.one_apply]
    split <;> simp
  have h : (a.tailMatrix.submatrix f g).det ≠ 0 := by
    rw [he, det_smul]
    simp [hl]
  have hb := minor_bound h
  rw [Fintype.card_fin] at hb
  unfold supportDim
  omega

theorem support_extra (h : a.Pivot) (i : Fin 3) (k l : Fin 4) (hk : 2 ≤ k.val)
    (he : (a.b i).skew k l ≠ 0) : 6 ≤ a.supportDim := by
  let c : Fin 3 → Mixed ⊕ Fin 4 × Fin 4 :=
    ![.inl (2,1), .inl (2,0), .inl (i,l)]
  have hd : (a.tailMatrix.submatrix ![0,1,k] c).det ≠ 0 := by
    have h0 : (a.b 2).skew 0 1 = 1 := by rw [h.1]; rfl
    have h1 : (a.b 2).skew 1 0 = -1 := by rw [Two.skew_flip, h0]
    have hz : (a.b 2).skew k 1 = 0 ∧ (a.b 2).skew k 0 = 0 := by
      rw [h.1]
      fin_cases k <;> first | contradiction | simp [Two.skew]
    rw [det_fin_three]
    simp [tailMatrix, c, h0, h1, hz.1, hz.2, Two.skew_diag, he]
  have hb := minor_bound hd
  rw [Fintype.card_fin] at hb
  unfold supportDim
  omega

private theorem cross_extra (h : a.Pivot) (i : Fin 3) (hi : i = 0 ∨ i = 1)
    (j : Fin 3) (k l : Fin 4) (hk : k.val < 2) (he : a.cross (i,k) (j,l) ≠ 0) :
    12 ≤ a.psi.rank := by
  let t : Fin 3 := if i = 0 then 1 else 0
  have hc : a.cross (i,2) (t,3) = (if i = 0 then -1 else 1) ∧
      a.cross (i,3) (t,2) = (if i = 0 then 1 else -1) := by
    rcases hi with rfl|rfl <;> simp [t, cross, Two.skew, Two.dual, congrArg Two.p h.1]
  have hz : a.cross (i,k) (t,2) = 0 ∧ a.cross (i,k) (t,3) = 0 := by
    have hq : (a.b 2).q = 0 := congrArg Two.q h.1
    have hr : (a.b 2).r = 0 := congrArg Two.r h.1
    have hs : (a.b 2).s = 0 := congrArg Two.s h.1
    have ht : (a.b 2).t = 0 := congrArg Two.t h.1
    rcases hi with rfl|rfl <;> fin_cases k <;>
      first | contradiction | simp [t, cross, Two.skew, Two.dual, hq, hr, hs, ht]
  apply a.cross_bound i ![2,3,k] ![(t,3),(t,2),(j,l)]
  simp only [det_fin_three, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, hc.1, hc.2, cross_repeat]
  split <;> simp [hz.1, hz.2, he]

private theorem no_extra_of_support (hp : a.Pivot) (h : a.supportDim < 6) (i : Fin 3) :
    (a.b i).q = 0 ∧ (a.b i).r = 0 ∧ (a.b i).s = 0 ∧ (a.b i).t = 0 ∧ (a.b i).u = 0 := by
  have hz (k l : Fin 4) (hk : 2 ≤ k.val) : (a.b i).skew k l = 0 :=
    by_contra fun he => h.not_ge (a.support_extra hp i k l hk he)
  have t := And.intro (hz 2 0 (by decide)) (And.intro (hz 3 0 (by decide))
    (And.intro (hz 2 1 (by decide)) (And.intro (hz 3 1 (by decide)) (hz 2 3 (by decide)))))
  simpa [Two.skew] using t

private theorem no_extra_of_rank (hp : a.Pivot) (h : a.psi.rank < 12) (i : Fin 3) :
    (a.b i).q = 0 ∧ (a.b i).r = 0 ∧ (a.b i).s = 0 ∧ (a.b i).t = 0 ∧ (a.b i).u = 0 := by
  have hz (x : Fin 3) (hx : x = 0 ∨ x = 1) (y : Fin 3) (k l : Fin 4) (hk : k.val < 2) :
      a.cross (x,k) (y,l) = 0 :=
    by_contra fun he => h.not_ge (a.cross_extra hp x hx y k l hk he)
  have ht (x : Fin 3) (hx : x = 0 ∨ x = 1) (y : Fin 3) :=
    And.intro (hz x hx y 1 3 (by decide)) (And.intro (hz x hx y 1 2 (by decide))
      (And.intro (hz x hx y 0 3 (by decide)) (And.intro (hz x hx y 0 2 (by decide))
        (hz x hx y 0 1 (by decide)))))
  fin_cases i
  · simpa [cross, Two.skew, Two.dual] using ht 1 (.inr rfl) 2
  · simpa [cross, Two.skew, Two.dual] using ht 0 (.inl rfl) 2
  · simpa [cross, Two.skew, Two.dual] using ht 0 (.inl rfl) 1

theorem pivot_dichotomy (hp : a.Pivot) :
    a = five K ∨ (6 ≤ a.supportDim ∧ 12 ≤ a.psi.rank) := by
  by_cases h : 6 ≤ a.supportDim ∧ 12 ≤ a.psi.rank
  · exact .inr h
  left
  have hd : a.d = 0 := by
    funext l
    exact by_contra fun hl => h ⟨a.tail_nonzero l hl, a.pure_tail_bound l hl⟩
  have he (i : Fin 3) : (a.b i).q = 0 ∧ (a.b i).r = 0 ∧ (a.b i).s = 0 ∧
      (a.b i).t = 0 ∧ (a.b i).u = 0 := by
    by_cases hs : 6 ≤ a.supportDim
    · exact a.no_extra_of_rank hp (by omega) i
    · exact a.no_extra_of_support hp (by omega) i
  have hp' : (a.b 2).p = 1 := congrArg Two.p hp.1
  have hb : a.b = (five K).b := by
    funext i
    have h0 := he i
    conv => lhs; rw [show a.b i = ⟨(a.b i).p, 0, 0, 0, 0, 0⟩ by
      change Two.mk (a.b i).p (a.b i).q (a.b i).r (a.b i).s (a.b i).t (a.b i).u = _
      rw [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2]]
    fin_cases i <;> simp [five, hp.2.1, hp.2.2, hp']
  exact congrArg₂ Coords.mk hb hd

end

end FormalChemResearch.CoupledCluster.Trivectors.Coords
