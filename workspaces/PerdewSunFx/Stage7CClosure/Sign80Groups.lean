import Stage7CClosure.Sign80Term
import Stage7CClosure.Sign80Row
import Stage7CClosure.Sign80Value

noncomputable section
namespace Stage7C.Sign80.Packed
open Phase
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

theorem terms_eq {xs ys : List Term} (h : termsEq xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [termsEq]
  | cons x xs ih =>
    cases ys with
    | nil => simp [termsEq] at h
    | cons y ys =>
      cases x; cases y
      simp only [termsEq,Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,he⟩ := h
      rw [ih he]

theorem extras_eq {xs ys : List Extra} (h : extraEq xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [extraEq]
  | cons x xs ih =>
    cases ys with
    | nil => simp [extraEq] at h
    | cons y ys =>
      obtain ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩⟩ := x
      obtain ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩⟩ := y
      simp only [extraEq,Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,he⟩ := h
      rw [ih he]

theorem verified_eq {r : Frame80} {w : Row} (h : verified r w = true) :
    w = build r ∧ (screen r).all fits = true ∧ ∀ i : Fin 8, (electric r i).all fits = true := by
  obtain ⟨hs,hg⟩ := Bool.and_eq_true_iff.mp h
  simp only [screenOK,groupOK,Bool.and_eq_true,beq_iff_eq] at hs
  have hh (i : Fin 8) := each_lt hg i.isLt
  simp only [rowOK,groupOK,Bool.and_eq_true] at hh
  obtain ⟨⟨⟨⟨hl,hu⟩,he⟩,hy⟩,hx⟩ := hs
  have ht : r.t = w.t := by
    generalize r.t = a, w.t = b at *
    cases a; cases b; simp_all only
  have eq : w.g = List.ofFn (fun i : Fin 8 => (electric r i).map pack) := by
    apply List.ext_getElem
    · simpa using he
    intro i hi hi'
    have hv := terms_eq (hh ⟨i,by omega⟩).2
    simpa only [List.getElem?_eq_getElem hi,Option.getD_some,List.getElem_ofFn] using hv.symm
  refine ⟨?_,hy.1,fun i => (hh i).1⟩
  rw [build,ht,← eq,terms_eq hy.2,extras_eq hx]

theorem append_eq (c d : ℕ) (xs ys : List Term) :
    applyAll (xs++ys) c d = plus (applyAll xs c d) (applyAll ys c d) := by
  induction xs with
  | nil => simp [applyAll,plus]
  | cons x xs ih =>
    change plus (evaluate x c d) (applyAll (xs++ys) c d) =
      plus (plus (evaluate x c d) (applyAll xs c d)) _
    rw [ih]
    have h (a b c : ℕ) : Nat.add a (Nat.add b c) = Nat.add (Nat.add a b) c := (Nat.add_assoc _ _ _).symm
    simp only [plus,h]

theorem groups {c d n : ℕ} {f : Fin n → List Term} {v : Fin n → ℝ}
    (h : ∀ i, Includes (applyAll (f i) c d) (v i)) :
    Includes (applyAll (List.ofFn f).flatten c d) (∑ i, v i) := by
  induction n with
  | zero => simp [applyAll,Includes,amount]
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,append_eq,Fin.sum_univ_succ]
    exact (h 0).plus (ih (f := fun i => f i.succ) (v := fun i => v i.succ) (fun i => h i.succ))

theorem terms {c d n : ℕ} {f : Fin n → Gaussian} {v : Fin n → ℝ}
    (h : ∀ i, Includes (evaluate (pack (f i)) c d) (v i)) :
    Includes (applyAll ((List.ofFn f).map pack) c d) (∑ i, v i) := by
  induction n with
  | zero => simp [applyAll,Includes,amount]
  | succ n ih =>
    rw [List.ofFn_succ,List.map_cons,Fin.sum_univ_succ]
    exact (h 0).plus (ih (f := fun i => f i.succ) (v := fun i => v i.succ) (fun i => h i.succ))

theorem constants {p y u : ℝ} {r z U : Box} (hr : Holds r p) (hp : 0 ≤ p) (hz : Holds z y)
    (hu : Holds U u) (hu' : 0 ≤ u) (hd : U.hi.toNat ≤ 2^102) (h : fits (single r z) = true) :
    Includes (evaluate (pack (single r z)) U.lo.toNat U.hi.toNat) (y*Real.exp (-(p*u))) := by
  obtain ⟨hl,hh⟩ := endpoints hu hu'
  have hc : ∀ k < (single r z).degree, Holds ((single r z).coeff k) y := by
    intro k hk
    change k < 1 at hk
    rw [show k = 0 by omega]
    exact hz
  have hv := enclosed (f := fun _ => y) h (by exact Nat.le_of_lt (show 1 < 13 by decide)) hc hr hp hl hh hd
  change Includes (evaluate (pack (single r z)) U.lo.toNat U.hi.toNat)
    ((∑ i : Fin 1, y*(p*u)^i.val)*Real.exp (-(p*u))) at hv
  rw [Fin.sum_univ_one,Fin.val_zero,pow_zero,mul_one] at hv
  exact hv

end Stage7C.Sign80.Packed
