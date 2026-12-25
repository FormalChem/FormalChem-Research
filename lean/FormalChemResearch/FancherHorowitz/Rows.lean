module

public import FormalChemResearch.FancherHorowitz.SI1

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph
noncomputable section
variable {N : ℕ} {G : Fin N → Fin N → Prop} {r : Fin N}

@[ext] structure Row (H : Fin N → Fin N → Prop) (root : Fin N) where
  parent : Fin N → Fin N
  legal : Exchange.Allowed H root parent

namespace Row
instance : DecidableEq (Row G r) := fun a b =>
  decidable_of_iff (a.parent = b.parent) ⟨Row.ext,congrArg parent⟩

instance [DecidableRel G] : Fintype (Row G r) :=
  Fintype.ofInjective parent (fun _ _ h => Row.ext h)

theorem root_fixed (T : Row G r) : T.parent r = r := T.legal.1.fixed
theorem valid_edge (T : Row G r) (x : Fin N) (h : x ≠ r) :
    G x (T.parent x) := T.legal.2 x h

def ofSteps (p : Fin N → Fin N) (h : p r = r) (ok : ∀ i, i ≠ r → G i (p i))
    (bound : ∀ i, p^[N] i = r) : Row G r :=
  ⟨p, ⟨h,fun i => ⟨N,bound i⟩⟩,ok⟩

def usesEdge (T : Row G r) (a : Fin N × Fin N) :=
  decide (a.fst ≠ r ∧ T.parent a.fst = a.snd)

@[simp] theorem usesEdge_root (T : Row G r) (i : Fin N) :
    T.usesEdge (r,i) = false := by simp [usesEdge]

end Row

theorem fixed_reached_by_card (p : Fin N → Fin N) (r v : Fin N)
    (hr : p r = r) (h : ∃ m, (p^[m]) v = r) : (p^[N]) v = r := by
  classical
  let m := Nat.find h
  have hm : (p^[m]) v = r := Nat.find_spec h
  have hmle : m ≤ N := by
    by_contra! hlt
    have hinj : Function.Injective (fun i : Fin (N + 1) => (p^[i.val]) v) := by
      intro i j hij
      apply Fin.ext
      by_contra hne
      wlog hij' : i.val < j.val generalizing i j
      · exact this hij.symm (Ne.symm hne) (by omega)
      have hj := j.isLt
      have he : m - j.val + j.val = m := by omega
      have ht := congrArg (p^[m - j.val]) hij
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, he, hm] at ht
      exact (Nat.not_lt_of_ge (Nat.find_min' h ht)) (by omega)
    have hc := Fintype.card_le_of_injective _ hinj
    simp at hc
  calc
    _ = (p^[N - m + m]) v := congrArg (fun k => (p^[k]) v) (Nat.sub_add_cancel hmle).symm
    _ = r := by rw [Function.iterate_add_apply, hm, Function.iterate_fixed hr]

theorem iterate_eq_fixed_of_exists {p : Fin N → Fin N} {a : Fin N}
    (h : p r = r) (reach : Exchange.Reach p a r) : p^[N] a = r :=
  fixed_reached_by_card p r a h reach

theorem Row.reaches_root (T : Row G r) (a : Fin N) : T.parent^[N] a = r :=
  iterate_eq_fixed_of_exists T.root_fixed (T.legal.1.path a)

abbrev Profile (H : Fin N → Fin N → Prop) := (i : Fin N) → Row H i

def edgeMultiset (A : Profile G) := Exchange.frequencies (fun i => (A i).parent)

def Identifiable (H : Fin N → Fin N → Prop) (A : Profile H) :=
  ∀ B : Profile H, edgeMultiset B = edgeMultiset A → B = A

def rowMass (w : Fin N → Fin N → ℝ) (t : Row G r) :=
  Exchange.productScore w r t.parent

def entry (A : Profile G) (i : Fin N) (a : Fin N × Fin N) : ℝ :=
  if (A i).usesEdge a then 1 else 0

def Strict (H : Fin N → Fin N → Prop) (A : Profile H) : Prop :=
  ∃ w : Fin N → Fin N → ℝ, (∀ a b, H a b → 0 < w a b) ∧
    ∀ i (t : Row H i), t ≠ A i → rowMass w t < rowMass w (A i)

theorem profile_si1 (A : Profile G) : Identifiable G A ↔ Strict G A := by
  let P (i : Fin N) := (A i).parent
  have h : Exchange.Admissible G P := fun i => (A i).legal
  have h1 : Identifiable G A ↔ Exchange.Rigid G P := by
    constructor
    · intro hu R hr he
      have eq := hu (fun i => ⟨R i,hr i⟩) he
      exact funext fun i => congrArg Row.parent (congrFun eq i)
    intro hu B he
    have eq := hu (fun i => (B i).parent) (fun i => (B i).legal) he
    exact funext fun i => Row.ext (congrFun eq i)
  rw [h1,(Exchange.all_n_si1 h).1]
  constructor
  · rintro ⟨w,hp,hw⟩
    exact ⟨w,hp,fun i t hn => hw i t.parent t.legal fun he => hn (Row.ext he)⟩
  rintro ⟨w,hp,hw⟩
  exact ⟨w,hp,fun i p ht hn => hw i ⟨p,ht⟩ fun he => hn (congrArg Row.parent he)⟩

theorem Strict.isUniquelyConstructable {A : Profile G} (h : Strict G A) :
    Identifiable G A := (profile_si1 A).mpr h

variable (G) [DecidableRel G]

def partition (w : Fin N → Fin N → ℝ) (i : Fin N) :=
  Finset.sum Finset.univ (fun t : Row G i => rowMass w t)

def prob (w : Fin N → Fin N → ℝ) (i : Fin N) (a : Fin N × Fin N) :=
  (∑ t : Row G i, if t.usesEdge a then rowMass w t else 0) / partition G w i

def traffic (w : Fin N → Fin N → ℝ) :=
  fun i j => if G i j then partition G w i * w i j else 0

def UniqueWeights (p : Profile G → ℝ) :=
  (∀ t, 0 ≤ p t) ∧ (∀ t, ¬ Identifiable G t → p t = 0) ∧ (∑ t, p t) = 1

def Hull (w : Fin N → Fin N → ℝ) :=
  ∃ p, UniqueWeights G p ∧ ∀ i a, prob G w i a = ∑ t, p t * entry t i a

def StrictHull (w : Fin N → Fin N → ℝ) :=
  ∃ p : Profile G → ℝ, (∀ t, 0 ≤ p t) ∧ (∀ t, ¬ Strict G t → p t = 0) ∧
    (∑ t, p t) = 1 ∧ ∀ i a, prob G w i a = ∑ t, p t * entry t i a

theorem StrictHull.toConjectureA {G : Fin N → Fin N → Prop} [DecidableRel G]
    {W : Fin N → Fin N → ℝ} (h : StrictHull G W) : Hull G W := by
  obtain ⟨p,hp,hs,hn,h⟩ := h
  exact ⟨p,⟨hp,fun t ht => hs t ((profile_si1 t).not.mp ht),hn⟩,h⟩
end

end FormalChemResearch.FancherHorowitz.FiniteGraph
