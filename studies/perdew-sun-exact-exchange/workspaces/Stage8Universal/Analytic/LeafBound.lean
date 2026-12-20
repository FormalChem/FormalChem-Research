import Stage8Universal.Core.Rows
import Stage8Universal.Analytic.Partition

noncomputable section
namespace Stage8Universal.Bernstein
open Stage8Universal.Core Profile
set_option maxHeartbeats 1000000

def correction (M : ℝ) (ps : List Piece) (inv : Bool) (r u : ℝ) :=
  B*(if inv then u else 1)*contribution M ps r (if inv then u⁻¹ else u)

theorem correction_nonneg {T m d : ℕ} {ps : List Piece}
    (hT : 0 < T) (hd : 0 < d) (ho : ordered T m d 0 ps = true)
    {inv : Bool} {r u : ℝ} (h : OnChart T inv r u) :
    0 ≤ correction ((m:ℝ)/d) ps inv r u := by
  let w := if inv then u⁻¹ else u
  have hu := h.2.1.1
  have hw : 0 < w := by unfold w; split <;> positivity
  have hr := h.1.1
  have h1 := sub_nonneg.mpr h.1.2.le
  have h2 : 0 ≤ 1-r^2 := sub_nonneg.mpr (pow_le_one₀ hr h.1.2.le)
  have ht : (1+r)/w ≤ node T := by
    have := h.2.2
    cases inv <;> simpa only [w, Bool.false_eq_true, ↓reduceIte, div_inv_eq_mul] using this
  have hf (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1+r) : 0 ≤ H ((m:ℝ)/d) 0 ps (a/w) := by
    have hz : 0 < node T := by simpa using node_lt hT
    apply le_trans _ (H_floor hT hd ho (by rw [node_zero]; positivity)
      ((div_le_div_of_nonneg_right hb hw.le).trans ht) hT)
    positivity
  have hplus := hf (1+r) (by positivity) le_rfl
  have hminus := hf (1-r) h1 (by linarith)
  have hfac : 0 ≤ (if inv then u else 1) := by split <;> positivity
  unfold correction contribution
  change 0 ≤ B*(if inv then u else 1)*((1-r^2)*
    ((1-r)^3*H ((m:ℝ)/d) 0 ps ((1+r)/w) + (1+r)^3*H ((m:ℝ)/d) 0 ps ((1-r)/w))/(2*w^3))
  positivity

def Minorant (M : ℝ) (ps : List Piece) (T : ℕ) (b : Box) (h : Table) :=
  ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
    OnChart T b.inv (pos b.r b.t x) (pos b.u b.v y) →
      surface 10 (if b.inv then 9 else 8) x y h ≤
        factor b y ^ (if b.inv then 0 else 8) *
          correction M ps b.inv (pos b.r b.t x) (pos b.u b.v y)

theorem paid_compare {n T : ℕ} {M : ℝ} {ps : List Piece} {b : Box} {a h : Table}
    (hc : compareProfile n b a h = true) (hh : Minorant M ps T b h) :
    Local (Paid M ps T) n b a := by
  intro x hx y hy hd
  have hv : 0 < b.v := by
    simp only [compareProfile, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1.2.2
  have hu := hd.2.1.1
  unfold pos at hu
  have hq : (0:ℝ) < Q := by norm_num [Q]
  rw [lt_div_iff₀ hq, zero_mul] at hu
  have hp : 0 < factor b y := div_pos hu (by positivity)
  have h1 := compare_le n b a h hx hy hc
  have h2 := hh x hx y hy hd
  apply nonneg_of_mul_nonneg_right _ (pow_pos hp (if b.inv then 0 else 8))
  rw [mul_add]
  exact h1.trans (add_le_add le_rfl h2)

def Evidence (M : ℝ) (ps : List Piece) (T n : ℕ) (b : Box) (a : Table) : Method → Prop
  | .simple => Rows.nonnegative (n+2) (n+1) a = true
  | .profile => ∃ h, Rows.compareProfile n b a h = true ∧ Minorant M ps T b h
  | .coarse | .tail => ∃ c : ℤ, Rows.nonnegative (n+2) (n+1) (fun i j => a i j + c) = true ∧
      ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
        OnChart T b.inv (pos b.r b.t x) (pos b.u b.v y) →
        (c:ℝ) ≤ correction M ps b.inv (pos b.r b.t x) (pos b.u b.v y)

theorem evidence_paid {T m d n : ℕ} {ps : List Piece} {b : Box} {a : Table} {method : Method}
    (hT : 0 < T) (hd : 0 < d) (ho : ordered T m d 0 ps = true)
    (he : Evidence ((m:ℝ)/d) ps T n b a method) : Local (Paid ((m:ℝ)/d) ps T) n b a := by
  cases method with
  | simple =>
    rw [Evidence,Rows.nonnegative_eq] at he
    intro x hx y hy h
    exact add_nonneg (table_nonneg he hx hy) (correction_nonneg hT hd ho h)
  | profile =>
    obtain ⟨_,hc,hh⟩ := he
    rw [Rows.compareProfile_eq] at hc
    exact paid_compare hc hh
  | tail | coarse =>
    obtain ⟨c,hc,hh⟩ := he
    intro x hx y hy h
    rw [Rows.nonnegative_eq] at hc
    have bound := table_nonneg hc hx hy
    simp only [Int.cast_add,value_add,average_const] at bound
    exact bound.trans (add_le_add le_rfl (hh x hx y hy h))

def CheckedTree (M : ℝ) (ps : List Piece) (T n : ℕ) : Tree → Box → Table → Prop
  | .leaf method, b, a => Evidence M ps T n b a method
  | .fork v l r, b, a =>
    CheckedTree M ps T n l (b.child v false) (Rows.split n a v false) ∧
    CheckedTree M ps T n r (b.child v true) (Rows.split n a v true)

theorem checked_leaves {T m d n : ℕ} {ps : List Piece} {t : Tree} {b : Box} {a : Table}
    (hT : 0 < T) (hd : 0 < d) (ho : ordered T m d 0 ps = true)
    (h : CheckedTree ((m:ℝ)/d) ps T n t b a) :
    Leaves (fun _ => Paid ((m:ℝ)/d) ps T) n t b a := by
  induction t generalizing b a with
  | leaf method =>
    rw [CheckedTree] at h
    rw [Leaves]
    exact evidence_paid hT hd ho h
  | fork v l r il ir =>
    rw [CheckedTree, Rows.split_eq, Rows.split_eq] at h
    rw [Leaves]
    exact ⟨il h.1, ir h.2⟩

end Stage8Universal.Bernstein
