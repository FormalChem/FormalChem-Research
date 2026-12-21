import Stage8Universal.Core.PackedSplit
import Stage8Universal.D512.Analytic.Simple
import Stage8Universal.Analytic.LeafBound

noncomputable section
namespace Stage8Universal.Bernstein
open Stage8Universal.Core Core.Bisect Stage8Universal.D512
set_option maxHeartbeats 1300000

private theorem sweep {f : ℕ → Bool} {n : ℕ} (h : ∀ i ≤ n, f i = true) :
    every f (n+1) = true := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [every,Bool.and_eq_true]
    exact ⟨ih (fun i hi => h i (by omega)),h _ le_rfl⟩

private theorem elevate_const {n d i : ℕ} (h : raisedOne n d = true)
    (hi : i ≤ n) (c : ℤ) :
    elevateSum n d (fun _ => c) i (d+1) = (binom n d:ℤ)*c := by
  have hh := every_of_lt (f := fun j => elevateSum n d (fun _ => 1) j (d+1) ==
    (binom n d:ℤ)) h (Nat.lt_succ_of_le hi)
  rw [beq_iff_eq] at hh
  rw [← hh]
  generalize d+1 = k
  induction k with
  | zero => simp [elevateSum]
  | succ k ih =>
    rw [elevateSum,elevateSum,ih,add_mul]
    split <;> simp

private theorem clear_floor {b : Box} {f : ℕ → ℤ} {c : ℕ}
    (h : ∀ j ≤ 61, 0 ≤ f j + c) (hu : b.u ≤ b.v) (hv : 0 < b.v) (n : ℕ) :
    ∀ i ≤ 61+n, -(c:ℤ) ≤ clearDirect 61 b f n i := by
  induction n with
  | zero => intro i hi; rw [clearDirect]; have := h i hi; omega
  | succ n ih =>
    intro i hi
    rw [clearDirect,linear,Int.le_ediv_iff_mul_le (by positivity)]
    refine le_trans ?_ (Simple.linearNum_floor hi (by positivity) (by positivity)
      (by exact_mod_cast hu) le_rfl (neg_nonpos.mpr (Int.natCast_nonneg c)) ih)
    exact le_of_eq (by ring)

theorem compare_constant {b : Box} {a : Table} {c : ℕ}
    (h : ∀ i ≤ 62, ∀ j ≤ 61, 0 ≤ a i j + c)
    (hu : b.u ≤ b.v) (hv : 0 < b.v) :
    Rows.compareProfile 60 b a (fun _ _ => (c:ℤ)) = true := by
  rw [Rows.compareProfile_eq]
  let k := if b.inv then 0 else 8
  let d := if b.inv then 9 else 8
  have hd : d ≤ 61+k := by unfold d k; split <;> decide +kernel
  have he : raisedOne (61+k) d = true := by
    unfold k d
    split
    · exact heights.2.2
    · exact heights.2.1
  simp only [compareProfile,Bool.and_eq_true,decide_eq_true_eq,Core.nonnegative]
  refine ⟨⟨by decide +kernel,hd,hv⟩,sweep (fun i hi => sweep (fun j hj => ?_))⟩
  apply decide_eq_true
  have hrow := clear_floor (h i hi) hu hv k j hj
  have hc : (fun _ : ℕ => elevateSum 62 10 (fun _ => (c:ℤ)) i 11 / (binom 62 10:ℤ)) =
      fun _ => (c:ℤ) := by
    funext p
    rw [elevate_const heights.1 hi,Int.mul_ediv_cancel_left _ (by decide +kernel)]
  change 0 ≤ clearDirect 61 b (a i) k j * (binom (61+k) d:ℤ) +
    elevateSum (61+k) d (fun _ => elevateSum 62 10 (fun _ => (c:ℤ)) i 11 /
      (binom 62 10:ℤ)) j (d+1)
  rw [hc,elevate_const he hj, mul_comm _ (c:ℤ),← add_mul]
  exact mul_nonneg (by omega) (by positivity)

def Credit (M : ℝ) (ps : List Piece) (T : ℕ) (credit : Method → Box → ℕ)
    (b : Box) : Method → Prop
  | .simple => True
  | .profile => b.u ≤ b.v ∧ 0 < b.v ∧
      Minorant M ps T b (fun _ _ => (credit .profile b:ℤ))
  | .coarse => ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      OnChart T b.inv (pos b.r b.t x) (pos b.u b.v y) →
        (credit .coarse b:ℝ) ≤ correction M ps b.inv (pos b.r b.t x) (pos b.u b.v y)
  | .tail => ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      OnChart T b.inv (pos b.r b.t x) (pos b.u b.v y) →
        (credit .tail b:ℝ) ≤ correction M ps b.inv (pos b.r b.t x) (pos b.u b.v y)

def Credits (M : ℝ) (ps : List Piece) (T : ℕ) (credit : Method → Box → ℕ) : Tree → Box → Prop
  | .leaf m, b => Credit M ps T credit b m
  | .fork v l r, b =>
    Credits M ps T credit l (b.child v false) ∧ Credits M ps T credit r (b.child v true)

theorem packed_leaf {M : ℝ} {ps : List Piece} {T : ℕ} {credit : Method → Box → ℕ}
    {m : Method} {b : Box} {a : Table} {x : ℕ} (ha : Models x a)
    (h : Bisect.nonnegative x (grant credit m b) = true) (hc : Credit M ps T credit b m) :
    Evidence M ps T 60 b a m := by
  have hh := floor_bound ha h
  have bound : Rows.nonnegative 62 61 (fun i j => a i j + (grant credit m b:ℤ)) = true := by
    rw [Rows.nonnegative_eq]
    exact sweep (fun i hi => sweep (fun j hj => decide_eq_true (hh i hi j hj)))
  cases m with
  | simple =>
    rw [Evidence,Rows.nonnegative_eq]
    exact sweep (fun i hi => sweep (fun j hj => decide_eq_true (by simpa [grant] using hh i hi j hj)))
  | profile =>
    rw [Credit] at hc
    exact ⟨_,compare_constant hh hc.1 hc.2.1,hc.2.2⟩
  | tail | coarse =>
    refine ⟨_,bound,?_⟩
    simpa only [grant,Int.cast_natCast,Credit] using hc

theorem packed_tree {M : ℝ} {ps : List Piece} {T : ℕ} {credit : Method → Box → ℕ}
    {t : Tree} {b : Box} {a : Table} {x : ℕ} (ha : Models x a)
    (h : Bisect.verify credit t b x = true) (hc : Credits M ps T credit t b) :
    CheckedTree M ps T 60 t b a := by
  unfold Bisect.verify at h
  induction t generalizing b x a with
  | leaf m =>
    rw [CheckedTree]
    exact packed_leaf ha h hc
  | fork v l r il ir =>
    rw [check,Bool.and_eq_true] at h
    rw [Credits] at hc
    rw [CheckedTree]
    exact ⟨il (split_sound ha v false) h.1 hc.1,ir (split_sound ha v true) h.2 hc.2⟩

end Stage8Universal.Bernstein
