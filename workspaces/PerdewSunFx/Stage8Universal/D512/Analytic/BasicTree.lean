import Stage8Universal.D512.Analytic.Coarse
noncomputable section
namespace Stage8Universal.D512
open Stage8Universal.Core Stage8Universal.Bernstein Stage8Universal.Profile
set_option maxHeartbeats 300000
set_option maxRecDepth 2048

private theorem paid_constant {M : ℝ} {m d : ℕ} (ok : ordered T m d 0 pieces = true)
    {b : Box} (hb : available b = true) :
    ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ w ∈ Set.Icc (0:ℝ) 1,
      OnChart T b.inv (pos b.r b.t r) (pos b.u b.v w) →
        (coarse b:ℝ) ≤ correction M pieces b.inv (pos b.r b.t r) (pos b.u b.v w) :=
  fun _ hr _ hw hz => coarse_bound ok M hb hr hw hz


private def accepts (c : ℕ) (b : Box) (x : ℕ) : Method → Bool
  | .simple => Bisect.nonnegative x 0
  | .profile => true
  | .tail | .coarse => available b && Bisect.nonnegative x c

private theorem basic_eq (k : Method) (b : Box) (x : ℕ) :
    basic k b x = accepts (coarse b) b x k := by cases k <;> rfl

private theorem basic_leaf {M : ℝ} {c : ℕ}
    {b : Box} {a : Table} {x : ℕ} (hx : Bisect.Models x a) (k : Method)
    (hb : accepts c b x k = true) (hp : ProfileLeaves M (.leaf k) b a)
    (hc : available b = true →
      ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ w ∈ Set.Icc (0:ℝ) 1,
      OnChart T b.inv (pos b.r b.t r) (pos b.u b.v w) →
        (c:ℝ) ≤ correction M pieces b.inv (pos b.r b.t r) (pos b.u b.v w)) :
    Evidence M pieces T 60 b a k := by
  cases k with
  | simple =>
    exact @packed_leaf M pieces T (fun _ _ => c) .simple b a x hx hb True.intro
  | profile => exact hp
  | coarse =>
    rw [accepts,Bool.and_eq_true] at hb
    exact @packed_leaf M pieces T (fun _ _ => c) .coarse b a x hx hb.2 (hc hb.1)
  | tail =>
    rw [accepts,Bool.and_eq_true] at hb
    exact @packed_leaf M pieces T (fun _ _ => c) .tail b a x hx hb.2 (hc hb.1)

theorem basic_sound {M : ℝ} {m d : ℕ} (ok : ordered T m d 0 pieces = true)
    {t : Tree} {b : Box} {a : Table} {x : ℕ} (hx : Bisect.Models x a)
    (hb : Bisect.check basic t b x = true) (hp : ProfileLeaves M t b a) :
    CheckedTree M pieces T 60 t b a := by
  induction t generalizing x b a with
  | leaf method =>
    rw [CheckedTree]
    rw [Bisect.check,basic_eq] at hb
    exact basic_leaf hx method hb hp (paid_constant ok)
  | fork v l r il ir =>
    rw [Bisect.check,Bool.and_eq_true] at hb
    change ProfileLeaves M l (b.child v false) (Rows.split 60 a v false) ∧
      ProfileLeaves M r (b.child v true) (Rows.split 60 a v true) at hp
    rw [CheckedTree]
    exact ⟨il (Bisect.split_sound hx v false) hb.1 hp.1,
      ir (Bisect.split_sound hx v true) hb.2 hp.2⟩

end Stage8Universal.D512
