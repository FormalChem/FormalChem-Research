module

public import FormalChemResearch.PerdewSunFx.ResidualSound

public import FormalChemResearch.PerdewSunFx.TailPaid

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

open Partition

/-- A terminal sign, independent of the Fourier kernel and of the
uniform approximation argument. -/
@[expose] def signAt (inv : Bool) (b : Box) (g : Table) :=
  ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
    let r := place b.x₀ b.x₁ x
    let u := place b.y₀ b.y₁ y
    r ∈ Set.Ico 0 1 → u ∈ Set.Ioc 0 1 →
    (1+r)/(if inv then u⁻¹ else u) ≤ Reciprocal.node lastKnot →
    0 ≤ blendGrid 62 61 g x y + scaleGrid * adjustment inv r u

theorem sign_of_entries {g : Table} (ok : ∀ i ≤ 62, ∀ j ≤ 61, 0 ≤ g i j)
    (inv : Bool) (b : Box) : signAt inv b g := by
  intro x hx y hy r u hr hu _
  have hw : 0 < (if inv then u⁻¹ else u) := by have := hu.1; split <;> positivity
  refine add_nonneg (positive_grid ok hx hy) (mul_nonneg scale_positive.le ?_)
  apply mul_nonneg _ (payment_nonnegative hr hw)
  have hp := sub_pos.mpr hr.2
  have hq : 0 < 1+r := by linarith [hr.1]
  have := hu.1
  split <;> positivity

theorem paid_of_sign {inv : Bool} {b : Box} {g : Table} (hb : below inv b g)
    (hs : signAt inv b g) : Paid inv b := by
  intro r u hi hr hu w hcap
  obtain ⟨x,hx,ex⟩ := place_exists hi.1 hi.2.1
  obtain ⟨y,hy,ey⟩ := place_exists hi.2.2.1 hi.2.2.2
  have hn := hs x hx y hy
  have he := hb x hx y hy
  dsimp only at hn he
  rw [ex,ey] at hn he
  have h := (hn hr hu hcap).trans (he hr hu.1)
  have hp : 0 < (if inv then u else 1) := by split; exact hu.1; norm_num
  exact nonneg_of_mul_nonneg_right h (mul_pos scale_positive hp)

@[expose] def signs (inv : Bool) : Tree → Box → Table → Prop
  | .terminal k, b, g => k ≠ 1 → signAt inv b g
  | .split axis l r, b, g =>
      signs inv l (half b axis false) (branchGrid g axis false) ∧
      signs inv r (half b axis true) (branchGrid g axis true)

theorem propagate {inv : Bool} {t : Tree} {b c : Box} {k : ℕ} (h : Reached t b k c)
    (hne : k ≠ 1) {g : Table} (hb : below inv b g) (hs : signs inv t b g) :
    Paid inv c := by
  induction h generalizing g with
  | stop k b => exact paid_of_sign hb (hs hne)
  | left _ ih => exact ih hne (below_branch hb _ false) hs.1
  | right _ ih => exact ih hne (below_branch hb _ true) hs.2

@[expose] def residuals :=
  ∀ (i j : ℕ) inv p q t, radial[i]? = some p → angle[j]? = some q →
    parse (codeAt i j inv) = some t →
    signs inv t (root p q) (baseGrid p q inv (gridEntry p q inv))

theorem all_paid (hs : residuals) (inv : Bool) (k : ℕ) (c : Box) (hc : Leaf inv k c) :
    Paid inv c := by
  by_cases hk : k = 1
  · subst k; exact low_frequency_paid hc
  obtain ⟨i,j,p,q,t,hp,hq,ht,h⟩ := hc
  exact propagate h hk (below_root (List.mem_of_getElem? hp) (List.mem_of_getElem? hq) inv)
    (hs i j inv p q t hp hq ht)

@[expose] def entryCheck (g : Table) (credit : ℤ) :=
  (List.range 63).all fun i => (List.range 62).all fun j => decide (0 ≤ g i j + credit)

theorem entryCheck_sound {g : Table} {credit : ℤ} (h : entryCheck g credit = true)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    0 ≤ blendGrid 62 61 g x y + credit := by
  have he : ∀ i ≤ 62, ∀ j ≤ 61, 0 ≤ g i j + credit := by
    intro i hi j hj
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i
      (List.mem_range.mpr (by omega))) j (List.mem_range.mpr (by omega)))
  have ha (n : ℕ) (z : ℝ) (f : ℕ → ℝ) :
      blendRow n z (fun k => f k + (credit:ℝ)) = blendRow n z f + credit := by
    simpa only [one_mul] using blend_affine n z 1 credit f
  have hp := positive_grid (g:=fun i j => g i j + credit) he hx hy
  simp only [blendGrid,Int.cast_add,ha] at hp
  exact hp

theorem sign_of_check {inv : Bool} {b : Box} {g : Table} {credit : ℤ}
    (h : entryCheck g credit = true)
    (hc : ∀ r u : ℝ, inside b r u → r ∈ Set.Ico 0 1 → u ∈ Set.Ioc 0 1 →
      (1+r)/(if inv then u⁻¹ else u) ≤ Reciprocal.node lastKnot →
      (credit:ℝ) ≤ scaleGrid * adjustment inv r u)
    (hb : b.x₀ ≤ b.x₁ ∧ b.y₀ ≤ b.y₁) : signAt inv b g := by
  have he (l h x : ℝ) (hl : l ≤ h) (hx : x ∈ Set.Icc 0 1) :
      l ≤ place l h x ∧ place l h x ≤ h := by
    unfold place
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hl hx.1]
    · linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hx.2)]
  intro x hx y hy r u hr hu ht
  have h₁ := he _ _ _ hb.1 hx
  have h₂ := he _ _ _ hb.2 hy
  exact (entryCheck_sound h hx hy).trans (add_le_add le_rfl
    (hc r u ⟨h₁.1,h₁.2,h₂.1,h₂.2⟩ hr hu ht))

end FormalChemResearch.PerdewSunFx.D128
