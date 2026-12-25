module

public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5Harmonics
public import FormalChemResearch.UniversalIonization.HeliumDianion.Bernstein

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.LithiumDianion

open AtomicIonization.HeliumDianion.Bernstein

/-- For midpoint distance h, the midpoint angle is t₀+t₂ h². After
    multiplication by 2 h³ the shifted pair minorant has degree seven. -/
def farPoly (a b r s g B m u v : ℚ) : List ℚ :=
  let A := a^2+b^2+5/2
  let t₀ := (a^2+b^2)/(2*a*b)
  let t₂ := -1/(2*a*b)
  [-A*(r^2+s^2-2*r*s*t₀), 0,
   2*(A+2*a*(r-a)+2*b*(s-b))+A*(1+2*r*s*t₂),
   2*(g*t₀-3*B*t₀^2+B-m-u*r-v*s), 0,
   2*(g*t₂-6*B*t₀*t₂), 0, -6*B*t₂^2]

noncomputable def minor (a b r s t h g B m u v : ℝ) :=
  let A := a^2+b^2+5/2
  2*h^2*(A+2*a*(r-a)+2*b*(s-b))-A*(r^2+s^2-2*r*s*t-h^2) +
    2*h^3*(g*t-3*B*t^2+B-m-u*r-v*s)

private theorem farPoly_eq (a b r s g B m u v : ℚ) (h t : ℝ)
    (ht : t = ((a:ℝ)^2+(b:ℝ)^2-h^2)/(2*a*b)) :
    evalPolyReal (farPoly a b r s g B m u v) h = minor a b r s t h g B m u v := by
  subst t
  simp only [farPoly, evalPolyReal, horner]
  push_cast
  unfold minor
  ring

def checkFarInterval (p : List ℚ) (lo hi : ℚ) : ℕ → Bool
  | 0 => checkBernstein1D p lo hi
  | k+1 => checkBernstein1D p lo hi ||
      (checkFarInterval p lo ((lo+hi)/2) k && checkFarInterval p ((lo+hi)/2) hi k)

private theorem farInterval_sound (p : List ℚ) (k : ℕ) (lo hi : ℚ) (h : ℝ)
    (hl : (lo:ℝ) ≤ h) (hu : h ≤ hi) (ok : checkFarInterval p lo hi k = true) :
    0 ≤ evalPolyReal p h := by
  induction k generalizing lo hi with
  | zero => exact checkBernstein1D_sound _ _ _ ok _ hl hu
  | succ k ih =>
    simp only [checkFarInterval, Bool.or_eq_true, Bool.and_eq_true] at ok
    rcases ok with ok | ⟨left,right⟩
    · exact checkBernstein1D_sound _ _ _ ok _ hl hu
    · rcases le_total h (((lo+hi)/2:ℚ):ℝ) with hmid | hmid
      · exact ih _ _ hl hmid left
      · exact ih _ _ hmid hu right

private theorem quadratic_chord (a b c l r u : ℝ) (ha : a ≤ 0)
    (hl : l ≤ r) (hu : r ≤ u) (h₁ : 0 ≤ a*l^2+b*l+c) (h₂ : 0 ≤ a*u^2+b*u+c) :
    0 ≤ a*r^2+b*r+c := by
  by_cases hs : 0 ≤ a*(r+l)+b
  · nlinarith only [h₁, mul_nonneg (sub_nonneg.mpr hl) hs]
  · have hs' : a*(r+u)+b ≤ 0 := by
      nlinarith only [hs, mul_nonpos_of_nonpos_of_nonneg ha (sub_nonneg.mpr (hl.trans hu))]
    nlinarith only [h₂, mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hu) hs']

private theorem minor_chord (a b l u r s t h g B m dx dy : ℝ) (hl : l ≤ r) (hu : r ≤ u)
    (h₁ : 0 ≤ minor a b l s t h g B m dx dy) (h₂ : 0 ≤ minor a b u s t h g B m dx dy) :
    0 ≤ minor a b r s t h g B m dx dy := by
  let A := a^2+b^2+5/2
  let L := 4*h^2*a + 2*A*s*t-2*h^3*dx
  let C := minor a b 0 s t h g B m dx dy
  have eqn (x : ℝ) : minor a b x s t h g B m dx dy = (-A)*x^2+L*x+C := by
    dsimp [C,L,A,minor]
    ring
  rw [eqn] at *
  exact quadratic_chord _ _ _ _ _ _ (by dsimp [A]; nlinarith only [sq_nonneg a, sq_nonneg b]) hl hu h₁ h₂

private theorem minor_swap (a b r s t h g B m dx dy : ℝ) :
    minor a b r s t h g B m dx dy = minor b a s r t h g B m dy dx := by unfold minor; ring

def checkFarCorners (a b l₁ u₁ l₂ u₂ g B m dx dy dl du : ℚ) : Bool :=
  [l₁,u₁].all fun r => [l₂,u₂].all fun s =>
    checkFarInterval (farPoly a b r s g B m dx dy) dl du 8

theorem li5_far_pair_sound (a b l₁ u₁ l₂ u₂ g B m dx dy dl du : ℚ) (r s D t h : ℝ)
    (hr : (l₁:ℝ) ≤ r ∧ r ≤ u₁) (hs : (l₂:ℝ) ≤ s ∧ s ≤ u₂)
    (hd : 0 < h) (hD : 0 < D) (hb : (dl:ℝ) ≤ h ∧ h ≤ du)
    (ht : t = ((a:ℝ)^2+(b:ℝ)^2-h^2)/(2*a*b))
    (hDist : D^2 = r^2+s^2-2*r*s*t)
    (ok : checkFarCorners a b l₁ u₁ l₂ u₂ g B m dx dy dl du = true) :
    m+dx*r+dy*s ≤ (r^2+s^2+5/2)/D + g*t-3*B*t^2+B := by
  simp only [checkFarCorners, List.all_eq_true] at ok
  have bound (p : ℚ) (hp : p ∈ [l₁,u₁]) (q : ℚ) (hq : q ∈ [l₂,u₂]) :=
    farInterval_sound _ _ dl du h hb.1 hb.2 (ok p hp q hq)
  simp_rw [farPoly_eq _ _ _ _ _ _ _ _ _ h t ht] at bound
  have row (p : ℚ) (hp : p ∈ [l₁,u₁]) : 0 ≤ minor a b p s t h g B m dx dy := by
    rw [minor_swap]
    apply minor_chord _ _ _ _ _ _ _ _ _ _ _ _ _ hs.1 hs.2
    · rw [minor_swap]; exact bound p hp l₂ (by simp)
    · rw [minor_swap]; exact bound p hp u₂ (by simp)
  have v := minor_chord _ _ _ _ _ _ _ _ _ _ _ _ _ hr.1 hr.2
    (row l₁ (by simp)) (row u₁ (by simp))
  have sup := li5_pair_convex_bound r s a b (5/2) D h t hD hd (by norm_num) hDist
  let A : ℝ := (a:ℝ)^2+(b:ℝ)^2+5/2
  have eqn : minor a b r s t h g B m dx dy / (2*h^3) =
      A/h + 2*(a*(r-a)+b*(s-b))/h - A*(r^2+s^2-2*r*s*t-h^2)/(2*h^3)
        + g*t - 3*B*t^2 + B - (m+dx*r+dy*s) := by
    dsimp [A,minor]
    field_simp
    ring
  have hv := div_nonneg v (show 0 ≤ 2*h^3 by positivity)
  rw [eqn] at hv
  dsimp [A] at hv
  linarith only [hv,sup]

end AtomicIonization.LithiumDianion
