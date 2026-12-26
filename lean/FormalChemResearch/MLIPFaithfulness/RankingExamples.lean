module
public import FormalChemResearch.MLIPFaithfulness.OER

@[expose] public section
noncomputable section
namespace FormalChemResearch.MLIPFaithfulness

open Set

structure Peak where
  f : ℝ → ℝ
  x : ℝ
  κ : ℝ
  radius : ℝ
  drop : ℝ
  strict : 0 < κ
  inside : ∀ y, |y-x| ≤ radius → κ*(y-x)^2 ≤ 2*(f x-f y)
  outside : ∀ y, radius ≤ |y-x| → drop ≤ f x-f y

namespace Peak
variable (p : Peak) {ε : ℝ}

def level (ε : ℝ) := {y | p.f p.x-2*ε ≤ p.f y}

theorem localize (h : 2*ε < p.drop) {y : ℝ} (m : y ∈ p.level ε) :
    |y-p.x| ≤ 2*√(ε/p.κ) := by
  change p.f p.x-2*ε ≤ p.f y at m
  have l : |y-p.x| ≤ p.radius := by
    by_contra! e
    linarith [p.outside y e.le]
  have b : ((y-p.x)/2)^2 ≤ ε/p.κ :=
    (le_div_iff₀ p.strict).mpr (by linarith [p.inside y l])
  have s := Real.sqrt_le_sqrt b
  rw [Real.sqrt_sq_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at s
  linarith

theorem perturbed (h : 2*ε < p.drop) {d : ℝ → ℝ} (hd : ∀ y, |d y| ≤ ε)
    {y : ℝ} (le : p.f p.x+d p.x ≤ p.f y+d y) : |y-p.x| ≤ 2*√(ε/p.κ) := by
  apply p.localize h
  change p.f p.x-2*ε ≤ p.f y
  linarith [(abs_le.mp (hd p.x)).1,(abs_le.mp (hd y)).2]

theorem diameter (h : 2*ε < p.drop) : Metric.diam (p.level ε) ≤ 4*√(ε/p.κ) := by
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  intro x hx y hy
  rw [Real.dist_eq]
  linarith [abs_sub_le x p.x y,abs_sub_comm p.x y,p.localize h hx,p.localize h hy]

def parabola : Peak where
  f u := -(u^2)/2
  x := 0
  κ := 1
  radius := 3
  drop := 4
  strict := zero_lt_one
  inside := by intros; linarith
  outside := by
    intro u h
    rw [sub_zero] at h
    nlinarith [sq_abs u]

theorem sharpLocalization (C : ℝ) (hc : C < 2) :
    ∃ d : ℝ → ℝ, (∀ y, |d y| ≤ 1) ∧
    (∀ y, parabola.f y+d y ≤ parabola.f 2+d 2) ∧ C*√(1/parabola.κ) < |2-parabola.x| := by
  refine ⟨fun y => min (y^2/2-1) 1,fun y => abs_le.mpr
    ⟨le_min (by nlinarith [sq_nonneg y]) (by norm_num),min_le_right _ _⟩,?_,?_⟩
  · intro y
    norm_num [parabola]
    linarith [min_le_left (y^2/2-1) 1]
  · simpa [parabola] using hc

theorem sharpDiameter : Metric.diam (parabola.level 1) = 4 := by
  have eq : parabola.level 1 = Icc (-2:ℝ) 2 := by
    ext u
    simp [level,parabola]
    constructor
    · intro h; constructor <;> nlinarith
    · rintro ⟨a,b⟩; nlinarith
  rw [eq,Real.diam_Icc] <;> norm_num
end Peak

namespace OER
def sample (t : ℝ) : Energy := ![0.86,2.46+3*t/2,4.06]

def mae (u v : Energy) := ((∑ i, |u i|)+(∑ i, |v i|))/6

def common (t : ℝ) := uniform (-t)
def mixed (t : ℝ) : Energy := ![t,-t,-t]
def small (t : ℝ) : Energy := ![-t/2,t/2,-t/2]

theorem maeValues {t : ℝ} (ht : 0 ≤ t) :
    mae (common t) (common t) = t ∧ mae (common t) (mixed t) = t ∧
    mae (small t) (-small t) = t/2 := by
  simp [mae,common,uniform,mixed,small,Fin.sum_univ_succ,abs_div,abs_of_nonneg ht]
  refine ⟨?_,?_,?_⟩ <;> ring

private theorem second (X : Energy) (v : ℝ) (eq : X 1-X 0 = v+1.23)
    (a : X 0 ≤ v+1.23) (b : X 2-X 1 ≤ v+1.23) (c : 4*1.23-X 2 ≤ v+1.23) :
    eta 1.23 X = v := by
  have h : ∀ j, steps 1.23 X j ≤ steps 1.23 X 1 := by
    rw [affine]
    intro j
    fin_cases j <;> simp <;> linarith
  rw [(limiting _ _ _).mpr h,affine]
  simp
  linarith

set_option maxHeartbeats 800000 in
theorem reversals {t : ℝ} (ht : 0 < t) (hu : t < 37/75) :
    eta 1.23 (sample 0) = 0.37 ∧ eta 1.23 (sample t) = 0.37+3*t/2 ∧
    eta 1.23 (sample 0+common t) = 0.37 ∧ eta 1.23 (sample t+common t) = 0.37+3*t/2 ∧
    eta 1.23 (sample t+mixed t) = 0.37-t/2 ∧
    eta 1.23 (sample 0+small t) = 0.37+t ∧ eta 1.23 (sample t-small t) = 0.37+t/2 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> apply second <;>
    norm_num [sample,common,uniform,mixed,small] <;> linarith

theorem numericalReversals :
    eta 1.23 (sample 0) = 0.37 ∧ eta 1.23 (sample 0.02) = 0.40 ∧
    eta 1.23 (sample 0+common 0.02) = 0.37 ∧ eta 1.23 (sample 0.02+common 0.02) = 0.40 ∧
    eta 1.23 (sample 0.02+mixed 0.02) = 0.36 ∧
    eta 1.23 (sample 0+small 0.02) = 0.39 ∧ eta 1.23 (sample 0.02-small 0.02) = 0.38 := by
  have h := reversals (t := 0.02) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h
