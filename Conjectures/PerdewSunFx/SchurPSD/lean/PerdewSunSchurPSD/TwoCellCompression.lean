import PerdewSunSchurPSD.SchurPSDL2Cost

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000

open MeasureTheory
noncomputable section
namespace PerdewSunSchurPSD.TwoDroplet

/- Indicator coordinates on the four measurable pieces of the cloud.
The two entries in each cell are the core and exterior coefficients. -/
abbrev V := Bool → ℝ × ℝ
def A (i : Bool) : V := fun j => if j = i then (1,0) else (0,0)
def B (i : Bool) : V := fun j => if j = i then (0,1) else (0,0)
def C (i : Bool) : V := A i + B i
def U : V := A false + A true
def total (v : Bool → ℝ) := v false + v true
def wt (u g : Space → ℝ) := ∫ x, u x * g x
def mass (u : Space → ℝ) := ∫ x, u x
def energy (u : Space → ℝ) := ∫ x, ∫ y, coulombHalf x y * u x * u y
def field (u : Space → ℝ) (x : Space) := ∫ y, coulombHalf x y * u y

-- In 4.34, Set was a predicate, so the generated size ignored the cell field.
set_option genSizeOf false in
structure TwoCellScreen where
  cell : Set Space
  δ : Space → ℝ
  H : LinearMap.BilinForm ℝ V
  K : LinearMap.BilinForm ℝ V
  pot : V → Space → ℝ

namespace TwoCellScreen

def _sizeOf_1 (s : TwoCellScreen) : ℕ := 1 + sizeOf s.H + sizeOf s.K

instance _sizeOf_inst : SizeOf TwoCellScreen := ⟨_sizeOf_1⟩

@[simp, grind =] lemma mk.sizeOf_spec (cell : Set Space) (δ : Space → ℝ)
    (H K : LinearMap.BilinForm ℝ V) (pot : V → Space → ℝ) :
    sizeOf (TwoCellScreen.mk cell δ H K pot) = 1 + sizeOf H + sizeOf K := rfl

variable (s : TwoCellScreen)

def part (i : Bool) (u : Space → ℝ) := (if i then s.cellᶜ else s.cell).indicator u
def piece (u v : Space → ℝ) (i : Bool) (b : Bool) := s.part i (if b then v else u)
def load (u v : Space → ℝ) (w : V) (x : Space) :=
  total fun i => (w i).1 * s.part i u x + (w i).2 * s.part i v x
def b := 2 * s.H (C false) (C true)
def M (i : Bool) (x : Space) := 2 * s.pot (C (!i)) x
def T (_ : TwoCellScreen) (_ _ : Space) : ℝ := 0
def contact (i : Bool) (x : Space) := s.M i x - s.b / 2
def μ (i : Bool) (x : Space) := max 0 (s.contact i x)
def neg (i : Bool) (x : Space) := max 0 (-s.contact i x)
def d (i : Bool) (x : Space) := s.pot (C i) x - s.M i x / 2 + s.δ x
def mean (u v : Space → ℝ) (i : Bool) := wt (s.part i u) s.δ + wt (s.part i v) s.δ

/-- Within-cell off-diagonal kernel, with the negative price split symmetrically. -/
def residualPair (u v : Space → ℝ) (i : Bool) (x y : Space → ℝ) (z : PairSpace) :=
  s.mean u v i * (x z.1 * y z.2) -
  (x z.1 * s.δ z.1) * y z.2 - x z.1 * (y z.2 * s.δ z.2) -
  ((x z.1 * s.neg i z.1) * y z.2 + x z.1 * (y z.2 * s.neg i z.2)) / 2

def pos (u v : Space → ℝ) (i j k : Bool) :=
  ∫ z, max (s.residualPair u v i (s.piece u v i j) (s.piece u v i k) z) 0
def R (u v : Space → ℝ) (i : Bool) :=
  s.pos u v i false false + s.pos u v i false true +
  s.pos u v i true false + s.pos u v i true true
def cost (u v : Space → ℝ) (i : Bool) :=
  wt (s.part i u) (s.d i) + wt (s.part i v) (s.d i) +
  wt (s.part i u) (s.μ i) + wt (s.part i v) (s.μ i) + s.R u v i
def Y (u v : Space → ℝ) := total (s.cost u v)

/-- Multiplication by d uses squared coefficients. The other terms use the
cell means of the trial and of δ times the trial, including the two subtractions
in the expansion of P δ P. The prescribed cross completion T vanishes. -/
def diagonal (u v : Space → ℝ) (w : V) (i : Bool) :=
  (w i).1^2 * wt (s.part i u) (s.d i) + (w i).2^2 * wt (s.part i v) (s.d i)
def off (u v : Space → ℝ) (w : V) (i : Bool) :=
  let m := (w i).1 * mass (s.part i u) + (w i).2 * mass (s.part i v)
  let q := (w i).1 * wt (s.part i u) s.δ + (w i).2 * wt (s.part i v) s.δ
  m^2 * s.mean u v i - 2*m*q
def correction (u v : Space → ℝ) (w : V) :=
  total (s.diagonal u v w) - s.H w w +
  (total fun i => (w i).1 * mass (s.part i u) + (w i).2 * mass (s.part i v)) *
    (total fun i => (w i).1 * wt (s.part i u) (s.contact i) +
      (w i).2 * wt (s.part i v) (s.contact i)) +
  total (s.off u v w)

def r (u v : Space → ℝ) (i : Bool) (x : Space → ℝ) :=
  mass x ^ 2 * s.mean u v i - 2 * mass x * wt x s.δ
def W (u v : Space → ℝ) (i : Bool) :=
  wt (s.part i v) (s.d i) + wt (s.part i v) (s.μ i) + wt (s.part i u) (s.neg i) +
  s.R u v i - s.r u v i (s.part i u)
def S (u : Space → ℝ) := total fun i => wt (s.part i u) (s.contact i)
end TwoCellScreen

structure AdmissibleTwoCellScreen (u v : Space → ℝ) (s : TwoCellScreen) : Prop where
  measurable : MeasurableSet s.cell
  core : ∀ x, 0 ≤ u x
  halo : ∀ x, 0 ≤ v x
  int_core : Integrable u
  int_halo : Integrable v
  disjoint : ∀ x, u x = 0 ∨ v x = 0
  unit : ∀ i, mass (s.part i u) + mass (s.part i v) = 1
  coulomb : ∀ w z, s.K w z = wt (s.load u v w) (field (s.load u v z))
  coulomb_int : ∀ w z, Integrable (fun x => s.load u v w x * field (s.load u v z) x)
  symmetric : ∀ w z, s.H w z = s.H z w
  kernel_symm : ∀ w z, s.K w z = s.K z w
  positive : ∀ w, 0 ≤ s.H w w
  dominates : ∀ w, s.K w w ≤ s.H w w
  screen : ∀ w z, s.H w z = wt (s.load u v w) (s.pot z)
  screen_int : ∀ w z, Integrable (fun x => s.load u v w x * s.pot z x)
  delta_int : ∀ i j, Integrable (fun x => s.piece u v i j x * s.δ x)
  nonneg : ∀ i j x, 0 ≤ s.piece u v i j x * s.d i x
  psd : ∀ w, 0 ≤ s.correction u v w

variable {u v : Space → ℝ} {s : TwoCellScreen}

private theorem loadA (s : TwoCellScreen) (u v : Space → ℝ) (i : Bool) :
    s.load u v (A i) = s.part i u := by
  funext x
  cases i <;> simp [TwoCellScreen.load, total, A]

private theorem loadB (s : TwoCellScreen) (u v : Space → ℝ) (i : Bool) :
    s.load u v (B i) = s.part i v := by
  funext x
  cases i <;> simp [TwoCellScreen.load, total, B]

private theorem loadU (s : TwoCellScreen) (u v : Space → ℝ) : s.load u v U = u := by
  funext x
  by_cases h : x ∈ s.cell <;>
    simp [TwoCellScreen.load, total, TwoCellScreen.part, U, A, h]

private theorem mass_total (h : AdmissibleTwoCellScreen u v s) :
    mass (s.part false u) + mass (s.part true u) = mass u := by
  unfold mass
  erw [← integral_add (h.int_core.indicator h.measurable) (h.int_core.indicator h.measurable.compl)]
  apply integral_congr_ae
  exact .of_forall fun x => by
    by_cases hx : x ∈ s.cell <;> simp [hx]

private theorem piece_data (h : AdmissibleTwoCellScreen u v s) (i j : Bool) :
    Integrable (s.piece u v i j) ∧ (∀ x, 0 ≤ s.piece u v i j x) ∧
    ∀ w, Integrable (fun x => s.piece u v i j x * s.pot w x) := by
  have hm : MeasurableSet (if i then s.cellᶜ else s.cell) := by
    split <;> first | exact h.measurable | exact h.measurable.compl
  cases j
  · refine ⟨h.int_core.indicator hm, fun x => Set.indicator_nonneg (fun y _ => h.core y) x, fun w => ?_⟩
    simpa [TwoCellScreen.piece, loadA] using h.screen_int (A i) w
  · refine ⟨h.int_halo.indicator hm, fun x => Set.indicator_nonneg (fun y _ => h.halo y) x, fun w => ?_⟩
    simpa [TwoCellScreen.piece, loadB] using h.screen_int (B i) w

private theorem signed_data (h : AdmissibleTwoCellScreen u v s) (i j : Bool) :
    let x := s.piece u v i j
    Integrable (fun t => x t * s.neg i t) ∧
    0 ≤ wt x (s.neg i) ∧ 0 ≤ wt x (s.μ i) ∧ 0 ≤ wt x (s.d i) ∧
    wt x (s.μ i) = wt x (s.contact i) + wt x (s.neg i) ∧
    wt x (s.contact i) = 2*wt x (s.pot (C (!i))) - s.b/2*mass x ∧
    wt x (s.d i) = wt x (s.pot (C i)) - wt x (s.pot (C (!i))) + wt x s.δ := by
  let x := s.piece u v i j
  obtain ⟨hi,hn,hp⟩ := piece_data h i j
  have he (t : Space) : x t * s.contact i t =
      2 * (x t * s.pot (C (!i)) t) - (s.b/2) * x t := by
    unfold TwoCellScreen.contact TwoCellScreen.M
    ring
  have hs : Integrable (fun t => x t * s.contact i t) := by
    simp_rw [he]
    exact ((hp _).const_mul _).sub (hi.const_mul _)
  have hg : Integrable (fun t => x t * s.neg i t) := by
    have e (t : Space) : x t * s.neg i t = max (-(x t * s.contact i t)) 0 := by
      rw [TwoCellScreen.neg, mul_max_of_nonneg _ _ (hn t), mul_zero, mul_neg, max_comm]
    simp_rw [e]
    exact hs.neg_part
  refine ⟨hg, integral_nonneg fun t => mul_nonneg (hn t) (le_max_left ..),
    integral_nonneg fun t => mul_nonneg (hn t) (le_max_left ..), integral_nonneg (h.nonneg i j),
    ?_, ?_, ?_⟩
  · change wt x _ = wt x _ + wt x _
    unfold wt
    rw [← integral_add hs hg]
    apply integral_congr_ae
    refine .of_forall fun t => ?_
    dsimp only
    rw [← mul_add]
    congr 1
    unfold TwoCellScreen.μ TwoCellScreen.neg
    rcases le_total 0 (s.contact i t) with ht | ht
    · rw [max_eq_right ht, max_eq_left (neg_nonpos.mpr ht), add_zero]
    · rw [max_eq_left ht, max_eq_right (neg_nonneg.mpr ht), add_neg_cancel]
  · change wt x _ = 2 * wt x _ - _ * mass x
    unfold wt mass
    simp_rw [he]
    rw [integral_sub ((hp _).const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul]
  · have e (t : Space) : x t * s.d i t =
        x t*s.pot (C i) t - x t*s.pot (C (!i)) t + x t*s.δ t := by
      unfold TwoCellScreen.d TwoCellScreen.M
      ring
    change wt x _ = wt x _ - wt x _ + wt x _
    unfold wt
    simp_rw [e]
    erw [integral_add ((hp _).sub (hp _)) (h.delta_int i j), integral_sub (hp _) (hp _)]

private theorem pos_ge (h : AdmissibleTwoCellScreen u v s) (i j k : Bool) :
    let x := s.piece u v i j
    let y := s.piece u v i k
    s.mean u v i * (mass x * mass y) - wt x s.δ * mass y - mass x * wt y s.δ -
      (wt x (s.neg i)*mass y + mass x * wt y (s.neg i))/2 ≤ s.pos u v i j k := by
  let x := s.piece u v i j
  let y := s.piece u v i k
  have hx := (piece_data h i j).1
  have hy := (piece_data h i k).1
  have hi := (hx.mul_prod hy).const_mul (s.mean u v i)
  have h₁ := (h.delta_int i j).mul_prod hy
  have h₂ := hx.mul_prod (h.delta_int i k)
  have h₃ := (signed_data h i j).1.mul_prod hy
  have h₄ := hx.mul_prod (signed_data h i k).1
  have hr : Integrable (s.residualPair u v i x y) :=
    ((hi.sub h₁).sub h₂).sub ((h₃.add h₄).div_const 2)
  refine le_trans (b := ∫ z, s.residualPair u v i x y z) (le_of_eq ?_)
    (integral_mono hr hr.pos_part fun _ => le_max_left ..)
  unfold TwoCellScreen.residualPair
  erw [integral_sub ((hi.sub h₁).sub h₂) ((h₃.add h₄).div_const 2),
    integral_sub (hi.sub h₁) h₂, integral_sub hi h₁, integral_const_mul, integral_div,
    integral_add h₃ h₄, integral_prod_mul x y, integral_prod_mul (fun t => x t*s.δ t) y,
    integral_prod_mul x (fun t => y t*s.δ t), integral_prod_mul (fun t => x t*s.neg i t) y,
    integral_prod_mul x (fun t => y t*s.neg i t)]
  rfl

private theorem pos_nn (s : TwoCellScreen) (u v : Space → ℝ) (i j k : Bool) :
    0 ≤ s.pos u v i j k := integral_nonneg fun _ => le_max_right .. 

private theorem residual_bounds (h : AdmissibleTwoCellScreen u v s) (i : Bool) :
    let x := s.part i u
    let y := s.part i v
    s.r u v i x - mass x * wt x (s.neg i) + s.pos u v i true true ≤ s.R u v i ∧
    s.r u v i y - mass y * wt y (s.neg i) ≤ s.pos u v i true true ∧
    -s.mean u v i - wt x (s.neg i) - wt y (s.neg i) ≤ s.R u v i := by
  have aa := pos_ge h i false false
  have ab := pos_ge h i false true
  have ba := pos_ge h i true false
  have bb := pos_ge h i true true
  have hp := h.unit i
  simp only [TwoCellScreen.piece, Bool.false_eq_true, ↓reduceIte] at aa ab ba bb
  dsimp only [TwoCellScreen.r, TwoCellScreen.R]
  refine ⟨by linarith only [aa, pos_nn s u v i true false, pos_nn s u v i false true],
    by linarith only [bb], ?_⟩
  have he : s.mean u v i = wt (s.part i u) s.δ + wt (s.part i v) s.δ := rfl
  have e : -s.mean u v i - wt (s.part i u) (s.neg i) - wt (s.part i v) (s.neg i) =
      s.mean u v i * (mass (s.part i u) + mass (s.part i v))^2 -
      2*(mass (s.part i u) + mass (s.part i v))*(wt (s.part i u) s.δ + wt (s.part i v) s.δ) -
      (mass (s.part i u) + mass (s.part i v))*(wt (s.part i u) (s.neg i) + wt (s.part i v) (s.neg i)) := by
    rw [hp, he]; ring
  rw [e]
  linarith only [aa,ab,ba,bb]

private theorem cell_tests (h : AdmissibleTwoCellScreen u v s) (i : Bool) :
    let x := s.part i u
    let y := s.part i v
    s.H (B i) (B i) ≤ wt y (s.d i) + mass y * wt y (s.contact i) + s.r u v i y ∧
    s.H (C i) (C i) ≤ wt x (s.d i) + wt y (s.d i) +
      (mass x + mass y) * (wt x (s.contact i) + wt y (s.contact i)) +
      ((mass x + mass y)^2 * s.mean u v i - 2*(mass x + mass y)*s.mean u v i) := by
  have hb := h.psd (B i)
  have hc := h.psd (C i)
  cases i <;>
    simp [TwoCellScreen.correction, TwoCellScreen.diagonal, TwoCellScreen.off,
      TwoCellScreen.r, total, C, A, B, TwoCellScreen.mean] at hb hc ⊢ <;>
    constructor <;> linarith only [hb,hc]

private theorem cell_bounds (h : AdmissibleTwoCellScreen u v s) (i : Bool) :
    let y := s.part i v
    s.H (C i) (C i) ≤ s.cost u v i ∧
    s.H (B i) (B i) ≤ s.W u v i ∧
    wt y (s.d i) ≤ s.W u v i ∧
    wt y (s.d i) - s.r u v i (s.part i u) ≤ s.W u v i ∧
    wt (s.part i u) (s.contact i) ≤ s.cost u v i := by
  obtain ⟨_,na,ma,da,ea,_,_⟩ := signed_data h i false
  obtain ⟨_,nb,mb,db,eb,_,_⟩ := signed_data h i true
  simp only [TwoCellScreen.piece, Bool.false_eq_true, ↓reduceIte] at na ma da ea nb mb db eb
  obtain ⟨ra,rb,rc⟩ := residual_bounds h i
  obtain ⟨hb,hc⟩ := cell_tests h i
  rw [h.unit i] at hc
  have ha : 0 ≤ mass (s.part i u) := integral_nonneg (piece_data h i false).2.1
  have hl : 0 ≤ mass (s.part i v) := integral_nonneg (piece_data h i true).2.1
  have hu := h.unit i
  have hr : 0 ≤ s.R u v i := by
    unfold TwoCellScreen.R
    exact add_nonneg (add_nonneg (add_nonneg (pos_nn ..) (pos_nn ..)) (pos_nn ..)) (pos_nn ..)
  have hw : wt (s.part i v) (s.d i) + wt (s.part i v) (s.μ i) + s.pos u v i true true ≤
      s.W u v i := by
    unfold TwoCellScreen.W
    linarith only [ra, mul_le_mul_of_nonneg_right (show mass (s.part i u) ≤ 1 by linarith) na]
  refine ⟨by unfold TwoCellScreen.cost; linarith only [ea,eb,hc,rc], ?_,
    by linarith only [hw,mb,pos_nn s u v i true true], ?_, ?_⟩
  · rw [← sub_eq_iff_eq_add.mpr eb] at hb
    linarith only [hb,rb,hw,mul_le_mul_of_nonneg_right (show mass (s.part i v) ≤ 1 by linarith) mb]
  · unfold TwoCellScreen.W
    linarith only [mb,na,hr]
  · unfold TwoCellScreen.cost
    linarith only [ea,na,da,db,mb,hr]

private theorem core_test (h : AdmissibleTwoCellScreen u v s) (hm : mass u = 151/150) :
    s.H U U ≤ s.Y u v + s.S u/150 - total (s.W u v) ∧ s.S u ≤ s.Y u v := by
  have ht := h.psd U
  have ex (i : Bool) : wt (s.part i u) (s.μ i) =
      wt (s.part i u) (s.contact i) + wt (s.part i u) (s.neg i) :=
    (signed_data h i false).2.2.2.2.1
  have hs := (mass_total h).trans hm
  constructor
  · have hu (i : Bool) : U i = (1,0) := by cases i <;> simp [U, A]
    simp only [TwoCellScreen.correction, TwoCellScreen.diagonal, TwoCellScreen.off, total,
      hu, one_pow, one_mul, zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul, add_zero, hs] at ht
    unfold TwoCellScreen.Y TwoCellScreen.S total TwoCellScreen.cost TwoCellScreen.W TwoCellScreen.r
    linarith only [ht, ex false, ex true]
  · exact add_le_add (cell_bounds h false).2.2.2.2 (cell_bounds h true).2.2.2.2

private theorem cross_data (h : AdmissibleTwoCellScreen u v s) (i : Bool) :
    let y := s.part i v
    wt y (s.d i) = s.H (B i) (C i) - s.H (B i) (C (!i)) + wt y s.δ ∧
    wt y (s.contact i) = 2*s.H (B i) (C (!i)) - s.b/2*mass y ∧
    wt (s.part i u) (s.contact i) =
      s.b - 2*s.H (B i) (C (!i)) - s.b/2*mass (s.part i u) := by
  have ha := (signed_data h i false).2.2.2.2.2.1
  obtain ⟨hb,hd⟩ := (signed_data h i true).2.2.2.2.2
  have he (w : V) : wt (s.part i v) (s.pot w) = s.H (B i) w := by rw [h.screen, loadB]
  have hf (w : V) : wt (s.part i u) (s.pot w) = s.H (A i) w := by rw [h.screen, loadA]
  simp only [TwoCellScreen.piece, Bool.false_eq_true, ↓reduceIte, he, hf] at ha hb hd
  have hc : s.b = 2*s.H (C i) (C (!i)) := by
    cases i
    · rfl
    · exact congrArg (2 * ·) (h.symmetric _ _)
  rw [show C i = A i + B i from rfl, map_add, LinearMap.add_apply] at hc
  exact ⟨hd,hb,by linarith only [ha,hc]⟩

private theorem form_cs (h : AdmissibleTwoCellScreen u v s) (x y : V) :
    (s.H x y)^2 ≤ s.H x x * s.H y y := by
  have hd := discrim_le_zero (a := s.H x x) (b := 2*s.H x y) (c := s.H y y) (fun t => by
    have hw := h.positive (t • x + y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h.symmetric y x] at hw
    linarith only [hw])
  unfold discrim at hd
  linarith only [hd]

private theorem cross_cs {X Y a b c d z : ℝ}
    (h₁ : X^2 ≤ a*d) (h₂ : Y^2 ≤ b*c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hz : 0 ≤ z) (he : (a+b)*(c+d) ≤ z^2) :
    -(X+Y) ≤ z ∧ X+Y ≤ z := by
  have hxy : 2*X*Y ≤ a*c+b*d := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [sq_nonneg (a*c-b*d),
      mul_le_mul h₁ h₂ (sq_nonneg _) (mul_nonneg ha hd)]
  have hl : (X+Y)^2 ≤ z^2 := by linarith only [he,h₁,h₂,hxy]
  exact ⟨le_of_sq_le_sq (by simpa only [neg_sq] using hl) hz, le_of_sq_le_sq hl hz⟩

private theorem eliminate_delta {l d δa δb own cross b w : ℝ}
    (hw : d - ((1-l)^2*(δa+δb) - 2*(1-l)*δa) ≤ w)
    (hb : 0 ≤ d + l*(2*cross-b/2*l) + (l^2*(δa+δb) - 2*l*δb))
    (hd : d = own - cross + δb) (hl : l ≤ 1) (hp : 0 ≤ l) :
    (1-l^2)*l^2*b/2 ≤ l^2*w - (2*l-1)*d + 2*(1-l)*l*(own + l*cross) := by
  have hq : 0 ≤ 1-l^2 := by nlinarith
  rw [show δb = d-own+cross by linarith only [hd]] at hw hb
  linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg l), mul_nonneg hq hb]

private theorem large_piece {l d own cross b w W D z : ℝ} (hl : 149/300 ≤ l) (hp : l < 1)
    (hd : 0 ≤ d) (hdw : d ≤ w) (hw : w ≤ W)
    (hb : (1-l^2)*l^2*b/2 ≤ l^2*w - (2*l-1)*d + 2*(1-l)*l*(own + l*cross))
    (hc : own^2+cross^2 ≤ D*W) (hz : 0 ≤ z) (he : z^2 = D*W)
    (hs : z < (1-l)*D) : b ≤ 8*z := by
  have hD : 0 < D := pos_of_mul_pos_right (hz.trans_lt hs) (by linarith)
  have hwz : W ≤ (1-l)*z := by
    apply le_of_mul_le_mul_left _ hD
    linarith only [he,mul_le_mul_of_nonneg_right hs.le hz]
  have hl0 : 0 < l := by linarith
  have hp0 : 0 < 1-l := by linarith
  have ht : own + l*cross ≤ 9/4*l*z := by
    apply le_of_sq_le_sq _ (by positivity)
    have hq : 1+l^2 ≤ (9/4*l)^2 := by nlinarith
    rw [← he] at hc
    linarith only [sq_nonneg (l*own-cross),mul_le_mul_of_nonneg_left hc
      (show 0 ≤ 1+l^2 by positivity), mul_le_mul_of_nonneg_right hq (sq_nonneg z)]
  have hw' : l^2*w - (2*l-1)*d ≤ 11/10*l^2*W := by
    have : 0 ≤ W := hd.trans (hdw.trans hw)
    have hq : 1-2*l ≤ l^2/10 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hq hd,
      mul_le_mul_of_nonneg_left (hdw.trans hw) (sq_nonneg l),
      mul_le_mul_of_nonneg_left hw (sq_nonneg l)]
  apply le_of_mul_le_mul_left _ (show 0 < (1-l^2)*l^2/2 by
    have : 0 < 1-l^2 := by nlinarith
    positivity)
  linarith only [hb, hw', mul_le_mul_of_nonneg_left hwz (sq_nonneg l),
    mul_le_mul_of_nonneg_left ht (mul_nonneg hp0.le hl0.le),
    mul_nonneg (show 0 ≤ 4*(1+l)-56/10 by linarith)
      (show 0 ≤ (1-l)*l^2*z by positivity)]

private theorem kernel_core (h : AdmissibleTwoCellScreen u v s) :
    s.K U U = energy u := by
  rw [h.coulomb, loadU]
  unfold wt field energy
  apply integral_congr_ae
  exact .of_forall fun x => by
    simp_rw [mul_comm (coulombHalf x _) (u x), mul_assoc, integral_const_mul]

private theorem kernel_small (h : AdmissibleTwoCellScreen u v s)
    (bound : ∀ x, 2*field u x ≤ 3*energy u) (i : Bool) :
    2*s.K (A i) (A (!i)) ≤ 3*energy u*mass (s.part i u) := by
  have e : U = A i + A (!i) := by cases i <;> simp [U,add_comm]
  have hn : 0 ≤ s.K (A i) (A i) := by
    rw [h.coulomb, loadA]
    have hp : ∀ x, 0 ≤ s.part i u x := (piece_data h i false).2.1
    exact integral_nonneg fun x => mul_nonneg (hp x) (integral_nonneg fun y =>
      mul_nonneg (by unfold coulombHalf; positivity) (hp y))
  have hm : 2*s.K (A i) U ≤ 3*energy u*mass (s.part i u) := by
    have hi := h.coulomb_int (A i) U
    rw [loadA,loadU] at hi
    rw [h.coulomb,loadA,loadU,wt,mass,← integral_const_mul,← integral_const_mul]
    refine integral_mono (hi.const_mul _) (((piece_data h i false).1).const_mul _) fun t => ?_
    have ht : 0 ≤ s.part i u t := (piece_data h i false).2.1 t
    linarith only [mul_le_mul_of_nonneg_left (bound t) ht]
  rw [e,map_add] at hm
  linarith only [hm,hn]

private theorem cross_small (h : AdmissibleTwoCellScreen u v s)
    (hm : mass u = 151/150) (bound : ∀ x, 2*field u x ≤ 3*energy u)
    (hy : s.Y u v < energy u) (i : Bool) {z : ℝ}
    (ht : mass (s.part i u)*energy u ≤ z)
    (hc : s.H (B false) (C true) + s.H (B true) (C false) ≤ z) :
    s.b ≤ 5*z + energy u/150 := by
  have hK : 2*s.K (A false) (A true) ≤ 3*z := by
    have hk := kernel_small h bound i
    cases i
    · exact hk.trans (by linarith only [ht])
    · rw [h.kernel_symm] at hk
      exact hk.trans (by linarith only [ht])
  have hu : s.H U U - s.K U U ≤ energy u/150 - total (s.W u v) := by
    rw [kernel_core h]
    linarith only [(core_test h hm).1,(core_test h hm).2,hy]
  have ha : 2*s.H (A false) (A true) ≤ 3*z + energy u/150 - total (s.W u v) := by
    simp only [U,map_add,LinearMap.add_apply,h.symmetric (A true) (A false),
      h.kernel_symm (A true) (A false)] at hu
    linarith only [hK,hu,h.dominates (A false),h.dominates (A true)]
  have hb : -(2*s.H (B false) (B true)) ≤ total (s.W u v) := by
    have hp := h.positive (B false + B true)
    simp only [map_add,LinearMap.add_apply,h.symmetric (B true) (B false)] at hp
    unfold total
    linarith only [hp,(cell_bounds h false).2.1,(cell_bounds h true).2.1]
  simp only [TwoCellScreen.b,C,map_add,LinearMap.add_apply,h.symmetric (B true) (A false),
    h.symmetric (B true) (B false)] at hc ⊢
  linarith only [ha,hb,hc]

private theorem cross_large (h : AdmissibleTwoCellScreen u v s)
    (hy : s.Y u v < energy u) (i : Bool) {z : ℝ}
    (ht : mass (s.part i u) ≤ 151/300)
    (hs : z < mass (s.part i u)*energy u)
    (hz : 0 ≤ z) (he : z^2 = energy u * total (s.W u v)) :
    s.b ≤ 8*z := by
  have hn (j : Bool) : 0 ≤ s.W u v j := (h.positive _).trans (cell_bounds h j).2.1
  have hw : s.W u v i ≤ total (s.W u v) := by
    cases i <;> unfold total <;> linarith only [hn false,hn true]
  have hc : s.H (C i) (C i) + s.H (C (!i)) (C (!i)) ≤ energy u := by
    have hsum := (add_le_add (cell_bounds h false).1 (cell_bounds h true).1).trans hy.le
    cases i
    · exact hsum
    · rw [add_comm]; exact hsum
  have hb := (cell_bounds h i).2.1
  have hcauchy : (s.H (B i) (C i))^2 + (s.H (B i) (C (!i)))^2 ≤
      energy u * total (s.W u v) := by
    have hmul := mul_le_mul hc (hb.trans hw) (h.positive _) ((h.positive _).trans (le_trans
      (le_add_of_nonneg_right (h.positive _)) hc))
    linarith only [hmul, form_cs h (B i) (C i),form_cs h (B i) (C (!i))]
  have hp := h.unit i
  have hl : 149/300 ≤ mass (s.part i v) := by linarith
  have hd0 : 0 ≤ energy u := integral_nonneg fun x => integral_nonneg fun y =>
    mul_nonneg (mul_nonneg (by unfold coulombHalf; positivity) (h.core x)) (h.core y)
  have ht0 : 0 < mass (s.part i u) := pos_of_mul_pos_left (hz.trans_lt hs) hd0
  have hd : 0 ≤ wt (s.part i v) (s.d i) := (signed_data h i true).2.2.2.1
  refine large_piece hl (by linarith) hd (cell_bounds h i).2.2.1 hw ?_ hcauchy hz he
    (by rw [show 1 - mass (s.part i v) = mass (s.part i u) by linarith]; exact hs)
  have hw' := (cell_bounds h i).2.2.2.1
  have hb' := (h.positive _).trans (cell_tests h i).1
  obtain ⟨hδ,hcontact,_⟩ := cross_data h i
  unfold TwoCellScreen.r TwoCellScreen.mean at hw' hb'
  rw [hcontact] at hb'
  rw [show mass (s.part i u) = 1-mass (s.part i v) by linarith] at hw'
  exact eliminate_delta hw' hb' hδ (by linarith) (by linarith)

/-- The only cloud inputs are its core mass and Newton potential bound. The
form hypotheses are imposed on the span of all four indicator functions. -/
theorem two_cell_compression (h : AdmissibleTwoCellScreen u v s)
    (hm : mass u = 151/150) (bound : ∀ x, 2 * field u x ≤ 3 * energy u)
    (hy : s.Y u v < energy u) :
    ∃ W z S : ℝ, 0 ≤ W ∧ 0 ≤ z ∧ z^2 = energy u * W ∧
      energy u ≤ s.Y u v + S/150 - W ∧ S ≤ 14*z + energy u/100 := by
  have hn (i : Bool) := (h.positive _).trans (cell_bounds h i).2.1
  have hw : 0 ≤ total (s.W u v) := add_nonneg (hn false) (hn true)
  have hc := add_le_add (cell_bounds h false).1 (cell_bounds h true).1
  have hd := ((add_nonneg (h.positive _) (h.positive _)).trans hc).trans hy.le
  let z := Real.sqrt (energy u * total (s.W u v))
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have he : z^2 = energy u * total (s.W u v) := Real.sq_sqrt (mul_nonneg hd hw)
  have hc' : s.H (C false) (C false) + s.H (C true) (C true) ≤ energy u := hc.trans hy.le
  have hb' := add_le_add (cell_bounds h false).2.1 (cell_bounds h true).2.1
  have hcs := cross_cs (form_cs h (B false) (C true)) (form_cs h (B true) (C false))
    (h.positive _) (h.positive _) (h.positive _) (h.positive _) hz
    (by rw [he,mul_comm (energy u) (total (s.W u v))]; exact mul_le_mul hb' hc' (add_nonneg (h.positive _) (h.positive _)) hw)
  refine ⟨_,z,s.S u,hw,hz,he,?_,?_⟩
  · exact (kernel_core h).symm.le.trans ((h.dominates U).trans (core_test h hm).1)
  have hsum := (mass_total h).trans hm
  obtain ⟨i,hi⟩ : ∃ i, mass (s.part i u) ≤ 151/300 := by
    by_cases ht : mass (s.part false u) ≤ 151/300
    · exact ⟨false,ht⟩
    · exact ⟨true,by linarith⟩
  have hb : s.b ≤ 8*z + energy u/150 := by
    rcases le_or_gt (mass (s.part i u)*energy u) z with ht | ht
    · linarith only [hz,cross_small h hm bound hy i ht hcs.2]
    · linarith only [hd,cross_large h hy i hi ht hz he]
  unfold TwoCellScreen.S total
  have hx := (cross_data h false).2.2
  have hy' := (cross_data h true).2.2
  simp only [Bool.not_false,Bool.not_true] at hx hy'
  linarith only [hx,hy',congrArg (s.b * ·) hsum,hcs.1,hb,hz,hd]

end PerdewSunSchurPSD.TwoDroplet
