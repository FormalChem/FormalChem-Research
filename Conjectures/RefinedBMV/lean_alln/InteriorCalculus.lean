import BoundaryUniformForm

namespace RefinedBMV.AllNCubic
open Filter
open scoped Topology

noncomputable section

/-- x=n log(t/c), y=−n log(s/c); β=x+y and q=−y. -/
def Chart (x y : ℝ) := 0 < x+y ∧ y < 0

structure InteriorJet where
  val : ℝ → ℝ → ℝ
  dx : ℝ → ℝ → ℝ
  dy : ℝ → ℝ → ℝ
  xy : ℝ → ℝ → ℝ
  hx : ∀ x y, Chart x y → HasDerivAt (fun u => val u y) (dx x y) x
  hy : ∀ x y, Chart x y → HasDerivAt (val x) (dy x y) y
  hyx : ∀ x y, Chart x y → HasDerivAt (dx x) (xy x y) y
  hxy : ∀ x y, Chart x y → HasDerivAt (fun u => dy u y) (xy x y) x

namespace InteriorJet

def ofX (f : Jet) : InteriorJet where
  val x _ := f.val x
  dx x _ := f.d x
  dy _ _ := 0
  xy _ _ := 0
  hx x y h := f.hd x (by linarith [h.1,h.2])
  hy x y _ := hasDerivAt_const y (f.val x)
  hyx x y _ := hasDerivAt_const y (f.d x)
  hxy x _ _ := hasDerivAt_const x 0

def ofBeta (f : Jet) : InteriorJet where
  val x y := f.val (x+y)
  dx x y := f.d (x+y)
  dy x y := f.d (x+y)
  xy x y := f.dd (x+y)
  hx x y h := by simpa [Function.comp_def] using (f.hd _ h.1).comp x ((hasDerivAt_id x).add_const y)
  hy x y h := by simpa [Function.comp_def] using (f.hd _ h.1).comp y ((hasDerivAt_id y).const_add x)
  hxy x y h := by simpa [Function.comp_def] using (f.hdd _ h.1).comp x ((hasDerivAt_id x).add_const y)
  hyx x y h := by simpa [Function.comp_def] using (f.hdd _ h.1).comp y ((hasDerivAt_id y).const_add x)

def ofQ (f : Jet) : InteriorJet where
  val _ y := f.val (-y)
  dx _ _ := 0
  dy _ y := -f.d (-y)
  xy _ _ := 0
  hx x y _ := hasDerivAt_const x (f.val (-y))
  hy _ y h := by simpa [Function.comp_def] using (f.hd _ (neg_pos.mpr h.2)).comp y (hasDerivAt_id y).neg
  hxy x y _ := hasDerivAt_const x (-f.d (-y))
  hyx _ y _ := hasDerivAt_const y 0

def add (f g : InteriorJet) : InteriorJet where
  val x y := f.val x y + g.val x y
  dx x y := f.dx x y + g.dx x y
  dy x y := f.dy x y + g.dy x y
  xy x y := f.xy x y + g.xy x y
  hx x y h := (f.hx x y h).add (g.hx x y h)
  hy x y h := (f.hy x y h).add (g.hy x y h)
  hxy x y h := (f.hxy x y h).add (g.hxy x y h)
  hyx x y h := (f.hyx x y h).add (g.hyx x y h)

def mul (f g : InteriorJet) : InteriorJet where
  val x y := f.val x y * g.val x y
  dx x y := f.dx x y * g.val x y + f.val x y * g.dx x y
  dy x y := f.dy x y * g.val x y + f.val x y * g.dy x y
  xy x y := f.xy x y * g.val x y + f.dx x y * g.dy x y +
    (f.dy x y * g.dx x y + f.val x y * g.xy x y)
  hx x y h := (f.hx x y h).mul (g.hx x y h)
  hy x y h := (f.hy x y h).mul (g.hy x y h)
  hyx x y h := ((f.hyx x y h).mul (g.hy x y h)).add ((f.hy x y h).mul (g.hyx x y h))
  hxy x y h := by
    apply (((f.hxy x y h).mul (g.hx x y h)).add ((f.hx x y h).mul (g.hxy x y h))).congr_deriv
    ring

def smul (a : ℝ) (f : InteriorJet) : InteriorJet where
  val x y := a*f.val x y
  dx x y := a*f.dx x y
  dy x y := a*f.dy x y
  xy x y := a*f.xy x y
  hx x y h := (f.hx x y h).const_mul a
  hy x y h := (f.hy x y h).const_mul a
  hyx x y h := (f.hyx x y h).const_mul a
  hxy x y h := (f.hxy x y h).const_mul a

def sub (f g : InteriorJet) := f.add (g.smul (-1))

def rate (a b : ℝ) : InteriorJet where
  val x y := Real.exp (a*x+b*y)
  dx x y := a*Real.exp (a*x+b*y)
  dy x y := b*Real.exp (a*x+b*y)
  xy x y := a*b*Real.exp (a*x+b*y)
  hx x y _ := by simpa [mul_comm] using ((((hasDerivAt_id x).const_mul a).add_const (b*y)).exp)
  hy x y _ := by simpa [mul_comm] using ((((hasDerivAt_id y).const_mul b).const_add (a*x)).exp)
  hyx x y _ := by
    simpa [mul_assoc,mul_comm,mul_left_comm] using
      (((((hasDerivAt_id y).const_mul b).const_add (a*x)).exp).const_mul a)
  hxy x y _ := by
    simpa [mul_assoc,mul_comm,mul_left_comm] using
      (((((hasDerivAt_id x).const_mul a).add_const (b*y)).exp).const_mul b)

def sum {ι : Type*} (s : Finset ι) (f : ι → InteriorJet) : InteriorJet where
  val x y := ∑ i ∈ s, (f i).val x y
  dx x y := ∑ i ∈ s, (f i).dx x y
  dy x y := ∑ i ∈ s, (f i).dy x y
  xy x y := ∑ i ∈ s, (f i).xy x y
  hx x y h := HasDerivAt.fun_sum fun i _ => (f i).hx x y h
  hy x y h := HasDerivAt.fun_sum fun i _ => (f i).hy x y h
  hxy x y h := HasDerivAt.fun_sum fun i _ => (f i).hxy x y h
  hyx x y h := HasDerivAt.fun_sum fun i _ => (f i).hyx x y h

theorem xy_eq {f g : InteriorJet} (h : ∀ x y, Chart x y → f.val x y = g.val x y)
    (x y : ℝ) (hC : Chart x y) : f.xy x y = g.xy x y := by
  have hy (u : ℝ) (hu : Chart u y) : f.dy u y = g.dy u y := by
    apply (f.hy u y hu).unique
    apply (g.hy u y hu).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (show -u < y by linarith [hu.1]),gt_mem_nhds hu.2] with v hv hv'
    exact h u v ⟨by linarith,hv'⟩
  apply (f.hxy x y hC).unique
  apply (g.hxy x y hC).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show -y < x by linarith [hC.1])] with u hu
  exact hy u ⟨by linarith,hC.2⟩

end InteriorJet

theorem mixedAt_of_chart {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) (f : InteriorJet)
    (profile : ∀ s t, c < s → s < t → upperF n c s t = f.val (logGap n c t) (-logGap n c s))
    (h : ∀ x y, Chart x y → 0 ≤ f.xy x y) : mixedAt n c := by
  let X (t : ℝ) := logGap n c t
  let Y (s : ℝ) := -logGap n c s
  have chart {s t : ℝ} (hs : c < s) (ht : s < t) : Chart (X t) (Y s) := by
    have hq := logGap_pos hn hc hs
    have hb := logGap_pos hn (hc.trans hs) ht
    constructor
    · dsimp [X,Y,logGap] at *; linarith
    · exact neg_neg_of_pos hq
  have dx {t : ℝ} (ht : 0 < t) : HasDerivAt X ((n:ℝ)/t) t := by
    unfold X logGap
    simpa [div_eq_mul_inv] using (((Real.hasDerivAt_log ht.ne').sub_const (Real.log c)).const_mul (n:ℝ))
  refine ⟨fun s t => -((n:ℝ)/s)*f.dy (X t) (Y s),?_⟩
  intro s t hs ht
  have hC := chart hs ht
  constructor
  · apply HasDerivAt.congr_of_eventuallyEq (f := fun u => f.val (X t) (Y u))
    · simpa [Function.comp_def,mul_comm] using (f.hy _ _ hC).comp s (dx (hc.trans hs)).neg
    · filter_upwards [lt_mem_nhds hs,gt_mem_nhds ht] with u hu hut
      exact profile u t hu hut
  · refine ⟨_, ((f.hxy _ _ hC).comp t (dx ((hc.trans hs).trans ht))).const_mul (-((n:ℝ)/s)),?_⟩
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg (by positivity) (hc.trans hs).le))
      (mul_nonneg (h _ _ hC) (div_nonneg (by positivity) ((hc.trans hs).trans ht).le))

end
end RefinedBMV.AllNCubic
