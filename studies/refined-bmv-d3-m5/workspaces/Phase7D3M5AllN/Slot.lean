import Binary
import Mathlib.Topology.Instances.Real.Lemmas

namespace RefinedBMV.Phase7H
set_option maxHeartbeats 4000000

/-- A quintic only uses the triangular part of the coefficient table. -/
noncomputable def quintic (f : Format) (i : Coord) (g : Grid) (s v w : ℝ) : ℝ :=
  g.a.a.val f i * s^0 * v^0 * w^5 +
  g.a.b.val f i * s^0 * v^1 * w^4 +
  g.a.c.val f i * s^0 * v^2 * w^3 +
  g.a.d.val f i * s^0 * v^3 * w^2 +
  g.a.e.val f i * s^0 * v^4 * w^1 +
  g.a.f.val f i * s^0 * v^5 * w^0 +
  g.b.a.val f i * s^1 * v^0 * w^4 +
  g.b.b.val f i * s^1 * v^1 * w^3 +
  g.b.c.val f i * s^1 * v^2 * w^2 +
  g.b.d.val f i * s^1 * v^3 * w^1 +
  g.b.e.val f i * s^1 * v^4 * w^0 +
  g.c.a.val f i * s^2 * v^0 * w^3 +
  g.c.b.val f i * s^2 * v^1 * w^2 +
  g.c.c.val f i * s^2 * v^2 * w^1 +
  g.c.d.val f i * s^2 * v^3 * w^0 +
  g.d.a.val f i * s^3 * v^0 * w^2 +
  g.d.b.val f i * s^3 * v^1 * w^1 +
  g.d.c.val f i * s^3 * v^2 * w^0 +
  g.e.a.val f i * s^4 * v^0 * w^1 +
  g.e.b.val f i * s^4 * v^1 * w^0 +
  g.f.a.val f i * s^5 * v^0 * w^0

noncomputable def Factor.eval (v w : ℝ) : Factor → ℝ
  | .sum => v+w
  | .right => w
  | .left => v

theorem lift_eval (f : Format) (i : Coord) (g : Grid) (u : Factor) (s v w : ℝ) :
    evalGrid f i (liftGrid g u) s 1 v w = quintic f i g (s*u.eval v w) v w := by
  cases u <;> simp [evalGrid, evalB, liftGrid, quintic, Factor.eval, Form.val] <;> ring

private theorem positive (f : Format) (i : Coord) (hi : i.Valid)
    (g : Grid) (p : Program) (h : checkSlot f g p = true)
    (s v w : ℝ) (hs : 0 ≤ s) (hv : 0 < v) (hw : 0 < w) :
    0 ≤ quintic f i g s v w := by
  cases p with
  | binary t =>
    have he := block_sound f i hi _ t h (s/w) 1 v w (by positivity) zero_le_one hv.le hw.le
    rwa [lift_eval, Factor.eval, div_mul_cancel₀ _ hw.ne'] at he
  | patch u t =>
    have hp : 0 < u.eval v w := by cases u <;> simp [Factor.eval] <;> positivity
    have he := patch_sound f i hi t _ h (s/u.eval v w) 1 v w (by positivity) zero_le_one hv.le hw.le
    rwa [lift_eval, div_mul_cancel₀ _ hp.ne'] at he

open Filter Topology in
theorem slot_sound (f : Format) (i : Coord) (hi : i.Valid)
    (g : Grid) (p : Program) (h : checkSlot f g p = true)
    (s v w : ℝ) (hs : 0 ≤ s) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ quintic f i g s v w := by
  have hc : Continuous (fun z : ℝ => quintic f i g s (v+z) (w+z)) := by
    unfold quintic
    fun_prop
  have ht := hc.continuousWithinAt (s := Set.Ioi (0:ℝ)) (x := 0)
  have hn : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 ≤ quintic f i g s (v+z) (w+z) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    change 0 < z at hz
    exact positive f i hi g p h s _ _ hs (by linarith) (by linarith)
  simpa using ge_of_tendsto ht hn

end RefinedBMV.Phase7H
