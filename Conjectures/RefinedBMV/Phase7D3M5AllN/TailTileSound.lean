import TailTile

namespace RefinedBMV.Phase7H.Newton.Sweep.Tile
set_option maxHeartbeats 4000000

variable {f : Format} {M : ℝ}

noncomputable def evalB (u : RRow) (x y : ℝ) : ℝ :=
  u.a * x^0 * y^5 +
  u.b * x^1 * y^4 +
  u.c * x^2 * y^3 +
  u.d * x^3 * y^2 +
  u.e * x^4 * y^1 +
  u.f * x^5 * y^0

theorem high_eval (u : RRow) (x y : ℝ) :
    evalB (realhigh u) x y = evalB u (x+y) y := by
  simp [evalB, realhigh, scale]
  ring

theorem low_eval (u : RRow) (x y : ℝ) :
    evalB (reallow u) x y = evalB u x (x+y) := by
  simp [evalB, reallow, scale]
  ring

noncomputable def evalGrid (g : RMatrix) (s t v w : ℝ) : ℝ :=
  evalB g.a v w * s^0 * t^5 +
  evalB g.b v w * s^1 * t^4 +
  evalB g.c v w * s^2 * t^3 +
  evalB g.d v w * s^3 * t^2 +
  evalB g.e v w * s^4 * t^1 +
  evalB g.f v w * s^5 * t^0

theorem transpose_eval (g : RMatrix) (s d v w : ℝ) :
    evalGrid (realtranspose g) v w s d = evalGrid g s d v w := by
  unfold evalGrid realtranspose evalB
  dsimp
  ring

noncomputable def quintic (g : RMatrix) (s v w : ℝ) : ℝ :=
  g.a.a * s^0 * v^0 * w^5 +
  g.a.b * s^0 * v^1 * w^4 +
  g.a.c * s^0 * v^2 * w^3 +
  g.a.d * s^0 * v^3 * w^2 +
  g.a.e * s^0 * v^4 * w^1 +
  g.a.f * s^0 * v^5 * w^0 +
  g.b.a * s^1 * v^0 * w^4 +
  g.b.b * s^1 * v^1 * w^3 +
  g.b.c * s^1 * v^2 * w^2 +
  g.b.d * s^1 * v^3 * w^1 +
  g.b.e * s^1 * v^4 * w^0 +
  g.c.a * s^2 * v^0 * w^3 +
  g.c.b * s^2 * v^1 * w^2 +
  g.c.c * s^2 * v^2 * w^1 +
  g.c.d * s^2 * v^3 * w^0 +
  g.d.a * s^3 * v^0 * w^2 +
  g.d.b * s^3 * v^1 * w^1 +
  g.d.c * s^3 * v^2 * w^0 +
  g.e.a * s^4 * v^0 * w^1 +
  g.e.b * s^4 * v^1 * w^0 +
  g.f.a * s^5 * v^0 * w^0

theorem lift_eval (g : RMatrix) (u : Factor) (s v w : ℝ) :
    evalGrid (realliftGrid g u) s 1 v w = quintic g (s*u.eval v w) v w := by
  cases u <;> simp [evalGrid, evalB, realliftGrid, quintic, Factor.eval, scale] <;> ring


theorem bp_sound (hm : 0 ≤ M) (t : Tree) {u : Row} {z : RRow}
    (ok : LineOK f M u z) (h : bp f t u = true)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ evalB z x y := by
  induction t generalizing u z x y with
  | leaf =>
    simp only [bp, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩ := h
    obtain ⟨a,b,c,d,e,g⟩ := ok
    have := a.nonneg ha hm
    have := b.nonneg hb hm
    have := c.nonneg hc hm
    have := d.nonneg hd hm
    have := e.nonneg he hm
    have := g.nonneg hf hm
    unfold evalB
    positivity
  | fork r l ihr ihl =>
    simp only [bp, Bool.and_eq_true] at h
    rcases le_total y x with hxy|hxy
    · have hp := ihr (high_ok ok) h.1 (x-y) y (by linarith) hy
      rwa [high_eval, sub_add_cancel] at hp
    · have hp := ihl (low_ok ok) h.2 x (y-x) hx (by linarith)
      rwa [low_eval, add_sub_cancel] at hp

theorem bin_sound (hm : 0 ≤ M) {u : Row} {z : RRow} (ok : LineOK f M u z)
    (t : Hint) (h : checkRow f u t = true)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ evalB z x y := by
  cases t with
  | direct => exact bp_sound hm .leaf ok h x y hx hy
  | split a b t =>
    simp only [checkRow, Bool.and_eq_true, Nat.ble_eq] at h
    have ha : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
    have hb : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
    have e (s w : ℝ) : evalB (realscaled z a b) s w = evalB z (a*s) (b*w) := by
      simp [evalB, realscaled, scale]
      ring
    have hp := bp_sound hm t (scaled_ok ok a b) h.2 (x/a) (y/b) (by positivity) (by positivity)
    rwa [e, mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hb.ne'] at hp

theorem block_sound (hm : 0 ≤ M) {g : Matrix} {z : RMatrix} (ok : GridOK f M g z)
    (t : Six Hint) (h : block f g t = true)
    (s d v w : ℝ) (hs : 0 ≤ s) (hd' : 0 ≤ d) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ evalGrid z s d v w := by
  simp only [block, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩ := h
  obtain ⟨a,b,c,i,e,j⟩ := ok
  have := bin_sound hm a _ ha v w hv hw
  have := bin_sound hm b _ hb v w hv hw
  have := bin_sound hm c _ hc v w hv hw
  have := bin_sound hm i _ hd v w hv hw
  have := bin_sound hm e _ he v w hv hw
  have := bin_sound hm j _ hf v w hv hw
  unfold evalGrid
  positivity

theorem patch_sound (hm : 0 ≤ M) (t : Patch) {g : Matrix} {z : RMatrix}
    (ok : GridOK f M g z) (h : patches f t g = true)
    (s d v w : ℝ) (hs : 0 ≤ s) (hd : 0 ≤ d) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ evalGrid z s d v w := by
  induction t generalizing g z v w with
  | leaf t =>
    rw [← transpose_eval]
    exact block_sound hm (transpose_ok ok) t h v w s d hv hw hs hd
  | fork r l ihr ihl =>
    simp only [patches, Bool.and_eq_true] at h
    rcases le_total w v with hsw|hsw
    · have hp := ihr (map_ok ok high_ok) h.1 (v-w) w (by linarith) hw
      simpa only [evalGrid, Six.map, high_eval, sub_add_cancel] using hp
    · have hp := ihl (map_ok ok low_ok) h.2 v (w-v) hv (by linarith)
      simpa only [evalGrid, Six.map, low_eval, add_sub_cancel] using hp

private theorem positive (hm : 0 ≤ M)
    {g : Matrix} {z : RMatrix} (ok : GridOK f M g z) (p : Program) (h : checkSlot f g p = true)
    (s v w : ℝ) (hs : 0 ≤ s) (hv : 0 < v) (hw : 0 < w) :
    0 ≤ quintic z s v w := by
  cases p with
  | binary t =>
    have he := block_sound hm (liftMatrix_ok ok .right) t h (s/w) 1 v w (by positivity) zero_le_one hv.le hw.le
    rwa [lift_eval, Factor.eval, div_mul_cancel₀ _ hw.ne'] at he
  | patch u t =>
    have hp : 0 < u.eval v w := by cases u <;> simp [Factor.eval] <;> positivity
    have he := patch_sound hm t (liftMatrix_ok ok u) h (s/u.eval v w) 1 v w (by positivity) zero_le_one hv.le hw.le
    rwa [lift_eval, div_mul_cancel₀ _ hp.ne'] at he

open Filter Topology in
theorem slot_sound (hm : 0 ≤ M)
    {g : Matrix} {z : RMatrix} (ok : GridOK f M g z) (p : Program) (h : checkSlot f g p = true)
    (s v w : ℝ) (hs : 0 ≤ s) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ quintic z s v w := by
  have hc : Continuous (fun eps : ℝ => quintic z s (v+eps) (w+eps)) := by
    unfold quintic
    fun_prop
  have ht := hc.continuousWithinAt (s := Set.Ioi (0:ℝ)) (x := 0)
  have hn : ∀ᶠ eps in 𝓝[>] (0:ℝ), 0 ≤ quintic z s (v+eps) (w+eps) := by
    filter_upwards [self_mem_nhdsWithin] with eps hz
    change 0 < eps at hz
    exact positive hm ok p h s _ _ hs (by linarith) (by linarith)
  simpa using ge_of_tendsto ht hn

end RefinedBMV.Phase7H.Newton.Sweep.Tile
