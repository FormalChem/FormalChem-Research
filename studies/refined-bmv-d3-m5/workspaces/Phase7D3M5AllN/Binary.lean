import Formula

namespace RefinedBMV.Phase7H
set_option maxHeartbeats 2400000

noncomputable def evalB (f : Format) (i : Coord) (u : Bin) (x y : ℝ) : ℝ :=
  u.a.val f i * x^0 * y^5 +
  u.b.val f i * x^1 * y^4 +
  u.c.val f i * x^2 * y^3 +
  u.d.val f i * x^3 * y^2 +
  u.e.val f i * x^4 * y^1 +
  u.f.val f i * x^5 * y^0

theorem high_eval (f : Format) (i : Coord) (u : Bin) (x y : ℝ) :
    evalB f i (high u) x y = evalB f i u (x+y) y := by
  simp [evalB, high, Form.val]
  ring

theorem low_eval (f : Format) (i : Coord) (u : Bin) (x y : ℝ) :
    evalB f i (low u) x y = evalB f i u x (x+y) := by
  simp [evalB, low, Form.val]
  ring

theorem bp_sound (f : Format) (i : Coord) (hi : i.Valid)
    (t : Tree) (u : Bin) (h : bp f t u = true)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ evalB f i u x y := by
  induction t generalizing u x y with
  | leaf =>
    simp only [bp, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩ := h
    have ha' := Form.check_sound f u.a ha i hi
    have hb' := Form.check_sound f u.b hb i hi
    have hc' := Form.check_sound f u.c hc i hi
    have hd' := Form.check_sound f u.d hd i hi
    have he' := Form.check_sound f u.e he i hi
    have hf' := Form.check_sound f u.f hf i hi
    unfold evalB
    positivity
  | fork r l ihr ihl =>
    simp only [bp, Bool.and_eq_true] at h
    rcases le_total y x with hxy|hxy
    · have hp := ihr _ h.1 (x-y) y (by linarith) hy
      rwa [high_eval, sub_add_cancel] at hp
    · have hp := ihl _ h.2 x (y-x) hx (by linarith)
      rwa [low_eval, add_sub_cancel] at hp

theorem bin_sound (f : Format) (i : Coord) (hi : i.Valid)
    (u : Bin) (t : Hint) (h : checkBin f u t = true)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ evalB f i u x y := by
  cases t with
  | direct => exact bp_sound f i hi .leaf u h x y hx hy
  | split a b t =>
    simp only [checkBin, Bool.and_eq_true, Nat.ble_eq] at h
    have ha : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
    have hb : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
    have e (z w : ℝ) : evalB f i (scaled u a b) z w = evalB f i u (a*z) (b*w) := by
      simp [evalB, scaled, Form.val]
      ring
    have hp := bp_sound f i hi t _ h.2 (x/a) (y/b) (by positivity) (by positivity)
    rwa [e, mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hb.ne'] at hp

noncomputable def evalGrid (f : Format) (i : Coord) (g : Grid) (s t v w : ℝ) : ℝ :=
  evalB f i g.a v w * s^0 * t^5 +
  evalB f i g.b v w * s^1 * t^4 +
  evalB f i g.c v w * s^2 * t^3 +
  evalB f i g.d v w * s^3 * t^2 +
  evalB f i g.e v w * s^4 * t^1 +
  evalB f i g.f v w * s^5 * t^0

theorem block_sound (f : Format) (i : Coord) (hi : i.Valid)
    (g : Grid) (t : Six Hint) (h : block f g t = true)
    (s d v w : ℝ) (hs : 0 ≤ s) (hd' : 0 ≤ d) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ evalGrid f i g s d v w := by
  simp only [block, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩ := h
  have ha'₁ := bin_sound f i hi _ _ ha v w hv hw
  have hb'₁ := bin_sound f i hi _ _ hb v w hv hw
  have hc'₁ := bin_sound f i hi _ _ hc v w hv hw
  have hd'₁ := bin_sound f i hi _ _ hd v w hv hw
  have he'₁ := bin_sound f i hi _ _ he v w hv hw
  have hf'₁ := bin_sound f i hi _ _ hf v w hv hw
  unfold evalGrid
  positivity

theorem transpose_eval (f : Format) (i : Coord) (g : Grid) (s d v w : ℝ) :
    evalGrid f i (transpose g) v w s d = evalGrid f i g s d v w := by
  unfold evalGrid transpose evalB
  dsimp
  ring

theorem patch_sound (f : Format) (i : Coord) (hi : i.Valid)
    (t : Patch) (g : Grid) (h : patches f t g = true)
    (s d v w : ℝ) (hs : 0 ≤ s) (hd : 0 ≤ d) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ evalGrid f i g s d v w := by
  induction t generalizing g v w with
  | leaf t =>
    rw [← transpose_eval]
    exact block_sound f i hi _ t h v w s d hv hw hs hd
  | fork r l ihr ihl =>
    simp only [patches, Bool.and_eq_true] at h
    rcases le_total w v with hsw|hsw
    · have hp := ihr _ h.1 (v-w) w (by linarith) hw
      simpa only [evalGrid, Six.map, high_eval, sub_add_cancel] using hp
    · have hp := ihl _ h.2 v (w-v) hv (by linarith)
      simpa only [evalGrid, Six.map, low_eval, add_sub_cancel] using hp

end RefinedBMV.Phase7H
