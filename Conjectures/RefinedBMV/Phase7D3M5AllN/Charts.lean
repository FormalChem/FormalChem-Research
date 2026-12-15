import RadixCore
import Simplex

namespace RefinedBMV.Phase7H
noncomputable section

def On (p : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ s v w : ℝ, 0 ≤ s → 0 ≤ v → 0 ≤ w → p s v w

def Chart.atGaps (p : ℝ → ℝ → ℝ → Prop) (n b c y s v w : ℝ) : Chart → Prop
  | .first =>
    let l := (b-1)*n*y*(s+v)
    let m := b*(c-1)*n*y*v
    let r := b*c*w
    p (l+m+r) (m+r) r
  | .second =>
    let l := (b-1)*n*y*v
    let m := b*(c-1)*n*y*(s+v)
    let r := b*c*w
    p (l+m+r) (m+r) r
  | .c102 =>
    let l := b*(c-1)*y*s
    let m := b*(c-1)*y*v
    let r := (b*c-1)*w
    p (m+r) (l+m+r) r
  | .c120 =>
    let l := b*(c-1)*s
    let m := (b-1)*v
    let r := (b-1)*w
    p r (l+m+r) (m+r)
  | .c201 => p (v+w) w (s+v+w)
  | .c210 => p w (v+w) (s+v+w)
  | .c021 => p (s+v+w) w (v+w)

def Chart.Valid (q : Chart) (n b c y : ℝ) (f : ℝ → ℝ → ℝ → Prop) : Prop :=
  On (fun s v w => q.atGaps f n b c y s v w)

private theorem ordered (p : ℝ → ℝ → ℝ → Prop) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : On (fun s v w => p (a*s+b*v+c*w) (b*v+c*w) (c*w)))
    {x y z : ℝ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) : p x y z := by
  have hp := h ((x-y)/a) ((y-z)/b) (z/c) (div_nonneg (sub_nonneg.mpr hyx) ha.le)
    (div_nonneg (sub_nonneg.mpr hzy) hb.le) (div_nonneg hz hc.le)
  dsimp only at hp
  rw [mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hb.ne', mul_div_cancel₀ _ hc.ne',
    add_assoc, sub_add_cancel, sub_add_cancel] at hp
  exact hp

theorem chart_cover {n b c y : ℝ} (hn : 0 < n) (hb : 1 < b) (hc : 1 < c) (hy : 0 < y)
    {p : ℝ → ℝ → ℝ → Prop} (h : ∀ q : Chart, q.Valid n b c y p) : On p := by
  have h1 := sub_pos.mpr hb
  have h2 := sub_pos.mpr hc
  have h3 : 0 < b*c-1 := sub_pos.mpr (one_lt_mul_of_lt_of_le hb hc.le)
  have hb' : 0 < b := by linarith
  have hc' : 0 < c := by linarith
  have h012 : On (fun s v w =>
      p ((b-1)*n*y*s + b*(c-1)*n*y*v + b*c*w) (b*(c-1)*n*y*v+b*c*w) (b*c*w)) := by
    intro s v w hs hv hw
    rcases le_total v s with he|he
    · have hf := h .first (s-v) v w (sub_nonneg.mpr he) hv hw
      simpa only [Chart.atGaps, sub_add_cancel] using hf
    · have hf := h .second (v-s) s w (sub_nonneg.mpr he) hs hw
      simpa only [Chart.atGaps, sub_add_cancel] using hf
  have unit (f : ℝ → ℝ → ℝ → Prop) (hf : On (fun s v w => f (s+v+w) (v+w) w))
      {x y z : ℝ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) : f x y z :=
    ordered f zero_lt_one zero_lt_one zero_lt_one (by simpa only [one_mul]) hz hzy hyx
  intro X Y Z hX hY hZ
  rcases le_total Y X with hxy|hyx
  · rcases le_total Z Y with hyz|hzy
    · exact ordered p (by positivity) (by positivity) (by positivity) h012 hZ hyz hxy
    rcases le_total Z X with hxz|hzx
    · exact unit (fun i j k => p i k j) (h .c021) hY hzy hxz
    · exact unit (fun i j k => p j k i) (h .c201) hY hxy hzx
  · rcases le_total Z X with hxz|hzx
    · exact ordered (fun i j k => p j i k) (a := b*(c-1)*y) (b := b*(c-1)*y)
        (by positivity) (by positivity) h3 (h .c102) hZ hxz hyx
    rcases le_total Z Y with hyz|hzy
    · exact ordered (fun i j k => p k i j) (a := b*(c-1))
        (by positivity) h1 h1 (h .c120) hX hzx hyz
    · exact unit (fun i j k => p k j i) (h .c210) hX hyx hzy

def ChartRows (n b c y : ℝ) (w : Weights) : Prop :=
  ∀ q : Chart, q.Valid n b c y (fun i j k => Boundary (w.scale i j k))

theorem rows_of_charts {n b c y : ℝ} (hn : 0 < n) (hb : 1 < b) (hc : 1 < c) (hy : 0 < y)
    {w : Weights} (h : ChartRows n b c y w) : Rows w :=
  chart_cover hn hb hc hy h

theorem rows_of_mul {w : Weights} {d : ℝ} (hd : 0 < d) (hr : Rows (w.mul d)) : Rows w := by
  intro x y z hx hy hz
  have h := hr x y z hx hy hz
  simp only [Boundary, row113, row122, row131, row212, row221, row311,
    Weights.scale, Weights.mul] at h ⊢
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply nonneg_of_mul_nonneg_right _ hd <;>
    linarith only [h1,h2,h3,h4,h5,h6]

end
end RefinedBMV.Phase7H
