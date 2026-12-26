module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ4Scalar

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness
namespace MorseAnd2DLJ.Pilot
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

abbrev Row := List ℤ
def dot : Row → List ℝ → ℝ
  | a::r, q::z => a*q + dot r z
  | _, _ => 0

def plus : Row → Row → Row
  | [], s => s
  | r, [] => r
  | a::r, b::s => (a+b)::plus r s

def times (w : ℤ) (r : Row) : Row := r.map (w * ·)

theorem dot_plus (r s : Row) (z : List ℝ) :
    dot (plus r s) z = dot r z + dot s z := by
  induction r generalizing s z with
  | nil => cases z <;> simp [plus,dot]
  | cons a r ih =>
    cases s <;> cases z <;> simp [plus,dot,ih]; ring

theorem dot_times (w : ℤ) (r : Row) (z : List ℝ) :
    dot (times w r) z = w * dot r z := by
  unfold times
  induction r generalizing z with
  | nil => cases z <;> simp [dot]
  | cons a r ih => cases z <;> simp [dot,ih]; ring

def Valid (z : List ℝ) (r : Row) := 0 ≤ dot r z

theorem Valid.add {z : List ℝ} {r s : Row} (h : Valid z r) (g : Valid z s) :
    Valid z (plus r s) := by unfold Valid; rw [dot_plus]; exact add_nonneg h g

theorem Valid.mul {z : List ℝ} {r : Row} (h : Valid z r) (w : ℕ) :
    Valid z (times w r) := by
  unfold Valid; rw [dot_times]; exact mul_nonneg (by positivity) h

abbrev Bounds := List (ℤ × ℤ)
def Covers : Bounds → List ℝ → Prop
  | [], [] => True
  | (a,b)::rs, q::z => ((a:ℝ) ≤ (den:ℝ)^2*q ∧ (den:ℝ)^2*q ≤ b) ∧ Covers rs z
  | _, _ => False

def lower : Row → Bounds → ℤ
  | c::r, (a,b)::bs => min (c*a) (c*b) + lower r bs
  | _, _ => 0

theorem lower_sound (r : Row) {bs : Bounds} {z : List ℝ} (h : Covers bs z) :
    (lower r bs : ℝ) ≤ (den:ℝ)^2 * dot r z := by
  induction r generalizing bs z with
  | nil => cases bs <;> cases z <;> simp [dot, lower]
  | cons c r ih =>
    cases z with
    | nil => cases bs <;> simp [dot,lower,Covers] at *
    | cons q z =>
      cases bs with
      | nil => simp [Covers] at h
      | cons p bs =>
        obtain ⟨a,b⟩ := p
        simp only [Covers] at h
        simp only [lower,dot,Int.cast_add,Int.cast_min,Int.cast_mul,mul_add]
        apply add_le_add _ (ih h.2)
        rw [mul_left_comm]
        rcases le_total (0:ℝ) c with hc|hc
        · exact min_le_of_left_le (mul_le_mul_of_nonneg_left h.1.1 hc)
        · exact min_le_of_right_le (mul_le_mul_of_nonpos_left h.1.2 hc)

theorem contradiction {bs : Bounds} {z : List ℝ} {g : Row} (f : Row)
    (hc : Covers bs z) (hg : Valid z g) (hf : dot f z ≤ 0)
    (ht : 0 < lower (plus f (times (-1) g)) bs) : False := by
  have h := lower_sound (plus f (times (-1) g)) hc
  rw [dot_plus,dot_times] at h
  push_cast at h
  unfold Valid at hg
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (den:ℝ))
    (by linarith only [hg,hf] : dot f z + -1 * dot g z ≤ 0)))
    (lt_of_lt_of_le (by exact_mod_cast ht) h)

def Scalar.add (s t : Scalar) : Scalar :=
  ⟨s.c+t.c,s.x+t.x,s.y+t.y,s.u+t.u,s.v+t.v⟩

def Scalar.mul (s : Scalar) (w : ℕ) : Scalar :=
  ⟨w*s.c,w*s.x,w*s.y,w*s.u,w*s.v⟩

theorem scalarAdd {q : ℝ} {s t : Scalar} (h : 0 ≤ s.val q) (g : 0 ≤ t.val q) :
    0 ≤ (s.add t).val q := by
  convert add_nonneg h g using 1
  simp [Scalar.val,Scalar.add]; ring

theorem scalarMul {q : ℝ} {s : Scalar} (h : 0 ≤ s.val q) (w : ℕ) :
    0 ≤ (s.mul w).val q := by
  convert mul_nonneg (Nat.cast_nonneg (α := ℝ) w) h using 1
  simp [Scalar.val,Scalar.mul]; ring

theorem strong {q : ℝ} (h : ljPair q < -1/10) :
    0 ≤ (Scalar.mk (-1) 0 0 (-10) 0).val q := by
  norm_num [Scalar.val]; linarith

theorem tau_bounds {q : ℝ} (hq : 0 < q) (he : ljPair q < -1/10) :
    -8 ≤ tau q ∧ tau q ≤ 8 := by
  have h : 0 ≤ q⁻¹^3 := by positivity
  have he' : (q⁻¹^3)^2 - 2*q⁻¹^3 < -1/10 := by
    unfold ljPair at he; rwa [← pow_mul]
  unfold tau
  rw [show q⁻¹^6 = (q⁻¹^3)^2 by ring]
  constructor <;> nlinarith [sq_nonneg (q⁻¹^3 - 2)]

variable {z : List ℝ} {x y : ℝ} {r s t u v : Row}
theorem productRow {a b c d : ℤ}
    (hu : dot u z = 1) (hr : dot r z = x) (hs : dot s z = y) (ht : dot t z = x*y)
    (hx : 0 ≤ (a:ℝ)+b*x) (hy : 0 ≤ (c:ℝ)+d*y) :
    Valid z (plus (times (a*c) u) (plus (times (b*c) r)
      (plus (times (a*d) s) (times (b*d) t)))) := by
  unfold Valid
  simp only [dot_plus,dot_times,hu,hr,hs,ht,Int.cast_mul]
  convert mul_nonneg hx hy using 1
  ring

theorem orderRow {w : ℝ} {a b : ℤ}
    (hr : dot r z = x) (hs : dot s z = y) (ht : dot t z = x*w) (hv : dot v z = y*w)
    (ho : y ≤ x) (hw : 0 ≤ (a:ℝ)+b*w) :
    Valid z (plus (times a r) (plus (times (-a) s) (plus (times b t) (times (-b) v)))) := by
  unfold Valid
  simp only [dot_plus,dot_times,hr,hs,ht,hv,Int.cast_neg]
  convert mul_nonneg (sub_nonneg.mpr ho) hw using 1
  ring

theorem basicOrder (hr : dot r z = x) (hs : dot s z = y) (ho : y ≤ x) :
    Valid z (plus r (times (-1) s)) := by
  unfold Valid; rw [dot_plus,dot_times,hr,hs]; push_cast; linarith

theorem lo {a b : ℤ} (h : Inside a b x) : 0 ≤ ((-a:ℤ):ℝ)+den*x := by
  push_cast; linarith only [h.1]
theorem hi {a b : ℤ} (h : Inside a b x) : 0 ≤ (b:ℝ)+((-den:ℤ):ℝ)*x := by
  push_cast; linarith only [h.2]

theorem rectangle {a b c d : ℤ} (hx : Inside a b x) (hy : Inside c d y)
    (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (((a*c:ℤ):ℝ) ≤ (den:ℝ)^2*(x*y) ∧ (den:ℝ)^2*(x*y) ≤ ((b*d:ℤ):ℝ)) := by
  push_cast
  rw [show (den:ℝ)^2*(x*y) = (den*x)*(den*y) by ring]
  have h₁ : (0:ℝ) ≤ a := by exact_mod_cast ha
  have h₂ : (0:ℝ) ≤ c := by exact_mod_cast hc
  exact ⟨mul_le_mul hx.1 hy.1 h₂ (h₁.trans hx.1),
    mul_le_mul hx.2 hy.2 (h₂.trans hy.1) ((h₁.trans hx.1).trans hx.2)⟩

theorem scaled {a b : ℤ} {q : ℝ} (h : (a:ℝ) ≤ q ∧ q ≤ b) :
    (((den^2*a:ℤ):ℝ) ≤ (den:ℝ)^2*q ∧ (den:ℝ)^2*q ≤ ((den^2*b:ℤ):ℝ)) := by
  push_cast
  exact ⟨mul_le_mul_of_nonneg_left h.1 (sq_nonneg _), mul_le_mul_of_nonneg_left h.2 (sq_nonneg _)⟩

theorem scaledDist {a b : ℤ} {q : ℝ} (h : Inside a b q) :
    (((den*a:ℤ):ℝ) ≤ (den:ℝ)^2*q ∧ (den:ℝ)^2*q ≤ ((den*b:ℤ):ℝ)) := by
  push_cast; rw [sq, mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left h.1 den_pos.le, mul_le_mul_of_nonneg_left h.2 den_pos.le⟩


-- Both children contain the cutting plane and neither extends outside the parent.
theorem splitCover {a b t : ℤ} {q : ℝ} (ht : a < t ∧ t < b) :
    Inside a b q ↔ Inside a t q ∨ Inside t b q := by
  refine ⟨split t, ?_⟩
  have ha : (a:ℝ) ≤ t := by exact_mod_cast ht.1.le
  have hb : (t:ℝ) ≤ b := by exact_mod_cast ht.2.le
  rintro (h|h)
  · exact ⟨h.1,h.2.trans hb⟩
  · exact ⟨ha.trans h.1,h.2⟩

end
end MorseAnd2DLJ.Pilot
