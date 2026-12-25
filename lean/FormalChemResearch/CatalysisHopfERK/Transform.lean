module

public import FormalChemResearch.CatalysisHopfERK.Intervals

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

namespace Cert

abbrev Bounds := Nine → Nine → Bool → ℤ
def combine (f : Nine → ℤ) (g : Nine → Bool → ℤ) (b : Bool) :=
  sum9 fun i => edge b (f i) (g i false) (g i true)

theorem combine_sound (f : Nine → ℤ) {g : Nine → Bool → ℤ} {v : Nine → ℝ}
    (h : ∀ i, InBox (g i) (v i)) :
    InBox (combine f g) (∑ i, (f i : ℝ)*v i) := by
  simp only [InBox,combine,cast9]
  exact ⟨Finset.sum_le_sum fun i _ => (scale (h i) (f i)).1,
    Finset.sum_le_sum fun i _ => (scale (h i) (f i)).2⟩

def right (W : Bounds) (T : ZMat) : Bounds :=
  fun i j => combine (fun k => T k j) (W i)
def left (B : ZMat) (W : Bounds) : Bounds :=
  fun i j => combine (B i) (fun k => W k j)

def Contains (W : Bounds) (X : Block) := ∀ i j, InBox (W i j) (X i j)

theorem transform {X : Block} {W : Bounds} (hx : Contains W X) (B T : ZMat) :
    Contains (left B (right W T)) (realMat B * (X * realMat T)) := by
  have h (i j : Nine) : InBox (right W T i j) ((X * realMat T) i j) := by
    rw [Matrix.mul_apply]
    simp only [realMat, Matrix.of_apply, mul_comm (X i _)]
    exact combine_sound _ (hx i)
  intro i j
  rw [Matrix.mul_apply]
  exact combine_sound (B i) (fun k => h k j)

def inverseRow (B T : ZMat) (d : ℤ) (i : Nine) : Prop :=
  ∀ j : Nine, sum9 (fun k => T i k * B k j) = if i = j then d else 0

instance (B T : ZMat) (d : ℤ) (i : Nine) : Decidable (inverseRow B T d i) := by
  unfold inverseRow
  infer_instance

theorem inverse_sound {B T : ZMat} {d : ℤ} (h : ∀ i, inverseRow B T d i) :
    realMat T * realMat B = (d : ℝ) • (1 : Block) := by
  ext i j
  have eq := congrArg (fun x : ℤ => (x : ℝ)) (h i j)
  rw [cast9] at eq
  simpa [realMat,Matrix.mul_apply,Matrix.one_apply] using eq

def mag (a : Bool → ℤ) : ℤ := max (-a false) (a true)

def radius (W : Bounds) (i : Nine) :=
  sum9 fun j => if j = i then 0 else mag (W i j)

def strict (W : Bounds) (saddle : Bool) (i : Nine) : Prop :=
  if saddle && i == 0 then radius W i < W i i false else W i i true < -radius W i

instance (W : Bounds) (s : Bool) (i : Nine) : Decidable (strict W s i) := by
  unfold strict
  infer_instance

open FormalChem.Foundations.Gershgorin

theorem radius_bound {X : Block} {W : Bounds} (hx : Contains W X) (i : Nine) :
    rowRadius (X.map Complex.ofReal) i ≤ (radius W i : ℝ) := by
  rw [rowRadius,radius,cast9,← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte, Int.cast_zero, add_zero]
  apply Finset.sum_le_sum
  intro j hj
  simp only [ite_eq_right (Finset.mem_erase.mp hj).1,mag, Int.cast_max,Int.cast_neg,
    Matrix.map_apply,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_le,neg_le]
  exact ⟨le_max_of_le_left (neg_le_neg (hx i j).1),le_max_of_le_right (hx i j).2⟩

end Cert

end CatalysisHopfERK.ERK
