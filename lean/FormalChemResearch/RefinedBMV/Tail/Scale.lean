module

public import FormalChemResearch.RefinedBMV.Tail.Tile

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Radix Newton

/-- A scale of zero selects the positive parameter 51 + M. -/
def dilate (f : Format) (k : ℕ) :=
  if k = 0 then plus (Radix.atom f 51 0 0) (Radix.atom f 1 1 0) else Radix.atom f k 0 0

def stretch (f : Format) (k : ℕ) (rotate : Bool) (z : Piece) : Piece :=
  let p := dilate f k
  if rotate then ⟨z.c,z.a,z.b,times z.p (power f p (z.a+z.b))⟩
  else ⟨z.a,z.b,z.c,times z.p (power f p z.a)⟩

def box (f : Format) (k d e : ℕ) (rotate : Bool) (zs : List Piece) :=
  passes f d e (zs.map (stretch f k rotate))

noncomputable section

def ratio (M : ℝ) (k : ℕ) := if k = 0 then 51+M else (k:ℝ)

def transform (rotate : Bool) (r : ℝ) (u : Value) : Value :=
  if rotate then fun a b c => u (b*r) (c*r) a else fun a b c => u (a*r) b c

theorem dilate_rep (f : Format) (M : ℝ) (k : ℕ) :
    Represents f (dilate f k) M 0 (ratio M k) := by
  unfold dilate ratio
  split
  · simpa using (atom_rep f M 0 51 0 0).add (atom_rep f M 0 1 1 0)
  · simpa using atom_rep f M 0 k 0 0

variable {f : Format} {M : ℝ} {zs : List Piece} {u : Value}

theorem stretch_rep (k : ℕ) (rotate : Bool) (hp : Encodes f M zs u) :
    Encodes f M (zs.map (stretch f k rotate)) (transform rotate (ratio M k) u) := by
  induction hp with
  | nil => cases rotate <;> exact Encodes.nil
  | @cons z zs x v hx _ ih =>
    rw [List.map_cons]
    cases rotate
    · convert Encodes.cons (z := stretch f k false z) (hx.mul ((dilate_rep f M k).pow z.a)) ih using 1
      ext
      simp only [stretch,transform,mul_pow,Bool.false_eq_true,↓reduceIte]
      ring
    · convert Encodes.cons (z := stretch f k true z) (hx.mul ((dilate_rep f M k).pow (z.a+z.b))) ih using 1
      ext
      simp [stretch,transform,mul_pow,pow_add]
      ring

open Filter Topology in
theorem from_box (hp : Encodes f M zs u) (hM : 0 ≤ M)
    {d e : ℕ} (hc : passes f d e zs = true)
    {s v w : ℝ} (hs : 0 ≤ s) (hv : 0 ≤ v) (hw : 0 ≤ w) : 0 ≤ u s v w := by
  have h : Continuous (fun t => u s t w) := by
    clear hc
    induction hp with
    | nil => exact continuous_const
    | cons _ _ ih => exact Continuous.add (by fun_prop) ih
  apply ge_of_tendsto (h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi v)))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h₁ : 0 < t := hv.trans_lt ht
  simpa only [div_mul_cancel₀ _ (show t+w ≠ 0 by positivity)] using
    pass_sound hp hM hc (div_nonneg hs (by positivity : 0 ≤ t+w)) h₁.le hw

theorem box_sound (hp : Encodes f M zs u) (hM : 0 ≤ M)
    {k d e : ℕ} {rotate : Bool} (hc : box f k d e rotate zs = true)
    {s v w : ℝ} (hs : 0 ≤ s) (hv : 0 ≤ v) (hw : 0 ≤ w) : 0 ≤ u s v w := by
  have h : 0 < ratio M k := by unfold ratio; split <;> positivity
  cases rotate
  · simpa [transform,h.ne'] using from_box (stretch_rep k false hp) hM hc
      (div_nonneg hs h.le) hv hw
  · simpa [transform,h.ne'] using from_box (stretch_rep k true hp) hM hc
      hw (div_nonneg hs h.le) (div_nonneg hv h.le)

theorem interior_direct {xs ys : Axis} {p : Panel} {qs : List Allocation} {i j : ℕ}
    (hc : ((remainder f xs ys p qs i j).all fun z => accept f z.p) = true) :
    Interior xs ys p qs i j := by
  intro M s v w hM hs hv hw
  exact sub_nonneg.mp (direct (remainder_encodes f M xs ys p qs i j) hM hc hs hv hw)

theorem interior_box {xs ys : Axis} {p : Panel} {qs : List Allocation} {i j k d e : ℕ}
    {rotate : Bool} (hc : box f k d e rotate (remainder f xs ys p qs i j) = true) :
    Interior xs ys p qs i j := by
  intro M s v w hM hs hv hw
  exact sub_nonneg.mp (box_sound (remainder_encodes f M xs ys p qs i j) hM hc hs hv hw)

end
end FormalChemResearch.RefinedBMV.Sweep
