module

public import FormalChemResearch.PerdewSunFx.LinearLift

public import FormalChemResearch.PerdewSunFx.RadialGrid

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

open Axis
abbrev Table := ℕ → ℕ → ℤ

@[expose] def penalty (g : Table) (i j : ℕ) : ℤ := -(2^44 + 220 + g i j)

@[expose] def centered (p : PanelEdge) (g : Table) (i j : ℕ) :=
  liftInt 61 (2^40+p.1) (2^40+p.2)
    (liftInt 60 (2^40-p.1) (2^40-p.2) (fun a => penalty g a j)) i

@[expose] def axisPair (q : PanelEdge) (active : Bool) : ℤ × ℤ :=
  if active then (q.1,q.2) else (2^40,2^40)

@[expose] def multiplyAxis (q : PanelEdge) (active : Bool) (f : ℕ → ℤ) :=
  liftInt 60 (axisPair q active).1 (axisPair q active).2 f

@[expose] def baseGrid (p q : PanelEdge) (inv : Bool) (g : Table) (i j : ℕ) : ℤ :=
  3 * multiplyAxis q inv (centered p g i) j +
  2 * 2^44 * 61 * 62 * 2^80 * multiplyAxis q (!inv) (fun _ => 1) j

noncomputable section
@[expose] def blendGrid (m n : ℕ) (g : Table) (x y : ℝ) :=
  blendRow m x (fun i => blendRow n y (fun j => g i j))

theorem centered_eq (p : PanelEdge) (g : Table) (x : ℝ) (j : ℕ) :
    blendRow 62 x (fun i => centered p g i j) =
      61*62*2^80*(1-interpolate p x)*(1+interpolate p x) *
        blendRow 60 x (fun i => penalty g i j) := by
  unfold centered
  rw [liftInt_value,liftInt_value]
  push_cast
  unfold interpolate
  ring

theorem multiplyAxis_eq (q : PanelEdge) (a : Bool) (y : ℝ) (f : ℕ → ℤ) :
    blendRow 61 y (fun j => multiplyAxis q a f j) =
      61*2^40*(if a then interpolate q y else 1)*blendRow 60 y (fun j => f j) := by
  rw [multiplyAxis,liftInt_value]
  congr 1
  cases a <;> simp [axisPair,interpolate] <;> ring

theorem penalized (g : Table) (x y : ℝ) :
    blendGrid 60 60 (penalty g) x y = -(2^44+220+blendGrid 60 60 g x y) := by
  have ha (f : ℕ → ℝ) (z : ℝ) : blendRow 60 z (fun i => -(2^44+220+f i)) =
      -(2^44+220+blendRow 60 z f) := by
    simp only [blendRow,mul_neg,mul_add,sum_neg_distrib,sum_add_distrib,
      ← sum_mul,weight_sum,one_mul]
  simp only [blendGrid,penalty,Int.cast_neg,Int.cast_add,Int.cast_pow,Int.cast_ofNat]
  simp_rw [ha]

theorem blend_affine (n : ℕ) (x a b : ℝ) (f : ℕ → ℝ) :
    blendRow n x (fun i => a*f i + b) = a*blendRow n x f + b := by
  simpa only [one_mul,blend_const] using blend_linear n x a 1 f (fun _ => b)

theorem blend_product (n : ℕ) (x a : ℝ) (f : ℕ → ℝ) :
    blendRow n x (fun i => a*f i) = a*blendRow n x f := by
  simpa using blend_affine n x a 0 f

theorem centered_blend (p : PanelEdge) (g : Table) (x y : ℝ) :
    blendGrid 62 60 (centered p g) x y =
      61*62*2^80*(1-interpolate p x)*(1+interpolate p x) * blendGrid 60 60 (penalty g) x y := by
  unfold blendGrid
  rw [blend_swap,blend_swap 60 60 x y]
  simp_rw [centered_eq,blend_product]

@[expose] def scaleGrid : ℝ := 3*61*61*62*2^120*2^44

theorem grid_formula (p q : PanelEdge) (inv : Bool) (g : Table) (x y : ℝ) :
    let r := interpolate p x
    let u := interpolate q y
    blendGrid 62 61 (baseGrid p q inv g) x y = scaleGrid *
      (2*(if inv then 1 else u)/3 - (if inv then u else 1)*(1-r)*(1+r)*
        (1+blendGrid 60 60 g x y/2^44+220/2^44)) := by
  dsimp only
  have row (i : ℕ) :
      blendRow 61 y (fun j => (baseGrid p q inv g i j:ℝ)) =
        (3 * (61*2^40*(if inv then interpolate q y else 1))) *
          blendRow 60 y (fun j => centered p g i j) +
        2*2^44*61*62*2^80 * (61*2^40*(if !inv then interpolate q y else 1)) := by
    simp only [baseGrid,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,blend_linear,
      multiplyAxis_eq,Int.cast_one,blend_const]
    ring
  rw [blendGrid]
  simp_rw [row,blend_affine]
  have he := centered_blend p g x y
  rw [penalized] at he
  unfold blendGrid at he
  rw [he]
  unfold scaleGrid blendGrid
  cases inv <;> simp only [Bool.false_eq_true,Bool.not_true,Bool.not_false,↓reduceIte] <;> ring

end
end FormalChemResearch.PerdewSunFx.D128
