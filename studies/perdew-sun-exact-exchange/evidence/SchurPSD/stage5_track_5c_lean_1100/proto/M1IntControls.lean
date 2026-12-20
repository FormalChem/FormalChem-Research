import M1IntBernsteinReal
import M1IntD4G10999
import M1IntD4G1105
import M1IntD4G1115
import M1IntD6G10999
import M1IntD6G1105
import M1IntD6G1115
import M1IntD8G10999
import M1IntD8G1105
import M1IntD8G1115
import M1IntD10G10999
import M1IntD10G1105
import M1IntD10G1115
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2400000
noncomputable section
open PerdewSunSchurPSD.M1IntCore
namespace PerdewSunSchurPSD.M1Controls
theorem columns4 (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    positiveColumns x 5 M1IntD4G10999.T := by
  have h₀ := hx.1
  have h₁ := sub_nonneg.mpr hx.2
  constructor
  · have h : 0 ≤ (1:ℝ)*x^0*(1-x)^4 := by positivity
    refine le_trans h (le_of_eq ?_)
    norm_num [M1IntD4G10999.T,evalZ,evalR,headZ]; ring
  constructor
  · have h : 0 ≤ (4:ℝ)*x^1*(1-x)^3 := by positivity
    refine le_trans h (le_of_eq ?_)
    norm_num [M1IntD4G10999.T,evalZ,evalR,headZ]; ring
  constructor
  · have h : 0 ≤ (6:ℝ)*x^2*(1-x)^2 := by positivity
    refine le_trans h (le_of_eq ?_)
    norm_num [M1IntD4G10999.T,evalZ,evalR,headZ]; ring
  constructor
  · have h : 0 ≤ (4:ℝ)*x^3*(1-x)^1 := by positivity
    refine le_trans h (le_of_eq ?_)
    norm_num [M1IntD4G10999.T,evalZ,evalR,headZ]; ring
  constructor
  · have h : 0 ≤ (1:ℝ)*x^4*(1-x)^0 := by positivity
    refine le_trans h (le_of_eq ?_)
    norm_num [M1IntD4G10999.T,evalZ,evalR,headZ]; ring
  trivial
theorem real_M1IntD4G10999 (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ evalTensor x y M1IntD4G10999.p0 ∧
    0 ≤ evalTensor x y M1IntD4G10999.p1 ∧
    0 ≤ evalTensor x y M1IntD4G10999.p2 ∧
    0 ≤ evalTensor x y M1IntD4G10999.p3 ∧
    0 ≤ evalTensor x y M1IntD4G10999.p4 ∧
    0 ≤ evalTensor x y M1IntD4G10999.p5 ∧
    0 ≤ evalTensor x y M1IntD4G10999.p6 ∧
    0 ≤ evalTensor x y M1IntD4G10999.p7 ∧
    0 ≤ evalTensor x y M1IntD4G10999.p8 ∧
    0 ≤ evalTensor x y M1IntD4G10999.p9 ∧
    0 ≤ evalTensor x y M1IntD4G10999.p10 ∧
    0 ≤ evalTensor x y M1IntD4G10999.p11 ∧
    0 ≤ evalTensor x y M1IntD4G10999.p12 ∧
    0 ≤ evalTensor x y M1IntD4G10999.p13 ∧
    0 ≤ evalTensor x y M1IntD4G10999.p14 ∧
    0 ≤ evalTensor x y M1IntD4G10999.p15 := by
  have ht : positiveColumns x 5 M1IntD4G10999.T := columns4 x hx
  have hu : positiveColumns y 5 M1IntD4G10999.T := columns4 y hy
  exact ⟨tensor_sound ht hu M1IntD4G10999.ok0,
    tensor_sound ht hu M1IntD4G10999.ok1,
    tensor_sound ht hu M1IntD4G10999.ok2,
    tensor_sound ht hu M1IntD4G10999.ok3,
    tensor_sound ht hu M1IntD4G10999.ok4,
    tensor_sound ht hu M1IntD4G10999.ok5,
    tensor_sound ht hu M1IntD4G10999.ok6,
    tensor_sound ht hu M1IntD4G10999.ok7,
    tensor_sound ht hu M1IntD4G10999.ok8,
    tensor_sound ht hu M1IntD4G10999.ok9,
    tensor_sound ht hu M1IntD4G10999.ok10,
    tensor_sound ht hu M1IntD4G10999.ok11,
    tensor_sound ht hu M1IntD4G10999.ok12,
    tensor_sound ht hu M1IntD4G10999.ok13,
    tensor_sound ht hu M1IntD4G10999.ok14,
    tensor_sound ht hu M1IntD4G10999.ok15⟩
theorem real_M1IntD4G1105 (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ evalTensor x y M1IntD4G1105.p0 ∧
    0 ≤ evalTensor x y M1IntD4G1105.p1 ∧
    0 ≤ evalTensor x y M1IntD4G1105.p2 ∧
    0 ≤ evalTensor x y M1IntD4G1105.p3 ∧
    0 ≤ evalTensor x y M1IntD4G1105.p4 ∧
    0 ≤ evalTensor x y M1IntD4G1105.p5 ∧
    0 ≤ evalTensor x y M1IntD4G1105.p6 ∧
    0 ≤ evalTensor x y M1IntD4G1105.p7 ∧
    0 ≤ evalTensor x y M1IntD4G1105.p8 ∧
    0 ≤ evalTensor x y M1IntD4G1105.p9 ∧
    0 ≤ evalTensor x y M1IntD4G1105.p10 ∧
    0 ≤ evalTensor x y M1IntD4G1105.p11 ∧
    0 ≤ evalTensor x y M1IntD4G1105.p12 ∧
    0 ≤ evalTensor x y M1IntD4G1105.p13 ∧
    0 ≤ evalTensor x y M1IntD4G1105.p14 ∧
    0 ≤ evalTensor x y M1IntD4G1105.p15 := by
  have ht : positiveColumns x 5 M1IntD4G1105.T := columns4 x hx
  have hu : positiveColumns y 5 M1IntD4G1105.T := columns4 y hy
  exact ⟨tensor_sound ht hu M1IntD4G1105.ok0,
    tensor_sound ht hu M1IntD4G1105.ok1,
    tensor_sound ht hu M1IntD4G1105.ok2,
    tensor_sound ht hu M1IntD4G1105.ok3,
    tensor_sound ht hu M1IntD4G1105.ok4,
    tensor_sound ht hu M1IntD4G1105.ok5,
    tensor_sound ht hu M1IntD4G1105.ok6,
    tensor_sound ht hu M1IntD4G1105.ok7,
    tensor_sound ht hu M1IntD4G1105.ok8,
    tensor_sound ht hu M1IntD4G1105.ok9,
    tensor_sound ht hu M1IntD4G1105.ok10,
    tensor_sound ht hu M1IntD4G1105.ok11,
    tensor_sound ht hu M1IntD4G1105.ok12,
    tensor_sound ht hu M1IntD4G1105.ok13,
    tensor_sound ht hu M1IntD4G1105.ok14,
    tensor_sound ht hu M1IntD4G1105.ok15⟩
theorem real_M1IntD4G1115 (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ evalTensor x y M1IntD4G1115.p0 ∧
    0 ≤ evalTensor x y M1IntD4G1115.p1 ∧
    0 ≤ evalTensor x y M1IntD4G1115.p2 ∧
    0 ≤ evalTensor x y M1IntD4G1115.p3 ∧
    0 ≤ evalTensor x y M1IntD4G1115.p4 ∧
    0 ≤ evalTensor x y M1IntD4G1115.p5 ∧
    0 ≤ evalTensor x y M1IntD4G1115.p6 ∧
    0 ≤ evalTensor x y M1IntD4G1115.p7 ∧
    0 ≤ evalTensor x y M1IntD4G1115.p8 ∧
    0 ≤ evalTensor x y M1IntD4G1115.p9 ∧
    0 ≤ evalTensor x y M1IntD4G1115.p10 ∧
    0 ≤ evalTensor x y M1IntD4G1115.p11 ∧
    0 ≤ evalTensor x y M1IntD4G1115.p12 ∧
    0 ≤ evalTensor x y M1IntD4G1115.p13 ∧
    0 ≤ evalTensor x y M1IntD4G1115.p14 ∧
    0 ≤ evalTensor x y M1IntD4G1115.p15 := by
  have ht : positiveColumns x 5 M1IntD4G1115.T := columns4 x hx
  have hu : positiveColumns y 5 M1IntD4G1115.T := columns4 y hy
  exact ⟨tensor_sound ht hu M1IntD4G1115.ok0,
    tensor_sound ht hu M1IntD4G1115.ok1,
    tensor_sound ht hu M1IntD4G1115.ok2,
    tensor_sound ht hu M1IntD4G1115.ok3,
    tensor_sound ht hu M1IntD4G1115.ok4,
    tensor_sound ht hu M1IntD4G1115.ok5,
    tensor_sound ht hu M1IntD4G1115.ok6,
    tensor_sound ht hu M1IntD4G1115.ok7,
    tensor_sound ht hu M1IntD4G1115.ok8,
    tensor_sound ht hu M1IntD4G1115.ok9,
    tensor_sound ht hu M1IntD4G1115.ok10,
    tensor_sound ht hu M1IntD4G1115.ok11,
    tensor_sound ht hu M1IntD4G1115.ok12,
    tensor_sound ht hu M1IntD4G1115.ok13,
    tensor_sound ht hu M1IntD4G1115.ok14,
    tensor_sound ht hu M1IntD4G1115.ok15⟩
theorem columns6 (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    positiveColumns x 7 M1IntD6G10999.T := by
  have h₀ := hx.1
  have h₁ := sub_nonneg.mpr hx.2
  constructor
  · have h : 0 ≤ (1:ℝ)*x^0*(1-x)^6 := by positivity
    refine le_trans h (le_of_eq ?_)
    norm_num [M1IntD6G10999.T,evalZ,evalR,headZ]; ring
  constructor
  · have h : 0 ≤ (6:ℝ)*x^1*(1-x)^5 := by positivity
    refine le_trans h (le_of_eq ?_)
    norm_num [M1IntD6G10999.T,evalZ,evalR,headZ]; ring
  constructor
  · have h : 0 ≤ (15:ℝ)*x^2*(1-x)^4 := by positivity
    refine le_trans h (le_of_eq ?_)
    norm_num [M1IntD6G10999.T,evalZ,evalR,headZ]; ring
  constructor
  · have h : 0 ≤ (20:ℝ)*x^3*(1-x)^3 := by positivity
    refine le_trans h (le_of_eq ?_)
    norm_num [M1IntD6G10999.T,evalZ,evalR,headZ]; ring
  constructor
  · have h : 0 ≤ (15:ℝ)*x^4*(1-x)^2 := by positivity
    refine le_trans h (le_of_eq ?_)
    norm_num [M1IntD6G10999.T,evalZ,evalR,headZ]; ring
  constructor
  · have h : 0 ≤ (6:ℝ)*x^5*(1-x)^1 := by positivity
    refine le_trans h (le_of_eq ?_)
    norm_num [M1IntD6G10999.T,evalZ,evalR,headZ]; ring
  constructor
  · have h : 0 ≤ (1:ℝ)*x^6*(1-x)^0 := by positivity
    refine le_trans h (le_of_eq ?_)
    norm_num [M1IntD6G10999.T,evalZ,evalR,headZ]; ring
  trivial
theorem real_M1IntD6G10999 (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ evalTensor x y M1IntD6G10999.p0 ∧
    0 ≤ evalTensor x y M1IntD6G10999.p1 ∧
    0 ≤ evalTensor x y M1IntD6G10999.p2 ∧
    0 ≤ evalTensor x y M1IntD6G10999.p3 ∧
    0 ≤ evalTensor x y M1IntD6G10999.p4 ∧
    0 ≤ evalTensor x y M1IntD6G10999.p5 ∧
    0 ≤ evalTensor x y M1IntD6G10999.p6 ∧
    0 ≤ evalTensor x y M1IntD6G10999.p7 ∧
    0 ≤ evalTensor x y M1IntD6G10999.p8 ∧
    0 ≤ evalTensor x y M1IntD6G10999.p9 ∧
    0 ≤ evalTensor x y M1IntD6G10999.p10 ∧
    0 ≤ evalTensor x y M1IntD6G10999.p11 ∧
    0 ≤ evalTensor x y M1IntD6G10999.p12 ∧
    0 ≤ evalTensor x y M1IntD6G10999.p13 ∧
    0 ≤ evalTensor x y M1IntD6G10999.p14 ∧
    0 ≤ evalTensor x y M1IntD6G10999.p15 := by
  have ht : positiveColumns x 7 M1IntD6G10999.T := columns6 x hx
  have hu : positiveColumns y 7 M1IntD6G10999.T := columns6 y hy
  exact ⟨tensor_sound ht hu M1IntD6G10999.ok0,
    tensor_sound ht hu M1IntD6G10999.ok1,
    tensor_sound ht hu M1IntD6G10999.ok2,
    tensor_sound ht hu M1IntD6G10999.ok3,
    tensor_sound ht hu M1IntD6G10999.ok4,
    tensor_sound ht hu M1IntD6G10999.ok5,
    tensor_sound ht hu M1IntD6G10999.ok6,
    tensor_sound ht hu M1IntD6G10999.ok7,
    tensor_sound ht hu M1IntD6G10999.ok8,
    tensor_sound ht hu M1IntD6G10999.ok9,
    tensor_sound ht hu M1IntD6G10999.ok10,
    tensor_sound ht hu M1IntD6G10999.ok11,
    tensor_sound ht hu M1IntD6G10999.ok12,
    tensor_sound ht hu M1IntD6G10999.ok13,
    tensor_sound ht hu M1IntD6G10999.ok14,
    tensor_sound ht hu M1IntD6G10999.ok15⟩
theorem real_M1IntD6G1105 (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ evalTensor x y M1IntD6G1105.p0 ∧
    0 ≤ evalTensor x y M1IntD6G1105.p1 ∧
    0 ≤ evalTensor x y M1IntD6G1105.p2 ∧
    0 ≤ evalTensor x y M1IntD6G1105.p3 ∧
    0 ≤ evalTensor x y M1IntD6G1105.p4 ∧
    0 ≤ evalTensor x y M1IntD6G1105.p5 ∧
    0 ≤ evalTensor x y M1IntD6G1105.p6 ∧
    0 ≤ evalTensor x y M1IntD6G1105.p7 ∧
    0 ≤ evalTensor x y M1IntD6G1105.p8 ∧
    0 ≤ evalTensor x y M1IntD6G1105.p9 ∧
    0 ≤ evalTensor x y M1IntD6G1105.p10 ∧
    0 ≤ evalTensor x y M1IntD6G1105.p11 ∧
    0 ≤ evalTensor x y M1IntD6G1105.p12 ∧
    0 ≤ evalTensor x y M1IntD6G1105.p13 ∧
    0 ≤ evalTensor x y M1IntD6G1105.p14 ∧
    0 ≤ evalTensor x y M1IntD6G1105.p15 := by
  have ht : positiveColumns x 7 M1IntD6G1105.T := columns6 x hx
  have hu : positiveColumns y 7 M1IntD6G1105.T := columns6 y hy
  exact ⟨tensor_sound ht hu M1IntD6G1105.ok0,
    tensor_sound ht hu M1IntD6G1105.ok1,
    tensor_sound ht hu M1IntD6G1105.ok2,
    tensor_sound ht hu M1IntD6G1105.ok3,
    tensor_sound ht hu M1IntD6G1105.ok4,
    tensor_sound ht hu M1IntD6G1105.ok5,
    tensor_sound ht hu M1IntD6G1105.ok6,
    tensor_sound ht hu M1IntD6G1105.ok7,
    tensor_sound ht hu M1IntD6G1105.ok8,
    tensor_sound ht hu M1IntD6G1105.ok9,
    tensor_sound ht hu M1IntD6G1105.ok10,
    tensor_sound ht hu M1IntD6G1105.ok11,
    tensor_sound ht hu M1IntD6G1105.ok12,
    tensor_sound ht hu M1IntD6G1105.ok13,
    tensor_sound ht hu M1IntD6G1105.ok14,
    tensor_sound ht hu M1IntD6G1105.ok15⟩
theorem real_M1IntD6G1115 (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ evalTensor x y M1IntD6G1115.p0 ∧
    0 ≤ evalTensor x y M1IntD6G1115.p1 ∧
    0 ≤ evalTensor x y M1IntD6G1115.p2 ∧
    0 ≤ evalTensor x y M1IntD6G1115.p3 ∧
    0 ≤ evalTensor x y M1IntD6G1115.p4 ∧
    0 ≤ evalTensor x y M1IntD6G1115.p5 ∧
    0 ≤ evalTensor x y M1IntD6G1115.p6 ∧
    0 ≤ evalTensor x y M1IntD6G1115.p7 ∧
    0 ≤ evalTensor x y M1IntD6G1115.p8 ∧
    0 ≤ evalTensor x y M1IntD6G1115.p9 ∧
    0 ≤ evalTensor x y M1IntD6G1115.p10 ∧
    0 ≤ evalTensor x y M1IntD6G1115.p11 ∧
    0 ≤ evalTensor x y M1IntD6G1115.p12 ∧
    0 ≤ evalTensor x y M1IntD6G1115.p13 ∧
    0 ≤ evalTensor x y M1IntD6G1115.p14 ∧
    0 ≤ evalTensor x y M1IntD6G1115.p15 := by
  have ht : positiveColumns x 7 M1IntD6G1115.T := columns6 x hx
  have hu : positiveColumns y 7 M1IntD6G1115.T := columns6 y hy
  exact ⟨tensor_sound ht hu M1IntD6G1115.ok0,
    tensor_sound ht hu M1IntD6G1115.ok1,
    tensor_sound ht hu M1IntD6G1115.ok2,
    tensor_sound ht hu M1IntD6G1115.ok3,
    tensor_sound ht hu M1IntD6G1115.ok4,
    tensor_sound ht hu M1IntD6G1115.ok5,
    tensor_sound ht hu M1IntD6G1115.ok6,
    tensor_sound ht hu M1IntD6G1115.ok7,
    tensor_sound ht hu M1IntD6G1115.ok8,
    tensor_sound ht hu M1IntD6G1115.ok9,
    tensor_sound ht hu M1IntD6G1115.ok10,
    tensor_sound ht hu M1IntD6G1115.ok11,
    tensor_sound ht hu M1IntD6G1115.ok12,
    tensor_sound ht hu M1IntD6G1115.ok13,
    tensor_sound ht hu M1IntD6G1115.ok14,
    tensor_sound ht hu M1IntD6G1115.ok15⟩
theorem columns8 (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    positiveColumns x 9 M1IntD8G10999.T := by
  have h₀ := hx.1
  have h₁ := sub_nonneg.mpr hx.2
  constructor
  · have h : 0 ≤ (1:ℝ)*x^0*(1-x)^8 := by positivity
    refine le_trans h (le_of_eq ?_)
    norm_num [M1IntD8G10999.T,evalZ,evalR,headZ]; ring
  constructor
  · have h : 0 ≤ (8:ℝ)*x^1*(1-x)^7 := by positivity
    refine le_trans h (le_of_eq ?_)
    norm_num [M1IntD8G10999.T,evalZ,evalR,headZ]; ring
  constructor
  · have h : 0 ≤ (28:ℝ)*x^2*(1-x)^6 := by positivity
    refine le_trans h (le_of_eq ?_)
    norm_num [M1IntD8G10999.T,evalZ,evalR,headZ]; ring
  constructor
  · have h : 0 ≤ (56:ℝ)*x^3*(1-x)^5 := by positivity
    refine le_trans h (le_of_eq ?_)
    norm_num [M1IntD8G10999.T,evalZ,evalR,headZ]; ring
  constructor
  · have h : 0 ≤ (70:ℝ)*x^4*(1-x)^4 := by positivity
    refine le_trans h (le_of_eq ?_)
    norm_num [M1IntD8G10999.T,evalZ,evalR,headZ]; ring
  constructor
  · have h : 0 ≤ (56:ℝ)*x^5*(1-x)^3 := by positivity
    refine le_trans h (le_of_eq ?_)
    norm_num [M1IntD8G10999.T,evalZ,evalR,headZ]; ring
  constructor
  · have h : 0 ≤ (28:ℝ)*x^6*(1-x)^2 := by positivity
    refine le_trans h (le_of_eq ?_)
    norm_num [M1IntD8G10999.T,evalZ,evalR,headZ]; ring
  constructor
  · have h : 0 ≤ (8:ℝ)*x^7*(1-x)^1 := by positivity
    refine le_trans h (le_of_eq ?_)
    norm_num [M1IntD8G10999.T,evalZ,evalR,headZ]; ring
  constructor
  · have h : 0 ≤ (1:ℝ)*x^8*(1-x)^0 := by positivity
    refine le_trans h (le_of_eq ?_)
    norm_num [M1IntD8G10999.T,evalZ,evalR,headZ]; ring
  trivial
theorem real_M1IntD8G10999 (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ evalTensor x y M1IntD8G10999.p0 ∧
    0 ≤ evalTensor x y M1IntD8G10999.p1 ∧
    0 ≤ evalTensor x y M1IntD8G10999.p2 ∧
    0 ≤ evalTensor x y M1IntD8G10999.p3 ∧
    0 ≤ evalTensor x y M1IntD8G10999.p4 ∧
    0 ≤ evalTensor x y M1IntD8G10999.p5 ∧
    0 ≤ evalTensor x y M1IntD8G10999.p6 ∧
    0 ≤ evalTensor x y M1IntD8G10999.p7 ∧
    0 ≤ evalTensor x y M1IntD8G10999.p8 ∧
    0 ≤ evalTensor x y M1IntD8G10999.p9 ∧
    0 ≤ evalTensor x y M1IntD8G10999.p10 ∧
    0 ≤ evalTensor x y M1IntD8G10999.p11 ∧
    0 ≤ evalTensor x y M1IntD8G10999.p12 ∧
    0 ≤ evalTensor x y M1IntD8G10999.p13 ∧
    0 ≤ evalTensor x y M1IntD8G10999.p14 ∧
    0 ≤ evalTensor x y M1IntD8G10999.p15 := by
  have ht : positiveColumns x 9 M1IntD8G10999.T := columns8 x hx
  have hu : positiveColumns y 9 M1IntD8G10999.T := columns8 y hy
  exact ⟨tensor_sound ht hu M1IntD8G10999.ok0,
    tensor_sound ht hu M1IntD8G10999.ok1,
    tensor_sound ht hu M1IntD8G10999.ok2,
    tensor_sound ht hu M1IntD8G10999.ok3,
    tensor_sound ht hu M1IntD8G10999.ok4,
    tensor_sound ht hu M1IntD8G10999.ok5,
    tensor_sound ht hu M1IntD8G10999.ok6,
    tensor_sound ht hu M1IntD8G10999.ok7,
    tensor_sound ht hu M1IntD8G10999.ok8,
    tensor_sound ht hu M1IntD8G10999.ok9,
    tensor_sound ht hu M1IntD8G10999.ok10,
    tensor_sound ht hu M1IntD8G10999.ok11,
    tensor_sound ht hu M1IntD8G10999.ok12,
    tensor_sound ht hu M1IntD8G10999.ok13,
    tensor_sound ht hu M1IntD8G10999.ok14,
    tensor_sound ht hu M1IntD8G10999.ok15⟩
theorem real_M1IntD8G1105 (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ evalTensor x y M1IntD8G1105.p0 ∧
    0 ≤ evalTensor x y M1IntD8G1105.p1 ∧
    0 ≤ evalTensor x y M1IntD8G1105.p2 ∧
    0 ≤ evalTensor x y M1IntD8G1105.p3 ∧
    0 ≤ evalTensor x y M1IntD8G1105.p4 ∧
    0 ≤ evalTensor x y M1IntD8G1105.p5 ∧
    0 ≤ evalTensor x y M1IntD8G1105.p6 ∧
    0 ≤ evalTensor x y M1IntD8G1105.p7 ∧
    0 ≤ evalTensor x y M1IntD8G1105.p8 ∧
    0 ≤ evalTensor x y M1IntD8G1105.p9 ∧
    0 ≤ evalTensor x y M1IntD8G1105.p10 ∧
    0 ≤ evalTensor x y M1IntD8G1105.p11 ∧
    0 ≤ evalTensor x y M1IntD8G1105.p12 ∧
    0 ≤ evalTensor x y M1IntD8G1105.p13 ∧
    0 ≤ evalTensor x y M1IntD8G1105.p14 ∧
    0 ≤ evalTensor x y M1IntD8G1105.p15 := by
  have ht : positiveColumns x 9 M1IntD8G1105.T := columns8 x hx
  have hu : positiveColumns y 9 M1IntD8G1105.T := columns8 y hy
  exact ⟨tensor_sound ht hu M1IntD8G1105.ok0,
    tensor_sound ht hu M1IntD8G1105.ok1,
    tensor_sound ht hu M1IntD8G1105.ok2,
    tensor_sound ht hu M1IntD8G1105.ok3,
    tensor_sound ht hu M1IntD8G1105.ok4,
    tensor_sound ht hu M1IntD8G1105.ok5,
    tensor_sound ht hu M1IntD8G1105.ok6,
    tensor_sound ht hu M1IntD8G1105.ok7,
    tensor_sound ht hu M1IntD8G1105.ok8,
    tensor_sound ht hu M1IntD8G1105.ok9,
    tensor_sound ht hu M1IntD8G1105.ok10,
    tensor_sound ht hu M1IntD8G1105.ok11,
    tensor_sound ht hu M1IntD8G1105.ok12,
    tensor_sound ht hu M1IntD8G1105.ok13,
    tensor_sound ht hu M1IntD8G1105.ok14,
    tensor_sound ht hu M1IntD8G1105.ok15⟩
theorem real_M1IntD8G1115 (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ evalTensor x y M1IntD8G1115.p0 ∧
    0 ≤ evalTensor x y M1IntD8G1115.p1 ∧
    0 ≤ evalTensor x y M1IntD8G1115.p2 ∧
    0 ≤ evalTensor x y M1IntD8G1115.p3 ∧
    0 ≤ evalTensor x y M1IntD8G1115.p4 ∧
    0 ≤ evalTensor x y M1IntD8G1115.p5 ∧
    0 ≤ evalTensor x y M1IntD8G1115.p6 ∧
    0 ≤ evalTensor x y M1IntD8G1115.p7 ∧
    0 ≤ evalTensor x y M1IntD8G1115.p8 ∧
    0 ≤ evalTensor x y M1IntD8G1115.p9 ∧
    0 ≤ evalTensor x y M1IntD8G1115.p10 ∧
    0 ≤ evalTensor x y M1IntD8G1115.p11 ∧
    0 ≤ evalTensor x y M1IntD8G1115.p12 ∧
    0 ≤ evalTensor x y M1IntD8G1115.p13 ∧
    0 ≤ evalTensor x y M1IntD8G1115.p14 ∧
    0 ≤ evalTensor x y M1IntD8G1115.p15 := by
  have ht : positiveColumns x 9 M1IntD8G1115.T := columns8 x hx
  have hu : positiveColumns y 9 M1IntD8G1115.T := columns8 y hy
  exact ⟨tensor_sound ht hu M1IntD8G1115.ok0,
    tensor_sound ht hu M1IntD8G1115.ok1,
    tensor_sound ht hu M1IntD8G1115.ok2,
    tensor_sound ht hu M1IntD8G1115.ok3,
    tensor_sound ht hu M1IntD8G1115.ok4,
    tensor_sound ht hu M1IntD8G1115.ok5,
    tensor_sound ht hu M1IntD8G1115.ok6,
    tensor_sound ht hu M1IntD8G1115.ok7,
    tensor_sound ht hu M1IntD8G1115.ok8,
    tensor_sound ht hu M1IntD8G1115.ok9,
    tensor_sound ht hu M1IntD8G1115.ok10,
    tensor_sound ht hu M1IntD8G1115.ok11,
    tensor_sound ht hu M1IntD8G1115.ok12,
    tensor_sound ht hu M1IntD8G1115.ok13,
    tensor_sound ht hu M1IntD8G1115.ok14,
    tensor_sound ht hu M1IntD8G1115.ok15⟩
theorem columns10 (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    positiveColumns x 11 M1IntD10G10999.T := by
  have h₀ := hx.1
  have h₁ := sub_nonneg.mpr hx.2
  constructor
  · have h : 0 ≤ (1:ℝ)*x^0*(1-x)^10 := by positivity
    refine le_trans h (le_of_eq ?_)
    norm_num [M1IntD10G10999.T,evalZ,evalR,headZ]; ring
  constructor
  · have h : 0 ≤ (10:ℝ)*x^1*(1-x)^9 := by positivity
    refine le_trans h (le_of_eq ?_)
    norm_num [M1IntD10G10999.T,evalZ,evalR,headZ]; ring
  constructor
  · have h : 0 ≤ (45:ℝ)*x^2*(1-x)^8 := by positivity
    refine le_trans h (le_of_eq ?_)
    norm_num [M1IntD10G10999.T,evalZ,evalR,headZ]; ring
  constructor
  · have h : 0 ≤ (120:ℝ)*x^3*(1-x)^7 := by positivity
    refine le_trans h (le_of_eq ?_)
    norm_num [M1IntD10G10999.T,evalZ,evalR,headZ]; ring
  constructor
  · have h : 0 ≤ (210:ℝ)*x^4*(1-x)^6 := by positivity
    refine le_trans h (le_of_eq ?_)
    norm_num [M1IntD10G10999.T,evalZ,evalR,headZ]; ring
  constructor
  · have h : 0 ≤ (252:ℝ)*x^5*(1-x)^5 := by positivity
    refine le_trans h (le_of_eq ?_)
    norm_num [M1IntD10G10999.T,evalZ,evalR,headZ]; ring
  constructor
  · have h : 0 ≤ (210:ℝ)*x^6*(1-x)^4 := by positivity
    refine le_trans h (le_of_eq ?_)
    norm_num [M1IntD10G10999.T,evalZ,evalR,headZ]; ring
  constructor
  · have h : 0 ≤ (120:ℝ)*x^7*(1-x)^3 := by positivity
    refine le_trans h (le_of_eq ?_)
    norm_num [M1IntD10G10999.T,evalZ,evalR,headZ]; ring
  constructor
  · have h : 0 ≤ (45:ℝ)*x^8*(1-x)^2 := by positivity
    refine le_trans h (le_of_eq ?_)
    norm_num [M1IntD10G10999.T,evalZ,evalR,headZ]; ring
  constructor
  · have h : 0 ≤ (10:ℝ)*x^9*(1-x)^1 := by positivity
    refine le_trans h (le_of_eq ?_)
    norm_num [M1IntD10G10999.T,evalZ,evalR,headZ]; ring
  constructor
  · have h : 0 ≤ (1:ℝ)*x^10*(1-x)^0 := by positivity
    refine le_trans h (le_of_eq ?_)
    norm_num [M1IntD10G10999.T,evalZ,evalR,headZ]; ring
  trivial
theorem real_M1IntD10G10999 (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ evalTensor x y M1IntD10G10999.p0 ∧
    0 ≤ evalTensor x y M1IntD10G10999.p1 ∧
    0 ≤ evalTensor x y M1IntD10G10999.p2 ∧
    0 ≤ evalTensor x y M1IntD10G10999.p3 ∧
    0 ≤ evalTensor x y M1IntD10G10999.p4 ∧
    0 ≤ evalTensor x y M1IntD10G10999.p5 ∧
    0 ≤ evalTensor x y M1IntD10G10999.p6 ∧
    0 ≤ evalTensor x y M1IntD10G10999.p7 ∧
    0 ≤ evalTensor x y M1IntD10G10999.p8 ∧
    0 ≤ evalTensor x y M1IntD10G10999.p9 ∧
    0 ≤ evalTensor x y M1IntD10G10999.p10 ∧
    0 ≤ evalTensor x y M1IntD10G10999.p11 ∧
    0 ≤ evalTensor x y M1IntD10G10999.p12 ∧
    0 ≤ evalTensor x y M1IntD10G10999.p13 ∧
    0 ≤ evalTensor x y M1IntD10G10999.p14 ∧
    0 ≤ evalTensor x y M1IntD10G10999.p15 := by
  have ht : positiveColumns x 11 M1IntD10G10999.T := columns10 x hx
  have hu : positiveColumns y 11 M1IntD10G10999.T := columns10 y hy
  exact ⟨tensor_sound ht hu M1IntD10G10999.ok0,
    tensor_sound ht hu M1IntD10G10999.ok1,
    tensor_sound ht hu M1IntD10G10999.ok2,
    tensor_sound ht hu M1IntD10G10999.ok3,
    tensor_sound ht hu M1IntD10G10999.ok4,
    tensor_sound ht hu M1IntD10G10999.ok5,
    tensor_sound ht hu M1IntD10G10999.ok6,
    tensor_sound ht hu M1IntD10G10999.ok7,
    tensor_sound ht hu M1IntD10G10999.ok8,
    tensor_sound ht hu M1IntD10G10999.ok9,
    tensor_sound ht hu M1IntD10G10999.ok10,
    tensor_sound ht hu M1IntD10G10999.ok11,
    tensor_sound ht hu M1IntD10G10999.ok12,
    tensor_sound ht hu M1IntD10G10999.ok13,
    tensor_sound ht hu M1IntD10G10999.ok14,
    tensor_sound ht hu M1IntD10G10999.ok15⟩
theorem real_M1IntD10G1105 (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ evalTensor x y M1IntD10G1105.p0 ∧
    0 ≤ evalTensor x y M1IntD10G1105.p1 ∧
    0 ≤ evalTensor x y M1IntD10G1105.p2 ∧
    0 ≤ evalTensor x y M1IntD10G1105.p3 ∧
    0 ≤ evalTensor x y M1IntD10G1105.p4 ∧
    0 ≤ evalTensor x y M1IntD10G1105.p5 ∧
    0 ≤ evalTensor x y M1IntD10G1105.p6 ∧
    0 ≤ evalTensor x y M1IntD10G1105.p7 ∧
    0 ≤ evalTensor x y M1IntD10G1105.p8 ∧
    0 ≤ evalTensor x y M1IntD10G1105.p9 ∧
    0 ≤ evalTensor x y M1IntD10G1105.p10 ∧
    0 ≤ evalTensor x y M1IntD10G1105.p11 ∧
    0 ≤ evalTensor x y M1IntD10G1105.p12 ∧
    0 ≤ evalTensor x y M1IntD10G1105.p13 ∧
    0 ≤ evalTensor x y M1IntD10G1105.p14 ∧
    0 ≤ evalTensor x y M1IntD10G1105.p15 := by
  have ht : positiveColumns x 11 M1IntD10G1105.T := columns10 x hx
  have hu : positiveColumns y 11 M1IntD10G1105.T := columns10 y hy
  exact ⟨tensor_sound ht hu M1IntD10G1105.ok0,
    tensor_sound ht hu M1IntD10G1105.ok1,
    tensor_sound ht hu M1IntD10G1105.ok2,
    tensor_sound ht hu M1IntD10G1105.ok3,
    tensor_sound ht hu M1IntD10G1105.ok4,
    tensor_sound ht hu M1IntD10G1105.ok5,
    tensor_sound ht hu M1IntD10G1105.ok6,
    tensor_sound ht hu M1IntD10G1105.ok7,
    tensor_sound ht hu M1IntD10G1105.ok8,
    tensor_sound ht hu M1IntD10G1105.ok9,
    tensor_sound ht hu M1IntD10G1105.ok10,
    tensor_sound ht hu M1IntD10G1105.ok11,
    tensor_sound ht hu M1IntD10G1105.ok12,
    tensor_sound ht hu M1IntD10G1105.ok13,
    tensor_sound ht hu M1IntD10G1105.ok14,
    tensor_sound ht hu M1IntD10G1105.ok15⟩
theorem real_M1IntD10G1115 (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ evalTensor x y M1IntD10G1115.p0 ∧
    0 ≤ evalTensor x y M1IntD10G1115.p1 ∧
    0 ≤ evalTensor x y M1IntD10G1115.p2 ∧
    0 ≤ evalTensor x y M1IntD10G1115.p3 ∧
    0 ≤ evalTensor x y M1IntD10G1115.p4 ∧
    0 ≤ evalTensor x y M1IntD10G1115.p5 ∧
    0 ≤ evalTensor x y M1IntD10G1115.p6 ∧
    0 ≤ evalTensor x y M1IntD10G1115.p7 ∧
    0 ≤ evalTensor x y M1IntD10G1115.p8 ∧
    0 ≤ evalTensor x y M1IntD10G1115.p9 ∧
    0 ≤ evalTensor x y M1IntD10G1115.p10 ∧
    0 ≤ evalTensor x y M1IntD10G1115.p11 ∧
    0 ≤ evalTensor x y M1IntD10G1115.p12 ∧
    0 ≤ evalTensor x y M1IntD10G1115.p13 ∧
    0 ≤ evalTensor x y M1IntD10G1115.p14 ∧
    0 ≤ evalTensor x y M1IntD10G1115.p15 := by
  have ht : positiveColumns x 11 M1IntD10G1115.T := columns10 x hx
  have hu : positiveColumns y 11 M1IntD10G1115.T := columns10 y hy
  exact ⟨tensor_sound ht hu M1IntD10G1115.ok0,
    tensor_sound ht hu M1IntD10G1115.ok1,
    tensor_sound ht hu M1IntD10G1115.ok2,
    tensor_sound ht hu M1IntD10G1115.ok3,
    tensor_sound ht hu M1IntD10G1115.ok4,
    tensor_sound ht hu M1IntD10G1115.ok5,
    tensor_sound ht hu M1IntD10G1115.ok6,
    tensor_sound ht hu M1IntD10G1115.ok7,
    tensor_sound ht hu M1IntD10G1115.ok8,
    tensor_sound ht hu M1IntD10G1115.ok9,
    tensor_sound ht hu M1IntD10G1115.ok10,
    tensor_sound ht hu M1IntD10G1115.ok11,
    tensor_sound ht hu M1IntD10G1115.ok12,
    tensor_sound ht hu M1IntD10G1115.ok13,
    tensor_sound ht hu M1IntD10G1115.ok14,
    tensor_sound ht hu M1IntD10G1115.ok15⟩
end PerdewSunSchurPSD.M1Controls
