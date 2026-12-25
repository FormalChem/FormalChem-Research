module

public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5Tail
public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5Harmonics

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.LithiumDianion

open scoped RealInnerProductSpace

/-- Tangential gradient term of the exponential angular trial. At each
    electron n, w is the weighted sum of the other directions. -/
theorem li5_barta_row (n w : Direction) (hn : ‖n‖ = 1) (s : ℝ) :
    -2*(1-s)*⟪n,w⟫-‖w‖^2-s^2 ≤ -2*⟪n,w⟫-‖w-⟪n,w⟫ • n‖^2 := by
  rw [norm_sub_sq_real, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs,
    real_inner_smul_right, real_inner_comm w n]
  nlinarith only [sq_nonneg (⟪w,n⟫-s)]

abbrev Index := Fin 5

structure BartaField where
  c : Index → ℚ
  edges : Index → Index → ℚ
  s : Index → ℚ

def BartaField.K (f : BartaField) (i j : Index) : ℚ :=
  if i = j then 0 else f.edges (min i j) (max i j)

def BartaField.constant (f : BartaField) : ℚ :=
  -(∑ m, f.c m*((∑ j, (f.K m j)^2)+(f.s m)^2))

def BartaField.gamma (f : BartaField) (i j : Index) : ℚ :=
  -2*(f.c i*(1-f.s i)+f.c j*(1-f.s j))*f.K i j -
  2*(∑ m, f.c m*f.K m i*f.K m j)

def BartaField.Admissible (f : BartaField) (r : Index → ℝ) : Prop :=
  ∀ i, 0 ≤ (f.c i:ℝ) ∧ 4*(f.c i:ℝ)*r i^2 ≤ r i^2+5/2

/-- Constant-coefficient angular Barta lower potential at fixed radii.
    The same field must work for every angular configuration on that fibre. -/
noncomputable def bartaPotential (f : BartaField) (x : Li5Config) (n : Index → Direction) : ℝ :=
  li5ZeroBarta x + f.constant +
    (li5Pairs.map fun (i,j) => (f.gamma i j:ℝ)*⟪n i,n j⟫).sum

def FibreBound (r : Index → ℝ) (G : ℝ) : Prop :=
  ∃ f : BartaField, f.Admissible r ∧ ∀ (x : Li5Config) (n : Index → Direction),
    li5Radius x = r → Function.Injective x → (∀ i, ‖n i‖=1) →
      (∀ i, r i • n i = x i) → G ≤ bartaPotential f x n

end AtomicIonization.LithiumDianion
