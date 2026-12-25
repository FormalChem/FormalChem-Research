module

public import FormalChemResearch.CoupledCluster.SD.Differential

@[expose] public section


noncomputable section
open MvPolynomial

namespace FormalChemResearch.CCSD.Four

variable {K : Type} [Field K]

def pt (s : Singles K) (d : Doubles K) : Pt K := fun i => Sum.elim s d i

def dir (u : Singles K) (w : Doubles K) : Delta K :=
  mkDerivation K (Function.comp C (pt u w))

def halfSquare (s : Singles K) : Doubles K := fun b => (2⁻¹ : K) * wedge (p := 1) rfl s s b

variable (s : Singles K) (d w : Doubles K)

@[simp] theorem evS : eval (pt s d) ∘ S K = s := by funext; simp [pt,S]
@[simp] theorem evD : eval (pt s d) ∘ D K = d := by funext; simp [pt,D]

@[simp] theorem dS (u : Singles K) : df (pt s d) (dir u w) ∘ S K = u := by
  funext; simp [df,dir,pt,S,mkDerivation_X]

@[simp] theorem dD (u : Singles K) : df (pt s d) (dir u w) ∘ D K = w := by
  funext; simp [df,dir,pt,D,mkDerivation_X]

@[simp] theorem evSquare :
    eval (pt s d) ∘ dividedSquare K = halfSquare s := by
  funext b
  rw [Function.comp_apply, dividedSquare, map_mul, eval_C, map_wedge, evS]
  rfl

@[simp] theorem dSquare : df (pt s d) (dir 0 w) ∘ dividedSquare K = 0 := by
  funext b
  rw [Function.comp_apply, dividedSquare, df_C_mul, df_wedge,dS,evS]
  simp [wedge]

@[simp] theorem evY : eval (pt s d) ∘ centered K =
    ((3 : K)⁻¹ • halfSquare s - d) := by
  funext b
  rw [Function.comp_apply,centered,map_sub,map_mul,eval_C]
  exact congrArg₂ (· - ·) (congrArg ((3 : K)⁻¹ * ·) (congrFun (evSquare s d) b))
    (congrFun (evD s d) b)

@[simp] theorem dY : df (pt s d) (dir 0 w) ∘ centered K = -w := by
  funext b
  rw [Function.comp_apply, centered, df_sub,df_C_mul,
    show df (pt s d) (dir 0 w) (dividedSquare K b) = 0 from congrFun (dSquare s d w) b,
    show df (pt s d) (dir 0 w) (D K b) = w b from congrFun (dD s d w 0) b]
  simp

variable [CharZero K]

theorem ev2 : eval (pt s d) ∘ exterior K 4 4 2 = halfSquare s - d := by
  funext b
  rw [Function.comp_apply, exterior_two, map_sub]
  exact congrArg₂ (· - ·) (congrFun (evSquare s d) b) (congrFun (evD s d) b)

theorem d2 : df (pt s d) (dir 0 w) ∘ exterior K 4 4 2 = -w := by
  funext b
  rw [Function.comp_apply,exterior_two,df_sub,
    show df (pt s d) (dir 0 w) (dividedSquare K b) = 0 from congrFun (dSquare s d w) b,
    show df (pt s d) (dir 0 w) (D K b) = w b from congrFun (dD s d w 0) b]
  simp

theorem ev3 (z : T) : eval (pt s d) (exterior K 4 4 3 z) =
    multiplySingle s ((3 : K)⁻¹ • halfSquare s - d) z := by
  rw [exterior_three, map_wedge, evS, evY]
  rfl

theorem d3 (z : T) : df (pt s d) (dir 0 w) (exterior K 4 4 3 z) =
    -(multiplySingle s w z) := by
  rw [exterior_three, df_wedge, dS, evS, dY,
    wedge_zero_left _ (0 : Singles K) _ _ (fun _ => rfl), zero_add]
  exact congrFun (map_neg (multiplySingle s) w) z

theorem d3_zero (u : Singles K) (z : T) :
    df (pt 0 d) (dir u 0) (exterior K 4 4 3 z) = -wedge rfl u d z := by
  rw [exterior_three, df_wedge,dS,evY,evS,
    wedge_zero_left _ (0 : Singles K) _ _ (fun _ => rfl),add_zero]
  have he : halfSquare (0 : Singles K) = 0 := by ext; simp [halfSquare,wedge]
  rw [he,smul_zero,zero_sub]
  exact congrFun (map_neg (multiplySingle u) d) z

theorem ev4 (h₃ : ∀ z, eval (pt s d) (exterior K 4 4 3 z) = 0) :
    eval (pt s d) (exterior K 4 4 4 top4) =
      (4:K)⁻¹ * (0 - 2 * pairing K d (halfSquare s - d)) := by
  rw [eval_exterior_step K _ 2]
  have he : eval (pt s d) ∘ exterior K 4 4 (2+1) = 0 := funext h₃
  rw [he,ev2,wedge_zero_right _ _ (0 : T → K) _ (fun _ => rfl)]
  norm_num
  rw [← map_sub]
  rfl

theorem d4 (hw : multiplySingle s w = 0) :
    df (pt s d) (dir 0 w) (exterior K 4 4 4 top4) =
      (4:K)⁻¹ * (0 - 2 * (pairing K w (halfSquare s - d) - pairing K w d)) := by
  have he : df (pt s d) (dir 0 w) ∘ exterior K 4 4 (2+1) = 0 := by
    funext z
    exact (d3 s d w z).trans (by rw [hw]; simp)
  rw [exterior, df_C_mul, df_sub,df_C_mul,df_wedge,df_wedge,dS,dD,evD,he,d2,ev2,
    wedge_zero_left _ (0 : Singles K) _ _ (fun _ => rfl),
    wedge_zero_right _ _ (0 : T → K) _ (fun _ => rfl),zero_add]
  change _ * (0 - 2 * (pairing K w (halfSquare s - d) + pairing K d (-w))) = _
  rw [map_neg,pairing_symm d w,← sub_eq_add_neg]
  norm_num

end FormalChemResearch.CCSD.Four
