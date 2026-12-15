import Phase4AFormalSource
import Phase4ATreeAValue
import Phase4ATreeBValue
import Phase4ATreeZValue
import Phase4ATreePValue
import Mathlib.Algebra.MonoidAlgebra.Lift

namespace RefinedBMV.AllNCubic.Interior.Phase4AKronecker
open MvPolynomial Phase4ASource
noncomputable section

private def outerRoots (X Y : ℝ) : Multiplicative (Nat × Nat) →* ℝ where
  toFun a := X^a.toAdd.1 * Y^a.toAdd.2
  map_one' := by change X^0*Y^0=1; simp
  map_mul' a b := by
    change X^(a.toAdd.1+b.toAdd.1)*Y^(a.toAdd.2+b.toAdd.2)=_ 
    rw [pow_add,pow_add]; ring

def coords (e β q : ℝ) : Fin 5 → ℝ :=
  ![e,gapL e q,gapL e β,step e q,step e β]

def physical (e β q : ℝ) : Outer →+* ℝ :=
  AddMonoidAlgebra.liftNCRingHom (eval₂Hom (Int.castRingHom ℝ) (coords e β q))
    (outerRoots (root β) (root q)) (fun _ _ => Commute.all ..)

theorem physical_layer (e β q : ℝ) (m r : Nat) (p : Poly) :
    physical e β q (layer (m,r,p)) =
      eval₂ (Int.castRingHom ℝ) (coords e β q) p * (root β^m * root q^r) := by
  rw [physical,layer,AddMonoidAlgebra.liftNCRingHom_single]
  rfl

theorem physical_tree (e β q : ℝ) (xs : TreeGroups) :
    physical e β q (sourceOuter xs) =
    (xs.map (fun (m,r,t) => t.eval (coords e β q) * root β^m * root q^r)).sum := by
  induction xs with
  | nil => simp [sourceOuter,treeGroups,layers]
  | cons a xs ih =>
    rcases a with ⟨m,r,t⟩
    change physical e β q (layer (m,r,t.poly)+sourceOuter xs) = _ + _
    rw [map_add,ih,physical_layer]
    change eval₂Hom (Int.castRingHom ℝ) (coords e β q) (t.eval X) * _ + _ = _
    rw [Phase4AHorner.map_eval]
    simp [mul_assoc] <;> rfl

theorem source_square_value (e β q : ℝ) (he : 0 < e) :
    5184*uniformInteriorSquare e he β q = physical e β q sourceSquare := by
  rw [Phase4ASource.square_value e β q he]
  have gap : physical e β q gapFour = gapL e q^4 := by
    rw [gapFour,physical_layer]
    simp [coords]
  simp only [sourceSquare,map_sub,map_mul,map_pow,gap,physical_tree,coords,atChart,
    treeA_value,treeB_value,treeZ_value,treeP_value]
  ring

end
end RefinedBMV.AllNCubic.Interior.Phase4AKronecker
