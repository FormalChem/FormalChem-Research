import Phase4ASpanSound
import PackedIdentity
import Mathlib.Algebra.MonoidAlgebra.Basic

namespace RefinedBMV.AllNCubic.Interior.Phase4AKronecker
noncomputable section

abbrev Outer := AddMonoidAlgebra Poly (Nat × Nat)
abbrev Group := Nat × Nat × Poly

def layer (g : Group) : Outer := AddMonoidAlgebra.single (g.1,g.2.1) g.2.2

def layers (xs : List Group) : Outer := (xs.map layer).sum

def packGroup (g : Group) : Nat × Nat × Int := (g.1,g.2.1,pack g.2.2)

private theorem pair_packed (a b : Group) (m r : Nat) :
    pack ((layer a * layer b).coeff (m,r)) =
      if a.1+b.1 == m && a.2.1+b.2.1 == r then pack a.2.2 * pack b.2.2 else 0 := by
  rcases a with ⟨i,j,p⟩
  rcases b with ⟨k,l,q⟩
  simp only [layer,AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  change pack (if (i+k,j+l) = (m,r) then p*q else 0) = _
  by_cases h₁ : i+k=m <;> by_cases h₂ : j+l=r <;> simp [Prod.ext_iff,h₁,h₂]

private theorem packed_row (a : Group) (ys : List Group) (m r : Nat) (acc : Int) :
    (ys.map packGroup).foldl (fun z (k,l,v) =>
      if a.1+k == m && a.2.1+l == r then z+pack a.2.2*v else z) acc =
    acc + pack ((layer a * layers ys).coeff (m,r)) := by
  induction ys generalizing acc with
  | nil => simp [layers]
  | cons b bs ih =>
    simp only [List.map_cons,List.foldl_cons,packGroup]
    rw [ih]
    change _ = acc + pack ((layer a * (layer b+layers bs)).coeff (m,r))
    rw [mul_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,map_add,pair_packed]
    split <;> simp_all [add_assoc]

theorem packed_product_slice (xs ys : List Group) (m r : Nat) :
    Phase4A.insertGroups (xs.map packGroup) (ys.map packGroup) m r =
    pack ((layers xs * layers ys).coeff (m,r)) := by
  unfold Phase4A.insertGroups
  suffices ∀ acc : Int,
      (xs.map packGroup).foldl (fun z (i,j,u) => z+(ys.map packGroup).foldl (fun a (k,l,v) =>
        if i+k == m && j+l == r then a+u*v else a) 0) acc =
      acc + pack ((layers xs * layers ys).coeff (m,r)) by
    simpa using this 0
  intro acc
  induction xs generalizing acc with
  | nil => simp [layers]
  | cons a as ih =>
    simp only [List.map_cons,List.foldl_cons,packGroup]
    rw [ih,packed_row]
    change _ = acc + pack (((layer a+layers as)*layers ys).coeff (m,r))
    simp [add_mul,AddMonoidAlgebra.coeff_add,add_assoc]

end
end RefinedBMV.AllNCubic.Interior.Phase4AKronecker
