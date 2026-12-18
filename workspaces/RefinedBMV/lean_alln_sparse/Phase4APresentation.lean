import Phase4AOuterSound
import Phase4AHornerSound

namespace RefinedBMV.AllNCubic.Interior.Phase4AKronecker
open MvPolynomial
noncomputable section

structure Limit where
  m : Nat
  r : Nat
  deg : Fin 5 → Nat
  cost : Nat

def Limit.mul (a b : Limit) : Limit :=
  ⟨a.m+b.m,a.r+b.r,fun i => a.deg i+b.deg i,a.cost*b.cost⟩

def Limit.add (a b : Limit) : Limit :=
  ⟨max a.m b.m,max a.r b.r,fun i => max (a.deg i) (b.deg i),a.cost+b.cost⟩

def Limit.fits (a : Limit) (g : Group) : Prop :=
  g.1 ≤ a.m ∧ g.2.1 ≤ a.r ∧ ∀ i, g.2.2.degreeOf i ≤ a.deg i

def groupCost (xs : List Group) := (xs.map fun g => mass g.2.2).sum

structure Presentation (p : Outer) (a : Limit) where
  rows : List Group
  poly : layers rows = p
  bounds : ∀ g ∈ rows, a.fits g
  cost : groupCost rows ≤ a.cost

def productGroup (a b : Group) : Group := (a.1+b.1,a.2.1+b.2.1,a.2.2*b.2.2)
def productRows (xs ys : List Group) := xs.flatMap fun g => ys.map (productGroup g)

private theorem product_layer (a b : Group) : layer (productGroup a b) = layer a * layer b := by
  simp [layer,productGroup]

private theorem layers_append (xs ys : List Group) : layers (xs++ys) = layers xs+layers ys := by
  simp [layers]

private theorem layers_row (a : Group) (ys : List Group) :
    layers (ys.map (productGroup a)) = layer a*layers ys := by
  induction ys with
  | nil => simp [layers]
  | cons y ys ih =>
    change layer (productGroup a y)+layers (ys.map _) = layer a*(layer y+layers ys)
    rw [product_layer,ih,mul_add]

theorem layers_product (xs ys : List Group) : layers (productRows xs ys) = layers xs*layers ys := by
  induction xs with
  | nil => simp [layers,productRows]
  | cons a xs ih =>
    change layers (ys.map (productGroup a) ++ productRows xs ys) = (layer a+layers xs)*layers ys
    rw [layers_append,layers_row,ih,add_mul]

private theorem cost_row (a : Group) (ys : List Group) :
    groupCost (ys.map (productGroup a)) ≤ mass a.2.2 * groupCost ys := by
  induction ys with
  | nil => simp [groupCost]
  | cons y ys ih =>
    change mass (a.2.2*y.2.2)+groupCost (ys.map (productGroup a)) ≤ mass a.2.2*(mass y.2.2+groupCost ys)
    rw [mul_add]
    exact add_le_add (mass_mul_le ..) ih

private theorem cost_product (xs ys : List Group) :
    groupCost (productRows xs ys) ≤ groupCost xs * groupCost ys := by
  induction xs with
  | nil => simp [groupCost,productRows]
  | cons a xs ih =>
    change groupCost (ys.map (productGroup a) ++ productRows xs ys) ≤ (mass a.2.2+groupCost xs)*groupCost ys
    rw [show ∀ u v : List Group, groupCost (u++v) = groupCost u+groupCost v by intros; simp [groupCost],add_mul]
    exact add_le_add (cost_row a ys) ih

private theorem cost_nonneg (xs : List Group) : 0 ≤ groupCost xs := by
  induction xs with
  | nil => simp [groupCost]
  | cons a xs ih => exact add_nonneg (mass_nonneg _) ih

def Presentation.mul {p q : Outer} {a b : Limit} (h : Presentation p a) (k : Presentation q b) :
    Presentation (p*q) (a.mul b) where
  rows := productRows h.rows k.rows
  poly := by rw [layers_product,h.poly,k.poly]
  bounds g hg := by
    obtain ⟨x,hx,hr⟩ := List.mem_flatMap.mp hg
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hr
    obtain ⟨hm,hr,hd⟩ := h.bounds x hx
    obtain ⟨km,kr,kd⟩ := k.bounds y hy
    exact ⟨Nat.add_le_add hm km,Nat.add_le_add hr kr,fun i =>
      (degreeOf_mul_le i x.2.2 y.2.2).trans (Nat.add_le_add (hd i) (kd i))⟩
  cost := (cost_product ..).trans (by simpa [Limit.mul] using mul_le_mul h.cost k.cost (cost_nonneg _) (Nat.cast_nonneg _))

private theorem coeff_layer (g : Group) (t : Nat × Nat) :
    (layer g).coeff t = if (g.1,g.2.1)=t then g.2.2 else 0 := by
  simp [layer,Finsupp.single_apply]

theorem mass_slice (xs : List Group) (t : Nat × Nat) :
    mass ((layers xs).coeff t) ≤ groupCost xs := by
  induction xs with
  | nil => simp [layers,groupCost,mass]
  | cons g xs ih =>
    change mass ((layer g+layers xs).coeff t) ≤ mass g.2.2+groupCost xs
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
    apply (mass_add_le ..).trans (add_le_add _ ih)
    rw [coeff_layer]; split
    · exact le_rfl
    · simpa [mass] using mass_nonneg g.2.2

theorem degree_slice (xs : List Group) (t : Nat × Nat) (i : Fin 5) (d : Nat)
    (h : ∀ g ∈ xs, g.2.2.degreeOf i ≤ d) : ((layers xs).coeff t).degreeOf i ≤ d := by
  induction xs with
  | nil => simp [layers]
  | cons g xs ih =>
    change ((layer g+layers xs).coeff t).degreeOf i ≤ d
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
    apply (degreeOf_add_le ..).trans
    apply max_le _ (ih (fun v hv => h v (by simp [hv])))
    rw [coeff_layer]; split
    · exact h g (by simp)
    · simp

end
end RefinedBMV.AllNCubic.Interior.Phase4AKronecker
