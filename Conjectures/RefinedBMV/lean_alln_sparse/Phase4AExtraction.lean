import Phase4APresentation
namespace RefinedBMV.AllNCubic.Interior.Phase4AKronecker
open MvPolynomial
noncomputable section

abbrev Key := Nat × Nat
def loc (g : Group) : Key := (g.1,g.2.1)
def extract (p : Outer) (ks : List Key) : List Group :=
  ks.map fun t => (t.1,t.2,p.coeff t)

private theorem layer_at (g : Group) (t : Key) :
    (layer g).coeff t = if loc g = t then g.2.2 else 0 := by classical simp [layer,loc,Finsupp.single_apply] <;> split <;> simp_all

theorem no_row (xs : List Group) (key : Key) (miss : key ∉ xs.map loc) :
    (layers xs).coeff key = 0 := by
  induction xs with
  | nil => simp [layers]
  | cons g gs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at miss
    change (layer g+layers gs).coeff key = 0
    simp [AddMonoidAlgebra.coeff_add,layer_at,Ne.symm miss.1,ih miss.2]

theorem extract_at (p : Outer) (ks : List Key) (nd : ks.Nodup) (k : Key) :
    (layers (extract p ks)).coeff k = if k ∈ ks then p.coeff k else 0 := by
  induction ks with
  | nil => simp [extract,layers]
  | cons a ks ih =>
    obtain ⟨ha,hs⟩ := List.nodup_cons.mp nd
    change (layer (a.1,a.2,p.coeff a)+layers (extract p ks)).coeff k = _
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,layer_at,ih hs]
    by_cases eq : k=a
    · subst a; simp [loc,ha]
    · simp [loc,eq,Ne.symm eq]

theorem recover_rows (xs : List Group) (ks : List Key) (hn : ks.Nodup)
    (cover : ∀ t ∈ xs.map loc, t ∈ ks) : layers (extract (layers xs) ks) = layers xs := by
  ext t
  rw [extract_at _ _ hn]
  by_cases h : t ∈ ks
  · simp [h]
  · simp [h,no_row _ t (fun ht => h (cover _ ht))]

def keysCover (ks left right : List Key) : Bool :=
  left.all fun a => right.all fun b => decide (a+b ∈ ks)

theorem recover_product (xs ys : List Group) (ks : List Key) (hn : ks.Nodup)
    (h : keysCover ks (xs.map loc) (ys.map loc) = true) :
    layers (extract (layers xs*layers ys) ks) = layers xs * layers ys := by
  rw [← layers_product]
  apply recover_rows _ ks hn
  intro t ht
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ht
  obtain ⟨a,ha,inner⟩ := List.mem_flatMap.mp hg
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp inner
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h (loc a) (List.mem_map_of_mem ha)) (loc b) (List.mem_map_of_mem hb))

end
end RefinedBMV.AllNCubic.Interior.Phase4AKronecker
