import BoxIndexedFactors
namespace RefinedBMV.AllNCubic.Interior

def BoxSourceCache.inputMass {s kb lb d stride b} (A : BoxSourceCache s kb lb d stride b)
    (prec k l : ℕ) : ℤ :=
  let left (a : BoxAxisIndex) :=
    let t := (A.beta a.beta).label
    boxAxisMassUpper t.thirds kb 63 prec k t.degree t.step *
      boxCeilDiv (((2^prec:ℕ):ℤ)*|a.weight|) ((22^a.eps:ℕ):ℤ)
  let right (j : ℕ) :=
    let t := (A.q j).label
    boxAxisMassUpper t.thirds lb 12 prec l t.degree t.step
  boxCeilDiv (boxGroupedSum A.indices BoxAxisIndex.q left right) (((2^prec:ℕ):ℤ)^2)

theorem box_index_upper_eq {s kb lb d stride b} (A : BoxSourceCache s kb lb d stride b)
    (prec k l : ℕ) : A.inputMass prec k l = boxMassUpper s kb lb prec k l := by
  simp only [BoxSourceCache.inputMass,box_grouped_sum_eq]
  apply Eq.trans _ (congrArg (fun t => boxMassUpper t kb lb prec k l) A.decodes)
  simp only [boxMassUpper,List.map_map]
  rfl

end RefinedBMV.AllNCubic.Interior
