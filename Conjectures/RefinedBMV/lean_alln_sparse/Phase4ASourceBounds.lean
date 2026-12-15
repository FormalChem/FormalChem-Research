import Phase4AInputLimits
import Phase4ASpanBounds

namespace RefinedBMV.AllNCubic.Interior.Phase4AKronecker
open MvPolynomial Phase4ASource
noncomputable section

private theorem mass_neg_eq (p : Poly) : mass (-p) = mass p := by
  classical
  simp [mass]

def Presentation.add {p q : Outer} {a b : Limit} (h : Presentation p a) (k : Presentation q b) :
    Presentation (p+q) (a.add b) where
  rows := h.rows++k.rows
  poly := by simp [layers,h.poly.symm,k.poly.symm]
  bounds g hg := by
    rcases List.mem_append.mp hg with hg|hg
    · obtain ⟨hm,hr,hd⟩ := h.bounds g hg
      exact ⟨hm.trans (le_max_left ..),hr.trans (le_max_left ..),fun i => (hd i).trans (le_max_left ..)⟩
    · obtain ⟨hm,hr,hd⟩ := k.bounds g hg
      exact ⟨hm.trans (le_max_right ..),hr.trans (le_max_right ..),fun i => (hd i).trans (le_max_right ..)⟩
  cost := by simpa [Limit.add,groupCost] using add_le_add h.cost k.cost

def Presentation.neg {p : Outer} {a : Limit} (h : Presentation p a) : Presentation (-p) a where
  rows := h.rows.map fun g => (g.1,g.2.1,-g.2.2)
  poly := by
    have hneg (xs : List Group) : layers (xs.map fun g => (g.1,g.2.1,-g.2.2)) = -layers xs := by
      induction xs with
      | nil => simp [layers]
      | cons g xs ih =>
        change layer (g.1,g.2.1,-g.2.2)+layers (xs.map (fun v => (v.1,v.2.1,-v.2.2))) =
          -(layer g+layers xs)
        rw [ih,neg_add]
        simp [layer]
    exact (hneg _).trans (congrArg Neg.neg h.poly)
  bounds g hg := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hg
    obtain ⟨hm,hr,hd⟩ := h.bounds v hv
    exact ⟨hm,hr,fun i => by simpa using hd i⟩
  cost := by simpa [groupCost,List.map_map,Function.comp_def,mass_neg_eq] using h.cost

private def limitQ : Limit := ⟨0,0,![0,4,0,0,0],1⟩
private def gapLimit : Presentation gapFour limitQ where
  rows := [(0,0,X (1:Fin 5)^4)]
  poly := by simp [gapFour,layers]
  bounds g hg := by
    simp only [List.mem_singleton] at hg; subst g
    refine ⟨le_rfl,le_rfl,?_⟩
    intro i
    rw [X_pow_eq_monomial,degreeOf_monomial_eq _ _ one_ne_zero]
    fin_cases i <;> simp [limitQ,Finsupp.single_apply]
  cost := by
    simp only [groupCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,X_pow_eq_monomial,mass_monomial]
    decide +kernel

private def posLimit := (((limitZ.mul limitZ).mul limitA).mul ((limitB.mul limitB).mul limitB))
private def negLimit := (limitP.mul limitP).mul limitQ
def squareLimit := posLimit.add negLimit

noncomputable def squarePresentation : Presentation sourceSquare squareLimit := by
  let pos := ((presentZ.mul presentZ).mul presentA).mul ((presentB.mul presentB).mul presentB)
  let neg := (presentP.mul presentP).mul gapLimit
  simpa only [squareLimit,posLimit,negLimit,sourceSquare,pow_succ,pow_zero,one_mul,sub_eq_add_neg] using pos.add neg.neg

theorem source_slice_degree (k : Nat × Nat) (i : Fin 5) : (sourceSquare.coeff k).degreeOf i < widths i := by
  let h := squarePresentation
  rw [← h.poly]
  have reserve : ∀ j, squareLimit.deg j < widths j := by decide +kernel
  exact (degree_slice h.rows k i (squareLimit.deg i) (fun g hg => (h.bounds g hg).2.2 i)).trans_lt (reserve i)

theorem source_slice_mass (k : Nat × Nat) : mass (sourceSquare.coeff k) ≤ 3530824909056 := by
  let h := squarePresentation
  rw [← h.poly]
  exact (mass_slice h.rows k).trans h.cost

end
end RefinedBMV.AllNCubic.Interior.Phase4AKronecker
