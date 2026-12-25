module

public import FormalChemResearch.MoharMedians.Extensions.Primal
public import FormalChemResearch.MoharMedians.General.ReflectivePolynomials

@[expose] public section

namespace FormalChemResearch.MoharMedians.Primal
open Reflective

/-- A separate height-bounded family. Some archived polynomials have
coefficients larger than twenty, so the original pools are retained in full. -/
def BoundedPool (d n : ℕ) (cs : List (List ℤ)) : Prop :=
  cs.length = n ∧ cs.Nodup ∧ ∀ p ∈ cs,
    0 < p.length ∧ p.length ≤ 5 ∧ (∀ a ∈ p, |a| ≤ 20) ∧
    (monicPoly p).Monic ∧ (monicPoly p).natDegree = p.length ∧
    Irreducible ((monicPoly p).map (Int.castRingHom ℚ)) ∧
    (realPoly p).Splits ∧ ∀ x ∈ (realPoly p).roots, |x| ≤ (d:ℝ)

def checkBounded (d n : ℕ) (data : List (List ℤ × List Box)) : Bool :=
  decide (data.length = n ∧ (data.map Prod.fst).Nodup) &&
    data.all fun z => decide (0 < z.1.length ∧ z.1.length ≤ 5 ∧ ∀ a ∈ z.1, |a| ≤ 20) &&
      checkIsolation d z.1 z.2 && checkIrreducible z.1 d

theorem bounded_sound (d n : ℕ) (data : List (List ℤ × List Box))
    (h : checkBounded d n data = true) : BoundedPool d n (data.map Prod.fst) := by
  simp only [checkBounded,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  refine ⟨by simpa using h.1.1, h.1.2, ?_⟩
  intro p hp
  obtain ⟨⟨q,bs⟩,hq,rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨⟨h1,h2,h3⟩,hi⟩,hir⟩ := h.2 _ hq
  obtain ⟨_,_,_,hs,hb⟩ := isolation_sound hi
  exact ⟨h1,h2,h3,monic_monicPoly _,natDegree_monicPoly _,
    checkIrreducible_sound hir hs hb,hs,hb⟩

def checkAdded (as : List Atom) (pool : List (List ℚ)) (cs : List (List ℤ)) : Bool :=
  decide (∀ a ∈ as, 0 ≤ a.mass ∧ 0 ≤ a.y) &&
    cs.all fun p => decide (ratCoeffs p ∈ pool) ||
      checkSum (ratCoeffs p) as (List.replicate as.length 0) 0

theorem add_bounded {d : ℕ} {rows : List Row} {pool : List (List ℚ)} {t : ℝ}
    {as : List Atom} (hc : Feasible d rows pool t (expand as)) (cs : List (List ℤ))
    (h : checkAdded as pool cs = true) :
    Feasible d rows (pool ++ cs.map ratCoeffs) t (expand as) := by
  simp only [checkAdded,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨ha,hb,he,ht,htail,hr,hp⟩ := hc
  refine ⟨ha,hb,he,ht,htail,hr,?_⟩
  intro p hm
  rcases List.mem_append.mp hm with hmem|hmem
  · exact hp _ hmem
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hmem
  rcases h.2 _ hq with hmem|hs
  · exact hp _ hmem
  have hh := log_sum _ _ _ _ h.1 hs
  rw [Rat.cast_zero] at hh
  linarith

end FormalChemResearch.MoharMedians.Primal
