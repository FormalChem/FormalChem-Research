import BoxPhysical

namespace RefinedBMV.AllNCubic.Interior
open Finset Polynomial
noncomputable section

private abbrev Planes (d : ℕ) := ℕ → ℕ → EpsJetEnclosure d 22
private abbrev ExactPlanes := ℕ → ℕ → Polynomial ℚ

private def productPlanes (p q : ExactPlanes) : ExactPlanes := fun k l =>
  ∑ i ∈ range (k+1), ∑ j ∈ range (l+1), p i j*q (k-i) (l-j)

private def covers {d : ℕ} (r : Planes d) (p : ExactPlanes) :=
  ∀ k l, Encloses (r k l) (fun e => evalRat (p k l) (22*e))

private def factorEnclosure (d : ℕ) (a : BoxExpr) : Planes d :=
  fun k l => enclosePoly d 22 (a.poly k l)

private theorem factor_covers (d : ℕ) (a : BoxExpr) :
    covers (factorEnclosure d a) a.poly := fun k l => enclosePoly_sound d 22 (a.poly k l)

private theorem cauchy_covers {d : ℕ} {a b : Planes d} {p q : ExactPlanes}
    (ha : covers a p) (hb : covers b q) : covers (jetCauchy a b) (productPlanes p q) := by
  intro k l e he
  have h := jetCauchy_sound a b
    (fun e i j => evalRat (p i j) (22*e)) (fun e i j => evalRat (q i j) (22*e)) k l
    (fun i _ j _ => ha i j) (fun i _ j _ => hb i j) e he
  simpa [cauchy,productPlanes,evalRat] using h

def boxMergedJet (d k l : ℕ) : EpsJetEnclosure d 22 :=
  let g := factorEnclosure d boxGExpr
  let h := factorEnclosure d boxHExpr
  let p := factorEnclosure d boxPExpr
  let q := factorEnclosure d boxQExpr
  jetSub (jetCauchy (jetCauchy g g) h k l) (jetCauchy (jetCauchy p p) q k l)

theorem box_merged_jet_sound (d k l : ℕ) :
    Encloses (boxMergedJet d k l) (fun e => evalRat (boxExactPoly k l) (22*e)) := by
  have g := factor_covers d boxGExpr
  have h := factor_covers d boxHExpr
  have p := factor_covers d boxPExpr
  have q := factor_covers d boxQExpr
  have hp := cauchy_covers (cauchy_covers g g) h k l
  have hn := cauchy_covers (cauchy_covers p p) q k l
  intro e he
  have hpoly : boxExactPoly k l =
      productPlanes (productPlanes boxGExpr.poly boxGExpr.poly) boxHExpr.poly k l -
      productPlanes (productPlanes boxPExpr.poly boxPExpr.poly) boxQExpr.poly k l := rfl
  simpa only [hpoly,boxMergedJet,evalRat,map_sub]
    using jetSub_sound hp hn e he

theorem box_coeff_of_lower_poly {count : ℕ} (term : Fin count → Term)
    (hrep : ∀ e (he : InRange 22 e), ∀ β q, 0 < β → 0 < q →
      (5184 : ℝ)*uniformInteriorSquare e he.1 β q = ∑ i, (term i).value e β q)
    (d k l : ℕ) (hlo : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ evalRat (lowerPoly (boxMergedJet d k l)) x)
    (e : ℝ) (he : InRange 22 e) : 0 ≤ coeff univ term 20 4 k l e := by
  rw [box_physical_coeff term hrep e he k l]
  exact mul_nonneg (by positivity) (jet_nonneg_of_lower (box_merged_jet_sound d k l) hlo he)

end
end RefinedBMV.AllNCubic.Interior
