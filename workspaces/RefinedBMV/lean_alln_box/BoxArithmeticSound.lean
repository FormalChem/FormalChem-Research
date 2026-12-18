import BoxTileCertificate
import BoxArithmeticPoint

namespace RefinedBMV.AllNCubic.Interior
open Finset
noncomputable section

def BoxMergedTile.arithmetic {kb lb d g h p q} (T : BoxMergedTile kb lb d g h p q) : BoxArithmeticTile :=
  ⟨kb,lb,d,T.ws,T.wk,T.wn,T.wu,T.wm,(fun k => T.signed.word k true),(fun k => T.kept.word k false),
    (fun k => T.lower.word k false),(fun k => T.upper.word k false),(fun k => T.total.word k false)⟩

theorem box_point_nonneg {count : ℕ} (term : Fin count → Term)
    (hrep : ∀ e (he : InRange 22 e), ∀ β q, 0 < β → 0 < q →
      (5184 : ℝ)*uniformInteriorSquare e he.1 β q = ∑ i, (term i).value e β q)
    {kb lb prec d : ℕ} (T : BoxPhaseTile kb lb prec d) (hkb : 0<kb) (hlb : 0<lb)
    (k l : ℕ) (hc : BoxPointChecked T.arithmetic k l) (e : ℝ) (he : InRange 22 e) :
    0 ≤ coeff univ term 20 4 k l e := by
  obtain ⟨r,hk,hl,hs,hblock,hsize,hbound,herr⟩ := hc
  exact box_trace_check_nonneg term hrep kb lb prec d k l hk hl hkb hlb r
    (box_tile_check T k l hk hl r hs hblock hsize hbound herr) e he

end
end RefinedBMV.AllNCubic.Interior
