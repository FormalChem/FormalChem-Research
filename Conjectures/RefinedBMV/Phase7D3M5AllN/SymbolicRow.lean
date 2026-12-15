import SpectralTerms

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 1600000


def number : BoundaryIndex → RowId
  | .r113 => .r113
  | .r122 => .r122
  | .r131 => .r131
  | .r212 => .r212
  | .r221 => .r221
  | .r311 => .r311

namespace Symbolic
variable (z : Args)

noncomputable def interpret (r : Values) (a : Args) : Point Plane :=
  ⟨a.n.eval r,a.b.eval r,a.c.eval r,a.x.eval r,a.y.eval r⟩

variable (r : Values)

@[local simp] private theorem number2 : (2:Term).eval r = 2 := eval_num r 2
@[local simp] private theorem number3 : (3:Term).eval r = 3 := eval_num r 3
@[local simp] private theorem number4 : (4:Term).eval r = 4 := eval_num r 4
@[local simp] private theorem number12 : (12:Term).eval r = 12 := eval_num r 12
@[local simp] private theorem number24 : (24:Term).eval r = 24 := eval_num r 24

@[simp] theorem eval_disc : (disc z).eval r = (interpret r z).disc := by
  simp [disc, Point.disc, interpret]

@[simp] theorem eval_mass : (mass z).eval r = (interpret r z).mass := by
  simp [mass, Point.mass, interpret]

@[simp] theorem eval_d0 : (d0 z).eval r = (interpret r z).d0 := by
  simp [d0, Point.d0, interpret]

@[simp] theorem eval_d1 : (d1 z).eval r = (interpret r z).d1 := by
  simp [d1, Point.d1, interpret]

@[simp] theorem eval_d2 : (d2 z).eval r = (interpret r z).d2 := by
  simp [d2, Point.d2, interpret]

@[simp] theorem eval_d00 : (d00 z).eval r = (interpret r z).d00 := by
  simp [d00, Point.d00, interpret]

@[simp] theorem eval_d01 : (d01 z).eval r = (interpret r z).d01 := by
  simp [d01, Point.d01, interpret]

@[simp] theorem eval_d02 : (d02 z).eval r = (interpret r z).d02 := by
  simp [d02, Point.d02, interpret]

@[simp] theorem eval_d11 : (d11 z).eval r = (interpret r z).d11 := by
  simp [d11, Point.d11, interpret]

@[simp] theorem eval_d12 : (d12 z).eval r = (interpret r z).d12 := by
  simp [d12, Point.d12, interpret]

@[simp] theorem eval_d22 : (d22 z).eval r = (interpret r z).d22 := by
  simp [d22, Point.d22, interpret]

@[simp] theorem eval_d000 : (d000 z).eval r = (interpret r z).d000 := by
  simp [d000, Point.d000, interpret]

@[simp] theorem eval_d001 : (d001 z).eval r = (interpret r z).d001 := by
  simp [d001, Point.d001, interpret]

@[simp] theorem eval_d002 : (d002 z).eval r = (interpret r z).d002 := by
  simp [d002, Point.d002, interpret]

@[simp] theorem eval_d011 : (d011 z).eval r = (interpret r z).d011 := by
  simp [d011, Point.d011, interpret]

@[simp] theorem eval_d012 : (d012 z).eval r = (interpret r z).d012 := by
  simp [d012, Point.d012, interpret]

@[simp] theorem eval_d022 : (d022 z).eval r = (interpret r z).d022 := by
  simp [d022, Point.d022, interpret]

@[simp] theorem eval_d111 : (d111 z).eval r = (interpret r z).d111 := by
  simp [d111, Point.d111, interpret]

@[simp] theorem eval_d112 : (d112 z).eval r = (interpret r z).d112 := by
  simp [d112, Point.d112, interpret]

@[simp] theorem eval_d122 : (d122 z).eval r = (interpret r z).d122 := by
  simp [d122, Point.d122, interpret]

@[simp] theorem eval_d222 : (d222 z).eval r = (interpret r z).d222 := by
  simp [d222, Point.d222, interpret]

@[simp] theorem eval_d0000 : (d0000 z).eval r = (interpret r z).d0000 := by
  simp [d0000, Point.d0000, interpret]

@[simp] theorem eval_d0001 : (d0001 z).eval r = (interpret r z).d0001 := by
  simp [d0001, Point.d0001, interpret]

@[simp] theorem eval_d0002 : (d0002 z).eval r = (interpret r z).d0002 := by
  simp [d0002, Point.d0002, interpret]

@[simp] theorem eval_d0011 : (d0011 z).eval r = (interpret r z).d0011 := by
  simp [d0011, Point.d0011, interpret]

@[simp] theorem eval_d0012 : (d0012 z).eval r = (interpret r z).d0012 := by
  simp [d0012, Point.d0012, interpret]

@[simp] theorem eval_d0022 : (d0022 z).eval r = (interpret r z).d0022 := by
  simp [d0022, Point.d0022, interpret]

@[simp] theorem eval_d0111 : (d0111 z).eval r = (interpret r z).d0111 := by
  simp [d0111, Point.d0111, interpret]

@[simp] theorem eval_d0112 : (d0112 z).eval r = (interpret r z).d0112 := by
  simp [d0112, Point.d0112, interpret]

@[simp] theorem eval_d0122 : (d0122 z).eval r = (interpret r z).d0122 := by
  simp [d0122, Point.d0122, interpret]

@[simp] theorem eval_d0222 : (d0222 z).eval r = (interpret r z).d0222 := by
  simp [d0222, Point.d0222, interpret]

@[simp] theorem eval_d1111 : (d1111 z).eval r = (interpret r z).d1111 := by
  simp [d1111, Point.d1111, interpret]

@[simp] theorem eval_d1112 : (d1112 z).eval r = (interpret r z).d1112 := by
  simp [d1112, Point.d1112, interpret]

@[simp] theorem eval_d1122 : (d1122 z).eval r = (interpret r z).d1122 := by
  simp [d1122, Point.d1122, interpret]

@[simp] theorem eval_d1222 : (d1222 z).eval r = (interpret r z).d1222 := by
  simp [d1222, Point.d1222, interpret]

@[simp] theorem eval_d2222 : (d2222 z).eval r = (interpret r z).d2222 := by
  simp [d2222, Point.d2222, interpret]

@[simp] theorem eval_d00001 : (d00001 z).eval r = (interpret r z).d00001 := by
  simp [d00001, Point.d00001, interpret]

@[simp] theorem eval_d00002 : (d00002 z).eval r = (interpret r z).d00002 := by
  simp [d00002, Point.d00002, interpret]

@[simp] theorem eval_d00011 : (d00011 z).eval r = (interpret r z).d00011 := by
  simp [d00011, Point.d00011, interpret]

@[simp] theorem eval_d00012 : (d00012 z).eval r = (interpret r z).d00012 := by
  simp [d00012, Point.d00012, interpret]

@[simp] theorem eval_d00022 : (d00022 z).eval r = (interpret r z).d00022 := by
  simp [d00022, Point.d00022, interpret]

@[simp] theorem eval_d00111 : (d00111 z).eval r = (interpret r z).d00111 := by
  simp [d00111, Point.d00111, interpret]

@[simp] theorem eval_d00112 : (d00112 z).eval r = (interpret r z).d00112 := by
  simp [d00112, Point.d00112, interpret]

@[simp] theorem eval_d00122 : (d00122 z).eval r = (interpret r z).d00122 := by
  simp [d00122, Point.d00122, interpret]

@[simp] theorem eval_d00222 : (d00222 z).eval r = (interpret r z).d00222 := by
  simp [d00222, Point.d00222, interpret]

@[simp] theorem eval_d01111 : (d01111 z).eval r = (interpret r z).d01111 := by
  simp [d01111, Point.d01111, interpret]

@[simp] theorem eval_d01112 : (d01112 z).eval r = (interpret r z).d01112 := by
  simp [d01112, Point.d01112, interpret]

@[simp] theorem eval_d01122 : (d01122 z).eval r = (interpret r z).d01122 := by
  simp [d01122, Point.d01122, interpret]

@[simp] theorem eval_d01222 : (d01222 z).eval r = (interpret r z).d01222 := by
  simp [d01222, Point.d01222, interpret]

@[simp] theorem eval_d02222 : (d02222 z).eval r = (interpret r z).d02222 := by
  simp [d02222, Point.d02222, interpret]

@[simp] theorem eval_d11112 : (d11112 z).eval r = (interpret r z).d11112 := by
  simp [d11112, Point.d11112, interpret]

@[simp] theorem eval_d11122 : (d11122 z).eval r = (interpret r z).d11122 := by
  simp [d11122, Point.d11122, interpret]

@[simp] theorem eval_d11222 : (d11222 z).eval r = (interpret r z).d11222 := by
  simp [d11222, Point.d11222, interpret]

@[simp] theorem eval_d12222 : (d12222 z).eval r = (interpret r z).d12222 := by
  simp [d12222, Point.d12222, interpret]

@[simp] theorem eval_w014 : (w014 z).eval r = (interpret r z).w014 := by
  simp [w014, Point.w014, interpret]

@[simp] theorem eval_w023 : (w023 z).eval r = (interpret r z).w023 := by
  simp [w023, Point.w023, interpret]

@[simp] theorem eval_w032 : (w032 z).eval r = (interpret r z).w032 := by
  simp [w032, Point.w032, interpret]

@[simp] theorem eval_w041 : (w041 z).eval r = (interpret r z).w041 := by
  simp [w041, Point.w041, interpret]

@[simp] theorem eval_w104 : (w104 z).eval r = (interpret r z).w104 := by
  simp [w104, Point.w104, interpret]

@[simp] theorem eval_w113 : (w113 z).eval r = (interpret r z).w113 := by
  simp [w113, Point.w113, interpret]

@[simp] theorem eval_w122 : (w122 z).eval r = (interpret r z).w122 := by
  simp [w122, Point.w122, interpret]

@[simp] theorem eval_w131 : (w131 z).eval r = (interpret r z).w131 := by
  simp [w131, Point.w131, interpret]

@[simp] theorem eval_w140 : (w140 z).eval r = (interpret r z).w140 := by
  simp [w140, Point.w140, interpret]

@[simp] theorem eval_w203 : (w203 z).eval r = (interpret r z).w203 := by
  simp [w203, Point.w203, interpret]

@[simp] theorem eval_w212 : (w212 z).eval r = (interpret r z).w212 := by
  simp [w212, Point.w212, interpret]

@[simp] theorem eval_w221 : (w221 z).eval r = (interpret r z).w221 := by
  simp [w221, Point.w221, interpret]

@[simp] theorem eval_w230 : (w230 z).eval r = (interpret r z).w230 := by
  simp [w230, Point.w230, interpret]

@[simp] theorem eval_w302 : (w302 z).eval r = (interpret r z).w302 := by
  simp [w302, Point.w302, interpret]

@[simp] theorem eval_w311 : (w311 z).eval r = (interpret r z).w311 := by
  simp [w311, Point.w311, interpret]

@[simp] theorem eval_w320 : (w320 z).eval r = (interpret r z).w320 := by
  simp [w320, Point.w320, interpret]

@[simp] theorem eval_w401 : (w401 z).eval r = (interpret r z).w401 := by
  simp [w401, Point.w401, interpret]

@[simp] theorem eval_w410 : (w410 z).eval r = (interpret r z).w410 := by
  simp [w410, Point.w410, interpret]


theorem eval_poly (a b c : Term) (k : BoundaryIndex) :
    (poly z a b c (number k)).eval r = (interpret r z).poly (a.eval r) (b.eval r) (c.eval r) k := by
  cases k <;> simp [poly, Point.poly, number]

private theorem eval_arg : interpret r arg = input r.n := by
  simp [interpret, arg, input, expo, Term.eval, Index.atom, Index.point, Index.weight]
  rfl

theorem eval_row (q : Chart) (k : BoundaryIndex) :
    (row q (number k)).eval r = source q k r.n r.s r.v r.w := by
  have hs : S.eval r = scalar r.s := by
    simp [S, Term.eval, Index.atom, Index.point, Index.weight]; rfl
  have hv : V.eval r = scalar r.v := by
    simp [V, Term.eval, Index.atom, Index.point, Index.weight]; rfl
  have hw : W.eval r = scalar r.w := by
    simp [W, Term.eval, Index.atom, Index.point, Index.weight]; rfl
  unfold row source
  dsimp only
  rw [eval_poly, eval_arg]
  have e := eval_arg r
  cases q <;> simp only [gaps, Newton.gaps, eval_add, eval_mul, eval_sub,
    eval_one, hs, hv, hw, ← e, interpret]

end Symbolic
end RefinedBMV.Phase7H.Newton.Code
