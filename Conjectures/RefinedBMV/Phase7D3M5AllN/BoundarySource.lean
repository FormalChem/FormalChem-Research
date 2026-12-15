import Polynomials
import Simplex

namespace RefinedBMV.Phase7H

inductive BoundaryIndex
  | r113
  | r122
  | r131
  | r212
  | r221
  | r311
  deriving DecidableEq

noncomputable def BoundaryIndex.eval : BoundaryIndex → Weights → ℝ
  | .r113 => row113
  | .r122 => row122
  | .r131 => row131
  | .r212 => row212
  | .r221 => row221
  | .r311 => row311

namespace Point

variable {α β : Type} [CommRing α] [CommRing β]

def map (p : Point α) (f : α →+* β) : Point β := ⟨f p.n, f p.b, f p.c, f p.x, f p.y⟩

@[local simp] private theorem map2 (f : α →+* β) : f 2 = 2 := by
  simpa only [Nat.cast_ofNat] using map_natCast f (2 : ℕ)

@[local simp] private theorem map3 (f : α →+* β) : f 3 = 3 := by
  simpa only [Nat.cast_ofNat] using map_natCast f (3 : ℕ)

@[local simp] private theorem map4 (f : α →+* β) : f 4 = 4 := by
  simpa only [Nat.cast_ofNat] using map_natCast f (4 : ℕ)

@[local simp] private theorem map12 (f : α →+* β) : f 12 = 12 := by
  simpa only [Nat.cast_ofNat] using map_natCast f (12 : ℕ)

@[local simp] private theorem map24 (f : α →+* β) : f 24 = 24 := by
  simpa only [Nat.cast_ofNat] using map_natCast f (24 : ℕ)

theorem map_disc (z : Point α) (f : α →+* β) : f (z.disc) = (z.map f).disc := by
  simp [disc, map]

theorem map_mass (z : Point α) (f : α →+* β) : f (z.mass) = (z.map f).mass := by
  simp [mass, map]

theorem map_d0 (z : Point α) (f : α →+* β) : f (z.d0) = (z.map f).d0 := by
  simp [d0, map]

theorem map_d1 (z : Point α) (f : α →+* β) : f (z.d1) = (z.map f).d1 := by
  simp [d1, map]

theorem map_d2 (z : Point α) (f : α →+* β) : f (z.d2) = (z.map f).d2 := by
  simp [d2, map]

theorem map_d00 (z : Point α) (f : α →+* β) : f (z.d00) = (z.map f).d00 := by
  simp [d00, map_disc, map]

theorem map_d01 (z : Point α) (f : α →+* β) : f (z.d01) = (z.map f).d01 := by
  simp [d01, map_d1, map_d0, map]

theorem map_d02 (z : Point α) (f : α →+* β) : f (z.d02) = (z.map f).d02 := by
  simp [d02, map_d2, map_d0, map]

theorem map_d11 (z : Point α) (f : α →+* β) : f (z.d11) = (z.map f).d11 := by
  simp [d11, map_disc, map]

theorem map_d12 (z : Point α) (f : α →+* β) : f (z.d12) = (z.map f).d12 := by
  simp [d12, map_d2, map_d1, map]

theorem map_d22 (z : Point α) (f : α →+* β) : f (z.d22) = (z.map f).d22 := by
  simp [d22, map_disc, map]

theorem map_d000 (z : Point α) (f : α →+* β) : f (z.d000) = (z.map f).d000 := by
  simp [d000, map_disc, map]

theorem map_d001 (z : Point α) (f : α →+* β) : f (z.d001) = (z.map f).d001 := by
  simp [d001, map_d01, map_d00, map]

theorem map_d002 (z : Point α) (f : α →+* β) : f (z.d002) = (z.map f).d002 := by
  simp [d002, map_d02, map_d00, map]

theorem map_d011 (z : Point α) (f : α →+* β) : f (z.d011) = (z.map f).d011 := by
  simp [d011, map_d11, map_d01, map]

theorem map_d012 (z : Point α) (f : α →+* β) : f (z.d012) = (z.map f).d012 := by
  simp [d012, map_d12, map_d01, map]

theorem map_d022 (z : Point α) (f : α →+* β) : f (z.d022) = (z.map f).d022 := by
  simp [d022, map_d22, map_d02, map]

theorem map_d111 (z : Point α) (f : α →+* β) : f (z.d111) = (z.map f).d111 := by
  simp [d111, map_disc, map]

theorem map_d112 (z : Point α) (f : α →+* β) : f (z.d112) = (z.map f).d112 := by
  simp [d112, map_d12, map_d11, map]

theorem map_d122 (z : Point α) (f : α →+* β) : f (z.d122) = (z.map f).d122 := by
  simp [d122, map_d22, map_d12, map]

theorem map_d222 (z : Point α) (f : α →+* β) : f (z.d222) = (z.map f).d222 := by
  simp [d222, map_disc, map]

theorem map_d0000 (z : Point α) (f : α →+* β) : f (z.d0000) = (z.map f).d0000 := by
  simp [d0000, map_disc, map]

theorem map_d0001 (z : Point α) (f : α →+* β) : f (z.d0001) = (z.map f).d0001 := by
  simp [d0001, map_d001, map_d000, map]

theorem map_d0002 (z : Point α) (f : α →+* β) : f (z.d0002) = (z.map f).d0002 := by
  simp [d0002, map_d002, map_d000, map]

theorem map_d0011 (z : Point α) (f : α →+* β) : f (z.d0011) = (z.map f).d0011 := by
  simp [d0011, map_d011, map_d001, map]

theorem map_d0012 (z : Point α) (f : α →+* β) : f (z.d0012) = (z.map f).d0012 := by
  simp [d0012, map_d012, map_d001, map]

theorem map_d0022 (z : Point α) (f : α →+* β) : f (z.d0022) = (z.map f).d0022 := by
  simp [d0022, map_d022, map_d002, map]

theorem map_d0111 (z : Point α) (f : α →+* β) : f (z.d0111) = (z.map f).d0111 := by
  simp [d0111, map_d111, map_d011, map]

theorem map_d0112 (z : Point α) (f : α →+* β) : f (z.d0112) = (z.map f).d0112 := by
  simp [d0112, map_d112, map_d011, map]

theorem map_d0122 (z : Point α) (f : α →+* β) : f (z.d0122) = (z.map f).d0122 := by
  simp [d0122, map_d122, map_d012, map]

theorem map_d0222 (z : Point α) (f : α →+* β) : f (z.d0222) = (z.map f).d0222 := by
  simp [d0222, map_d222, map_d022, map]

theorem map_d1111 (z : Point α) (f : α →+* β) : f (z.d1111) = (z.map f).d1111 := by
  simp [d1111, map_disc, map]

theorem map_d1112 (z : Point α) (f : α →+* β) : f (z.d1112) = (z.map f).d1112 := by
  simp [d1112, map_d112, map_d111, map]

theorem map_d1122 (z : Point α) (f : α →+* β) : f (z.d1122) = (z.map f).d1122 := by
  simp [d1122, map_d122, map_d112, map]

theorem map_d1222 (z : Point α) (f : α →+* β) : f (z.d1222) = (z.map f).d1222 := by
  simp [d1222, map_d222, map_d122, map]

theorem map_d2222 (z : Point α) (f : α →+* β) : f (z.d2222) = (z.map f).d2222 := by
  simp [d2222, map_disc, map]

theorem map_d00001 (z : Point α) (f : α →+* β) : f (z.d00001) = (z.map f).d00001 := by
  simp [d00001, map_d0001, map_d0000, map]

theorem map_d00002 (z : Point α) (f : α →+* β) : f (z.d00002) = (z.map f).d00002 := by
  simp [d00002, map_d0002, map_d0000, map]

theorem map_d00011 (z : Point α) (f : α →+* β) : f (z.d00011) = (z.map f).d00011 := by
  simp [d00011, map_d0011, map_d0001, map]

theorem map_d00012 (z : Point α) (f : α →+* β) : f (z.d00012) = (z.map f).d00012 := by
  simp [d00012, map_d0012, map_d0001, map]

theorem map_d00022 (z : Point α) (f : α →+* β) : f (z.d00022) = (z.map f).d00022 := by
  simp [d00022, map_d0022, map_d0002, map]

theorem map_d00111 (z : Point α) (f : α →+* β) : f (z.d00111) = (z.map f).d00111 := by
  simp [d00111, map_d0111, map_d0011, map]

theorem map_d00112 (z : Point α) (f : α →+* β) : f (z.d00112) = (z.map f).d00112 := by
  simp [d00112, map_d0112, map_d0011, map]

theorem map_d00122 (z : Point α) (f : α →+* β) : f (z.d00122) = (z.map f).d00122 := by
  simp [d00122, map_d0122, map_d0012, map]

theorem map_d00222 (z : Point α) (f : α →+* β) : f (z.d00222) = (z.map f).d00222 := by
  simp [d00222, map_d0222, map_d0022, map]

theorem map_d01111 (z : Point α) (f : α →+* β) : f (z.d01111) = (z.map f).d01111 := by
  simp [d01111, map_d1111, map_d0111, map]

theorem map_d01112 (z : Point α) (f : α →+* β) : f (z.d01112) = (z.map f).d01112 := by
  simp [d01112, map_d1112, map_d0111, map]

theorem map_d01122 (z : Point α) (f : α →+* β) : f (z.d01122) = (z.map f).d01122 := by
  simp [d01122, map_d1122, map_d0112, map]

theorem map_d01222 (z : Point α) (f : α →+* β) : f (z.d01222) = (z.map f).d01222 := by
  simp [d01222, map_d1222, map_d0122, map]

theorem map_d02222 (z : Point α) (f : α →+* β) : f (z.d02222) = (z.map f).d02222 := by
  simp [d02222, map_d2222, map_d0222, map]

theorem map_d11112 (z : Point α) (f : α →+* β) : f (z.d11112) = (z.map f).d11112 := by
  simp [d11112, map_d1112, map_d1111, map]

theorem map_d11122 (z : Point α) (f : α →+* β) : f (z.d11122) = (z.map f).d11122 := by
  simp [d11122, map_d1122, map_d1112, map]

theorem map_d11222 (z : Point α) (f : α →+* β) : f (z.d11222) = (z.map f).d11222 := by
  simp [d11222, map_d1222, map_d1122, map]

theorem map_d12222 (z : Point α) (f : α →+* β) : f (z.d12222) = (z.map f).d12222 := by
  simp [d12222, map_d2222, map_d1222, map]

theorem map_w014 (z : Point α) (f : α →+* β) : f (z.w014) = (z.map f).w014 := by
  simp [w014, map_d12222, map_disc, map_mass, map]

theorem map_w023 (z : Point α) (f : α →+* β) : f (z.w023) = (z.map f).w023 := by
  simp [w023, map_d11222, map_disc, map_mass, map]

theorem map_w032 (z : Point α) (f : α →+* β) : f (z.w032) = (z.map f).w032 := by
  simp [w032, map_d11122, map_disc, map_mass, map]

theorem map_w041 (z : Point α) (f : α →+* β) : f (z.w041) = (z.map f).w041 := by
  simp [w041, map_d11112, map_disc, map_mass, map]

theorem map_w104 (z : Point α) (f : α →+* β) : f (z.w104) = (z.map f).w104 := by
  simp [w104, map_d02222, map_disc, map_mass, map]

theorem map_w113 (z : Point α) (f : α →+* β) : f (z.w113) = (z.map f).w113 := by
  simp [w113, map_d01222, map_disc, map_mass, map]

theorem map_w122 (z : Point α) (f : α →+* β) : f (z.w122) = (z.map f).w122 := by
  simp [w122, map_d01122, map_disc, map_mass, map]

theorem map_w131 (z : Point α) (f : α →+* β) : f (z.w131) = (z.map f).w131 := by
  simp [w131, map_d01112, map_disc, map_mass, map]

theorem map_w140 (z : Point α) (f : α →+* β) : f (z.w140) = (z.map f).w140 := by
  simp [w140, map_d01111, map_disc, map_mass, map]

theorem map_w203 (z : Point α) (f : α →+* β) : f (z.w203) = (z.map f).w203 := by
  simp [w203, map_d00222, map_disc, map_mass, map]

theorem map_w212 (z : Point α) (f : α →+* β) : f (z.w212) = (z.map f).w212 := by
  simp [w212, map_d00122, map_disc, map_mass, map]

theorem map_w221 (z : Point α) (f : α →+* β) : f (z.w221) = (z.map f).w221 := by
  simp [w221, map_d00112, map_disc, map_mass, map]

theorem map_w230 (z : Point α) (f : α →+* β) : f (z.w230) = (z.map f).w230 := by
  simp [w230, map_d00111, map_disc, map_mass, map]

theorem map_w302 (z : Point α) (f : α →+* β) : f (z.w302) = (z.map f).w302 := by
  simp [w302, map_d00022, map_disc, map_mass, map]

theorem map_w311 (z : Point α) (f : α →+* β) : f (z.w311) = (z.map f).w311 := by
  simp [w311, map_d00012, map_disc, map_mass, map]

theorem map_w320 (z : Point α) (f : α →+* β) : f (z.w320) = (z.map f).w320 := by
  simp [w320, map_d00011, map_disc, map_mass, map]

theorem map_w401 (z : Point α) (f : α →+* β) : f (z.w401) = (z.map f).w401 := by
  simp [w401, map_d00002, map_disc, map_mass, map]

theorem map_w410 (z : Point α) (f : α →+* β) : f (z.w410) = (z.map f).w410 := by
  simp [w410, map_d00001, map_disc, map_mass, map]

def poly (p : Point α) (x y z : α) : BoundaryIndex → α
  | .r113 =>
    (p.w032*y^3*z^2) + 3*(p.w041*y^4*z) + (p.w122*x*y^2*z^2) - 2*(p.w131*x*y^3*z) + (p.w140*x*y^4) + (p.w212*x^2*y*z^2) - 2*(p.w221*x^2*y^2*z) + (p.w230*x^2*y^3) + (p.w302*x^3*z^2) - 2*(p.w311*x^3*y*z) + (p.w320*x^3*y^2) + 3*(p.w401*x^4*z) + (p.w410*x^4*y)
  | .r122 =>
    3*(p.w023*y^2*z^3) + 3*(p.w032*y^3*z^2) + 2*(p.w113*x*y*z^3) - 4*(p.w122*x*y^2*z^2) + 2*(p.w131*x*y^3*z) + (p.w203*x^2*z^3) - (p.w212*x^2*y*z^2) - (p.w221*x^2*y^2*z) + (p.w230*x^2*y^3) + 2*(p.w302*x^3*z^2) - 4*(p.w311*x^3*y*z) + 2*(p.w320*x^3*y^2) + 3*(p.w401*x^4*z) + 3*(p.w410*x^4*y)
  | .r131 =>
    3*(p.w014*y*z^4) + (p.w023*y^2*z^3) + (p.w104*x*z^4) - 2*(p.w113*x*y*z^3) + (p.w122*x*y^2*z^2) + (p.w203*x^2*z^3) - 2*(p.w212*x^2*y*z^2) + (p.w221*x^2*y^2*z) + (p.w302*x^3*z^2) - 2*(p.w311*x^3*y*z) + (p.w320*x^3*y^2) + (p.w401*x^4*z) + 3*(p.w410*x^4*y)
  | .r212 =>
    (p.w023*y^2*z^3) + 2*(p.w032*y^3*z^2) + 3*(p.w041*y^4*z) + 2*(p.w113*x*y*z^3) - (p.w122*x*y^2*z^2) - 4*(p.w131*x*y^3*z) + 3*(p.w140*x*y^4) + 3*(p.w203*x^2*z^3) - 4*(p.w212*x^2*y*z^2) - (p.w221*x^2*y^2*z) + 2*(p.w230*x^2*y^3) + 3*(p.w302*x^3*z^2) + 2*(p.w311*x^3*y*z) + (p.w320*x^3*y^2)
  | .r221 =>
    3*(p.w014*y*z^4) + 2*(p.w023*y^2*z^3) + (p.w032*y^3*z^2) + 3*(p.w104*x*z^4) - 4*(p.w113*x*y*z^3) - (p.w122*x*y^2*z^2) + 2*(p.w131*x*y^3*z) + 2*(p.w203*x^2*z^3) - (p.w212*x^2*y*z^2) - 4*(p.w221*x^2*y^2*z) + 3*(p.w230*x^2*y^3) + (p.w302*x^3*z^2) + 2*(p.w311*x^3*y*z) + 3*(p.w320*x^3*y^2)
  | .r311 =>
    (p.w014*y*z^4) + (p.w023*y^2*z^3) + (p.w032*y^3*z^2) + (p.w041*y^4*z) + 3*(p.w104*x*z^4) - 2*(p.w113*x*y*z^3) - 2*(p.w122*x*y^2*z^2) - 2*(p.w131*x*y^3*z) + 3*(p.w140*x*y^4) + (p.w203*x^2*z^3) + (p.w212*x^2*y*z^2) + (p.w221*x^2*y^2*z) + (p.w230*x^2*y^3)

set_option maxHeartbeats 1600000 in
theorem map_poly (z : Point α) (f : α →+* β) (a b c : α) (k : BoundaryIndex) :
    f (z.poly a b c k) = (z.map f).poly (f a) (f b) (f c) k := by
  cases k <;> simp [poly, map_w014, map_w023, map_w032, map_w041, map_w104, map_w113, map_w122, map_w131, map_w140, map_w203, map_w212, map_w221, map_w230, map_w302, map_w311, map_w320, map_w401, map_w410]

theorem eval_poly (z : Point ℝ) (a b c : ℝ) (k : BoundaryIndex) :
    z.poly a b c k = k.eval (z.values.scale a b c) := by
  cases k <;> rfl

end Point
end RefinedBMV.Phase7H
