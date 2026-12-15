import Weights
import Mathlib.Algebra.Ring.Basic

namespace RefinedBMV.Phase7H

structure Point (α : Type) where
  n : α
  b : α
  c : α
  x : α
  y : α

namespace Point

variable {α : Type} [CommRing α] (z : Point α)

def disc := (z.b-1)*(z.b*z.c-1)*(z.b*z.c-z.b)

def mass := (z.n+1)*(z.n+2)*(z.n+3)*(z.n+4)

def d0 := 24*z.disc^0*1*1^4
def d1 := 24*z.disc^0*z.x^5*z.b^4
def d2 := 24*z.disc^0*(z.x*z.y)^5*(z.b*z.c)^4

def d00 := 24*(z.n+4)*z.disc^1*1*1^3
def d01 := (z.b*z.c-1)*(z.b*z.c-z.b)*(d1 z - d0 z)
def d02 := (z.b-1)*(z.b*z.c-z.b)*(d2 z - d0 z)
def d11 := 24*(z.n+4)*z.disc^1*z.x^5*z.b^3
def d12 := (z.b-1)*(z.b*z.c-1)*(d2 z - d1 z)
def d22 := 24*(z.n+4)*z.disc^1*(z.x*z.y)^5*(z.b*z.c)^3

def d000 := 12*(z.n+3)*(z.n+4)*z.disc^2*1*1^2
def d001 := (z.b*z.c-1)*(z.b*z.c-z.b)*(d01 z - d00 z)
def d002 := (z.b-1)*(z.b*z.c-z.b)*(d02 z - d00 z)
def d011 := (z.b*z.c-1)*(z.b*z.c-z.b)*(d11 z - d01 z)
def d012 := (z.b-1)*(z.b*z.c-z.b)*(d12 z - d01 z)
def d022 := (z.b-1)*(z.b*z.c-z.b)*(d22 z - d02 z)
def d111 := 12*(z.n+3)*(z.n+4)*z.disc^2*z.x^5*z.b^2
def d112 := (z.b-1)*(z.b*z.c-1)*(d12 z - d11 z)
def d122 := (z.b-1)*(z.b*z.c-1)*(d22 z - d12 z)
def d222 := 12*(z.n+3)*(z.n+4)*z.disc^2*(z.x*z.y)^5*(z.b*z.c)^2

def d0000 := 4*(z.n+2)*(z.n+3)*(z.n+4)*z.disc^3*1*1^1
def d0001 := (z.b*z.c-1)*(z.b*z.c-z.b)*(d001 z - d000 z)
def d0002 := (z.b-1)*(z.b*z.c-z.b)*(d002 z - d000 z)
def d0011 := (z.b*z.c-1)*(z.b*z.c-z.b)*(d011 z - d001 z)
def d0012 := (z.b-1)*(z.b*z.c-z.b)*(d012 z - d001 z)
def d0022 := (z.b-1)*(z.b*z.c-z.b)*(d022 z - d002 z)
def d0111 := (z.b*z.c-1)*(z.b*z.c-z.b)*(d111 z - d011 z)
def d0112 := (z.b-1)*(z.b*z.c-z.b)*(d112 z - d011 z)
def d0122 := (z.b-1)*(z.b*z.c-z.b)*(d122 z - d012 z)
def d0222 := (z.b-1)*(z.b*z.c-z.b)*(d222 z - d022 z)
def d1111 := 4*(z.n+2)*(z.n+3)*(z.n+4)*z.disc^3*z.x^5*z.b^1
def d1112 := (z.b-1)*(z.b*z.c-1)*(d112 z - d111 z)
def d1122 := (z.b-1)*(z.b*z.c-1)*(d122 z - d112 z)
def d1222 := (z.b-1)*(z.b*z.c-1)*(d222 z - d122 z)
def d2222 := 4*(z.n+2)*(z.n+3)*(z.n+4)*z.disc^3*(z.x*z.y)^5*(z.b*z.c)^1

def d00001 := (z.b*z.c-1)*(z.b*z.c-z.b)*(d0001 z - d0000 z)
def d00002 := (z.b-1)*(z.b*z.c-z.b)*(d0002 z - d0000 z)
def d00011 := (z.b*z.c-1)*(z.b*z.c-z.b)*(d0011 z - d0001 z)
def d00012 := (z.b-1)*(z.b*z.c-z.b)*(d0012 z - d0001 z)
def d00022 := (z.b-1)*(z.b*z.c-z.b)*(d0022 z - d0002 z)
def d00111 := (z.b*z.c-1)*(z.b*z.c-z.b)*(d0111 z - d0011 z)
def d00112 := (z.b-1)*(z.b*z.c-z.b)*(d0112 z - d0011 z)
def d00122 := (z.b-1)*(z.b*z.c-z.b)*(d0122 z - d0012 z)
def d00222 := (z.b-1)*(z.b*z.c-z.b)*(d0222 z - d0022 z)
def d01111 := (z.b*z.c-1)*(z.b*z.c-z.b)*(d1111 z - d0111 z)
def d01112 := (z.b-1)*(z.b*z.c-z.b)*(d1112 z - d0111 z)
def d01122 := (z.b-1)*(z.b*z.c-z.b)*(d1122 z - d0112 z)
def d01222 := (z.b-1)*(z.b*z.c-z.b)*(d1222 z - d0122 z)
def d02222 := (z.b-1)*(z.b*z.c-z.b)*(d2222 z - d0222 z)
def d11112 := (z.b-1)*(z.b*z.c-1)*(d1112 z - d1111 z)
def d11122 := (z.b-1)*(z.b*z.c-1)*(d1122 z - d1112 z)
def d11222 := (z.b-1)*(z.b*z.c-1)*(d1222 z - d1122 z)
def d12222 := (z.b-1)*(z.b*z.c-1)*(d2222 z - d1222 z)

def w014 := d12222 z - z.disc^4*z.mass*z.x^5*z.y^4
def w023 := d11222 z - z.disc^4*z.mass*z.x^5*z.y^3
def w032 := d11122 z - z.disc^4*z.mass*z.x^5*z.y^2
def w041 := d11112 z - z.disc^4*z.mass*z.x^5*z.y^1
def w104 := d02222 z - z.disc^4*z.mass*z.x^4*z.y^4
def w113 := d01222 z - z.disc^4*z.mass*z.x^4*z.y^3
def w122 := d01122 z - z.disc^4*z.mass*z.x^4*z.y^2
def w131 := d01112 z - z.disc^4*z.mass*z.x^4*z.y^1
def w140 := d01111 z - z.disc^4*z.mass*z.x^4*z.y^0
def w203 := d00222 z - z.disc^4*z.mass*z.x^3*z.y^3
def w212 := d00122 z - z.disc^4*z.mass*z.x^3*z.y^2
def w221 := d00112 z - z.disc^4*z.mass*z.x^3*z.y^1
def w230 := d00111 z - z.disc^4*z.mass*z.x^3*z.y^0
def w302 := d00022 z - z.disc^4*z.mass*z.x^2*z.y^2
def w311 := d00012 z - z.disc^4*z.mass*z.x^2*z.y^1
def w320 := d00011 z - z.disc^4*z.mass*z.x^2*z.y^0
def w401 := d00002 z - z.disc^4*z.mass*z.x^1*z.y^1
def w410 := d00001 z - z.disc^4*z.mass*z.x^1*z.y^0

noncomputable def values (q : Point ℝ) : Weights :=
  ⟨q.w014, q.w023, q.w032, q.w041, q.w104, q.w113, q.w122, q.w131, q.w140, q.w203, q.w212, q.w221, q.w230, q.w302, q.w311, q.w320, q.w401, q.w410⟩

end Point
end RefinedBMV.Phase7H
