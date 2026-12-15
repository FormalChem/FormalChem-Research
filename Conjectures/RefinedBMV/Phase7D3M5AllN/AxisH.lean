import Collision

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 2500000

namespace AxisH
open Collision
variable {R : Type} [CommRing R] (z : Point R)

theorem pure0 : z.d0 =
    ((z.b*z.c-1)*(z.b*z.c-z.b))^0 * f0 z.n (z.b-1) z.x := by
  rw [Point.d0, f0]
  ring

theorem pure1 : z.d1 =
    ((z.b*z.c-1)*(z.b*z.c-z.b))^0 * f1 z.n (z.b-1) z.x := by
  rw [Point.d1, f1]
  ring

theorem pure00 : z.d00 =
    ((z.b*z.c-1)*(z.b*z.c-z.b))^1 * f00 z.n (z.b-1) z.x := by
  simp only [Point.d00, f00, Point.disc]
  ring

theorem pure01 : z.d01 =
    ((z.b*z.c-1)*(z.b*z.c-z.b))^1 * f01 z.n (z.b-1) z.x := by
  rw [Point.d01,pure1,pure0,f01]
  ring

theorem pure11 : z.d11 =
    ((z.b*z.c-1)*(z.b*z.c-z.b))^1 * f11 z.n (z.b-1) z.x := by
  simp only [Point.d11, f11, Point.disc]
  ring

theorem pure000 : z.d000 =
    ((z.b*z.c-1)*(z.b*z.c-z.b))^2 * f000 z.n (z.b-1) z.x := by
  simp only [Point.d000, f000, Point.disc]
  ring

theorem pure001 : z.d001 =
    ((z.b*z.c-1)*(z.b*z.c-z.b))^2 * f001 z.n (z.b-1) z.x := by
  rw [Point.d001,pure01,pure00,f001]
  ring

theorem pure011 : z.d011 =
    ((z.b*z.c-1)*(z.b*z.c-z.b))^2 * f011 z.n (z.b-1) z.x := by
  rw [Point.d011,pure11,pure01,f011]
  ring

theorem pure111 : z.d111 =
    ((z.b*z.c-1)*(z.b*z.c-z.b))^2 * f111 z.n (z.b-1) z.x := by
  simp only [Point.d111, f111, Point.disc]
  ring

theorem pure0000 : z.d0000 =
    ((z.b*z.c-1)*(z.b*z.c-z.b))^3 * f0000 z.n (z.b-1) z.x := by
  simp only [Point.d0000, f0000, Point.disc]
  ring

theorem pure0001 : z.d0001 =
    ((z.b*z.c-1)*(z.b*z.c-z.b))^3 * f0001 z.n (z.b-1) z.x := by
  rw [Point.d0001,pure001,pure000,f0001]
  ring

theorem pure0011 : z.d0011 =
    ((z.b*z.c-1)*(z.b*z.c-z.b))^3 * f0011 z.n (z.b-1) z.x := by
  rw [Point.d0011,pure011,pure001,f0011]
  ring

theorem pure0111 : z.d0111 =
    ((z.b*z.c-1)*(z.b*z.c-z.b))^3 * f0111 z.n (z.b-1) z.x := by
  rw [Point.d0111,pure111,pure011,f0111]
  ring

theorem pure1111 : z.d1111 =
    ((z.b*z.c-1)*(z.b*z.c-z.b))^3 * f1111 z.n (z.b-1) z.x := by
  simp only [Point.d1111, f1111, Point.disc]
  ring

theorem pure00001 : z.d00001 =
    ((z.b*z.c-1)*(z.b*z.c-z.b))^4 * f00001 z.n (z.b-1) z.x := by
  rw [Point.d00001,pure0001,pure0000,f00001]
  ring

theorem pure00011 : z.d00011 =
    ((z.b*z.c-1)*(z.b*z.c-z.b))^4 * f00011 z.n (z.b-1) z.x := by
  rw [Point.d00011,pure0011,pure0001,f00011]
  ring

theorem pure00111 : z.d00111 =
    ((z.b*z.c-1)*(z.b*z.c-z.b))^4 * f00111 z.n (z.b-1) z.x := by
  rw [Point.d00111,pure0111,pure0011,f00111]
  ring

theorem pure01111 : z.d01111 =
    ((z.b*z.c-1)*(z.b*z.c-z.b))^4 * f01111 z.n (z.b-1) z.x := by
  rw [Point.d01111,pure1111,pure0111,f01111]
  ring

theorem div0 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 0 z.d0 := by
  exact Divisible.of_dvd _ (by simp)

theorem div1 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 0 z.d1 := by
  exact Divisible.of_dvd _ (by simp)

theorem div2 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 0 z.d2 := by
  exact Divisible.of_dvd _ (by simp)

theorem div00 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 1 z.d00 := by
  apply Divisible.of_dvd
  refine ⟨24*(z.n+4)*((z.b*z.c-1)*(z.b*z.c-z.b))^1*1*1^3, ?_⟩
  rw [Point.d00, Point.disc]
  ring

theorem div01 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 1 z.d01 := by
  rw [pure01]
  exact Divisible.left _ (Collision.div01 _ _ _)

theorem div02 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 1 z.d02 := by
  rw [Point.d02]
  exact Divisible.step ⟨z.b*z.c-z.b, by ring⟩ ((div2 z).sub (div0 z))

theorem div11 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 1 z.d11 := by
  apply Divisible.of_dvd
  refine ⟨24*(z.n+4)*((z.b*z.c-1)*(z.b*z.c-z.b))^1*z.x^5*z.b^3, ?_⟩
  rw [Point.d11, Point.disc]
  ring

theorem div12 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 1 z.d12 := by
  rw [Point.d12]
  exact Divisible.step ⟨z.b*z.c-1, by ring⟩ ((div2 z).sub (div1 z))

theorem div22 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 1 z.d22 := by
  apply Divisible.of_dvd
  refine ⟨24*(z.n+4)*((z.b*z.c-1)*(z.b*z.c-z.b))^1*(z.x*z.y)^5*(z.b*z.c)^3, ?_⟩
  rw [Point.d22, Point.disc]
  ring

theorem div000 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 2 z.d000 := by
  apply Divisible.of_dvd
  refine ⟨12*(z.n+3)*(z.n+4)*((z.b*z.c-1)*(z.b*z.c-z.b))^2*1*1^2, ?_⟩
  rw [Point.d000, Point.disc]
  ring

theorem div001 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 2 z.d001 := by
  rw [pure001]
  exact Divisible.left _ (Collision.div001 _ _ _)

theorem div002 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 2 z.d002 := by
  rw [Point.d002]
  exact Divisible.step ⟨z.b*z.c-z.b, by ring⟩ ((div02 z).sub (div00 z))

theorem div011 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 2 z.d011 := by
  rw [pure011]
  exact Divisible.left _ (Collision.div011 _ _ _)

theorem div012 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 2 z.d012 := by
  rw [Point.d012]
  exact Divisible.step ⟨z.b*z.c-z.b, by ring⟩ ((div12 z).sub (div01 z))

theorem div022 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 2 z.d022 := by
  rw [Point.d022]
  exact Divisible.step ⟨z.b*z.c-z.b, by ring⟩ ((div22 z).sub (div02 z))

theorem div111 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 2 z.d111 := by
  apply Divisible.of_dvd
  refine ⟨12*(z.n+3)*(z.n+4)*((z.b*z.c-1)*(z.b*z.c-z.b))^2*z.x^5*z.b^2, ?_⟩
  rw [Point.d111, Point.disc]
  ring

theorem div112 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 2 z.d112 := by
  rw [Point.d112]
  exact Divisible.step ⟨z.b*z.c-1, by ring⟩ ((div12 z).sub (div11 z))

theorem div122 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 2 z.d122 := by
  rw [Point.d122]
  exact Divisible.step ⟨z.b*z.c-1, by ring⟩ ((div22 z).sub (div12 z))

theorem div222 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 2 z.d222 := by
  apply Divisible.of_dvd
  refine ⟨12*(z.n+3)*(z.n+4)*((z.b*z.c-1)*(z.b*z.c-z.b))^2*(z.x*z.y)^5*(z.b*z.c)^2, ?_⟩
  rw [Point.d222, Point.disc]
  ring

theorem div0000 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 3 z.d0000 := by
  apply Divisible.of_dvd
  refine ⟨4*(z.n+2)*(z.n+3)*(z.n+4)*((z.b*z.c-1)*(z.b*z.c-z.b))^3*1*1^1, ?_⟩
  rw [Point.d0000, Point.disc]
  ring

theorem div0001 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 3 z.d0001 := by
  rw [pure0001]
  exact Divisible.left _ (Collision.div0001 _ _ _)

theorem div0002 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 3 z.d0002 := by
  rw [Point.d0002]
  exact Divisible.step ⟨z.b*z.c-z.b, by ring⟩ ((div002 z).sub (div000 z))

theorem div0011 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 3 z.d0011 := by
  rw [pure0011]
  exact Divisible.left _ (Collision.div0011 _ _ _)

theorem div0012 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 3 z.d0012 := by
  rw [Point.d0012]
  exact Divisible.step ⟨z.b*z.c-z.b, by ring⟩ ((div012 z).sub (div001 z))

theorem div0022 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 3 z.d0022 := by
  rw [Point.d0022]
  exact Divisible.step ⟨z.b*z.c-z.b, by ring⟩ ((div022 z).sub (div002 z))

theorem div0111 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 3 z.d0111 := by
  rw [pure0111]
  exact Divisible.left _ (Collision.div0111 _ _ _)

theorem div0112 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 3 z.d0112 := by
  rw [Point.d0112]
  exact Divisible.step ⟨z.b*z.c-z.b, by ring⟩ ((div112 z).sub (div011 z))

theorem div0122 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 3 z.d0122 := by
  rw [Point.d0122]
  exact Divisible.step ⟨z.b*z.c-z.b, by ring⟩ ((div122 z).sub (div012 z))

theorem div0222 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 3 z.d0222 := by
  rw [Point.d0222]
  exact Divisible.step ⟨z.b*z.c-z.b, by ring⟩ ((div222 z).sub (div022 z))

theorem div1111 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 3 z.d1111 := by
  apply Divisible.of_dvd
  refine ⟨4*(z.n+2)*(z.n+3)*(z.n+4)*((z.b*z.c-1)*(z.b*z.c-z.b))^3*z.x^5*z.b^1, ?_⟩
  rw [Point.d1111, Point.disc]
  ring

theorem div1112 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 3 z.d1112 := by
  rw [Point.d1112]
  exact Divisible.step ⟨z.b*z.c-1, by ring⟩ ((div112 z).sub (div111 z))

theorem div1122 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 3 z.d1122 := by
  rw [Point.d1122]
  exact Divisible.step ⟨z.b*z.c-1, by ring⟩ ((div122 z).sub (div112 z))

theorem div1222 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 3 z.d1222 := by
  rw [Point.d1222]
  exact Divisible.step ⟨z.b*z.c-1, by ring⟩ ((div222 z).sub (div122 z))

theorem div2222 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 3 z.d2222 := by
  apply Divisible.of_dvd
  refine ⟨4*(z.n+2)*(z.n+3)*(z.n+4)*((z.b*z.c-1)*(z.b*z.c-z.b))^3*(z.x*z.y)^5*(z.b*z.c)^1, ?_⟩
  rw [Point.d2222, Point.disc]
  ring

theorem div00001 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.d00001 := by
  rw [pure00001]
  exact Divisible.left _ (Collision.div00001 _ _ _)

theorem div00002 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.d00002 := by
  rw [Point.d00002]
  exact Divisible.step ⟨z.b*z.c-z.b, by ring⟩ ((div0002 z).sub (div0000 z))

theorem div00011 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.d00011 := by
  rw [pure00011]
  exact Divisible.left _ (Collision.div00011 _ _ _)

theorem div00012 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.d00012 := by
  rw [Point.d00012]
  exact Divisible.step ⟨z.b*z.c-z.b, by ring⟩ ((div0012 z).sub (div0001 z))

theorem div00022 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.d00022 := by
  rw [Point.d00022]
  exact Divisible.step ⟨z.b*z.c-z.b, by ring⟩ ((div0022 z).sub (div0002 z))

theorem div00111 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.d00111 := by
  rw [pure00111]
  exact Divisible.left _ (Collision.div00111 _ _ _)

theorem div00112 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.d00112 := by
  rw [Point.d00112]
  exact Divisible.step ⟨z.b*z.c-z.b, by ring⟩ ((div0112 z).sub (div0011 z))

theorem div00122 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.d00122 := by
  rw [Point.d00122]
  exact Divisible.step ⟨z.b*z.c-z.b, by ring⟩ ((div0122 z).sub (div0012 z))

theorem div00222 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.d00222 := by
  rw [Point.d00222]
  exact Divisible.step ⟨z.b*z.c-z.b, by ring⟩ ((div0222 z).sub (div0022 z))

theorem div01111 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.d01111 := by
  rw [pure01111]
  exact Divisible.left _ (Collision.div01111 _ _ _)

theorem div01112 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.d01112 := by
  rw [Point.d01112]
  exact Divisible.step ⟨z.b*z.c-z.b, by ring⟩ ((div1112 z).sub (div0111 z))

theorem div01122 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.d01122 := by
  rw [Point.d01122]
  exact Divisible.step ⟨z.b*z.c-z.b, by ring⟩ ((div1122 z).sub (div0112 z))

theorem div01222 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.d01222 := by
  rw [Point.d01222]
  exact Divisible.step ⟨z.b*z.c-z.b, by ring⟩ ((div1222 z).sub (div0122 z))

theorem div02222 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.d02222 := by
  rw [Point.d02222]
  exact Divisible.step ⟨z.b*z.c-z.b, by ring⟩ ((div2222 z).sub (div0222 z))

theorem div11112 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.d11112 := by
  rw [Point.d11112]
  exact Divisible.step ⟨z.b*z.c-1, by ring⟩ ((div1112 z).sub (div1111 z))

theorem div11122 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.d11122 := by
  rw [Point.d11122]
  exact Divisible.step ⟨z.b*z.c-1, by ring⟩ ((div1122 z).sub (div1112 z))

theorem div11222 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.d11222 := by
  rw [Point.d11222]
  exact Divisible.step ⟨z.b*z.c-1, by ring⟩ ((div1222 z).sub (div1122 z))

theorem div12222 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.d12222 := by
  rw [Point.d12222]
  exact Divisible.step ⟨z.b*z.c-1, by ring⟩ ((div2222 z).sub (div1222 z))

private theorem disc4 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 (z.disc^4) := by
  apply Divisible.of_dvd
  refine ⟨((z.b*z.c-1)*(z.b*z.c-z.b))^4, ?_⟩
  rw [Point.disc]
  ring

theorem w014 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.w014 :=
  (div12222 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w023 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.w023 :=
  (div11222 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w032 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.w032 :=
  (div11122 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w041 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.w041 :=
  (div11112 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w104 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.w104 :=
  (div02222 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w113 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.w113 :=
  (div01222 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w122 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.w122 :=
  (div01122 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w131 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.w131 :=
  (div01112 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w140 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.w140 :=
  (div01111 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w203 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.w203 :=
  (div00222 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w212 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.w212 :=
  (div00122 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w221 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.w221 :=
  (div00112 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w230 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.w230 :=
  (div00111 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w302 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.w302 :=
  (div00022 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w311 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.w311 :=
  (div00012 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w320 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.w320 :=
  (div00011 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w401 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.w401 :=
  (div00002 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w410 : Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 z.w410 :=
  (div00001 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem row (a b c : R) (k : BoundaryIndex) :
    Divisible (z.b-1) (truncation z.n (z.b-1) z.x) 4 (z.poly a b c k) := by
  cases k
  · exact (((((((((((((((w032 z).mul (b^3)).mul (c^2)).add
      (Divisible.left 3 (((w041 z).mul (b^4)).mul (c)))).add
      ((((w122 z).mul (a)).mul (b^2)).mul (c^2))).sub
      (Divisible.left 2 ((((w131 z).mul (a)).mul (b^3)).mul (c)))).add
      (((w140 z).mul (a)).mul (b^4))).add
      ((((w212 z).mul (a^2)).mul (b)).mul (c^2))).sub
      (Divisible.left 2 ((((w221 z).mul (a^2)).mul (b^2)).mul (c)))).add
      (((w230 z).mul (a^2)).mul (b^3))).add
      (((w302 z).mul (a^3)).mul (c^2))).sub
      (Divisible.left 2 ((((w311 z).mul (a^3)).mul (b)).mul (c)))).add
      (((w320 z).mul (a^3)).mul (b^2))).add
      (Divisible.left 3 (((w401 z).mul (a^4)).mul (c)))).add
      (((w410 z).mul (a^4)).mul (b)))
  · exact ((((((((((((((Divisible.left 3 (((w023 z).mul (b^2)).mul (c^3))).add
      (Divisible.left 3 (((w032 z).mul (b^3)).mul (c^2)))).add
      (Divisible.left 2 ((((w113 z).mul (a)).mul (b)).mul (c^3)))).sub
      (Divisible.left 4 ((((w122 z).mul (a)).mul (b^2)).mul (c^2)))).add
      (Divisible.left 2 ((((w131 z).mul (a)).mul (b^3)).mul (c)))).add
      (((w203 z).mul (a^2)).mul (c^3))).sub
      ((((w212 z).mul (a^2)).mul (b)).mul (c^2))).sub
      ((((w221 z).mul (a^2)).mul (b^2)).mul (c))).add
      (((w230 z).mul (a^2)).mul (b^3))).add
      (Divisible.left 2 (((w302 z).mul (a^3)).mul (c^2)))).sub
      (Divisible.left 4 ((((w311 z).mul (a^3)).mul (b)).mul (c)))).add
      (Divisible.left 2 (((w320 z).mul (a^3)).mul (b^2)))).add
      (Divisible.left 3 (((w401 z).mul (a^4)).mul (c)))).add
      (Divisible.left 3 (((w410 z).mul (a^4)).mul (b))))
  · exact (((((((((((((Divisible.left 3 (((w014 z).mul (b)).mul (c^4))).add
      (((w023 z).mul (b^2)).mul (c^3))).add
      (((w104 z).mul (a)).mul (c^4))).sub
      (Divisible.left 2 ((((w113 z).mul (a)).mul (b)).mul (c^3)))).add
      ((((w122 z).mul (a)).mul (b^2)).mul (c^2))).add
      (((w203 z).mul (a^2)).mul (c^3))).sub
      (Divisible.left 2 ((((w212 z).mul (a^2)).mul (b)).mul (c^2)))).add
      ((((w221 z).mul (a^2)).mul (b^2)).mul (c))).add
      (((w302 z).mul (a^3)).mul (c^2))).sub
      (Divisible.left 2 ((((w311 z).mul (a^3)).mul (b)).mul (c)))).add
      (((w320 z).mul (a^3)).mul (b^2))).add
      (((w401 z).mul (a^4)).mul (c))).add
      (Divisible.left 3 (((w410 z).mul (a^4)).mul (b))))
  · exact ((((((((((((((((w023 z).mul (b^2)).mul (c^3)).add
      (Divisible.left 2 (((w032 z).mul (b^3)).mul (c^2)))).add
      (Divisible.left 3 (((w041 z).mul (b^4)).mul (c)))).add
      (Divisible.left 2 ((((w113 z).mul (a)).mul (b)).mul (c^3)))).sub
      ((((w122 z).mul (a)).mul (b^2)).mul (c^2))).sub
      (Divisible.left 4 ((((w131 z).mul (a)).mul (b^3)).mul (c)))).add
      (Divisible.left 3 (((w140 z).mul (a)).mul (b^4)))).add
      (Divisible.left 3 (((w203 z).mul (a^2)).mul (c^3)))).sub
      (Divisible.left 4 ((((w212 z).mul (a^2)).mul (b)).mul (c^2)))).sub
      ((((w221 z).mul (a^2)).mul (b^2)).mul (c))).add
      (Divisible.left 2 (((w230 z).mul (a^2)).mul (b^3)))).add
      (Divisible.left 3 (((w302 z).mul (a^3)).mul (c^2)))).add
      (Divisible.left 2 ((((w311 z).mul (a^3)).mul (b)).mul (c)))).add
      (((w320 z).mul (a^3)).mul (b^2)))
  · exact ((((((((((((((Divisible.left 3 (((w014 z).mul (b)).mul (c^4))).add
      (Divisible.left 2 (((w023 z).mul (b^2)).mul (c^3)))).add
      (((w032 z).mul (b^3)).mul (c^2))).add
      (Divisible.left 3 (((w104 z).mul (a)).mul (c^4)))).sub
      (Divisible.left 4 ((((w113 z).mul (a)).mul (b)).mul (c^3)))).sub
      ((((w122 z).mul (a)).mul (b^2)).mul (c^2))).add
      (Divisible.left 2 ((((w131 z).mul (a)).mul (b^3)).mul (c)))).add
      (Divisible.left 2 (((w203 z).mul (a^2)).mul (c^3)))).sub
      ((((w212 z).mul (a^2)).mul (b)).mul (c^2))).sub
      (Divisible.left 4 ((((w221 z).mul (a^2)).mul (b^2)).mul (c)))).add
      (Divisible.left 3 (((w230 z).mul (a^2)).mul (b^3)))).add
      (((w302 z).mul (a^3)).mul (c^2))).add
      (Divisible.left 2 ((((w311 z).mul (a^3)).mul (b)).mul (c)))).add
      (Divisible.left 3 (((w320 z).mul (a^3)).mul (b^2))))
  · exact (((((((((((((((w014 z).mul (b)).mul (c^4)).add
      (((w023 z).mul (b^2)).mul (c^3))).add
      (((w032 z).mul (b^3)).mul (c^2))).add
      (((w041 z).mul (b^4)).mul (c))).add
      (Divisible.left 3 (((w104 z).mul (a)).mul (c^4)))).sub
      (Divisible.left 2 ((((w113 z).mul (a)).mul (b)).mul (c^3)))).sub
      (Divisible.left 2 ((((w122 z).mul (a)).mul (b^2)).mul (c^2)))).sub
      (Divisible.left 2 ((((w131 z).mul (a)).mul (b^3)).mul (c)))).add
      (Divisible.left 3 (((w140 z).mul (a)).mul (b^4)))).add
      (((w203 z).mul (a^2)).mul (c^3))).add
      ((((w212 z).mul (a^2)).mul (b)).mul (c^2))).add
      ((((w221 z).mul (a^2)).mul (b^2)).mul (c))).add
      (((w230 z).mul (a^2)).mul (b^3)))

end AxisH

end RefinedBMV.Phase7H.Newton.Code
