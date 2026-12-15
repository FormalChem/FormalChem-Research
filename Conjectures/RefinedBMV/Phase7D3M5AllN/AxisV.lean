import Collision

namespace RefinedBMV.Phase7H.Newton.Code
set_option maxHeartbeats 2500000

namespace AxisV
open Collision
variable {R : Type} [CommRing R] (z : Point R)

theorem pure1 : z.d1 =
    (z.x^5*z.b^4)*((z.b-1)*(z.b*z.c-1))^0 * f0 z.n (z.c-1) z.y := by
  rw [Point.d1, f0]
  ring

theorem pure2 : z.d2 =
    (z.x^5*z.b^4)*((z.b-1)*(z.b*z.c-1))^0 * f1 z.n (z.c-1) z.y := by
  rw [Point.d2, f1]
  ring

theorem pure11 : z.d11 =
    (z.x^5*z.b^4)*((z.b-1)*(z.b*z.c-1))^1 * f00 z.n (z.c-1) z.y := by
  simp only [Point.d11, f00, Point.disc]
  ring

theorem pure12 : z.d12 =
    (z.x^5*z.b^4)*((z.b-1)*(z.b*z.c-1))^1 * f01 z.n (z.c-1) z.y := by
  rw [Point.d12,pure2,pure1,f01]
  ring

theorem pure22 : z.d22 =
    (z.x^5*z.b^4)*((z.b-1)*(z.b*z.c-1))^1 * f11 z.n (z.c-1) z.y := by
  simp only [Point.d22, f11, Point.disc]
  ring

theorem pure111 : z.d111 =
    (z.x^5*z.b^4)*((z.b-1)*(z.b*z.c-1))^2 * f000 z.n (z.c-1) z.y := by
  simp only [Point.d111, f000, Point.disc]
  ring

theorem pure112 : z.d112 =
    (z.x^5*z.b^4)*((z.b-1)*(z.b*z.c-1))^2 * f001 z.n (z.c-1) z.y := by
  rw [Point.d112,pure12,pure11,f001]
  ring

theorem pure122 : z.d122 =
    (z.x^5*z.b^4)*((z.b-1)*(z.b*z.c-1))^2 * f011 z.n (z.c-1) z.y := by
  rw [Point.d122,pure22,pure12,f011]
  ring

theorem pure222 : z.d222 =
    (z.x^5*z.b^4)*((z.b-1)*(z.b*z.c-1))^2 * f111 z.n (z.c-1) z.y := by
  simp only [Point.d222, f111, Point.disc]
  ring

theorem pure1111 : z.d1111 =
    (z.x^5*z.b^4)*((z.b-1)*(z.b*z.c-1))^3 * f0000 z.n (z.c-1) z.y := by
  simp only [Point.d1111, f0000, Point.disc]
  ring

theorem pure1112 : z.d1112 =
    (z.x^5*z.b^4)*((z.b-1)*(z.b*z.c-1))^3 * f0001 z.n (z.c-1) z.y := by
  rw [Point.d1112,pure112,pure111,f0001]
  ring

theorem pure1122 : z.d1122 =
    (z.x^5*z.b^4)*((z.b-1)*(z.b*z.c-1))^3 * f0011 z.n (z.c-1) z.y := by
  rw [Point.d1122,pure122,pure112,f0011]
  ring

theorem pure1222 : z.d1222 =
    (z.x^5*z.b^4)*((z.b-1)*(z.b*z.c-1))^3 * f0111 z.n (z.c-1) z.y := by
  rw [Point.d1222,pure222,pure122,f0111]
  ring

theorem pure2222 : z.d2222 =
    (z.x^5*z.b^4)*((z.b-1)*(z.b*z.c-1))^3 * f1111 z.n (z.c-1) z.y := by
  simp only [Point.d2222, f1111, Point.disc]
  ring

theorem pure11112 : z.d11112 =
    (z.x^5*z.b^4)*((z.b-1)*(z.b*z.c-1))^4 * f00001 z.n (z.c-1) z.y := by
  rw [Point.d11112,pure1112,pure1111,f00001]
  ring

theorem pure11122 : z.d11122 =
    (z.x^5*z.b^4)*((z.b-1)*(z.b*z.c-1))^4 * f00011 z.n (z.c-1) z.y := by
  rw [Point.d11122,pure1122,pure1112,f00011]
  ring

theorem pure11222 : z.d11222 =
    (z.x^5*z.b^4)*((z.b-1)*(z.b*z.c-1))^4 * f00111 z.n (z.c-1) z.y := by
  rw [Point.d11222,pure1222,pure1122,f00111]
  ring

theorem pure12222 : z.d12222 =
    (z.x^5*z.b^4)*((z.b-1)*(z.b*z.c-1))^4 * f01111 z.n (z.c-1) z.y := by
  rw [Point.d12222,pure2222,pure1222,f01111]
  ring

theorem div0 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 0 z.d0 := by
  exact Divisible.of_dvd _ (by simp)

theorem div1 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 0 z.d1 := by
  exact Divisible.of_dvd _ (by simp)

theorem div2 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 0 z.d2 := by
  exact Divisible.of_dvd _ (by simp)

theorem div00 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 1 z.d00 := by
  apply Divisible.of_dvd
  refine ⟨24*(z.n+4)*((z.b-1)*(z.b*z.c-1)*z.b)^1*1*1^3, ?_⟩
  rw [Point.d00, Point.disc]
  ring

theorem div01 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 1 z.d01 := by
  rw [Point.d01]
  exact Divisible.step ⟨(z.b*z.c-1)*z.b, by ring⟩ ((div1 z).sub (div0 z))

theorem div02 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 1 z.d02 := by
  rw [Point.d02]
  exact Divisible.step ⟨(z.b-1)*z.b, by ring⟩ ((div2 z).sub (div0 z))

theorem div11 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 1 z.d11 := by
  apply Divisible.of_dvd
  refine ⟨24*(z.n+4)*((z.b-1)*(z.b*z.c-1)*z.b)^1*z.x^5*z.b^3, ?_⟩
  rw [Point.d11, Point.disc]
  ring

theorem div12 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 1 z.d12 := by
  rw [pure12]
  exact Divisible.left _ (Collision.div01 _ _ _)

theorem div22 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 1 z.d22 := by
  apply Divisible.of_dvd
  refine ⟨24*(z.n+4)*((z.b-1)*(z.b*z.c-1)*z.b)^1*(z.x*z.y)^5*(z.b*z.c)^3, ?_⟩
  rw [Point.d22, Point.disc]
  ring

theorem div000 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 2 z.d000 := by
  apply Divisible.of_dvd
  refine ⟨12*(z.n+3)*(z.n+4)*((z.b-1)*(z.b*z.c-1)*z.b)^2*1*1^2, ?_⟩
  rw [Point.d000, Point.disc]
  ring

theorem div001 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 2 z.d001 := by
  rw [Point.d001]
  exact Divisible.step ⟨(z.b*z.c-1)*z.b, by ring⟩ ((div01 z).sub (div00 z))

theorem div002 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 2 z.d002 := by
  rw [Point.d002]
  exact Divisible.step ⟨(z.b-1)*z.b, by ring⟩ ((div02 z).sub (div00 z))

theorem div011 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 2 z.d011 := by
  rw [Point.d011]
  exact Divisible.step ⟨(z.b*z.c-1)*z.b, by ring⟩ ((div11 z).sub (div01 z))

theorem div012 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 2 z.d012 := by
  rw [Point.d012]
  exact Divisible.step ⟨(z.b-1)*z.b, by ring⟩ ((div12 z).sub (div01 z))

theorem div022 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 2 z.d022 := by
  rw [Point.d022]
  exact Divisible.step ⟨(z.b-1)*z.b, by ring⟩ ((div22 z).sub (div02 z))

theorem div111 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 2 z.d111 := by
  apply Divisible.of_dvd
  refine ⟨12*(z.n+3)*(z.n+4)*((z.b-1)*(z.b*z.c-1)*z.b)^2*z.x^5*z.b^2, ?_⟩
  rw [Point.d111, Point.disc]
  ring

theorem div112 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 2 z.d112 := by
  rw [pure112]
  exact Divisible.left _ (Collision.div001 _ _ _)

theorem div122 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 2 z.d122 := by
  rw [pure122]
  exact Divisible.left _ (Collision.div011 _ _ _)

theorem div222 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 2 z.d222 := by
  apply Divisible.of_dvd
  refine ⟨12*(z.n+3)*(z.n+4)*((z.b-1)*(z.b*z.c-1)*z.b)^2*(z.x*z.y)^5*(z.b*z.c)^2, ?_⟩
  rw [Point.d222, Point.disc]
  ring

theorem div0000 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 3 z.d0000 := by
  apply Divisible.of_dvd
  refine ⟨4*(z.n+2)*(z.n+3)*(z.n+4)*((z.b-1)*(z.b*z.c-1)*z.b)^3*1*1^1, ?_⟩
  rw [Point.d0000, Point.disc]
  ring

theorem div0001 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 3 z.d0001 := by
  rw [Point.d0001]
  exact Divisible.step ⟨(z.b*z.c-1)*z.b, by ring⟩ ((div001 z).sub (div000 z))

theorem div0002 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 3 z.d0002 := by
  rw [Point.d0002]
  exact Divisible.step ⟨(z.b-1)*z.b, by ring⟩ ((div002 z).sub (div000 z))

theorem div0011 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 3 z.d0011 := by
  rw [Point.d0011]
  exact Divisible.step ⟨(z.b*z.c-1)*z.b, by ring⟩ ((div011 z).sub (div001 z))

theorem div0012 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 3 z.d0012 := by
  rw [Point.d0012]
  exact Divisible.step ⟨(z.b-1)*z.b, by ring⟩ ((div012 z).sub (div001 z))

theorem div0022 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 3 z.d0022 := by
  rw [Point.d0022]
  exact Divisible.step ⟨(z.b-1)*z.b, by ring⟩ ((div022 z).sub (div002 z))

theorem div0111 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 3 z.d0111 := by
  rw [Point.d0111]
  exact Divisible.step ⟨(z.b*z.c-1)*z.b, by ring⟩ ((div111 z).sub (div011 z))

theorem div0112 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 3 z.d0112 := by
  rw [Point.d0112]
  exact Divisible.step ⟨(z.b-1)*z.b, by ring⟩ ((div112 z).sub (div011 z))

theorem div0122 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 3 z.d0122 := by
  rw [Point.d0122]
  exact Divisible.step ⟨(z.b-1)*z.b, by ring⟩ ((div122 z).sub (div012 z))

theorem div0222 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 3 z.d0222 := by
  rw [Point.d0222]
  exact Divisible.step ⟨(z.b-1)*z.b, by ring⟩ ((div222 z).sub (div022 z))

theorem div1111 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 3 z.d1111 := by
  apply Divisible.of_dvd
  refine ⟨4*(z.n+2)*(z.n+3)*(z.n+4)*((z.b-1)*(z.b*z.c-1)*z.b)^3*z.x^5*z.b^1, ?_⟩
  rw [Point.d1111, Point.disc]
  ring

theorem div1112 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 3 z.d1112 := by
  rw [pure1112]
  exact Divisible.left _ (Collision.div0001 _ _ _)

theorem div1122 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 3 z.d1122 := by
  rw [pure1122]
  exact Divisible.left _ (Collision.div0011 _ _ _)

theorem div1222 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 3 z.d1222 := by
  rw [pure1222]
  exact Divisible.left _ (Collision.div0111 _ _ _)

theorem div2222 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 3 z.d2222 := by
  apply Divisible.of_dvd
  refine ⟨4*(z.n+2)*(z.n+3)*(z.n+4)*((z.b-1)*(z.b*z.c-1)*z.b)^3*(z.x*z.y)^5*(z.b*z.c)^1, ?_⟩
  rw [Point.d2222, Point.disc]
  ring

theorem div00001 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.d00001 := by
  rw [Point.d00001]
  exact Divisible.step ⟨(z.b*z.c-1)*z.b, by ring⟩ ((div0001 z).sub (div0000 z))

theorem div00002 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.d00002 := by
  rw [Point.d00002]
  exact Divisible.step ⟨(z.b-1)*z.b, by ring⟩ ((div0002 z).sub (div0000 z))

theorem div00011 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.d00011 := by
  rw [Point.d00011]
  exact Divisible.step ⟨(z.b*z.c-1)*z.b, by ring⟩ ((div0011 z).sub (div0001 z))

theorem div00012 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.d00012 := by
  rw [Point.d00012]
  exact Divisible.step ⟨(z.b-1)*z.b, by ring⟩ ((div0012 z).sub (div0001 z))

theorem div00022 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.d00022 := by
  rw [Point.d00022]
  exact Divisible.step ⟨(z.b-1)*z.b, by ring⟩ ((div0022 z).sub (div0002 z))

theorem div00111 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.d00111 := by
  rw [Point.d00111]
  exact Divisible.step ⟨(z.b*z.c-1)*z.b, by ring⟩ ((div0111 z).sub (div0011 z))

theorem div00112 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.d00112 := by
  rw [Point.d00112]
  exact Divisible.step ⟨(z.b-1)*z.b, by ring⟩ ((div0112 z).sub (div0011 z))

theorem div00122 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.d00122 := by
  rw [Point.d00122]
  exact Divisible.step ⟨(z.b-1)*z.b, by ring⟩ ((div0122 z).sub (div0012 z))

theorem div00222 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.d00222 := by
  rw [Point.d00222]
  exact Divisible.step ⟨(z.b-1)*z.b, by ring⟩ ((div0222 z).sub (div0022 z))

theorem div01111 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.d01111 := by
  rw [Point.d01111]
  exact Divisible.step ⟨(z.b*z.c-1)*z.b, by ring⟩ ((div1111 z).sub (div0111 z))

theorem div01112 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.d01112 := by
  rw [Point.d01112]
  exact Divisible.step ⟨(z.b-1)*z.b, by ring⟩ ((div1112 z).sub (div0111 z))

theorem div01122 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.d01122 := by
  rw [Point.d01122]
  exact Divisible.step ⟨(z.b-1)*z.b, by ring⟩ ((div1122 z).sub (div0112 z))

theorem div01222 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.d01222 := by
  rw [Point.d01222]
  exact Divisible.step ⟨(z.b-1)*z.b, by ring⟩ ((div1222 z).sub (div0122 z))

theorem div02222 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.d02222 := by
  rw [Point.d02222]
  exact Divisible.step ⟨(z.b-1)*z.b, by ring⟩ ((div2222 z).sub (div0222 z))

theorem div11112 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.d11112 := by
  rw [pure11112]
  exact Divisible.left _ (Collision.div00001 _ _ _)

theorem div11122 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.d11122 := by
  rw [pure11122]
  exact Divisible.left _ (Collision.div00011 _ _ _)

theorem div11222 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.d11222 := by
  rw [pure11222]
  exact Divisible.left _ (Collision.div00111 _ _ _)

theorem div12222 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.d12222 := by
  rw [pure12222]
  exact Divisible.left _ (Collision.div01111 _ _ _)

private theorem disc4 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 (z.disc^4) := by
  apply Divisible.of_dvd
  refine ⟨((z.b-1)*(z.b*z.c-1)*z.b)^4, ?_⟩
  rw [Point.disc]
  ring

theorem w014 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.w014 :=
  (div12222 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w023 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.w023 :=
  (div11222 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w032 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.w032 :=
  (div11122 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w041 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.w041 :=
  (div11112 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w104 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.w104 :=
  (div02222 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w113 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.w113 :=
  (div01222 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w122 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.w122 :=
  (div01122 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w131 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.w131 :=
  (div01112 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w140 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.w140 :=
  (div01111 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w203 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.w203 :=
  (div00222 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w212 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.w212 :=
  (div00122 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w221 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.w221 :=
  (div00112 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w230 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.w230 :=
  (div00111 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w302 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.w302 :=
  (div00022 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w311 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.w311 :=
  (div00012 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w320 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.w320 :=
  (div00011 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w401 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.w401 :=
  (div00002 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem w410 : Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 z.w410 :=
  (div00001 z).sub ((((disc4 z).mul z.mass).mul _).mul _)

theorem row (a b c : R) (k : BoundaryIndex) :
    Divisible (z.c-1) (truncation z.n (z.c-1) z.y) 4 (z.poly a b c k) := by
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

end AxisV

end RefinedBMV.Phase7H.Newton.Code
