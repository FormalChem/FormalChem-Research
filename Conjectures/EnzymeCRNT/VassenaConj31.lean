import Conjectures.EnzymeCRNT.VassenaHalfTree16D
import Conjectures.EnzymeCRNT.VassenaBandCert16D

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Conjectures.EnzymeCRNT.VassenaConj31

attribute [local irreducible] Matrix.det

open VassenaBoundary15D VassenaGPlus16D VassenaReduction16D VassenaFaceCore16D
open VassenaBandCert16D VassenaHalfTree16D

/-- Upper-root bound used in the proof of Vassena, arXiv:2608.27081v2, Conjecture 3.1.
For core-positive parameters with `0 ≤ c6`, the value of `R` at `uPlus` is at least `N6`. -/
theorem vassena_conjecture_3_1_R_uPlus_ge_N6 (p : Params) (hp : CorePositive p)
    (hc6 : 0 ≤ c6 p) : N6 p ≤ R p (uPlus p) :=
  R_uPlus_ge_N6_of_band_poly band_poly_nonneg p hp hc6

/-- Vassena, arXiv:2608.27081v2, Conjecture 3.1. For all sixteen positive parameters,
a positive reduced determinant puts every characteristic root in the open left half-plane. -/
theorem vassena_conjecture_3_1 (p : Params) (hp : AllPositive p) (hdet : 0 < (G_red p).det) :
    ∀ s : ℂ, charPolyComplex p s = 0 → s.re < 0 :=
  vassena_conjecture_3_1_of_band_poly band_poly_nonneg p hp hdet

/-- Vassena, arXiv:2608.27081v2, Conjecture 3.1 in eigenvalue form. For positive parameters
and positive reduced determinant, every eigenvalue of the reduced Jacobian has negative real part. -/
theorem vassena_conjecture_3_1_eigenvalue (p : Params) (hp : AllPositive p)
    (hdet : 0 < (G_red p).det) :
    ∀ μ : ℂ, Module.End.HasEigenvalue ((G_red p).map Complex.ofReal).toLin' μ → μ.re < 0 :=
  vassena_conjecture_3_1_eigenvalue_of_band_poly band_poly_nonneg p hp hdet

end Conjectures.EnzymeCRNT.VassenaConj31
