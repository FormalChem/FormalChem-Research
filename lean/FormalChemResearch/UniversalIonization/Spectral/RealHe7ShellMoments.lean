module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Shell
public import FormalChemResearch.UniversalIonization.Spectral.RealRadialIntegrals

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 850000

open Set HydrogenRadial

def rOrb (n l : ℕ) : ℝ :=
  ∫ r in Ioi (0:ℝ), r^2 * 2 * (hydrogenRadial n l (2*r))^2

namespace HeShell

def moment (a : ℝ) (j : ℕ) := (j.factorial : ℝ) / a ^ (j+1)
def quad (a b c t : ℝ) (j : ℕ) :=
  a^2*moment t (j+2) + 2*a*b*moment t (j+3) + (b^2+2*a*c)*moment t (j+4) +
  2*b*c*moment t (j+5) + c^2*moment t (j+6)

private theorem expanded (a b c t : ℝ) (ht : 0 < t) (j : ℕ) :
    (∫ r in Ioi (0:ℝ), r^j * ((a*r+b*r^2+c*r^3)*Real.exp (-(t/2)*r))^2) =
      quad a b c t j := by
  let m (i : ℕ) (r : ℝ) := r^(j+i)*Real.exp (-t*r)
  have hi i : IntegrableOn (m i) (Ioi 0) := integrable_radial_moment _ ht
  have he (i : ℕ) : (∫ r in Ioi (0:ℝ), m i r) = moment t (j+i) := radial_moment _ ht
  have hp (r : ℝ) : r^j * ((a*r+b*r^2+c*r^3)*Real.exp (-(t/2)*r))^2 =
      a^2*m 2 r + 2*a*b*m 3 r + (b^2+2*a*c)*m 4 r + 2*b*c*m 5 r + c^2*m 6 r := by
    rw [mul_pow,sq (Real.exp _),← Real.exp_add,show -(t/2)*r + -(t/2)*r = -t*r by ring]
    simp only [m,pow_add]
    ring
  have h2 := (hi 2).const_mul (a^2)
  have h3 := (hi 3).const_mul (2*a*b)
  have h4 := (hi 4).const_mul (b^2+2*a*c)
  have h5 := (hi 5).const_mul (2*b*c)
  have h6 := (hi 6).const_mul (c^2)
  simp_rw [hp]
  rw [integral_add (f := fun r => a^2*m 2 r + 2*a*b*m 3 r + (b^2+2*a*c)*m 4 r + 2*b*c*m 5 r)
      (((h2.add h3).add h4).add h5) h6,
    integral_add (f := fun r => a^2*m 2 r + 2*a*b*m 3 r + (b^2+2*a*c)*m 4 r)
      ((h2.add h3).add h4) h5,
    integral_add (f := fun r => a^2*m 2 r + 2*a*b*m 3 r) (h2.add h3) h4,integral_add h2 h3]
  simp only [integral_const_mul,he,quad]

private theorem ratio {n l : ℕ} (hl : l < n) (a b c t : ℝ) (ht : 0 < t)
    (h : ∀ r : ℝ, raw n l (n-l-1) (2*r) = (a*r+b*r^2+c*r^3)*Real.exp (-(t/2)*r))
    (w : ℝ) (hw : quad a b c t 2 = w * quad a b c t 0) :
    rOrb n l = w := by
  have he (j : ℕ) : (∫ r in Ioi (0:ℝ), r^j * 2 * (hydrogenRadial n l (2*r))^2) =
      (2 * scale n l ^ 2) * quad a b c t j := by
    rw [← expanded a b c t ht,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with r
    rw [hydrogenRadial,h]
    ring
  have h0 := integral_comp_mul_left_Ioi' (fun r => hydrogenRadial n l r * hydrogenRadial n l r)
    0 (by norm_num : (0:ℝ) < 2)
  rw [mul_zero,hydrogenRadial_orthonormal hl hl,ite_eq_left rfl,smul_eq_mul,← integral_const_mul] at h0
  have hu := he 0
  simp only [pow_zero,one_mul,sq (hydrogenRadial _ _ _),h0] at hu
  rw [rOrb,he,hw,mul_left_comm,← hu,mul_one]

end HeShell

open HeShell

theorem radial_second (n l : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 3) (hl : l < n) :
    rOrb n l = (n:ℝ)^2 * (5*(n:ℝ)^2+1-3*l*((l:ℝ)+1))/8 := by
  interval_cases n <;> interval_cases l
  · refine ratio hl 2 0 0 4 (by norm_num) ?_ _ ?_
    · intro r
      norm_num [raw,poly,HydrogenRadial.rate]
    · norm_num [quad,moment,Nat.factorial]
  · refine ratio hl (-6) 6 0 2 (by norm_num) ?_ _ ?_
    · intro r
      norm_num [raw,poly,HydrogenRadial.rate]
      ring_nf
    · norm_num [quad,moment,Nat.factorial]
  · refine ratio hl 0 4 0 2 (by norm_num) ?_ _ ?_
    · intro r
      norm_num [raw,poly,HydrogenRadial.rate]
      ring_nf
    · norm_num [quad,moment,Nat.factorial]
  · refine ratio hl 30 (-40) (80/9) (4/3) (by norm_num) ?_ _ ?_
    · intro r
      norm_num [raw,poly,HydrogenRadial.rate]
      ring_nf
    · norm_num [quad,moment,Nat.factorial]
  · refine ratio hl 0 (-20) (20/3) (4/3) (by norm_num) ?_ _ ?_
    · intro r
      norm_num [raw,poly,HydrogenRadial.rate]
      ring_nf
    · norm_num [quad,moment,Nat.factorial]
  · refine ratio hl 0 0 8 (4/3) (by norm_num) ?_ _ ?_
    · intro r
      norm_num [raw,poly,HydrogenRadial.rate]
      ring_nf
    · norm_num [quad,moment,Nat.factorial]

end
end AtomicIonization.Unconditional
