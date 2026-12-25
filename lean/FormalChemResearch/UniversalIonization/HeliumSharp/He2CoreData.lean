module

public import FormalChemResearch.UniversalIonization.HeliumDianion.HeliumTrial

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.HeliumSharp

abbrev Term := ℕ × ℕ × ℕ × ℚ

/-- Coefficients of 10000 times the audited singlet trial polynomial, in (s,t,u). -/
def trialTerms : List Term :=
  [(0,0,0,10000),(0,0,1,3221),(0,0,2,-542),(1,0,0,-982),
   (1,0,1,404),(0,2,0,1329),(2,0,0,133),(0,2,1,-46)]

def timesTerms (p q : List Term) : List Term :=
  p.flatMap fun (i,j,k,c) =>
    q.map fun (l,m,n,d) => (i+l,j+m,k+n,c*d)

/-- Monomial integral against exp(-18s/5) on |t| ≤ u ≤ s. -/
def monoIntegral (i j k : ℕ) : ℚ :=
  if j % 2 = 1 then 0 else
  (2 * (i+j+k+2).factorial : ℚ) / ((j+1 : ℚ)*(j+k+2)*(18/5 : ℚ)^(i+j+k+3))

def densityMoment (p : List Term) : ℚ :=
  ((timesTerms (timesTerms trialTerms trialTerms) p).map fun (i,j,k,c) =>
    c*(monoIntegral (i+2) j (k+1) - monoIntegral i (j+2) (k+1))).sum

def dipolePoly : List Term := [(2,0,0,1),(0,2,0,1),(0,0,2,-1)]
def trialDipoleTwo : ℚ := 413811874590775/551490111666072
def trialDipoleFour : ℚ := 32048644901145875/14890233014983944

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem trial_dipole_moments_exact :
    let norm := densityMoment [(0,0,0,1)]
    0 < norm ∧ densityMoment dipolePoly / (3*norm) = trialDipoleTwo ∧
    densityMoment (timesTerms dipolePoly dipolePoly) / (5*norm) = trialDipoleFour := by
  decide +kernel

def laplace (n a : ℕ) : ℚ := n.factorial/(a : ℚ)^(n+1)
def directTerm (n : ℕ) :=
  4*laplace (n+3) 2 + laplace (n+1) 2 - laplace (n+1) 6 - laplace (n+2) 6

theorem shell_compressions_exact :
    directTerm 0 - 2*directTerm 1 + directTerm 2 = 1007/324 ∧
    -(256/729 : ℚ)*(laplace 2 6 + 6*laplace 3 6 + 9*laplace 4 6) = -448/19683 ∧
    1007/324 + |(-448/19683 : ℚ)| ≤ 47/15 ∧
    (35/4 : ℚ) < 9 ∧ (9:ℚ) < (47/15 : ℚ)^2 ∧ (105/2 : ℚ) ≤ (29/4 : ℚ)^2 := by
  decide +kernel

noncomputable def schurSlack (t : ℝ) := (144/5-29/4)*(16/5-t)-45/4+t^2

theorem block_schur_slack : schurSlack (47/15) = 1/225 := by norm_num [schurSlack]

theorem block_schur_uniform (t : ℝ) (ht : t ≤ 47/15) : 1/225 ≤ schurSlack t := by
  rw [← block_schur_slack]
  unfold schurSlack
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ (144/5-29/4)-(47/15+t) by linarith)]

noncomputable def shellFloor : ℝ := min (-2-1/2+1/(16/5)) (min (-2-2/9+1/(144/5)) (-2-1/8))

theorem shell_floors_exact :
    (-2-1/2+1/(16/5):ℝ) = -35/16 ∧ (-2-2/9+1/(144/5):ℝ) = -35/16 ∧
    (-2-1/8:ℝ) = -17/8 ∧ shellFloor = -35/16 := by norm_num [shellFloor]

end AtomicIonization.HeliumSharp
