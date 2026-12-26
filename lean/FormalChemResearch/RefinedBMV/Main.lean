module

public import FormalChemResearch.RefinedBMV.Dagger4Refutation
public import FormalChemResearch.RefinedBMV.Discrete.Words
public import FormalChemResearch.RefinedBMV.QuadraticCycles
public import FormalChemResearch.RefinedBMV.Charts.Assembly
public import FormalChemResearch.RefinedBMV.Tail.Axes
public import FormalChemResearch.RefinedBMV.Charts.Bridge
public import FormalChemResearch.RefinedBMV.PhaseOrder.Boundary
public import FormalChemResearch.RefinedBMV.Walks
public import FormalChemResearch.RefinedBMV.Continuum
public import FormalChemResearch.RefinedBMV.Golden
public import FormalChemResearch.RefinedBMV.Commutator
public import FormalChemResearch.RefinedBMV.SpectralReduction
public import FormalChemResearch.RefinedBMV.QuinticPhase
public import FormalChemResearch.RefinedBMV.Coupling
public import FormalChemResearch.RefinedBMV.SignedALT
public import FormalChemResearch.RefinedBMV.Certificates.UnitCharts
public import FormalChemResearch.RefinedBMV.Endpoints
public import FormalChemResearch.RefinedBMV.Spectral
public import FormalChemResearch.RefinedBMV.Donor
public import FormalChemResearch.RefinedBMV.Certificates.Polynomial
public import FormalChemResearch.RefinedBMV.Certificates.Assembly

public section
namespace FormalChemResearch.RefinedBMV
open Certificate

theorem certified_transfer {m : Move} (hm : m ∈ allMoves)
    {dl dc dr : ℕ} (hd : dl+dr = 2*dc)
    {x : Fin 4 → ℝ} (hx : ∀ i, 0 ≤ x i)
    {L R Z : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (hz : Z^2 ≤ 2*L*R) :
    m.c*Z*monomial x ![m.s,m.v,m.w,dc] ≤
      m.a*L*monomial x ![m.ls,m.lv,m.lw,dl] + m.b*R*monomial x ![m.rs,m.rv,m.rw,dr] :=
  transfer_of_valid (member_valid allMoves_checked hm) hd hx hL hR hz

open scoped ComplexOrder in
theorem walks_of_certificates {B : Mat 3} (hb : B.PosSemidef) {w : Weight}
    (ha : w 500 = 0) (hc : w 050 = 0) (hd : w 005 = 0) (hw : ∀ i, 0 ≤ w i)
    (g : Gaps) (cert : ∀ q i, Proof fun a b c =>
      let p := chart g q a b c
      row (scale w p.1 p.2.1 p.2.2) i) : 0 ≤ (walks B w).re :=
  walks_of_charts hb ha hc hd hw (g := g) fun q i => chart_bound (cert q i)

theorem refinedBMV_E_d3_m5 (n : ℕ) (hn : 0 < n) : ConjectureE 3 n 5 :=
  quintic_all.1 n hn

theorem refinedBMV_L_d3_m5 (n : ℕ) (hn : 0 < n) : ConjectureL 3 n 5 :=
  quintic_all.2.1 n hn

theorem refinedBMV_L_d3_swap (n : ℕ) (hn : 0 < n) : ConjectureL 3 5 n :=
  quintic_all.2.2.1 n hn

open scoped ComplexOrder MatrixOrder in
theorem refinedBMV_continuum_d3_m5 (H B : Mat 3) (hh : H.IsHermitian) (hb : B.PosSemidef) :
    0 ≤ continuousDefect 5 H B :=
  quintic_all.2.2.2 H B hh hb

end FormalChemResearch.RefinedBMV
