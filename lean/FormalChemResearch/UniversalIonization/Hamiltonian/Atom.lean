module

public import FormalChemResearch.UniversalIonization.Operator.FormDomain.FullSpectral

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.RealHamiltonian

open OAI.CoulombAtom
open scoped InnerProductSpace

noncomputable def H (Z N : ℕ) : fermionSpace N →ₗ.[ℂ] fermionSpace N :=
  coulombHamiltonian Z (Nat.cast_nonneg Z) N

noncomputable def E (Z N : ℕ) : ℝ :=
  spectralEnergy Z (Nat.cast_nonneg Z) N

def HasEigenLeThreshold (Z N : ℕ) : Prop :=
  ∃ e : ℝ, e ≤ E Z (N - 1) ∧ ∃ u : fermionSpace N,
    u ≠ 0 ∧ (u, (e : ℂ) • u) ∈ (H Z N).graph

theorem H_selfAdjoint (Z N : ℕ) : IsSelfAdjoint (H Z N) :=
  coulombHamiltonian_selfAdjoint Z (Nat.cast_nonneg Z) N

theorem H_graph (Z N : ℕ) (x y : fermionSpace N) :
    (x, y) ∈ (H Z N).graph ↔
      ∃ F : fermionGraph N, fermionGraphValue N F = x ∧
        ∀ G : fermionGraph N, ⟪G, coulombFormOperator Z N F⟫_ℂ =
          ⟪fermionGraphValue N G, y⟫_ℂ :=
  coulombHamiltonian_graph Z (Nat.cast_nonneg Z) N x y

theorem E_eq_variational (Z N : ℕ) : E Z N = energy Z N :=
  spectralEnergy_eq_energy Z (Nat.cast_nonneg Z) N

end AtomicIonization.RealHamiltonian
