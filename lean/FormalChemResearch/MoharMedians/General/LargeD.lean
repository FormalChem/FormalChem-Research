module

public import FormalChemResearch.MoharMedians.General.LargeDCore
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open scoped BigOperators
open Polynomial
open Classical

namespace FormalChemResearch.MoharMedians
namespace LargeD

noncomputable section

def a (s : ℝ) : ℝ := A s - B s * s + K s * s ^ 2 + 3 * e s * s ^ 4
def b₁ (s : ℝ) : ℝ := B s - 2 * K s * s - 8 * e s * s ^ 3
def c (s : ℝ) : ℝ := K s + e s * (2 * s ^ 2 - 3)
def H (s : ℝ) : ℝ := s ^ 4 - 3 * s ^ 2 + 1
def F (s : ℝ) : ℝ := s ^ 4 + s ^ 3 + s ^ 2
def J (s : ℝ) : ℝ := D s ^ 3 * Y s

theorem q_moments (s x : ℝ) :
    q s (x - s) = a s + b₁ s * x + c s * x ^ 2 + e s * ((4 * (s ^ 2 + 1) - 1) * x ^ 2 - x ^ 4) := by
  unfold q a b₁ c
  ring

def objective (s : ℝ) : ℝ :=
  a s + (s ^ 2 + 1) * c s + 2 * (s ^ 2 + 1) ^ 2 * e s - jump s / 2

def R (s : ℝ) : ℝ := 2 * k * F s / V s + ρ * H s / J s
def E (s : ℝ) : ℝ :=
  (3 / 4) * Real.log s - (1 / 2) * Real.log (g s) + (1 / 2) * Real.log (4 * r) -
    3 / 4 + δ / 2 + R s

theorem V_pos {s : ℝ} (b : Bounds s) : 0 < V s :=
  (pow_pos b.s_pos 4).trans_le b.V_min

theorem J_pos {s : ℝ} (b : Bounds s) : 0 < J s := by
  exact mul_pos (pow_pos (by linarith only [b.D_min]) 3) b.Y_pos

theorem R_eq {s : ℝ} (b : Bounds s) : R s = K s - e s * H s := by
  have hd : 0 < D s := by linarith only [b.D_min]
  have hy := b.Y_pos
  unfold R e T K J V
  field_simp
  unfold F H D Y
  ring

theorem objective_eq {s : ℝ} (b : Bounds s) : objective s = E s := by
  have hs := b.s_pos
  have hg : 0 < g s := (by positivity : 0 < 2 * s).trans b.g_min
  have hr := r_pos
  have hlog : Real.log (2 * r) + Real.log 2 = Real.log (4 * r) := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    congr 1
    ring
  have hA : A s = Real.log (2 * r) + Real.log s / 2 - 1 / 2 + δ := by
    rw [A, Real.log_mul (by positivity) (Real.sqrt_ne_zero'.2 hs), Real.log_sqrt hs.le]
  have hU : U s = Real.log 2 + Real.log s - Real.log (g s) - 1 := by
    rw [U, Real.log_div (by positivity) hg.ne', Real.log_mul (by norm_num) hs.ne']
  unfold objective a c jump q E
  rw [R_eq b, hA, hU, ← hlog]
  unfold H
  ring

theorem E_log_quotient {s : ℝ} (b : Bounds s) :
    E s = Real.log (16 * r ^ 2 * s ^ 3 / g s ^ 2) / 4 - 3 / 4 + δ / 2 + R s := by
  have hs := b.s_pos
  have hr := r_pos
  have hg : 0 < g s := (by positivity : 0 < 2 * s).trans b.g_min
  rw [show 16 * r ^ 2 = (4 * r) ^ 2 by ring, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, E]
  push_cast
  ring

theorem E_base : E (156 / 25) < -1 / 2000 := by
  rw [E_log_quotient (bounds (by norm_num : (6 : ℝ) ≤ 156 / 25))]
  have h := Real.log_le_sub_one_of_pos
    (show 0 < 16 * r ^ 2 * (156 / 25) ^ 3 / g (156 / 25) ^ 2 by
      norm_num [r, g, S, B, K, k, e, T, ρ, V, D, Y])
  rw [show (-1 / 2000 : ℝ) = -δ by norm_num [δ]]
  have hbase : (16 * r ^ 2 * (156 / 25) ^ 3 / g (156 / 25) ^ 2 - 1) / 4 -
      3 / 4 + δ / 2 + R (156 / 25) < -δ := by
    norm_num [R, F, H, J, r, g, S, B, K, k, e, T, ρ, V, D, Y, δ]
  linarith only [h, hbase]

def D' (s : ℝ) : ℝ := 2 * s - 1
def Y' (s : ℝ) : ℝ := 2 * s + 3
def V' (s : ℝ) : ℝ := D' s * Y s + D s * Y' s
def J' (s : ℝ) : ℝ := 3 * D s ^ 2 * D' s * Y s + D s ^ 3 * Y' s
def F' (s : ℝ) : ℝ := 4 * s ^ 3 + 3 * s ^ 2 + 2 * s
def H' (s : ℝ) : ℝ := 4 * s ^ 3 - 6 * s

theorem derivD (s : ℝ) : HasDerivAt D (D' s) s := by
  have hi := hasDerivAt_id' (x := s)
  convert ((hi.pow 2).sub hi).add_const 1 using 1
  all_goals first | rfl | (unfold D'; push_cast; ring)

theorem derivY (s : ℝ) : HasDerivAt Y (Y' s) s := by
  have hi := hasDerivAt_id' (x := s)
  convert ((hi.pow 2).add (hi.const_mul 3)).add_const 1 using 1
  all_goals first | rfl | (unfold Y'; push_cast; ring)

theorem derivV (s : ℝ) : HasDerivAt V (V' s) s :=
  (derivD s).mul (derivY s)

theorem derivJ (s : ℝ) : HasDerivAt J (J' s) s := by
  convert ((derivD s).pow 3).mul (derivY s) using 1
  all_goals rfl

theorem derivF (s : ℝ) : HasDerivAt F (F' s) s := by
  have hi := hasDerivAt_id' (x := s)
  convert ((hi.pow 4).add (hi.pow 3)).add (hi.pow 2) using 1
  all_goals first | rfl | (unfold F'; push_cast; ring)

theorem derivH (s : ℝ) : HasDerivAt H (H' s) s := by
  have hi := hasDerivAt_id' (x := s)
  convert ((hi.pow 4).sub ((hi.pow 2).const_mul 3)).add_const 1 using 1
  all_goals first | rfl | (unfold H'; push_cast; ring)

theorem J_deriv_bound {s : ℝ} (hs : 6 ≤ s) : 6 * J s ≤ s * J' s := by
  have b := bounds hs
  have hs₀ := b.s_pos
  have hy := b.Y_pos
  have hd : 0 < D s := by linarith only [b.D_min]
  have hY' : 0 < Y' s := by unfold Y'; positivity
  have hd' : 0 ≤ s * D' s - 2 * D s := by unfold D' D; nlinarith only [hs]
  have heq : s * J' s - 6 * J s =
      3 * D s ^ 2 * Y s * (s * D' s - 2 * D s) + s * D s ^ 3 * Y' s := by
    unfold J' J
    ring
  have : 0 ≤ 3 * D s ^ 2 * Y s * (s * D' s - 2 * D s) + s * D s ^ 3 * Y' s := by positivity
  linarith only [heq, this]

def Q (s : ℝ) : ℝ := k * s ^ 4 / V s - ρ * s ^ 3 / J s
def Q' (s : ℝ) : ℝ :=
  (k * (4 * s ^ 3) * V s - k * s ^ 4 * V' s) / V s ^ 2 -
    (ρ * (3 * s ^ 2) * J s - ρ * s ^ 3 * J' s) / J s ^ 2

theorem Q_eq {s : ℝ} (b : Bounds s) : Q s = e s * s ^ 3 := by
  have hd : 0 < D s := by linarith only [b.D_min]
  have hy := b.Y_pos
  unfold Q e K T J V
  field_simp

theorem derivQ {s : ℝ} (b : Bounds s) : HasDerivAt Q (Q' s) s := by
  have hi := hasDerivAt_id' (x := s)
  convert (((hi.pow 4).const_mul k).div (derivV s) (V_pos b).ne').sub
    (((hi.pow 3).const_mul ρ).div (derivJ s) (J_pos b).ne') using 1
  all_goals first | rfl | (unfold Q'; norm_num)

theorem Q'_nonneg {s : ℝ} (hs : 6 ≤ s) : 0 ≤ Q' s := by
  have b := bounds hs
  have hp : 0 ≤ 4 * V s - s * V' s := by
    have heq : 4 * V s - s * V' s = 2 * (s - 1) * s ^ 2 + 6 * s + 4 := by
      unfold V V' D D' Y Y'
      ring
    rw [heq]
    have := b.s_pos
    have : 0 ≤ s - 1 := by linarith
    positivity
  have hJ := J_deriv_bound hs
  have hJ₀ := J_pos b
  have h1 : 0 ≤ k * (4 * s ^ 3) * V s - k * s ^ 4 * V' s := by
    have h := mul_nonneg (show 0 ≤ k * s ^ 3 by have := k_pos; have := b.s_pos; positivity) hp
    nlinarith only [h]
  have h2 : ρ * (3 * s ^ 2) * J s - ρ * s ^ 3 * J' s ≤ 0 := by
    have h := mul_nonneg (show 0 ≤ ρ * s ^ 2 by have := ρ_pos; positivity)
      (show 0 ≤ s * J' s - 3 * J s by linarith)
    nlinarith only [h]
  exact sub_nonneg.mpr ((div_nonpos_of_nonpos_of_nonneg h2 (sq_nonneg _)).trans
    (div_nonneg h1 (sq_nonneg _)))

def g' (s : ℝ) : ℝ :=
  8 * k * s + (16 - 4 * r ^ 2 / s ^ 3) * Q' s +
    (12 * r ^ 2 / s ^ 4) * Q s + 1 / s ^ 2

theorem derivg {s : ℝ} (b : Bounds s) : HasDerivAt g (g' s) s := by
  have hi := hasDerivAt_id' (x := s)
  have hs := b.s_pos
  have h1 : HasDerivAt (fun x : ℝ => 16 - 4 * r ^ 2 / x ^ 3) (12 * r ^ 2 / s ^ 4) s := by
    convert HasDerivAt.const_sub (16 : ℝ)
      ((hasDerivAt_const s (4 * r ^ 2)).div (hi.pow 3) (pow_ne_zero 3 hs.ne')) using 1
    norm_num
    field_simp
    ring
  have h2 : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / s ^ 2)) s := by
    convert (hasDerivAt_const s (1 : ℝ)).div hi hs.ne' using 1
    ring
  have hd : HasDerivAt
      (fun x => 4 * k * x ^ 2 + (16 - 4 * r ^ 2 / x ^ 3) * Q x - 1 / x) (g' s) s := by
    convert (((hi.pow 2).const_mul (4 * k)).add (h1.mul (derivQ b))).sub h2 using 1
    unfold g'
    push_cast
    ring
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hs] with x hx
  have hD : 0 < D x := by unfold D; nlinarith only [sq_nonneg (x - 1 / 2)]
  have hY : 0 < Y x := by unfold Y; positivity
  unfold g S B Q e K T J V
  field_simp
  ring

theorem g'_bound {s : ℝ} (hs : 6 ≤ s) : 9 * g s ≤ 5 * s * g' s := by
  have b := bounds hs
  have hs₀ := b.s_pos
  have he := b.e_pos
  have hk := k_pos
  have hQ : 0 ≤ Q s := by rw [Q_eq b]; positivity
  have h' := Q'_nonneg hs
  have hs₂ : 36 ≤ s ^ 2 := by nlinarith only [hs, sq_nonneg (s - 6)]
  have hs₃ : 216 ≤ s ^ 3 := by
    nlinarith only [mul_le_mul hs₂ hs (by norm_num : (0 : ℝ) ≤ 6) (sq_nonneg s)]
  have hf : 0 ≤ 16 - 4 * r ^ 2 / s ^ 3 := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (pow_pos hs₀ 3)).mpr
    unfold r
    linarith only [hs₃]
  have hg' : 8 * k * s ≤ g' s := by
    unfold g'
    have : 0 ≤ (16 - 4 * r ^ 2 / s ^ 3) * Q' s + (12 * r ^ 2 / s ^ 4) * Q s + 1 / s ^ 2 := by
      positivity
    linarith
  have hg : g s ≤ 4 * k * (s ^ 2 + 4) := by
    unfold g S B K
    have h1 : 0 ≤ 4 * e s * r ^ 2 := by positivity
    have h2 : 0 ≤ 1 / (2 * s) := by positivity
    nlinarith only [b.e_scale, h1, h2]
  have hmul := mul_le_mul_of_nonneg_left hg' (show 0 ≤ 5 * s by positivity)
  have hsq := mul_nonneg hk.le (sub_nonneg.mpr hs₂)
  nlinarith only [hg, hmul, hsq]


def R' (s : ℝ) : ℝ :=
  2 * k * (F' s * V s - F s * V' s) / V s ^ 2 +
    ρ * (H' s * J s - H s * J' s) / J s ^ 2

theorem derivR {s : ℝ} (b : Bounds s) : HasDerivAt R (R' s) s := by
  convert (((derivF s).const_mul (2 * k)).div (derivV s) (V_pos b).ne').add
    (((derivH s).const_mul ρ).div (derivJ s) (J_pos b).ne') using 1
  all_goals first | rfl | (unfold R'; ring)

theorem polynomial_bound {s : ℝ} (hs : 6 ≤ s) :
    0 ≤ 121 * V s ^ 2 - 1000 * s * (F' s * V s - F s * V' s) := by
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ s = 6 + t :=
    ⟨s - 6, sub_nonneg.mpr hs, by ring⟩
  have heq : 121 * V (6 + t) ^ 2 -
      1000 * (6 + t) * (F' (6 + t) * V (6 + t) - F (6 + t) * V' (6 + t)) =
      223590025 + 274608700 * t + 148262010 * t ^ 2 + 46364800 * t ^ 3 +
      9270171 * t ^ 4 + 1223232 * t ^ 5 + 104538 * t ^ 6 + 5292 * t ^ 7 + 121 * t ^ 8 := by
    unfold F F' V V' D D' Y Y'
    ring
  rw [heq]
  positivity

theorem R'_bound {s : ℝ} (hs : 6 ≤ s) : R' s ≤ 1 / (10 * s) := by
  have b := bounds hs
  have hs₀ := b.s_pos
  have hJ := J_pos b
  have hJ' := J_deriv_bound hs
  have hpoly : 0 ≤ H s ∧ s * H' s ≤ 5 * H s := by
    obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ s = 6 + t :=
      ⟨s - 6, sub_nonneg.mpr hs, by ring⟩
    have h1 : H (6 + t) = 1189 + 828 * t + 213 * t ^ 2 + 24 * t ^ 3 + t ^ 4 := by
      unfold H
      ring
    have h2 : 5 * H (6 + t) - (6 + t) * H' (6 + t) =
        977 + 756 * t + 207 * t ^ 2 + 24 * t ^ 3 + t ^ 4 := by
      unfold H H'
      ring
    refine ⟨?_, sub_nonneg.mp ?_⟩
    · rw [h1]; positivity
    · rw [h2]; positivity
  have hJ'' : 5 * J s ≤ s * J' s := by linarith only [hJ, hJ']
  have h1 := mul_le_mul_of_nonneg_right hpoly.2 hJ.le
  have h2 := mul_le_mul_of_nonneg_left hJ'' hpoly.1
  have hnum : H' s * J s - H s * J' s ≤ 0 := by
    apply nonpos_of_mul_nonpos_left _ hs₀
    nlinarith only [h1, h2]
  have hfrac : ρ * (H' s * J s - H s * J' s) / J s ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ρ_pos.le hnum) (sq_nonneg _)
  have hbound : 2 * k * (F' s * V s - F s * V' s) / V s ^ 2 ≤ 1 / (10 * s) := by
    apply (div_le_div_iff₀ (pow_pos (V_pos b) 2) (show 0 < 10 * s by positivity)).2
    unfold k
    nlinarith only [polynomial_bound hs]
  unfold R'
  linarith only [hfrac, hbound]

theorem derivE {s : ℝ} (b : Bounds s) :
    HasDerivAt E (3 / (4 * s) - g' s / (2 * g s) + R' s) s := by
  have hs := b.s_pos
  have hg : 0 < g s := (by positivity : 0 < 2 * s).trans b.g_min
  have hlog := (Real.hasDerivAt_log hs.ne').const_mul (3 / 4)
  have hlogg := ((derivg b).log hg.ne').const_mul (1 / 2)
  have h := ((hlog.sub hlogg).add_const (1 / 2 * Real.log (4 * r))).sub_const (3 / 4)
  convert (h.add_const (δ / 2)).add (derivR b) using 1
  all_goals first | rfl | field_simp

theorem E_antitone : AntitoneOn E (Set.Ici 6) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact fun s hs => (derivE (bounds hs)).continuousAt.continuousWithinAt
  · intro s hs
    have hs' : 6 ≤ s := interior_subset hs
    exact (derivE (bounds hs')).differentiableAt.differentiableWithinAt
  · intro s hs
    have hs' : 6 ≤ s := interior_subset hs
    have b := bounds hs'
    have hp := b.s_pos
    have hg : 0 < g s := (by positivity : 0 < 2 * s).trans b.g_min
    have hquot : 9 / (10 * s) ≤ g' s / (2 * g s) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith only [g'_bound hs']
    have heq : 3 / (4 * s) - 9 / (10 * s) + 1 / (10 * s) = -(1 / (20 * s)) := by
      field_simp
      ring
    rw [(derivE b).deriv]
    have hneg : 0 < 1 / (20 * s) := by positivity
    linarith only [hquot, R'_bound hs', heq, hneg]

theorem objective_neg {s : ℝ} (hs : 156 / 25 ≤ s) : objective s < 0 := by
  have h6 : 6 ≤ s := by linarith
  rw [objective_eq (bounds h6)]
  exact (E_antitone (by norm_num) h6 hs).trans_lt (E_base.trans (by norm_num))

section Graph

open Matrix Unitary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (G : SimpleGraph ι) [DecidableRel G.Adj]

theorem square_charpoly :
    ((G.adjMatrix ℤ ^ 2).charpoly.map (Int.castRingHom ℝ)) =
      ∏ i, (X - C (adjacencyEigenvalue G i ^ 2)) := by
  have hmap : (G.adjMatrix ℤ).map (Int.castRingHom ℝ) = G.adjMatrix ℝ := by
    ext i j
    by_cases h : G.Adj i j <;> simp [Matrix.map_apply, h]
  rw [← Matrix.charpoly_map, Matrix.map_pow, hmap]
  let hA := Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G
  let U := hA.eigenvectorUnitary
  let Λ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues : ι → ℝ)
  have hd : G.adjMatrix ℝ = conjStarAlgAut ℝ _ U Λ := hA.spectral_theorem
  rw [hd, ← map_pow, conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← mul_assoc]
  simp [Λ, Matrix.diagonal_pow, Matrix.charpoly_diagonal, adjacencyEigenvalue]

-- The linear factor is stripped with all its multiplicity by sum_logs_nonneg.
-- Its discarded roots contribute log 0 = 0 to the displayed sum.
theorem square_logs_nonneg (m : ℤ) :
    0 ≤ ∑ i, Real.log (adjacencyEigenvalue G i ^ 2 - (m : ℝ)) := by
  let f := (G.adjMatrix ℤ ^ 2).charpoly
  let p : Fin 1 → ℤ[X] := fun _ => X - C m
  have hp : ∀ i, (p i).Monic := fun _ => monic_X_sub_C _
  have hi : ∀ i, Irreducible ((p i).map (Int.castRingHom ℚ)) := fun _ => by
    simpa [p] using (irreducible_X_sub_C (m : ℚ))
  have hd : ∀ i, 0 < (p i).natDegree := fun _ => by simp only [p, natDegree_X_sub_C, Nat.zero_lt_one]
  have hχ : f.map (Int.castRingHom ℝ) = ∏ i, (X - C (adjacencyEigenvalue G i ^ 2)) :=
    square_charpoly G
  have hsplit : (f.map (Int.castRingHom ℝ)).Splits := by
    rw [hχ]
    exact Splits.prod fun _ _ => Splits.X_sub_C _
  have hroots : (f.map (Int.castRingHom ℝ)).roots =
      Finset.univ.val.map (fun i => adjacencyEigenvalue G i ^ 2) := by
    rw [hχ, roots_prod]
    · simp only [roots_X_sub_C, Multiset.bind_singleton]
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _
  have h := sum_logs_nonneg p hp hi hd 0 f (Matrix.charpoly_monic _) hsplit
  rw [hroots, Multiset.map_map] at h
  simpa [p, Function.comp_def] using h

end Graph
end
end LargeD

open Classical in
/-- For every maximum degree bound at least forty, the strict negative tail
contains fewer than half of the adjacency eigenvalues, with multiplicity. -/
theorem mohar_large_d_neg_tail_lt {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {d : ℕ} (hd : 40 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d) :
    2 * Fintype.card {v : V // (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues v < -Real.sqrt (d - 1)} <
      Fintype.card V := by
  let s := Real.sqrt ((d : ℝ) - 1)
  have hd₄₀ : (40 : ℝ) ≤ d := by exact_mod_cast hd
  have hs_sq : s ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hs : 156 / 25 ≤ s := by
    by_contra! h
    have := pow_le_pow_left₀ hs₀ h.le 2
    nlinarith only [this, hs_sq, hd₄₀]
  have h6 : 6 ≤ s := by linarith
  have b := LargeD.bounds h6
  have hd_eq : s ^ 2 + 1 = (d : ℝ) := by linarith
  have hlog : 0 ≤ ∑ v, Real.log (adjacencyEigenvalue G v ^ 2 - s ^ 2) := by
    simpa only [hs_sq, Int.cast_sub, Int.cast_natCast, Int.cast_one] using
      LargeD.square_logs_nonneg G ((d : ℤ) - 1)
  have hsum : 0 ≤ ∑ v, LargeD.φ s (adjacencyEigenvalue G v) :=
    hlog.trans (Finset.sum_le_sum fun v _ => LargeD.pointwise h6 (hd_eq ▸ abs_eigenvalue_le G hdeg v))
  change 2 * Fintype.card {v : V // adjacencyEigenvalue G v < -s} < Fintype.card V
  by_contra! h
  have hcard : (Fintype.card V : ℝ) ≤ 2 * (Fintype.card {v : V // adjacencyEigenvalue G v < -s} : ℝ) := by
    exact_mod_cast h
  have hpenalty :
      (∑ v : V, if adjacencyEigenvalue G v < -s then LargeD.jump s else 0) =
        LargeD.jump s * (Fintype.card {v : V // adjacencyEigenvalue G v < -s} : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, Fintype.card_subtype]
  simp only [LargeD.φ, LargeD.q_moments, hd_eq, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    sum_eigenvalue, mul_zero, add_zero] at hsum
  rw [hpenalty] at hsum
  have hc : 0 ≤ LargeD.c s := by
    have hk : 0 ≤ LargeD.K s := by linarith only [b.K_min]
    have ht : 0 ≤ 2 * s ^ 2 - 3 := by nlinarith only [h6, sq_nonneg (s - 6)]
    have he := b.e_pos
    unfold LargeD.c
    positivity
  have htwo := mul_le_mul_of_nonneg_left (sum_eigenvalue_sq_le G hdeg) hc
  have hfour := mul_le_mul_of_nonneg_left (sum_eigenvalue_moment_bound G d) b.e_pos.le
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hfour
  have htail := mul_le_mul_of_nonneg_left hcard (LargeD.jump_pos h6).le
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hobj := mul_neg_of_neg_of_pos (LargeD.objective_neg hs) hn
  rw [LargeD.objective, hd_eq] at hobj
  nlinarith only [hsum, htwo, hfour, htail, hobj]

/-- The lower median of the adjacency spectrum is at least the negative threshold. -/
theorem mohar_large_d_lower_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {d : ℕ} (hd : 40 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d) :
    -Real.sqrt (d - 1) ≤ (Chemlib.Structure.AdjacencySpectrum.adjacency_hermitian G).eigenvalues₀
      ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩ :=
  lower_median_of_neg_tail_lt G _ (mohar_large_d_neg_tail_lt hd G hdeg)

end FormalChemResearch.MoharMedians
