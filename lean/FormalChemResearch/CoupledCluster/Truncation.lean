module

public import FormalChemResearch.CoupledCluster.CCD
public import FormalChemResearch.CoupledCluster.Segre
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Data.Set.Card

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster
variable {K : Type*} [Field K] {d v : ℕ}

abbrev Sector (d v : ℕ) (K : Type*) := K × (Exc d v 2 → K) × (Exc d v 4 → K)

def excite (t : Exc d v 2 → K) : Sector d v K →ₗ[K] Sector d v K where
  toFun x := (0, x.1 • t, wedge t x.2.1)
  map_add' x y := by
    refine Prod.ext (by simp) (Prod.ext (by simp [add_smul]) ?_)
    funext z
    simp [wedge, mul_add, Finset.sum_add_distrib, ite_add_zero]
  map_smul' a x := by
    refine Prod.ext (by simp) (Prod.ext (by simp [mul_smul]) ?_)
    funext z
    simp [wedge, Finset.mul_sum, mul_ite, mul_left_comm, mul_assoc, mul_comm]

theorem cube_zero (t : Exc d v 2 → K) : excite t ^ 3 = 0 := by
  ext x <;> simp [pow_succ, excite, wedge]

def psi (t : Exc d v 2 → K) : Sector d v K :=
  let e : Sector d v K := (1,0,0)
  e + excite t e + (2 : K)⁻¹ • excite t (excite t e)

theorem psi_coordinates (t : Exc d v 2 → K) :
    psi t = (1, t, fun z => MvPolynomial.eval t (CCD.quadric z)) := by
  refine Prod.ext (by simp [psi, excite]) (Prod.ext (by simp [psi, excite]) ?_)
  funext z
  simp [psi, excite, wedge, CCD.quadric, map_sum, apply_ite (MvPolynomial.eval t)]

def solutions (B : Matrix (Fin 2) (Fin 2) K) : Set K :=
  {x | ∃ E, B 0 0 + B 0 1 * x = E ∧ B 1 0 + B 1 1 * x = E * x}

def genericBlock (B : Matrix (Fin 2) (Fin 2) K) : Prop :=
  B 0 1 ≠ 0 ∧ discrim (B 0 1) (B 0 0 - B 1 1) (-B 1 0) ≠ 0

theorem generic_nonempty (K : Type*) [Field K] [CharZero K] :
    ∃ B : Matrix (Fin 2) (Fin 2) K, genericBlock B := by
  refine ⟨!![0,1;1,0], ?_⟩
  norm_num [genericBlock, discrim]

theorem two_four_FS [CharZero K] [IsAlgClosed K] (B : Matrix (Fin 2) (Fin 2) K)
    (hg : genericBlock B) :
    ((solutions B).ncard : ℤ) = ∑ i ∈ Finset.range 2, Segre.delta (Segre.sigma 0) i ∧
    (solutions B).ncard = 2 := by
  let a := B 0 1
  let b := B 0 0 - B 1 1
  let c := -B 1 0
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (discrim a b c) (by decide : 0 < 2)
  have h : discrim a b c = s*s := by rw [← hs, sq]
  have hn : s ≠ 0 := fun e => hg.2 (h.trans (by rw [e, zero_mul]))
  have pair : solutions B = {(-b+s)/(2*a), (-b-s)/(2*a)} := by
    ext x
    rw [Set.mem_insert_iff, Set.mem_singleton_iff, ← quadratic_eq_zero_iff hg.1 h]
    change (∃ E, _ ∧ _) ↔ _
    dsimp [a,b,c]
    constructor
    · rintro ⟨_, rfl, he⟩
      linear_combination -he
    · intro he
      exact ⟨_, rfl, by linear_combination -he⟩
  have sep : (-b+s)/(2*a) ≠ (-b-s)/(2*a) := by
    intro eq
    have e := (div_left_inj₀ (mul_ne_zero (two_ne_zero : (2 : K) ≠ 0) hg.1)).mp eq
    apply hn
    apply (mul_eq_zero.mp (show 2*s = 0 by linear_combination e)).resolve_left
    exact two_ne_zero
  rw [pair, Set.ncard_pair sep, Segre.total (m := 1) (by decide)]
  norm_num

end FormalChemResearch.CoupledCluster
