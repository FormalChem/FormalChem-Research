module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJLocalRigidityAndVacancy
public import FormalChemResearch.LJ2DCrystallization.SurfaceEnergy.Isoperimetry

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Finset LJBochnerKernel LJ2DAnalyticBridgeAndUniqueness LJStage4
open LJMod36PoissonDeriv (aStar)

namespace LJStage5

def patch (T : Finset Site) (i : Fin T.card) : Point2 :=
  a2Pt (T.equivFin.symm i).val

theorem patch_injective (T : Finset Site) : Function.Injective (patch T) :=
  a2Pt_injective.comp (Subtype.val_injective.comp T.equivFin.symm.injective)

theorem a2Pt_sub (q p : Site) : a2Pt (q - p) = a2Pt q - a2Pt p := by
  unfold a2Pt
  rw [← smul_sub]
  congr 1
  ext k
  fin_cases k <;> simp [a2Vec] <;> ring

/-- The six steps are exactly the nearest-neighbour shell. -/
theorem mem_directions_iff (d : Site) : d ∈ directions ↔ ‖a2Pt d‖ = aStar := by
  have ha : 0 < aStar := LJEwaldConstants.a_star_pos
  obtain ⟨m,n⟩ := d
  rw [← pow_left_inj₀ (norm_nonneg _) ha.le (show (2 : ℕ) ≠ 0 by decide), a2Pt_norm_sq,
    mul_eq_right₀ (pow_ne_zero 2 ha.ne'), Int.cast_eq_one]
  constructor
  · simp only [directions, mem_insert, mem_singleton, Prod.mk.injEq]
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;>
      norm_num
  · intro h
    have hs : m ^ 2 + n ^ 2 ≤ 2 := by nlinarith [sq_nonneg (m+n)]
    have hm : -1 ≤ m ∧ m ≤ 1 := by
      have : m ^ 2 ≤ 2 := by linarith [sq_nonneg n]
      constructor <;> by_contra! h' <;> nlinarith
    have hn : -1 ≤ n ∧ n ≤ 1 := by
      have : n ^ 2 ≤ 2 := by linarith [sq_nonneg m]
      constructor <;> by_contra! h' <;> nlinarith
    obtain ⟨hm₁,hm₂⟩ := hm
    obtain ⟨hn₁,hn₂⟩ := hn
    interval_cases m <;> interval_cases n <;> norm_num [directions] at *

def bond (d : Site) : ℝ := -ljPotential ‖a2Pt d‖

theorem bond_pos {d : Site} (hd : d ≠ 0) : 0 < bond d :=
  neg_pos.mpr (a2Pt_potential_neg hd)

@[simp] theorem bond_zero : bond 0 = 0 := by
  change -ljPotential ‖a2Pt (0, 0)‖ = 0
  simp [ljPotential]

theorem bond_nonneg (d : Site) : 0 ≤ bond d := by
  by_cases h : d = 0
  · simp [h]
  exact (bond_pos h).le

theorem bond_hasSum : HasSum bond (-(2 * e_tri Z_A2_6 Z_A2_12)) :=
  a2_potential_hasSum.neg

theorem bond_sub (p q : Site) : bond (q - p) = -ljPotential ‖a2Pt p - a2Pt q‖ := by
  rw [bond, a2Pt_sub, norm_sub_rev]

theorem energy_reindex {N : ℕ} (X : Fin N → Point2) (v : Fin N → Site)
    (T : Finset Site) (hx : ∀ i, a2Pt (v i) = X i)
    (reindex : ∀ g : Site → ℝ, (∑ i, g (v i)) = ∑ p ∈ T, g p) :
    ljEnergy X = -(1 / 2 : ℝ) * ∑ p ∈ T, ∑ q ∈ T, bond (q - p) := by
  rw [ljEnergy_eq_half_offDiag_sum, neg_mul, ← mul_neg, ← sum_neg_distrib]
  congr 1
  rw [← reindex (fun p => -(∑ q ∈ T, bond (q - p)))]
  apply sum_congr rfl
  intro i _
  rw [← reindex (fun q => bond (q - v i)), ← sum_neg_distrib, sum_filter_of_ne (by
    intro j _ hj h
    subst j
    simp [ljPotential] at hj)]
  simp only [bond_sub, neg_neg, hx]

theorem patch_energy (T : Finset Site) :
    ljEnergy (patch T) = -(1 / 2 : ℝ) * ∑ p ∈ T, ∑ q ∈ T, bond (q - p) :=
  energy_reindex _ (fun i => (T.equivFin.symm i).val) T (fun _ => rfl) (fun g =>
    (T.equivFin.symm.sum_comp (fun p : T => g p.val)).trans (T.sum_attach g))

/-- Any injectively enumerated set of physical lattice sites has the energy of
    its coordinate patch, independently of the original ordering. -/
theorem energy_of_lattice_sites {N : ℕ} (X : Fin N → Point2) (hi : Function.Injective X)
    (hX : ∀ i, X i ∈ a2Set aStar) :
    ∃ T : Finset Site, T.card = N ∧ ljEnergy X = ljEnergy (patch T) := by
  change ∀ i, ∃ d : Site, a2Pt d = X i at hX
  choose v hv using hX
  have hinj : Function.Injective v := by
    intro i j he
    exact hi (by rw [← hv, ← hv, he])
  refine ⟨univ.image v, by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin], ?_⟩
  rw [patch_energy]
  exact energy_reindex X v _ hv (fun _ => (sum_image hinj.injOn).symm)

/-- The inner sum ranges over the entire complement in the infinite lattice. -/
def cut (T : Finset Site) : ℝ :=
  (1 / 2 : ℝ) * ∑ p ∈ T, ∑' q : {q : Site // q ∉ T}, -ljPotential ‖a2Pt p - a2Pt q.val‖

theorem lj2d_exact_a2_patch_cut (T : Finset Site) :
    ljEnergy (patch T) - T.card * e_tri Z_A2_6 Z_A2_12 = cut T := by
  have row (p : Site) : HasSum (fun q => bond (q - p)) (-(2 * e_tri Z_A2_6 Z_A2_12)) := by
    simpa only [Function.comp_def, Equiv.subRight_apply] using
      (Equiv.subRight p).hasSum_iff.mpr bond_hasSum
  have total := sum_congr (s₁ := T) (s₂ := T) rfl (fun p _ =>
    ((row p).summable.sum_add_tsum_subtype_compl T).trans (row p).tsum_eq)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at total
  rw [patch_energy, cut]
  simp only [← bond_sub]
  linarith only [total]

def crossing (T : Finset Site) (d : Site) : ℝ := (exits T d).card * bond d

/-- Regroup the absolutely convergent cut by displacement. -/
theorem crossing_hasSum (T : Finset Site) : HasSum (crossing T) (2 * cut T) := by
  let row (p d : Site) := if p + d ∉ T then bond d else 0
  have hs (p : Site) (_ : p ∈ T) : Summable (row p) :=
    (bond_hasSum.summable.indicator {d | p + d ∉ T}).congr (by
      intro d
      by_cases hd : p + d ∈ T <;> simp [row, Set.indicator, hd])
  have he : crossing T = fun d => ∑ p ∈ T, row p d := by
    funext d
    rw [crossing, exits, ← sum_boole, sum_mul]
    simp [row, ite_mul]
  have hr (p : Site) : (∑' d, row p d) =
      ∑' q : {q : Site // q ∉ T}, -ljPotential ‖a2Pt p - a2Pt q.val‖ := by
    let g (q : Site) := -ljPotential ‖a2Pt p - a2Pt q‖
    let S := {q : Site | q ∉ T}
    refine Eq.trans ?_ (_root_.tsum_subtype S g).symm
    refine Eq.trans ?_ ((Equiv.addLeft p).tsum_eq (S.indicator g))
    apply tsum_congr
    intro d
    by_cases hd : p + d ∈ T <;>
      simp [S, Set.indicator, Equiv.coe_addLeft, row, hd, g, ← bond_sub]
  rw [he]
  apply (summable_sum hs).hasSum_iff.mpr
  rw [Summable.tsum_finsetSum hs, cut, ← mul_assoc]
  simp [hr]

theorem nearest_cut_lower (T : Finset Site) :
    (1 / 2 : ℝ) * |ljPotential aStar| * boundary T ≤ cut T := by
  have h := (crossing_hasSum T).summable.sum_le_tsum (f := crossing T) directions
    (fun d _ => mul_nonneg (Nat.cast_nonneg _) (bond_nonneg d))
  have hb (d : Site) (hd : d ∈ directions) : bond d = |ljPotential aStar| := by
    have hn := (mem_directions_iff d).mp hd
    rw [← hn, abs_of_neg (a2Pt_potential_neg (by
      intro he
      rw [he] at hd
      exact (by decide : (0 : Site) ∉ directions) hd))]
    rfl
  rw [(crossing_hasSum T).tsum_eq,
    sum_congr rfl (fun d hd => show crossing T d = (exits T d).card * |ljPotential aStar|
      by rw [crossing, hb d hd]), ← sum_mul, ← Nat.cast_sum] at h
  unfold boundary
  linarith only [h]

end LJStage5
