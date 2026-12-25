module

public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5Barta

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.LithiumDianion

open scoped RealInnerProductSpace

noncomputable def angularForce (f : BartaField) (n : Index → Direction) (i : Index) :=
  ∑ j, (f.K i j:ℝ) • n j

/-- Angular local energy of the positive trial exp(-∑ Kᵢⱼ nᵢ·nⱼ). -/
noncomputable def angularBarta (f : BartaField) (n : Index → Direction) :=
  ∑ i, let w := angularForce f n i
       let z := ⟪n i,w⟫
       (f.c i:ℝ)*(-2*z-‖w-z • n i‖^2)

private theorem force_inner (f : BartaField) (n : Index → Direction) (i : Index) :
    ⟪n i,angularForce f n i⟫ = ∑ j, (f.K i j:ℝ)*⟪n i,n j⟫ := by
  simp [angularForce,inner_sum,real_inner_smul_right]

private theorem force_square (f : BartaField) (n : Index → Direction) (i : Index) :
    ‖angularForce f n i‖^2 = ∑ j, ∑ k, (f.K i j:ℝ)*(f.K i k:ℝ)*⟪n j,n k⟫ := by
  rw [← real_inner_self_eq_norm_sq, angularForce, sum_inner]
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

set_option maxHeartbeats 2000000 in
theorem li5_barta_expansion (f : BartaField) (n : Index → Direction) (hn : ∀ i, ‖n i‖=1)
    (hc : ∀ i, 0 ≤ (f.c i:ℝ)) :
    (f.constant:ℝ)+(li5Pairs.map fun (i,j) => (f.gamma i j:ℝ)*⟪n i,n j⟫).sum ≤ angularBarta f n := by
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (li5_barta_row (n i) (angularForce f n i) (hn i) (f.s i)) (hc i))
  refine le_trans (le_of_eq ?_) bound
  simp_rw [force_inner, force_square]
  norm_num [BartaField.constant, BartaField.gamma, BartaField.K, li5Pairs, Fin.sum_univ_succ,
    Fin.reduceFinMk, min_def, max_def, hn]
  simp only [real_inner_comm (n 1) (n 0), real_inner_comm (n 2) (n 0), real_inner_comm (n 3) (n 0), real_inner_comm (n 4) (n 0), real_inner_comm (n 2) (n 1), real_inner_comm (n 3) (n 1), real_inner_comm (n 4) (n 1), real_inner_comm (n 3) (n 2), real_inner_comm (n 4) (n 2), real_inner_comm (n 4) (n 3)]
  ring

def AngularFibreBound (r : Index → ℝ) (G : ℝ) : Prop :=
  ∃ f : BartaField, f.Admissible r ∧ ∀ (x : Li5Config) (n : Index → Direction),
    li5Radius x = r → Function.Injective x → (∀ i, ‖n i‖=1) →
      (∀ i, r i • n i = x i) → G ≤ li5ZeroBarta x + angularBarta f n

theorem FibreBound.toAngular {r : Index → ℝ} {G : ℝ} (h : FibreBound r G) :
    AngularFibreBound r G := by
  obtain ⟨f,ha,hf⟩ := h
  refine ⟨f,ha,?_⟩
  intro x n hx hi hn he
  refine (hf x n hx hi hn he).trans ?_
  rw [bartaPotential,add_assoc]
  exact add_le_add le_rfl (li5_barta_expansion f n hn (fun i => (ha i).1))

end AtomicIonization.LithiumDianion
