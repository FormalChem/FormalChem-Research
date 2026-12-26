module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Attainment

@[expose] public section
set_option warningAsError false

/-! Stationarity is expressed by derivatives along actual coordinate lines.
The two-centre and deletion estimates use the same shifted pair energy. -/

open LJ8SoundnessKernel LJ8UpperAndSeparation Pure3DSubclusters Finset
namespace Pure3DLJ8
noncomputable section

def Stationary (X : Config 8) : Prop :=
  ∀ V : Config 8, HasDerivAt (fun t : ℝ => ljEnergy (X + t • V)) 0 0

theorem stationary_of_minimizer {X : Config 8} (hm : Minimizer X) : Stationary X := by
  intro V
  have ho : IsOpen {Y : Config 8 | CollisionFree Y} := by
    simp only [CollisionFree, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (by unfold sqDist; fun_prop)
  have hl : IsLocalMin (fun t : ℝ => ljEnergy (X + t • V)) 0 := by
    have hc : Continuous (fun t : ℝ => X + t • V) := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (ho.mem_nhds (x := X + (0:ℝ) • V) (by simpa using hm.1))] with t ht
    change ljEnergy (X + (0:ℝ) • V) ≤ ljEnergy (X + t • V)
    simpa using hm.2 _ ht
  have hd : DifferentiableAt ℝ (fun t : ℝ => ljEnergy (X + t • V)) 0 := by
    unfold ljEnergy
    apply DifferentiableAt.fun_sum
    intro p hp
    have hn : sqDist (X + (0:ℝ) • V) p.1 p.2 ≠ 0 := by
      simpa using (hm.1 p.1 p.2 (mem_filter.mp hp).2.ne).ne'
    have hq : DifferentiableAt ℝ (fun t : ℝ => sqDist (X + t • V) p.1 p.2) 0 := by
      simp only [sqDist, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    exact ((hq.inv hn).pow 6).sub (differentiableAt_const _ |>.mul ((hq.inv hn).pow 3))
  have h := hd.hasDerivAt
  rw [hl.deriv_eq_zero] at h
  exact h

theorem Stationary.perm {X : Config 8} (hs : Stationary X) (σ : Equiv.Perm (Fin 8)) :
    Stationary (X ∘ σ) := by
  intro V
  have h (t : ℝ) : ljEnergy ((X ∘ σ) + t • V) = ljEnergy (X + t • (V ∘ σ.symm)) := by
    rw [← Pure3DLJ6.energy_perm (X + t • (V ∘ σ.symm)) σ]
    congr 1
    ext i a
    simp
  simp_rw [h]
  exact hs _

theorem Stationary.dilation {X : Config 8} (hs : Stationary X) :
    HasDerivAt (fun t => ljEnergy (dilate t X)) 0 1 := by
  have hd : HasDerivAt (fun t : ℝ => t-1) 1 1 := (hasDerivAt_id' _).sub_const _
  have ht : HasDerivAt (fun t : ℝ => ljEnergy (X + t • X)) 0 ((1:ℝ)-1) := by
    simpa using hs X
  have e : (fun t : ℝ => ljEnergy (dilate t X)) =
      (fun t : ℝ => ljEnergy (X + t • X)) ∘ (fun t : ℝ => t-1) := by
    funext t
    simp only [Function.comp_apply]
    congr 1
    ext i k
    simp [dilate]; ring
  rw [e]
  simpa using ht.comp (h := fun t : ℝ => t-1) 1 hd

def shift (s q : ℝ) : ℝ := (1+s)*q⁻¹^6 - (2+s)*q⁻¹^3
def vir (q : ℝ) : ℝ := q⁻¹^6 - q⁻¹^3
def proj (d a b : ℝ) : ℝ := (a+d-b)/2
def force (d a b : ℝ) : ℝ := proj d a b / a * vir a
def bond (s w d a b : ℝ) : ℝ := shift s a + w * force d a b

theorem shifted_lower {n : ℕ} (X : Config n) (hf : CollisionFree X)
    {L : ℝ} (hl : ∀ Y : Config n, CollisionFree Y → L ≤ ljEnergy Y)
    (s : ℝ) (hs : 0 ≤ s) :
    (2+s)^2/(4*(1+s))*L ≤ pairSum (shift s) X := by
  let c := (2+s)/(2*(1+s))
  have hc : 0 < c := by unfold c; positivity
  let t := c ^ (1/6 : ℝ)
  have ht : 0 < t := by unfold t; positivity
  have ht6 : t^6 = c := by
    unfold t
    rw [← Real.rpow_mul_natCast hc.le]
    norm_num
  have hY : CollisionFree (dilate t X) := by
    intro i j hn
    have e : sqDist (dilate t X) i j = t^2 * sqDist X i j := by
      simp only [dilate,sqDist,Fin.sum_univ_three]; ring
    rw [e]
    exact mul_pos (by positivity) (hf i j hn)
  apply le_trans (mul_le_mul_of_nonneg_left (hl _ hY) (by positivity))
  rw [ljEnergy_dilate, Finset.mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro p _
  rw [show t⁻¹^12 = (t⁻¹^6)^2 by ring, inv_pow, ht6]
  unfold shift c
  field_simp
  ring

theorem Stationary.energy {X : Config 8} (hs : Stationary X) (s : ℝ) :
    ljEnergy X = pairSum (shift s) X := ljEnergy_virial_shift X hs.dilation s

theorem Stationary.axial {X : Config 8} (hs : Stationary X) (hf : CollisionFree X)
    (i j : Fin 8) (hne : i ≠ j) :
    vir (sqDist X i j) +
      ∑ k ∈ (univ.erase i).erase j,
        force (sqDist X i j) (sqDist X i k) (sqDist X j k) = 0 := by
  let u := fun a => X i a - X j a
  let V : Config 8 := fun k => if k = i then u else 0
  have e (t : ℝ) : translateParticle X i u t = X + t • V := by
    ext k a
    by_cases hk : k = i <;> simp [translateParticle,V,hk]
  have hd : HasDerivAt (fun t => ljEnergy (translateParticle X i u t)) 0 0 := by
    simp_rw [e]; exact hs V
  have hb := stationary_axial_force_balance X hf i j hne hd
  have hdot (k : Fin 8) :
      coordDot (fun a => X i a - X k a) (fun a => X i a - X j a) =
      proj (sqDist X i j) (sqDist X i k) (sqDist X j k) := by
    simp only [coordDot,proj,sqDist,Fin.sum_univ_three]; ring
  have hsum : ∀ k : Fin 8,
      (12 * (sqDist X i k)⁻¹ ^ 4 - 12 * (sqDist X i k)⁻¹ ^ 7) *
        coordDot (fun a => X i a - X k a) (fun a => X i a - X j a) =
        -12 * force (sqDist X i j) (sqDist X i k) (sqDist X j k) := by
    intro k
    rw [hdot]
    unfold force vir
    ring
  simp_rw [hsum, ← mul_sum] at hb
  have hj : 12 * ((sqDist X i j)⁻¹ ^ 7 - (sqDist X i j)⁻¹ ^ 4) * sqDist X i j =
      12 * vir (sqDist X i j) := by
    unfold vir
    field_simp [(hf i j hne).ne']
  rw [hj] at hb
  linarith only [hb]

abbrev other (k : Fin 6) : Fin 8 := k.succ.succ
def leftQ (X : Config 8) (k : Fin 6) := sqDist X 0 (other k)
def rightQ (X : Config 8) (k : Fin 6) := sqDist X 1 (other k)
abbrev axis (X : Config 8) := sqDist X 0 1

theorem Stationary.balance {X : Config 8} (hs : Stationary X) (hf : CollisionFree X) :
    (vir (axis X) + ∑ k, force (axis X) (leftQ X k) (rightQ X k) = 0) ∧
    (vir (axis X) + ∑ k, force (axis X) (rightQ X k) (leftQ X k) = 0) := by
  have a := hs.axial hf 0 1 (by decide)
  have b := hs.axial hf 1 0 (by decide)
  rw [sq_symm X 1 0] at b
  rw [show ((univ : Finset (Fin 8)).erase 0).erase 1 = {2,3,4,5,6,7} by decide] at a
  rw [show ((univ : Finset (Fin 8)).erase 1).erase 0 = {2,3,4,5,6,7} by decide] at b
  constructor
  · simpa [axis,leftQ,rightQ,other,Fin.sum_univ_succ,Fin.succ,add_assoc] using a
  · simpa [axis,leftQ,rightQ,other,Fin.sum_univ_succ,Fin.succ,add_assoc] using b

theorem Stationary.two_center {X : Config 8} (hs : Stationary X) (hf : CollisionFree X)
    (s w : ℝ) (h : 0 ≤ s) :
    (2+s)^2/(4*(1+s))*(-3267/257) + shift s (axis X) + 2*w*vir (axis X) +
      ∑ k, (bond s w (axis X) (leftQ X k) (rightQ X k) +
        bond s w (axis X) (rightQ X k) (leftQ X k)) ≤ ljEnergy X := by
  have hl := shifted_lower (X ∘ other)
    (fun i j ne => hf _ _ ((Fin.succ_injective _).ne ((Fin.succ_injective _).ne ne)))
    UnconditionalSubclusters.lj3d_n6_energy_lower_bound s h
  obtain ⟨ha,hb⟩ := hs.balance hf
  rw [hs.energy s, pairSum_eight]
  simp only [bond, sum_add_distrib, ← mul_sum]
  unfold leftQ rightQ axis other at *
  dsimp only [Function.comp_def] at hl
  linarith only [hl, congrArg (w * ·) ha, congrArg (w * ·) hb]

theorem Stationary.deletion {X : Config 8} (hs : Stationary X) (hf : CollisionFree X)
    (s w : ℝ) (h : 0 ≤ s) :
    (2+s)^2/(4*(1+s))*(-165053841681/10000000000) + shift s (axis X) + w*vir (axis X) +
      ∑ k, bond s w (axis X) (leftQ X k) (rightQ X k) ≤ ljEnergy X := by
  have hl := shifted_lower (fun i : Fin 7 => X i.succ)
    (fun i j ne => hf _ _ ((Fin.succ_injective _).ne ne))
    UnconditionalSubclusters.lj3d_n7_energy_lower_bound s h
  have ha := (hs.balance hf).1
  rw [hs.energy s, pairSum_succ, Fin.sum_univ_succ (n := 6), show (0 : Fin 7).succ = 1 from rfl]
  simp only [bond, sum_add_distrib, ← mul_sum, Function.comp_def]
  unfold leftQ rightQ axis other at *
  linarith only [hl, congrArg (w * ·) ha]

end
end Pure3DLJ8
