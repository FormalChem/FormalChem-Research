module

public import FormalChemResearch.CoupledCluster.SD.FibreRanks

@[expose] public section


noncomputable section
open MvPolynomial

namespace FormalChemResearch.CCSD.Four

private def other (a : A1) : T :=
  rest (q := 3) a top4 ⟨Finset.subset_univ _,Finset.subset_univ _⟩ rfl

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private theorem compatible : ∀ (a : A1) (b : B), inside a (opp b) ↔ inside b (other a) := by
  decide +kernel

private theorem signs : ∀ (a : A1) (b : B) (h : inside a (opp b)) (g : inside b (other a)),
    let u := rest a (opp b) h (show 2=1+1 from rfl)
    let v := rest b (other a) g (show 3=2+1 from rfl)
    u = v ∧
    (-1:ℤ)^crossings b (opp b) * (-1:ℤ)^crossings a u =
      (-1:ℤ)^crossings a (other a) * (-1:ℤ)^crossings b v := by
  decide +kernel

variable {K : Type} [Field K]

theorem associate44 (s : Singles K) (w : Doubles K) :
    pairing K w (wedge rfl s s) = wedge rfl s (wedge rfl w s) top4 := by
  have hleft (x : Doubles K) :
      pairing K w x = ∑ b, (-1:K)^crossings b (opp b) * (w b * x (opp b)) := by
    change wedge rfl w x top4 = _
    unfold wedge
    apply Finset.sum_congr rfl
    intro b _
    rw [dite_eq_left (show inside b top4 from ⟨Finset.subset_univ _,Finset.subset_univ _⟩)]
    rfl
  have hright (x : T → K) :
      wedge rfl s x top4 = ∑ a, (-1:K)^crossings a (other a) * (s a * x (other a)) := by
    unfold wedge
    apply Finset.sum_congr rfl
    intro a _
    rw [dite_eq_left (show inside a top4 from ⟨Finset.subset_univ _,Finset.subset_univ _⟩)]
    rfl
  rw [hleft,hright]
  simp only [wedge, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : inside a (opp b)
  · have g := (compatible a b).mp h
    obtain ⟨he,hs⟩ := signs a b h g
    have hk := congrArg (Int.castRingHom K) hs
    simp only [map_mul,map_pow,map_neg,map_one] at hk
    rw [dite_eq_left h,dite_eq_left g]
    rw [he] at hk ⊢
    linear_combination w b * s a * s (rest b (other a) g (show 3=2+1 from rfl)) * hk
  · rw [dite_eq_right h,dite_eq_right (mt (compatible a b).mpr h)]
    ring

theorem orthogonal (s : Singles K) (w : Doubles K) (hw : w ∈ (multiplySingle s).ker) :
    pairing K w (halfSquare s) = 0 := by
  change pairing K w ((2:K)⁻¹ • wedge rfl s s) = 0
  have he : wedge rfl w s = 0 := by
    funext z
    rw [wedge_comm]
    exact congrFun (LinearMap.mem_ker.mp hw) z
  rw [map_smul,associate44,he,wedge_zero_right _ _ (0 : T → K) _ (fun _ => rfl),smul_zero]

variable [CharZero K]

/-- The fibre in the translated coordinate y = S²/6 - D = -W/3. -/
theorem fibre44 (s : Singles K) (d : Doubles K) :
    let a := halfSquare s
    let y := (3:K)⁻¹ • a - d
    pt s d ∈ ccsdZeroLocus K 4 4 ↔
      y ∈ (multiplySingle s).ker ∧ 9 * pairing K y y = 2 * pairing K a a := by
  intro a y
  have h3 : (∀ z, eval (pt s d) (exterior K 4 4 3 z) = 0) ↔ y ∈ (multiplySingle s).ker := by
    simp only [ev3,LinearMap.mem_ker,funext_iff,Pi.zero_apply]
    rfl
  have hq (hy : y ∈ (multiplySingle s).ker) :
      eval (pt s d) (exterior K 4 4 4 top4) = 0 ↔ 9 * pairing K y y = 2 * pairing K a a := by
    have hya : pairing K y a = 0 := orthogonal s y hy
    have hay : pairing K a y = 0 := (pairing_symm a y).trans hya
    have hd : d = (3:K)⁻¹ • a - y := (sub_sub_cancel _ _).symm
    rw [ev4 s d (h3.mpr hy),hd]
    change (4:K)⁻¹ * (0 - 2 * pairing K ((3:K)⁻¹ • a - y) (a - ((3:K)⁻¹ • a - y))) = 0 ↔ _
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,hya,hay,smul_eq_mul]
    constructor
    · intro h
      linear_combination (norm := (field_simp; ring)) 18 * h
    · intro h
      linear_combination (norm := (field_simp; ring)) h / 18
  constructor
  · intro h
    have hv := (mem_iff_exterior K _).mp h
    have hy := h3.mp (hv 3 le_rfl)
    exact ⟨hy,(hq hy).mp (hv 4 (by decide) _)⟩
  · rintro ⟨hy,h⟩
    exact mem44 _ (h3.mpr hy) ((hq hy).mpr h)

end FormalChemResearch.CCSD.Four
