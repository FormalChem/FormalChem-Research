module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7TriProject

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 900000



theorem P₃_swap (Z : ℕ) (i : Fin 3) (v : TriH) :
    triPerm (flip3 1) (P₃ Z i v) = P₃ Z (flip3 1 i) (triPerm (flip3 1) v) := by
  apply v3_injective
  rw [turn_val,P₃_val,P₃_val,turn_val]
  apply triKet_ext
  intro f g h
  rw [← turn_inner,← projL_inner,← projL_inner,← turn_inner]
  fin_cases i <;> simp [show flip3 1 0 = 1 by decide,show flip3 1 1 = 0 by decide,
    show flip3 1 2 = 2 by decide,turn_one_ket,projL_ket_zero,projL_ket_one,projL_ket_two]

theorem tri_alt_eq {v : TriH} (hv : alt v) : triPerm (flip3 1) v = -v :=
  v3_injective ((swapTri_alt_iff v).mp hv)

theorem P₃_pauli (Z : ℕ) {v : TriH} (hv : alt v) : P₃ Z 0 (P₃ Z 1 v) = 0 := by
  have ha : triPerm (flip3 1) (P₃ Z 0 (P₃ Z 1 v)) = P₃ Z 0 (P₃ Z 1 v) := by
    apply v3_injective
    rw [turn_val,P₃_val,P₃_val]
    apply triKet_ext
    intro f g h
    rw [← turn_inner,turn_one_ket]
    simp only [← projL_inner,projL_ket_zero,map_smul,projL_ket_one,smul_smul,mul_comm]
  rw [P₃_swap,P₃_swap,tri_alt_eq hv,show flip3 1 0 = 1 by decide,
    show flip3 1 1 = 0 by decide,map_neg,map_neg,P₃_comm Z 1 0] at ha
  let w := P₃ Z 0 (P₃ Z 1 v)
  have hz : (2:ℂ) • w = 0 := by
    rw [two_smul,← neg_eq_iff_add_eq_zero]
    exact ha
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

def occN (Z : ℕ) : TriH →ₗ[ℂ] TriH := P₃ Z 0 + P₃ Z 1 + P₃ Z 2

theorem occN_apply (Z : ℕ) (u : TriH) :
    occN Z u = P₃ Z 0 u + P₃ Z 1 u + P₃ Z 2 u := rfl

/-- Coefficients of the occupation generating polynomial ∏ᵢ(Qᵢ + t Pᵢ). -/
def occ (Z n : ℕ) (u : TriH) : TriH :=
  let a := P₃ Z 0 (P₃ Z 1 u)
  let b := P₃ Z 0 (P₃ Z 2 u) + P₃ Z 1 (P₃ Z 2 u)
  let t := P₃ Z 2 a
  match n with
  | 0 => u - occN Z u + (a + b) - t
  | 1 => occN Z u - (a + b) - (a + b) + (t + t + t)
  | 2 => a + b - (t + t + t)
  | 3 => t
  | _ => 0

theorem occ_three (Z : ℕ) {v : TriH} (hv : alt v) : occ Z 3 v = 0 := by
  simp [occ,P₃_pauli Z hv]

theorem occ_two (Z : ℕ) {v : TriH} (hv : alt v) :
    occ Z 2 v = P₃ Z 0 (P₃ Z 2 v) + P₃ Z 1 (P₃ Z 2 v) := by
  simp [occ,P₃_pauli Z hv]

theorem occ_one (Z : ℕ) {v : TriH} (hv : alt v) :
    occ Z 1 v = occN Z v - occ Z 2 v - occ Z 2 v := by
  simp [occ,P₃_pauli Z hv]

theorem occ_sum (Z : ℕ) {v : TriH} (hv : alt v) :
    occ Z 0 v + occ Z 1 v + occ Z 2 v = v := by
  simp only [occ,P₃_pauli Z hv,map_zero]
  abel

theorem occN_two (Z : ℕ) (hZ : 1 ≤ Z) {v : TriH} (hv : alt v) :
    occN Z (occ Z 2 v) = occ Z 2 v + occ Z 2 v := by
  have h0 : P₃ Z 0 (P₃ Z 1 (P₃ Z 2 v)) = 0 := by
    rw [P₃_comm Z 1 2,P₃_comm Z 0 2,P₃_pauli Z hv,map_zero]
  have h1 : P₃ Z 1 (P₃ Z 0 (P₃ Z 2 v)) = 0 := by rw [P₃_comm Z 1 0,h0]
  rw [occ_two Z hv,occN_apply]
  simp only [map_add,P₃_idem Z hZ,h0,h1,P₃_comm Z 2 0,P₃_comm Z 2 1,zero_add,add_zero]

theorem occN_sq (Z : ℕ) (hZ : 1 ≤ Z) {v : TriH} (hv : alt v) :
    occN Z (occN Z v) = occN Z v + occ Z 2 v + occ Z 2 v := by
  simp only [occ_two Z hv,occN_apply,map_add,P₃_idem Z hZ,P₃_comm Z 2 0,P₃_comm Z 2 1,
    P₃_comm Z 1 0,P₃_pauli Z hv]
  abel

theorem occN_one (Z : ℕ) (hZ : 1 ≤ Z) {v : TriH} (hv : alt v) :
    occN Z (occ Z 1 v) = occ Z 1 v := by
  rw [occ_one Z hv,map_sub,map_sub,occN_sq Z hZ hv,occN_two Z hZ hv]
  abel

theorem occN_zero (Z : ℕ) (hZ : 1 ≤ Z) {v : TriH} (hv : alt v) :
    occN Z (occ Z 0 v) = 0 := by
  have h := congrArg (occN Z) (occ_sum Z hv)
  rw [map_add,map_add,occN_one Z hZ hv,occN_two Z hZ hv,occ_one Z hv] at h
  calc
    _ = occN Z (occ Z 0 v) + (occN Z v - occ Z 2 v - occ Z 2 v) +
        (occ Z 2 v + occ Z 2 v) - occN Z v := by abel
    _ = 0 := by rw [h,sub_self]


theorem occupation_split (Z : ℕ) (hZ : 1 ≤ Z) {v : TriH} (hv : alt v)
    (B : TriH → TriH → ℝ)
    (add : ∀ x y z, B x (y+z) = B x y + B x z)
    (sym : ∀ x y, B x y = B y x)
    (comm : ∀ x y, B (occN Z x) y = B x (occN Z y)) :
    B v v = B (occ Z 0 v) (occ Z 0 v) + B (occ Z 1 v) (occ Z 1 v) +
        B (occ Z 2 v) (occ Z 2 v) ∧
    B v (occN Z v) = B (occ Z 1 v) (occ Z 1 v) + 2 * B (occ Z 2 v) (occ Z 2 v) := by
  let a := occ Z 0 v
  let b := occ Z 1 v
  let c := occ Z 2 v
  have ha : occN Z a = 0 := occN_zero Z hZ hv
  have hb : occN Z b = b := occN_one Z hZ hv
  have hc : occN Z c = c + c := occN_two Z hZ hv
  have hd : a + b + c = v := occ_sum Z hv
  have hz (x) : B 0 x = 0 := by
    have h := add x 0 0
    rw [add_zero] at h
    rw [sym]
    linarith
  have hadd (x y z) : B (x+y) z = B x z + B y z := by rw [sym,add,sym z x,sym z y]
  have hab := comm a b
  have hac := comm a c
  have hbc := comm b c
  rw [ha,hb,hz] at hab
  rw [ha,hc,hz,add] at hac
  rw [hb,hc,add] at hbc
  change B v v = B a a + B b b + B c c ∧ B v (occN Z v) = B b b + 2 * B c c
  rw [← hd,map_add,map_add,ha,hb,hc]
  simp only [hadd,add,sym b a,sym c a,sym c b,zero_add]
  constructor <;> linarith only [hab,hac,hbc]

theorem occ_mass_split (Z : ℕ) (hZ : 1 ≤ Z) {v : TriH} (hv : alt v) :
    ‖v3 v‖^2 = ‖v3 (occ Z 0 v)‖^2 + ‖v3 (occ Z 1 v)‖^2 + ‖v3 (occ Z 2 v)‖^2 ∧
    (⟪v3 v,v3 (occN Z v)⟫_ℂ).re = ‖v3 (occ Z 1 v)‖^2 + 2 * ‖v3 (occ Z 2 v)‖^2 := by
  simp only [norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact occupation_split Z hZ hv (fun x y => (⟪v3 x,v3 y⟫_ℂ).re)
    (by intros; rw [v3_add,inner_add_right,Complex.add_re])
    (fun x y => inner_re_symm (𝕜 := ℂ) (v3 x) (v3 y))
    (by intros; simp only [occN_apply,v3_add,inner_add_right,inner_add_left,P₃_inner])

attribute [local irreducible] P₃ occ occN

theorem occ_double_mass (Z : ℕ) {v : TriH} (hv : alt v) :
    ‖v3 (occ Z 2 v)‖^2 = 2 * ‖v3 (P₃ Z 1 (P₃ Z 2 v))‖^2 := by
  have hh : P₃ Z 0 (P₃ Z 1 (P₃ Z 2 v)) = 0 := by
    rw [P₃_comm Z 1 2,P₃_comm Z 0 2,P₃_pauli Z hv,map_zero]
  have h := triPerm_norm (flip3 1) (P₃ Z 0 (P₃ Z 2 v))
  rw [P₃_swap,P₃_swap,tri_alt_eq hv,show flip3 1 0 = 1 by decide,
    show flip3 1 2 = 2 by decide,map_neg,map_neg,v3_neg,norm_neg] at h
  have ho : ⟪v3 (P₃ Z 0 (P₃ Z 2 v)),v3 (P₃ Z 1 (P₃ Z 2 v))⟫_ℂ = 0 := by
    rw [P₃_inner,hh,v3_zero,inner_zero_right]
  rw [occ_two Z hv,v3_add]
  have aux (x y : TriL) (he : ⟪x,y⟫_ℂ = 0) (he' : ‖y‖ = ‖x‖) :
      ‖x+y‖^2 = 2 * ‖y‖^2 := by
    rw [norm_add_sq (𝕜 := ℂ),he,map_zero,he']
    ring
  exact aux _ _ ho h

theorem sector_mass (Z : ℕ) (hZ : 1 ≤ Z) (v : TriH) (hv : alt v) :
    occ Z 3 v = 0 ∧ ‖v3 v‖^2 = ∑ n : Fin 3, ‖v3 (occ Z n.val v)‖^2 ∧
    ‖v3 (occ Z 2 v)‖^2 = 2 * ‖v3 (P₃ Z 1 (P₃ Z 2 v))‖^2 := by
  refine ⟨occ_three Z hv,?_,occ_double_mass Z hv⟩
  rw [Fin.sum_univ_three]
  exact (occ_mass_split Z hZ hv).1

theorem occ_mass_proj (Z : ℕ) (hZ : 1 ≤ Z) (v : TriH) :
    (∑ i, ‖v3 (P₃ Z i v)‖^2) = (⟪v3 v,v3 (occN Z v)⟫_ℂ).re := by
  have hi i : ‖v3 (P₃ Z i v)‖^2 = (⟪v3 v,v3 (P₃ Z i v)⟫_ℂ).re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),P₃_inner,P₃_idem Z hZ,RCLike.re_to_complex]
  simp only [Fin.sum_univ_three,hi,occN_apply,v3_add,inner_add_right,Complex.add_re]

end
end AtomicIonization.Unconditional
