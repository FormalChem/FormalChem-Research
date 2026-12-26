module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7ShellSlice

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian HeSpatial
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 850000

namespace HeShell

def row (b : Bool) (n : ℕ) (u : PairL) : PairL :=
  ∑ a : Idx n, put b (basisOrb n a) (takeOrb b (basisOrb n a) u)

theorem row_inner (b : Bool) (n : ℕ) (u : PairL) :
    ⟪row b n u,u⟫_ℂ = (occ b n u : ℂ) := by
  simp only [row,occ,sum_inner,put_inner,
    inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_sum,
    Complex.ofReal_pow]

theorem row_same (b : Bool) (n : ℕ) (u : PairL) :
    ⟪row b n u,row b n u⟫_ℂ = (occ b n u : ℂ) := by
  suffices h : ∀ a : Idx n, takeOrb b (basisOrb n a) (row b n u) =
      takeOrb b (basisOrb n a) u by
    rw [← row_inner]
    conv_lhs => lhs; rw [row]
    conv_rhs => lhs; rw [row]
    simp only [sum_inner,put_inner,h]
  intro a
  simp [row,map_sum,take_put,basis_same,ite_smul]

theorem row_diff (b : Bool) {n m : ℕ} (hne : n ≠ m) (u : PairL) :
    ⟪row b n u,row b m u⟫_ℂ = 0 := by
  simp [row,sum_inner,inner_sum,put_eq,tens_inner,basis_inner,hne]

theorem occ_total (b : Bool) (u : PairL) :
    occ b 1 u + occ b 2 u + occ b 3 u ≤ ‖u‖ ^ 2 := by
  let v := row b 1 u + row b 2 u + row b 3 u
  have h : ⟪v,v⟫_ℂ = ((occ b 1 u + occ b 2 u + occ b 3 u : ℝ) : ℂ) := by
    simp only [v,inner_add_left,inner_add_right,row_same,
      row_diff b (show 1 ≠ 2 by decide), row_diff b (show 2 ≠ 1 by decide),
      row_diff b (show 1 ≠ 3 by decide), row_diff b (show 3 ≠ 1 by decide),
      row_diff b (show 2 ≠ 3 by decide), row_diff b (show 3 ≠ 2 by decide),
      zero_add,add_zero,Complex.ofReal_add]
  have h' : ⟪v,u⟫_ℂ = ⟪v,v⟫_ℂ := by
    rw [h]
    simp only [v,inner_add_left,row_inner,Complex.ofReal_add]
  have k := sq_nonneg ‖v-u‖
  rw [norm_sub_sq (𝕜 := ℂ),h',norm_sq_eq_re_inner (𝕜 := ℂ) v,h] at k
  simp only [RCLike.re_to_complex,Complex.ofReal_re] at k
  linarith only [k]

def base (b : Bool) (u : PairL) := takeOrb b e0 u

theorem occ_one (b : Bool) (u : PairL) : occ b 1 u = ‖base b u‖ ^ 2 := by
  obtain ⟨z,hz,h⟩ := e_phase
  have ht : takeOrb b (z • e0) u = conj z • base b u := by
    apply ext_inner_left ℂ
    intro f
    have hf : put b (z • e0) f = z • put b e0 f := by
      rw [put_eq,put_eq,← tens_flip b f,← tens_flip b f e0,← put_eq,← put_eq,map_smul]
    rw [← put_inner,hf,inner_smul_left,inner_smul_right,
      base,← put_inner]
  rw [occ,one_univ,Finset.sum_singleton,h,ht,norm_smul,mul_pow,RCLike.norm_conj,hz,one_mul]

def removeBase (b : Bool) (u : PairL) := u - put b e0 (base b u)

theorem removeBase_sq (b : Bool) (u : PairL) :
    ‖removeBase b u‖ ^ 2 = ‖u‖ ^ 2 - ‖base b u‖ ^ 2 := by
  rw [removeBase,norm_sub_sq (𝕜 := ℂ),inner_re_symm,put_inner,
    ← show base b u = takeOrb b e0 u from rfl,← norm_sq_eq_re_inner,put_eq,tens_sq,e_norm]
  ring

theorem occ_remove (b : Bool) (n : ℕ) (u : PairL) :
    occ b n (removeBase (!b) u) = occ b n u - ‖pN n (base (!b) u)‖ ^ 2 := by
  rw [occ,occ,pN_sq,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hp : ⟪basisOrb n a,base (!b) u⟫_ℂ = ⟪e0,takeOrb b (basisOrb n a) u⟫_ℂ := by
    rw [base,← put_inner,← put_inner,
      put_eq,tens_flip,put_eq]
  rw [removeBase,map_sub,take_flip,hp]
  have h := Q₀Z_sq (by norm_num : (0:ℝ) < 2) (takeOrb b (basisOrb n a) u)
  rwa [Q₀Z_apply,hyd1s_two] at h

theorem occ_bound (b : Bool) (u : PairL) :
    0 ≤ ‖u‖ ^ 2 - ‖base (!b) u‖ ^ 2 - ‖base b u‖ ^ 2 +
      ‖⟪he1sPairValue,u⟫_ℂ‖ ^ 2 -
      (occ b 2 u - ‖pN 2 (base (!b) u)‖ ^ 2) -
      (occ b 3 u - ‖pN 3 (base (!b) u)‖ ^ 2) := by
  have h := occ_total b (removeBase (!b) u)
  rw [occ_remove,occ_remove,occ_remove,removeBase_sq,occ_one,pN_one,norm_smul,mul_pow,e_norm,
    show ⟪e0,base (!b) u⟫_ℂ = ⟪he1sPairValue,u⟫_ℂ by
      rw [base,← put_inner,he_tens]] at h
  linarith only [h]

theorem occ_le (b : Bool) (n : ℕ) (u : PairL) :
    ‖pN n (base (!b) u)‖ ^ 2 ≤ occ b n u := by
  rw [← sub_nonneg,← occ_remove]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem pot_self {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (u : H1) :
    pot w u u = ((∫ x, ‖val u x‖ ^ 2 / w x : ℝ) : ℂ) := by
  rw [pot,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  rw [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,norm_div,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),← Complex.ofReal_pow,div_pow,Real.sq_sqrt (hw _)]

theorem free_form (u : H1) :
    energyOf u - W2 (val u) = partEnergy 0 u + partEnergy 1 u := by
  have hn (i : Fin 2) : pot (nuc i) u u = ((∫ x, ‖val u x‖^2 / ‖x i‖ : ℝ) : ℂ) :=
    pot_self (fun x => norm_nonneg (x i)) u
  have hs : pot sep u u = (W2 (val u) : ℂ) := pot_self (fun x => norm_nonneg (x 0-x 1)) u
  simp only [energyOf,form,Fin.sum_univ_two,hn,hs,inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,← Complex.ofReal_sum]
  unfold partEnergy
  rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num]
  simp only [← Complex.ofReal_add,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.ofReal_re]
  ring

end HeShell
open HeShell

theorem two_shell_bound (u : H1) :
    -(17/8 : ℝ)*‖val u‖^2 - 15/8*‖⟪he1sPairValue,val u⟫_ℂ‖^2 -
      3/8*‖pPair 2 (val u)‖^2 - 7/72*‖pPair 3 (val u)‖^2 ≤ energyOf u - W2 (val u) := by
  have hd a : axes true (spaceDirections a,0) = direction 0 a := by
    apply pairJoin.symm.injective
    change pairJoin.symm (pairJoin _) = _
    rw [pairJoin.symm_apply_apply]
    change _ = (direction (N := 2) 0 a 0,direction (N := 2) 0 a 1)
    simp [spaceDirections,direction]
  have hx := slice_bound u true 0 (fun _ => rfl) hd
  have hy := slice_bound u false 1 (fun _ => rfl) pairFlip_dir
  rw [occ_one] at hx hy
  rw [free_form,pPair_sq (by decide : 2 ≤ 2),pPair_sq (by decide : 2 ≤ 3)]
  have f := occ_bound true (val u)
  have g := occ_bound false (val u)
  have k := occ_le true 3 (val u)
  have l := occ_le false 3 (val u)
  have p := occ_le true 2 (val u)
  have q := occ_le false 2 (val u)
  simp only [Bool.not_true,Bool.not_false,base] at hx hy f g k l p q
  linarith only [hx,hy,f,g,k,l,p,q]

end
end AtomicIonization.Unconditional
