import Conjectures.CoupledCluster.CCN2RHFBranchAO0
import Conjectures.CoupledCluster.CCN2RHFBranchAO1
import Conjectures.CoupledCluster.CCN2RHFBranchAO2
import Conjectures.CoupledCluster.CCN2RHFBranchAO3
import Conjectures.CoupledCluster.CCN2RHFBranchAO4
import Conjectures.CoupledCluster.CCN2RHFBranchAO5
import Conjectures.CoupledCluster.CCN2RHFBranchAO6
import Conjectures.CoupledCluster.CCN2RHFBranchAO7
import Conjectures.CoupledCluster.CCN2RHFBranchAO8
import Conjectures.CoupledCluster.CCN2RHFBranchAO9
import Conjectures.CoupledCluster.CCN2RHFBranchAO10
import Conjectures.CoupledCluster.CCN2RHFBranchAO11
import Conjectures.CoupledCluster.CCN2RHFBranchAO12
import Conjectures.CoupledCluster.CCN2RHFBranchAO13
import Conjectures.CoupledCluster.CCN2AllERIs
import Conjectures.CoupledCluster.CCN2RHFBranchOrth
import Conjectures.CoupledCluster.CCN2RHFBranchReal
import Conjectures.CoupledCluster.CCN2RHFBranchCore
import Conjectures.CoupledCluster.CCN2RHFBranchInv

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2ERIData CCN2AllERIs CCBeH2Integrals.Packed
open CCBeH2RHFBranch.Precise (zero_mem)

noncomputable section

set_option synthInstance.maxSize 4096 in
private theorem coverage : ∀ k : Fin 199,
    k ∈ group0 ∨ k ∈ group1 ∨ k ∈ group2 ∨ k ∈ group3 ∨ k ∈ group4 ∨ k ∈ group5 ∨
    k ∈ group6 ∨ k ∈ group7 ∨ k ∈ group8 ∨ k ∈ group9 ∨ k ∈ group10 ∨ k ∈ group11 ∨
    k ∈ group12 ∨ k ∈ group13 := by decide +kernel

private theorem checkedAO (s : SubInt) (k : Fin 199) : aoCheck s k = true := by
  rcases coverage k with h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact group0_ok s h
  · exact group1_ok s h
  · exact group2_ok s h
  · exact group3_ok s h
  · exact group4_ok s h
  · exact group5_ok s h
  · exact group6_ok s h
  · exact group7_ok s h
  · exact group8_ok s h
  · exact group9_ok s h
  · exact group10_ok s h
  · exact group11_ok s h
  · exact group12_ok s h
  · exact group13_ok s h

theorem aoMem {s : SubInt} {R : ℝ} (hR : R ∈ subNeighborhood s) (k : Fin 199) :
    (eriW s k).model.Mem (coordSub s R)
      (n2AOERI R (aoRep k).1.1 (aoRep k).1.2 (aoRep k).2.1 (aoRep k).2.2) := by
  have hc := checkedAO s k
  unfold aoCheck at hc
  dsimp only at hc
  have ho : (FastERI.fastTwo s (aoRep k).1.1 (aoRep k).1.2 (aoRep k).2.1 (aoRep k).2.2).ok = true := by
    simp only [Witness.check, N2TM.forceTM_eq, TM.tighten, TM.sub, TM.add,
      FastTM.toTM, Bool.and_eq_true_iff] at hc
    exact hc.1.1.1
  rw [FastERI.fastTwo_matches _ _ _ _ _ ho] at hc
  exact Witness.sound (coordSub_bound hR) ((Atom.two _ _ _ _).valid s hR) hc

theorem rawMem {s : SubInt} {R : ℝ} (hR : R ∈ subNeighborhood s) (a b c d : AO) :
    (raw s a b c d).Mem (coordSub s R) (n2AOERI R a b c d) := by
  rw [AOSym.n2AOERI_eq_lut]
  have h := aoMem hR (AOSym.lutIdx a b c d)
  change (if AOSym.lutCode a b c d = 0 then TM.exact 0
    else if AOSym.lutCode a b c d < 256 then (eriW s (AOSym.lutIdx a b c d)).model
    else (eriW s (AOSym.lutIdx a b c d)).model.neg).Mem _ _
  unfold AOSym.lutSign
  split_ifs
  · simpa using zero_mem (coordSub s R)
  · simpa using h
  · simpa using TM.mem_neg h

theorem selectMem {x R : ℝ} {t : AO → TM} {f : AO → F}
    (i : AO) (h : ∀ a, (t a).Mem x ((f a).val R)) :
    (selectTM i t).Mem x ((Sym.select i f).val R) := by
  unfold selectTM Sym.select
  dsimp only
  split
  · exact TM.mem_add (h _) (h _)
  · exact TM.mem_sub (h _) (h _)

theorem saoMem {s : SubInt} {R : ℝ} (hR : R ∈ subNeighborhood s) (i j k l : AO) :
    (sao s i j k l).Mem (coordSub s R) (n2SAOERI R i j k l) := by
  unfold n2SAOERI Sym.saoERIF sao
  apply stored
  exact selectMem i fun a => selectMem j fun b => selectMem k fun c =>
    selectMem l fun d => rawMem hR a b c d

private theorem sum_fin10 (f : Fin 10 → ℝ) :
    ∑ k : Fin 10, f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) = _
  ring

private theorem sumMem {x : ℝ} {f : AO → TM} {g : AO → ℝ}
    (h : ∀ i, (f i).Mem x (g i)) : (sum10 f).Mem x (∑ i, g i) := by
  rw [sum_fin10]
  exact TM.mem_add (TM.mem_add (TM.mem_add (TM.mem_add (TM.mem_add (TM.mem_add (TM.mem_add
    (TM.mem_add (TM.mem_add (h 0) (h 1)) (h 2)) (h 3)) (h 4)) (h 5)) (h 6)) (h 7)) (h 8)) (h 9)

private theorem colMem {s : SubInt} {R : ℝ} (hR : R ∈ subNeighborhood s) (i : AO)
    {f : AO → TM} {g : AO → ℝ} (h : ∀ j, (f j).Mem (coordSub s R) (g j)) :
    (col s i f).Mem (coordSub s R) (∑ j, n2CholeskyInvT R j i * g j) := by
  apply stored
  apply sumMem
  intro j
  split
  · rename_i hz
    rw [n2CholeskyInvT_zero R hz,zero_mul]
    exact zero_mem _
  · exact TM.mem_mul (coordSub_bound hR) (invMem hR j i) (h j)

theorem gX12 (R : ℝ) (i j k l : AO) : gX R j i k l = gX R i j k l := by
  simp only [gX,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [n2SAOERI_swap12]
  ring

theorem gX34 (R : ℝ) (i j k l : AO) : gX R i j l k = gX R i j k l := by
  simp only [gX,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [n2SAOERI_swap34]
  ring

theorem gXpair (R : ℝ) (i j k l : AO) : gX R k l i j = gX R i j k l := by
  simp only [gX,Finset.mul_sum]
  let e : (AO × AO) × (AO × AO) ≃ (AO × AO) × (AO × AO) :=
    ⟨fun x => (x.2, x.1), fun x => (x.2, x.1), fun _ => rfl, fun _ => rfl⟩
  have h1 : ∀ f : AO → AO → AO → AO → ℝ,
      ∑ a : AO, ∑ b : AO, ∑ c : AO, ∑ d : AO, f a b c d =
      ∑ x : (AO × AO) × (AO × AO), f x.1.1 x.1.2 x.2.1 x.2.2 := by
    intro f
    simp only [Fintype.sum_prod_type]
  rw [h1, h1]
  refine Fintype.sum_equiv e _ _ fun x => ?_
  dsimp only [e, Equiv.coe_fn_mk]
  rw [n2SAOERI_swap1234]
  ring

theorem gXsort (R : ℝ) (a b c d : AO) :
    let q := Sym.sort4 a b c d
    gX R q.1.1 q.1.2 q.2.1 q.2.2 = gX R a b c d := by
  dsimp only [Sym.sort4, Sym.sort2]
  have h12 : ∀ x y u v : AO, gX R (min x y) (max x y) u v = gX R x y u v := by
    intro x y u v
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, gX12]
  have h34 : ∀ x y u v : AO, gX R x y (min u v) (max u v) = gX R x y u v := by
    intro x y u v
    rcases le_total u v with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, gX34]
  by_cases hc :
      10 * (min a b).val + (max a b).val ≤ 10 * (min c d).val + (max c d).val
  · simp only [hc, ite_true]; rw [h12, h34]
  · simp only [hc, ite_false]; rw [gXpair, h12, h34]


private theorem directMem {s : SubInt} {R : ℝ} (hR : R ∈ subNeighborhood s) (i j k l : AO) :
    (directGT s i j k l).Mem (coordSub s R) (gX R i j k l) := by
  unfold directGT gX
  exact colMem hR i fun a => colMem hR j fun b =>
    colMem hR k fun c => colMem hR l fun d => saoMem hR a b c d

theorem gtMem {s : SubInt} {R : ℝ} (hR : R ∈ subNeighborhood s) (i j k l : AO) :
    (gt s i j k l).Mem (coordSub s R) (gX R i j k l) := by
  unfold gt
  dsimp only
  split
  · rename_i hq
    have hc := orthChecked s (orthIndex (Sym.sort4 i j k l))
    unfold orthCheck at hc
    rw [hq] at hc
    rw [← gXsort R i j k l]
    exact Witness.sound (coordSub_bound hR) (directMem hR _ _ _ _) hc
  · exact directMem hR i j k l

theorem models {s : SubInt} {R : ℝ} (hR : R ∈ subNeighborhood s) : Models s R where
  inv := invMem hR
  h i j := by
    unfold ht hX
    exact colMem hR i fun a => colMem hR j fun b => coreMem hR a b
  g := gtMem hR

end
end W4_CoupledCluster.CCN2RHFBranch
