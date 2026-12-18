import Conjectures.CoupledCluster.CCN2RHFBranchReal
import Conjectures.CoupledCluster.CCN2ActiveMOEnvelopesModel
import Conjectures.CoupledCluster.CCN2AllERIs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCN2AllERIs Sym
noncomputable section

theorem xSwap (R : ℝ) (i j : AO) :
    n2CholeskyInvT R (swapXYSAO i) (swapXYSAO j) = n2CholeskyInvT R i j := by
  have hu : Chol.unitU R (swapXYSAO i) (swapXYSAO j) = Chol.unitU R i j := by
    fin_cases i <;> fin_cases j <;> rfl
  have hp : Chol.pivot (swapXYSAO j) R = Chol.pivot j R := by fin_cases j <;> rfl
  simp only [n2CholeskyInvT, Matrix.mul_diagonal, hu, hp]

theorem hSwap (R : ℝ) (i j : AO) :
    n2SAOCoreH R (swapXYSAO i) (swapXYSAO j) = n2SAOCoreH R i j := by
  fin_cases i <;> fin_cases j <;> rfl

def sw : AO ≃ AO :=
  ⟨swapXYSAO,swapXYSAO,by intro i; fin_cases i <;> rfl,by intro i; fin_cases i <;> rfl⟩

theorem hXswap (R : ℝ) (i j : AO) : hX R (sw i) (sw j) = hX R i j := by
  symm
  simp only [hX,Finset.mul_sum]
  refine Fintype.sum_equiv sw _ _ fun a => Fintype.sum_equiv sw _ _ fun b => ?_
  simp only [sw,Equiv.coe_fn_mk,xSwap,hSwap]

theorem gXswap (R : ℝ) (i j k l : AO) : gX R (sw i) (sw j) (sw k) (sw l) = gX R i j k l := by
  symm
  simp only [gX,Finset.mul_sum]
  refine Fintype.sum_equiv sw _ _ fun a => Fintype.sum_equiv sw _ _ fun b =>
    Fintype.sum_equiv sw _ _ fun c => Fintype.sum_equiv sw _ _ fun d => ?_
  simp only [sw,Equiv.coe_fn_mk,xSwap,n2SAOERI_swapXY]

theorem gXzero (R : ℝ) (i j k l : AO)
    (h : irrep i ^^^ irrep j ≠ irrep k ^^^ irrep l) : gX R i j k l = 0 := by
  simp only [gX,Finset.mul_sum]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
    Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
  by_cases ha : irrep a = irrep i
  · by_cases hb : irrep b = irrep j
    · by_cases hc : irrep c = irrep k
      · by_cases hd : irrep d = irrep l
        · have hx : saoAllowed a b c d = false := by simp [saoAllowed,ha,hb,hc,hd,h]
          rw [n2SAOERI_eq_zero_of_not_allowed R hx]
          simp
        · simp [n2CholeskyInvT_zero R (.inr hd)]
      · simp [n2CholeskyInvT_zero R (.inr hc)]
    · simp [n2CholeskyInvT_zero R (.inr hb)]
  · simp [n2CholeskyInvT_zero R (.inr ha)]

def index (p : Orb) (i : Three) :=
  if p = 2 then sigma 0 i else if p = 5 then sigma 1 i else piIndex p

def weight (p : Orb) (i : Three) :=
  if p = 2 then axis 0 i else if p = 5 then axis 1 i else
    if i = 0 then Expr.unit else Expr.zero

theorem orbitVal (R : ℝ) (z : Pair → V) (p : Orb) (f : AO → Expr) :
    (orbit p f).val R z = ∑ i, (weight p i).val R z * (f (index p i)).val R z := by
  fin_cases p <;> simp [orbit,weight,index,sum3,Fin.sum_univ_three,Expr.val]

theorem irrepIndex : ∀ p i, irrep (index p i) = CCN2ActiveBridge.character p := by decide
theorem swIndex (p : Orb) (i : Three) : index (xy p) i = sw (index p i) := by
  fin_cases p <;> fin_cases i <;> rfl
theorem swWeight (p : Orb) (i : Three) : weight (xy p) i = weight p i := by
  fin_cases p <;> rfl

theorem valG (R : ℝ) (z : Pair → V) (p q r t : Orb) :
    (activeG p q r t).val R z =
    ∑ i, ∑ j, ∑ k, ∑ l, (weight p i).val R z * ((weight q j).val R z *
      ((weight r k).val R z * ((weight t l).val R z *
        gX R (index p i) (index q j) (index r k) (index t l)))) := by
  simp only [activeG,orbitVal,Finset.mul_sum,Expr.val]

theorem activeGzero (R : ℝ) (z : Pair → V) (p q r t : Orb)
    (h : CCN2ActiveBridge.character p ^^^ CCN2ActiveBridge.character q ≠
      CCN2ActiveBridge.character r ^^^ CCN2ActiveBridge.character t) :
    (activeG p q r t).val R z = 0 := by
  rw [valG]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
  rw [gXzero R _ _ _ _ (by simpa only [irrepIndex] using h)]
  simp

theorem activeGswap (R : ℝ) (z : Pair → V) (p q r t : Orb) :
    (activeG (xy p) (xy q) (xy r) (xy t)).val R z = (activeG p q r t).val R z := by
  simp only [valG,swWeight,swIndex,gXswap]

theorem kernelSwap (R : ℝ) (z : Pair → V) (i j k l : AO) :
    (kernel (sw i) (sw j) (sw k) (sw l)).val R z = (kernel i j k l).val R z := by
  change gX R (sw i) (sw j) (sw k) (sw l) + gX R (sw i) (sw j) (sw k) (sw l) -
    gX R (sw i) (sw k) (sw l) (sw j) = _
  rw [gXswap,gXswap]
  rfl

theorem splitSwap (R : ℝ) (z : Pair → V) (b : Pair) (i j : AO) :
    (splitField b (sw i) (sw j)).val R z = (splitField b i j).val R z := by
  have h (a c : Three) :
      (kernel (sw i) (sw j) (sigma b a) (sigma b c)).val R z =
      (kernel i j (sigma b a) (sigma b c)).val R z := by
    have hσ (x : Three) : sw (sigma b x) = sigma b x := by fin_cases b <;> fin_cases x <;> rfl
    simpa only [hσ] using kernelSwap R z i j (sigma b a) (sigma b c)
  have valSum (f : Three → Expr) : (sum3 f).val R z = ∑ k, (f k).val R z := by
    rw [Fin.sum_univ_three]; rfl
  have valMul (a c : Expr) : (a*c).val R z = a.val R z * c.val R z := rfl
  simp only [splitField,valSum,valMul,h]

theorem coreSwap (R : ℝ) (z : Pair → V) (i j : AO) :
    (coreField (sw i) (sw j)).val R z = (coreField i j).val R z := by
  change hX R (sw i) (sw j) + (splitField 0 (sw i) (sw j)).val R z +
    (splitField 1 (sw i) (sw j)).val R z = _
  rw [hXswap,splitSwap,splitSwap]
  rfl

theorem activeHswap (R : ℝ) (z : Pair → V) (p : Orb) :
    (activeH (xy p)).val R z = (activeH p).val R z := by
  simp only [activeH,orbitVal,swWeight,swIndex,coreSwap]

end
end W4_CoupledCluster.CCN2RHFBranch
