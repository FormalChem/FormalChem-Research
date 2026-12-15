import Phase4AProjectionBase
import Phase4AGeometricPoly
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip
open MvPolynomial LowOrders Phase4AKronecker
noncomputable section

def gapMonomial (u a d : Nat) (c : Int) : Geom := monomialAt u a c*(1-X 0)^d

private theorem gap_succ (u a d : Nat) (c : Int) :
    gapMonomial u a (d+1) c = gapMonomial u a d c-gapMonomial (u+1) a d c := by
  simp only [gapMonomial,monomialAt,pow_succ]; ring

def atomKernel (rev : Bool) (w : Nat) : Geom :=
  let a := (fields rev w).1
  gapMonomial a.2.1 (idx a.2.2 (phase4aWordDigit w 6)) a.2.2 (phase4aWordCoefficient w)

def kernelPoly (u : Kernel) : Geom :=
  (u.weights.map fun h => monomialAt u.step h.1 h.2).sum

def fromAtoms (b : Block) (rev : Bool) : Geom :=
  (b.ids.map (fun i => atomKernel rev (rawWord rev i))).sum

def fromKernels (b : Block) : Geom := (b.kernels.map kernelPoly).sum

private theorem mono_mass (u a : Nat) (c : Int) : Phase4AKronecker.mass (monomialAt u a c) = |c| := by
  rw [mono_eq,mass_monomial]

private theorem mono_degree (u a : Nat) (c : Int) : (monomialAt u a c).degreeOf 0 ≤ u := by
  rw [mono_eq]
  by_cases hc : c=0
  · simp [hc]
  · rw [degreeOf_monomial_eq _ _ hc]; simp

private theorem gap_bounds (u a d : Nat) (c : Int) :
    (gapMonomial u a d c).degreeOf 0 ≤ u+d ∧ Phase4AKronecker.mass (gapMonomial u a d c) ≤ |c| * (2:ℤ)^d := by
  induction d generalizing u with
  | zero => simp [gapMonomial,mono_mass,mono_degree]
  | succ d ih =>
    obtain ⟨da,ma⟩ := ih u
    obtain ⟨db,mb⟩ := ih (u+1)
    rw [gap_succ]
    refine ⟨(degreeOf_sub_le ..).trans (max_le (by omega) (by omega)),?_⟩
    rw [sub_eq_add_neg]
    apply (mass_add_le ..).trans
    have hn (p : Geom) : Phase4AKronecker.mass (-p)=Phase4AKronecker.mass p := by classical simp [Phase4AKronecker.mass]
    rw [hn,pow_succ]
    linarith

private theorem list_bounds {ι : Type*} (xs : List ι) (f : ι → Geom) (cost : ι → Int)
    (degree : ∀ x ∈ xs, (f x).degreeOf 0<35) (size : ∀ x ∈ xs, Phase4AKronecker.mass (f x) ≤ cost x) :
    ((xs.map f).sum).degreeOf 0<35 ∧ Phase4AKronecker.mass (xs.map f).sum ≤ (xs.map cost).sum := by
  induction xs with
  | nil => simp [Phase4AKronecker.mass]
  | cons x xs ih =>
    obtain ⟨d,m⟩ := ih (fun a h => degree a (by simp [h])) (fun a h => size a (by simp [h]))
    simp only [List.map_cons,List.sum_cons]
    exact ⟨(degreeOf_add_le ..).trans_lt (max_lt (degree x (by simp)) d),
      (mass_add_le ..).trans (add_le_add (size x (by simp)) m)⟩

private theorem mono_pack (u a : Nat) (c : Int) :
    geometricPack (monomialAt u a c) = Phase4A.shift c (80*(u+35*a)) := by
  simp only [monomialAt,map_mul,map_pow,phase4a_shift_eq]
  change (geometricPack (C c))*geometricPack (X 0)^u*geometricPack (X 1)^a = _
  simp only [geometricPack,eval_C,eval_X]
  change c*geometricBase^u*(geometricBase^35)^a = _
  rw [← pow_mul,mul_assoc,← pow_add]
  exact congrArg (c*·) (pow_mul (2:ℤ) 80 (u+35*a)).symm

private theorem input_pack (rev : Bool) (w : Nat) :
    geometricPack (atomKernel rev w)=inputAt rev w := by
  simp only [atomKernel,gapMonomial,map_mul,map_pow,mono_pack,inputAt,phase4a_shift_eq,map_sub,map_one]
  have x0 : geometricPack (X 0) = smallBase := by simp [geometricPack,geometricBase,smallBase]
  rw [x0]; ac_rfl

private theorem target_pack (u : Kernel) : geometricPack (kernelPoly u)=kernelAt u := by
  simp [kernelPoly,map_list_sum,List.map_map,Function.comp_def,mono_pack,kernelAt]

theorem kernel_identity (b : Block) (rev : Bool) (tail : Int × Nat × Nat) (h : b.Valid rev tail) :
    fromAtoms b rev = fromKernels b := by
  let w (i : Nat) := rawWord rev i
  have ok (i) (hi : i∈b.ids) := of_decide_eq_true (List.all_eq_true.mp h.atoms i hi)
  have sa := list_bounds b.ids (fun i => atomKernel rev (w i))
    (fun i => |phase4aWordCoefficient (w i)| * (2:ℤ)^18) (by
      intro i hi; exact (gap_bounds ..).1.trans_lt (ok i hi).2.2.2.1) (by
      intro i hi; exact (gap_bounds ..).2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by decide +kernel) (ok i hi).2.2.2.2.1) (abs_nonneg _)))
  have bind (u : Kernel) (hu : u∈b.kernels) :
      (kernelPoly u).degreeOf 0<35 ∧ Phase4AKronecker.mass (kernelPoly u) ≤ (costKernel u : ℤ) := by
    have good := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h.kernels u hu)
    obtain ⟨degree,cost⟩ := list_bounds u.weights (fun x => monomialAt u.step x.1 x.2)
      (fun x => |x.2|) (fun x _ => (mono_degree ..).trans_lt (of_decide_eq_true good.1))
      (fun x _ => (mono_mass ..).le)
    exact ⟨degree,by simpa [kernelPoly,costKernel,Function.comp_def,Int.natCast_natAbs] using cost⟩
  have sb := list_bounds b.kernels kernelPoly (fun u => (costKernel u:ℤ))
    (fun u hu => (bind u hu).1) (fun u hu => (bind u hu).2)
  have low : Phase4AKronecker.mass (fromAtoms b rev) ≤ (((b.ids.map fun i => (phase4aWordCoefficient (w i)).natAbs).sum:Nat):ℤ)*2^18 := by
    simpa [fromAtoms,w,List.sum_map_mul_right,Function.comp_def,Int.natCast_natAbs] using sa.2
  have high : Phase4AKronecker.mass (fromKernels b) ≤ (((b.kernels.map costKernel).sum:Nat):ℤ) := by
    simpa [fromKernels,Function.comp_def] using sb.2
  apply equal_of_geometric_pack
  · exact (degreeOf_sub_le ..).trans_lt (max_lt sa.1 sb.1)
  · intro d _
    change |(fromAtoms b rev).coeff d-(fromKernels b).coeff d| < geometricBase
    have ma := (coeff_le_mass _ d).trans low
    have mb := (coeff_le_mass _ d).trans high
    have na : (((b.ids.map fun i => (phase4aWordCoefficient (w i)).natAbs).sum:Nat):ℤ)<2^45 := by exact_mod_cast h.sourceCost
    have nb : (((b.kernels.map costKernel).sum:Nat):ℤ)<2^60 := by exact_mod_cast h.kernelCost
    have hh := abs_add_le ((fromAtoms b rev).coeff d) (-(fromKernels b).coeff d)
    rw [← sub_eq_add_neg,abs_neg] at hh
    unfold geometricBase; omega
  · simpa [fromAtoms,fromKernels,map_list_sum,List.map_map,Function.comp_def,input_pack,target_pack] using h.exactValue

end
end RefinedBMV.AllNCubic.Interior.Phase4AStrip
