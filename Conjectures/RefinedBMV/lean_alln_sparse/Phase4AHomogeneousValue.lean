import Phase4AProjectionKernel
import Phase4AStripAtoms
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip
open MvPolynomial LowOrders
noncomputable section

private def linearRead (f : Nat → Nat → ℝ) : Geom →+ ℝ where
  toFun p := (AddMonoidAlgebra.coeff p).sum (fun s c => (c:ℝ)*f (s 0) (s 1))
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := by classical exact Finsupp.sum_add_index (by simp) (by simp [add_mul])

private theorem readMono (f : Nat → Nat → ℝ) (u a : Nat) (c : Int) :
    linearRead f (monomialAt u a c) = (c:ℝ)*f u a := by
  rw [mono_eq]
  change (AddMonoidAlgebra.coeff (monomial (Finsupp.single 0 u+Finsupp.single 1 a) c : Geom)).sum
    (fun s v => (v:ℝ)*f (s 0) (s 1)) = _
  rw [MvPolynomial.sum_monomial_eq (by simp)]
  simp [Finsupp.single_apply]

private def differences : Nat → (Nat → ℝ) → Nat → ℝ
  | 0,f,u => f u
  | d+1,f,u => differences d f u - differences d f (u+1)

private theorem readGap (f : Nat → Nat → ℝ) (u a d : Nat) (c : Int) :
    linearRead f (gapMonomial u a d c) = (c:ℝ)*differences d (fun j => f j a) u := by
  induction d generalizing u with
  | zero => simp [gapMonomial,readMono,differences]
  | succ d ih =>
    have recur : gapMonomial u a (d+1) c=gapMonomial u a d c-gapMonomial (u+1) a d c := by
      simp only [gapMonomial,monomialAt,pow_succ]; ring
    rw [recur,map_sub,ih,ih,differences,mul_sub]

private theorem diff_scaled (s : ℝ) (d : Nat) (f : ℝ → ℝ) (u : Nat) :
    differences d (fun j => s*f j) u=s*finiteDiff d f u := by
  induction d generalizing u with
  | zero => rfl
  | succ d ih =>
    simp only [differences,ih,finiteDiff,Nat.cast_add_one,mul_sub]

private theorem low_difference {k d : ℕ} (hlt : k<d) (c e u : ℝ) :
    finiteDiff d (fun t => (c-e*t)^k) u=0 := by
  induction d generalizing u with
  | zero => omega
  | succ d ih =>
    rw [finiteDiff]
    rcases (show k≤d by omega).eq_or_lt with rfl|h
    · have eq (x : ℝ) := finiteDiff_moment k 0 c e x
      simp only [zero_add,pow_zero,cubeMean_const,mul_one] at eq
      rw [eq,eq,sub_self]
    · rw [ih h,ih h,sub_self]

private theorem difference_moment (k d : Nat) (c e u : ℝ) :
    finiteDiff d (fun t => (c-e*t)^k) u=e^d*RefinedBMV.AllNCubic.gapMoment k d c e u := by
  by_cases hd : d≤k
  · have h := finiteDiff_moment d (k-d) c e u
    rw [Nat.sub_add_cancel hd] at h
    rw [h,RefinedBMV.AllNCubic.gapMoment]; ring
  · simp [low_difference (by omega : k<d),RefinedBMV.AllNCubic.gapMoment,
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : k<d)]

def homWeight (t : ℝ) (a : Nat) := t^a*(22*(1+t))^(32-a)
def homPower (t : ℝ) (k shift : Nat) (m : Int) (u : Nat) :=
  let a := 22*(3*(shift:ℝ)+(m:ℝ))
  (a+(a-3*(u:ℝ))*t)^k

private theorem weight_identity (t e : ℝ) (et : e*(22*(1+t))=t)
    (eps d : Nat) (le : eps≤14) (ld : d≤18) :
    homWeight t (idx d eps)*e^d = t^18*(22*(1+t))^14*e^eps := by
  let a := idx d eps
  have h1 : a+d=18+eps := by dsimp [a,idx]; omega
  have h2 : a+(32-a)=32 := by dsimp [a,idx]; omega
  let F := 22*(1+t)
  change t^a*F^(32-a)*e^d=t^18*F^14*e^eps
  calc
    _ = e^(a+d)*F^(a+(32-a)) := by
      rw [← et,pow_add,pow_add,mul_pow]; dsimp [F]; ring
    _ = _ := by
      rw [h1,h2,pow_add,show F^(32:Nat)=F^18*F^14 from pow_add F 18 14]
      have h18 : t^18=e^18*F^18 := by rw [← show e*F=t from et,mul_pow]
      rw [h18]; ring

def atomAxis (rev : Bool) (w : Nat) : Axis :=
  let a := (fields rev w).1
  ⟨a.1,a.2.1,a.2.2⟩

def fixedValue (rev : Bool) (shift k : Nat) (e : ℝ) (w : Nat) :=
  (phase4aWordCoefficient w:ℝ)*e^phase4aWordDigit w 6*(atomAxis rev w).moment shift k e

private theorem at_atom (reverse : Bool) (b : Block) (tail : Int × Nat × Nat) (i : Nat)
    (good : shape reverse tail b.rate i=true) (t e : ℝ) (et : e*(22*(1+t))=t)
    (k shift : Nat) :
    linearRead (fun u a => homWeight t a*homPower t k shift b.rate u)
      (atomKernel reverse (rawWord reverse i)) =
      (t^18*(22*(1+t))^14*(66*(1+t))^k)*fixedValue reverse shift k e (rawWord reverse i) := by
  let w := rawWord reverse i
  let ax := atomAxis reverse w
  let d := ax.degree
  let eps := phase4aWordDigit w 6
  let a := idx d eps
  obtain ⟨_,_,rate,_,degree,epsilon⟩ := of_decide_eq_true good
  have hd : d≤18 := degree
  have he : eps≤14 := epsilon
  have hr : ax.rate=b.rate := rate
  have power (j : Nat) : homPower t k shift b.rate j =
      (66*(1+t))^k*(ax.base shift-e*j)^k := by
    unfold homPower
    rw [← mul_pow]; apply congrArg (fun x : ℝ => x^k)
    unfold Axis.base
    rw [hr]
    linear_combination 3*(j:ℝ)*et
  have f : (fun j => homWeight t a*homPower t k shift b.rate j) =
      (fun j : Nat => (homWeight t a*(66*(1+t))^k)*(ax.base shift-e*j)^k) := by
    funext j; rw [power]; ring
  change linearRead _ (gapMonomial ax.step a d (phase4aWordCoefficient w))=_
  rw [readGap,f,diff_scaled (homWeight t a*(66*(1+t))^k) d (fun z : ℝ => (ax.base shift-e*z)^k) ax.step,difference_moment]
  change (phase4aWordCoefficient w:ℝ)*(_*(e^d*ax.moment shift k e))=_
  have weight := weight_identity t e et eps d he hd
  unfold fixedValue
  change _ = _*((phase4aWordCoefficient w:ℝ)*e^eps*ax.moment shift k e)
  dsimp only [a]
  linear_combination ((phase4aWordCoefficient w:ℝ)*(66*(1+t))^k*ax.moment shift k e)*weight

def evaluateKernel (k shift : Nat) (t : ℝ) (b : Block) (u : Kernel) :=
  (u.weights.map fun v => (v.2:ℝ)*homWeight t v.1).sum*homPower t k shift b.rate u.step

theorem block_value (reverse : Bool) (tail : Int × Nat × Nat) (b : Block) (ok : b.Valid reverse tail)
    (k shift : Nat) (e t : ℝ) (et : e*(22*(1+t))=t) :
    (b.kernels.map (evaluateKernel k shift t b)).sum =
      (t^18*(22*(1+t))^14*(66*(1+t))^k)*
        (b.ids.map fun i => fixedValue reverse shift k e (rawWord reverse i)).sum := by
  let F := linearRead (fun u a => homWeight t a*homPower t k shift b.rate u)
  have atom (i : Nat) (hi : i∈b.ids) := at_atom reverse b tail i (List.all_eq_true.mp ok.atoms i hi) t e et k shift
  have target (u : Kernel) : F (kernelPoly u) = evaluateKernel k shift t b u := by
    simp only [F,kernelPoly,map_list_sum,List.map_map,Function.comp_def,readMono,evaluateKernel,
      ← List.sum_map_mul_right,mul_assoc]
  have h := congrArg F (kernel_identity b reverse tail ok).symm
  simp only [fromKernels,fromAtoms,map_list_sum,List.map_map,Function.comp_def] at h
  calc
    _ = (b.kernels.map fun u => F (kernelPoly u)).sum := by simp only [target]
    _ = _ := h
    _ = _ := by
      rw [← List.sum_map_mul_left]
      exact congrArg List.sum (List.map_congr_left atom)

end
end RefinedBMV.AllNCubic.Interior.Phase4AStrip
