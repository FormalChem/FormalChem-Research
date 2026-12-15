import Phase4AHomogeneousValue
import Phase4AExpressionSound
import Phase4AStripLower
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip
open Finset
noncomputable section

def groupValue (rev : Bool) (g : Target) (shift k : Nat) (e : ℝ) :=
  (g.blocks.map fun b => (b.ids.map fun i => fixedValue rev shift k e (rawWord rev i)).sum).sum

def modelValue (c : Nat → Int) (d : Nat) (x : ℝ) :=
  ∑ j ∈ range (d+1), (c j:ℝ)*basis d j x

def scale (k peak : Nat) : ℝ :=
  (2:ℝ)^192*22^14*66^k / (2*(22*(peak:ℝ))^k)

theorem scale_pos (k peak : Nat) (hp : 0<peak) : 0<scale k peak := by unfold scale; positivity

private theorem kernel_real (k shift : Nat) (t : ℝ) (b : Block) (u : Kernel) :
    (kernelExpr k shift b.rate u).realValue t = evaluateKernel k shift t b u := by
  simp [kernelExpr,evaluateKernel,Expression.realSum,Expression.realValue,weightExpr,powerExpr,
    homWeight,homPower,List.map_map,Function.comp_def]

private theorem target_real (rev : Bool) (g : Target) (k shift : Nat) (t e : ℝ)
    (valid : ∀ b ∈ g.blocks,b.Valid rev g.axis) (et : e*(22*(1+t))=t) :
    (targetExpr k shift g).realValue t =
    (t^18*(22*(1+t))^14*(66*(1+t))^k)*groupValue rev g shift k e := by
  simp only [targetExpr,Expression.realSum,List.map_map,Function.comp_def,kernel_real,groupValue,
    ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left; intro b hb
  simpa only [List.sum_map_mul_left] using block_value rev g.axis b (valid b hb) k shift e t et

theorem model_real (c : Nat → Int) (d : Nat) (t x : ℝ) (tx : x*(1+t)=t)
    (yx : (1-x)*(1+t)=1) :
    (modelExpr d c).realValue t = modelValue c d x * (1+t)^d := by
  simp only [modelExpr,Expression.realSum,List.map_map,Function.comp_def,Expression.realValue,
    Int.cast_mul,Int.cast_natCast,←Nat.choose_eq_fast_choose,modelValue,sum_mul]
  rw [← List.sum_toFinset _ (List.nodup_range (n:=d+1)),List.toFinset_range]
  apply sum_congr rfl; intro j hj
  have le : j≤d := by simpa using hj
  unfold basis
  rw [show (1+t)^d=(1+t)^j*(1+t)^(d-j) by rw [←pow_add]; congr 1; omega]
  have ht := congrArg (fun y : ℝ => y^j) tx
  have hy := congrArg (fun y : ℝ => y^(d-j)) yx
  simp only [mul_pow,one_pow] at ht hy
  calc
    _ = (c j:ℝ)*(d.choose j:ℝ)*(x^j*(1+t)^j)*((1-x)^(d-j)*(1+t)^(d-j)) := by rw [ht,hy]; ring
    _ = _ := by ring

private theorem interior_bound (rev : Bool) (g : Target) (k shift peak d : Nat) (c : Nat → Int)
    (valid : ∀ b ∈ g.blocks,b.Valid rev g.axis) (hp : 0<peak)
    (ok : projectionDigits g k shift peak d c=true) (e : ℝ) (he : 0<e) (hE : e<1/22) :
    modelValue c d (22*e) ≤ scale k peak * groupValue rev g shift k e := by
  let x := 22*e
  have hx : 0<x := by dsimp [x]; positivity
  have hx' : x<1 := by dsimp [x]; linarith
  let t := x/(1-x)
  let p := 1+t
  have ht : 0<t := div_pos hx (sub_pos.mpr hx')
  have pp : 0<p := by dsimp [p]; linarith
  have tx : x*(1+t)=t := by dsimp [t]; field_simp [(sub_pos.mpr hx').ne']; ring
  have yx : (1-x)*(1+t)=1 := by dsimp [t]; field_simp [(sub_pos.mpr hx').ne']; ring
  have et : e*(22*(1+t))=t := by change 22*e*(1+t)=t at tx; linarith only [tx]
  have positive := Expression.checked_value _ _ ok t ht.le
  have packed := sub_nonneg.mp positive
  simp only [Expression.realValue,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat,Int.cast_one,
    target_real rev g k shift t e valid et,model_real c d t x tx yx] at packed
  let top := max (k+14) d
  have m (n : Nat) (hn : n≤top) : p^(top-n)*p^n=p^top := by rw [←pow_add,Nat.sub_add_cancel hn]
  let q := groupValue rev g shift k e
  let ctrl := modelValue c d x
  have a1 : 2*(22*(peak:ℝ))^k*t^18*p^(top-d)*(ctrl*p^d) =
      (t^18*p^top)*(2*(22*(peak:ℝ))^k)*ctrl := by
    calc
      _ = t^18*(p^(top-d)*p^d)*(2*(22*(peak:ℝ))^k)*ctrl := by ring
      _ = _ := by rw [m d (le_max_right ..)]
  have a2 : (2:ℝ)^192*(t^18*(22*p)^14*(66*p)^k*q)*p^(top-(k+14)) =
      (t^18*p^top)*((2:ℝ)^192*22^14*66^k)*q := by
    simp only [mul_pow]
    calc
      _ = (t^18*(p^(top-(k+14))*(p^k*p^14)))*((2:ℝ)^192*22^14*66^k)*q := by ring
      _ = _ := by rw [← pow_add,m (k+14) (le_max_left ..)]
  change 2*(22*(peak:ℝ))^k*t^18*p^(top-d)*(ctrl*p^d) ≤
    (2:ℝ)^192*(t^18*(22*p)^14*(66*p)^k*q)*p^(top-(k+14)) at packed
  rw [a1,a2] at packed
  have common : (t^18*p^top)*((2*(22*(peak:ℝ))^k)*ctrl) ≤
      (t^18*p^top)*(((2:ℝ)^192*22^14*66^k)*q) := by
    simpa only [← mul_assoc] using packed
  have canceled := (mul_le_mul_iff_right₀ (show 0<t^18*p^top by positivity)).mp common
  change ctrl ≤ (2:ℝ)^192*22^14*66^k/(2*(22*(peak:ℝ))^k)*q
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  simpa [mul_comm] using canceled

private theorem list_continuous {ι : Type*} (xs : List ι) (f : ι → ℝ → ℝ)
    (hf : ∀ u∈xs, Continuous (f u)) : Continuous fun x => (xs.map fun u => f u x).sum := by
  induction xs with
  | nil => simpa using (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))
  | cons a xs ih =>
    exact (hf a (by simp)).add (ih (fun v hv => hf v (by simp [hv])))

private theorem group_continuous (rev : Bool) (g : Target) (shift k : Nat) :
    Continuous (groupValue rev g shift k) := by
  apply list_continuous
  intro b _
  apply list_continuous
  intro i _
  unfold fixedValue
  simp_rw [← axisNumerator_eval]
  exact (continuous_const.mul (continuous_id.pow _)).mul
    ((axisNumerator _ shift k).continuous_aeval.comp (continuous_const.mul continuous_id))

theorem extend_group_bound (rev : Bool) (g : Target) (k shift peak d : Nat) (c : Nat → Int)
    (inside : ∀ z : ℝ, 0<z → z<1/22 →
      modelValue c d (22*z) ≤ scale k peak*groupValue rev g shift k z) (e : ℝ) (he : InRange 22 e) :
    modelValue c d (22*e) ≤ scale k peak*groupValue rev g shift k e := by
  have lhs : Continuous (fun z : ℝ => modelValue c d (22*z)) := by
    unfold modelValue basis
    fun_prop
  have rhs : Continuous (fun z : ℝ => scale k peak*groupValue rev g shift k z) :=
    (group_continuous rev g shift k).const_mul (scale k peak)
  let closed := isClosed_le lhs (show Continuous (fun z : ℝ => scale k peak*groupValue rev g shift k z) from rhs)
  have h : Set.Ioo (0:ℝ) (1/22) ⊆ {z | modelValue c d (22*z) ≤ scale k peak*groupValue rev g shift k z} :=
    fun z hz => inside z hz.1 hz.2
  exact closure_minimal h closed (by rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1/22)]; exact ⟨he.1.le,he.2⟩)


theorem projection_bound (rev : Bool) (g : Target) (k shift peak d : Nat) (c : Nat → Int)
    (valid : ∀ b ∈ g.blocks,b.Valid rev g.axis) (hp : 0<peak)
    (ok : projectionDigits g k shift peak d c=true) (e : ℝ) (he : InRange 22 e) :
    modelValue c d (22*e) ≤ scale k peak*groupValue rev g shift k e := by
  exact extend_group_bound rev g k shift peak d c (interior_bound rev g k shift peak d c valid hp ok) e he

end
end RefinedBMV.AllNCubic.Interior.Phase4AStrip
