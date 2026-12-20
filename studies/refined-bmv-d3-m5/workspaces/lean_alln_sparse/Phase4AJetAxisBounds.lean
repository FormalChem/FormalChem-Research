import Phase4AJetMoments
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip.Jets
open Finset
noncomputable section

theorem amplitude_scaled (b : Basis) (k peak i : Nat) (hp : 0 < peak) (hi : b.degree+i ≤ k) :
    amplitude b k peak i * ((peak:ℝ)^k*22^i) =
      (2:ℝ)^192*(k.choose (b.degree+i):ℝ)*(b.rate:ℝ)^(k-(b.degree+i))*
        (3^(i+b.degree)*(difference b.degree b.step (fun u => (u:Int)^(i+b.degree)):ℝ)) := by
  have cf : (k.descFactorial b.degree:ℝ)*((k-b.degree).choose i:ℝ) =
      (k.choose (b.degree+i):ℝ)*((i+b.degree).descFactorial b.degree:ℝ) := by
    exact_mod_cast (by simpa [Nat.add_comm b.degree i] using choose_factor k b.degree i)
  have moment : (k.descFactorial b.degree:ℝ)*((k-b.degree).choose i:ℝ)*kernelMoment b i =
      (k.choose (b.degree+i):ℝ)*(difference b.degree b.step (fun u => (u:Int)^(i+b.degree)):ℝ) := by
    rw [cf,step_moment,mul_assoc]
  have exp : k-b.degree-i = k-(b.degree+i) := by omega
  have h3 : (3:ℝ)^k=3^(k-(b.degree+i))*3^(i+b.degree) := by
    rw [←pow_add]; congr 1 <;> omega
  have scalar : normal peak k*((b.rate:ℝ)/3)^(k-b.degree-i)*(1/22:ℝ)^i*
      ((peak:ℝ)^k*22^i)=(2:ℝ)^192*(b.rate:ℝ)^(k-(b.degree+i))*3^(i+b.degree) := by
    simp only [normal,div_pow,one_pow,exp,h3]
    field_simp [(Nat.cast_pos.mpr hp : (0:ℝ) < peak).ne']
  calc
    _ = ((k.descFactorial b.degree:ℝ)*((k-b.degree).choose i:ℝ)*kernelMoment b i)*
      (normal peak k*((b.rate:ℝ)/3)^(k-b.degree-i)*(1/22:ℝ)^i*((peak:ℝ)^k*22^i)) := by unfold amplitude; ring
    _ = _ := by rw [moment,scalar]; ring

private theorem finite_scale (d : Nat) (c : ℝ) (f : ℝ→ℝ) (x : ℝ) :
    finiteDiff d (fun t => c*f t) x = c*finiteDiff d f x := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih => simp only [finiteDiff,ih,mul_sub]

theorem endpoint_scaled (b : Basis) (k peak : Nat) (hp : 0 < peak) (hd : b.degree ≤ k) :
    ((2:Int)^192*22^b.degree*difference b.degree b.step (fun u => (22*(b.rate:Int)+3*u)^k):ℝ) =
      (22*(peak:ℝ))^k*(normal peak k*gapMoment k b.degree ((b.rate:ℝ)/3) (-1/22) b.step) := by
  let f (t : ℝ) := ((b.rate:ℝ)/3-(-1/22)*t)^k
  have phys := finiteDiff_moment b.degree (k-b.degree) ((b.rate:ℝ)/3) (-1/22) (b.step:ℝ)
  rw [Nat.sub_add_cancel hd] at phys
  have hphys : finiteDiff b.degree f b.step=(-1/22:ℝ)^b.degree*gapMoment k b.degree ((b.rate:ℝ)/3) (-1/22) b.step := by
    unfold gapMoment; dsimp [f]; rw [phys]; ring
  have eq (u : Nat) : (((22*(b.rate:Int)+3*u)^k:Int):ℝ)=(66:ℝ)^k*f u := by
    push_cast
    rw [←mul_pow]
    congr 1 <;> ring
  have h := difference_real b.degree b.step (fun u => (22*(b.rate:Int)+3*u)^k) (fun t => (66:ℝ)^k*f t) eq
  rw [finite_scale,hphys] at h
  have signed : (22:ℝ)^b.degree*(-1)^b.degree*(-1/22)^b.degree=1 := by
    rw [←mul_pow,←mul_pow]; norm_num
  have base : (22*(peak:ℝ))^k*(3/(peak:ℝ))^k=66^k := by
    rw [←mul_pow]; congr 1; field_simp [(Nat.cast_pos.mpr hp : (0:ℝ) < peak).ne']; ring
  push_cast
  rw [h]
  unfold normal
  calc
    _ = (2:ℝ)^192*(22^b.degree*(-1)^b.degree*(-1/22)^b.degree)*66^k*gapMoment k b.degree ((b.rate:ℝ)/3) (-1/22) b.step := by ring
    _ = _ := by rw [signed,←base]; ring

theorem low_floor (b : Basis) (jet : Jet) (k peak i : Nat) (basis : b.valid=true)
    (hp : 0 < peak) (hi : i < 33) (en : Jet.lowOK b jet k peak i=true) (hi' : b.degree+i ≤ k) :
    (jet.get i:ℝ) ≤ amplitude b k peak i := by
  have h := en
  simp only [Jet.lowOK,show ¬ b.degree+i > k by omega,ite_false,decide_eq_true_eq] at h
  have mom := of_decide_eq_true (List.all_eq_true.mp basis i (List.mem_range.mpr hi))
  rw [←Nat.choose_eq_fast_choose] at h
  have hm : (b.moments[i]?.getD 0:ℝ)= (3:ℝ)^(i+b.degree)*(difference b.degree b.step (fun u => (u:Int)^(i+b.degree)):ℝ) := by exact_mod_cast mom
  have h' : (jet.get i:ℝ)*(peak:ℝ)^k*22^i ≤ (2:ℝ)^192*(k.choose (b.degree+i):ℝ)*(b.rate:ℝ)^(k-(b.degree+i))*(b.moments[i]?.getD 0:ℝ) := by exact_mod_cast h
  rw [hm,←amplitude_scaled b k peak i hp hi',mul_assoc] at h'
  exact (mul_le_mul_iff_left₀ (by positivity : 0 < (peak:ℝ)^k*22^i)).mp h'

theorem total_mass (b : Basis) (jet : Jet) (k peak : Nat) (hp : 0 < peak) (hd : b.degree ≤ k)
    (h : (2:Int)^192*22^b.degree*difference b.degree b.step (fun u => (22*(b.rate:Int)+3*u)^k) ≤ (jet.mass:Int)*(22*(peak:Int))^k) :
    ∑ i∈range (k-b.degree+1), amplitude b k peak i ≤ (jet.mass:ℝ) := by
  have cast : ((2:Int)^192*22^b.degree*difference b.degree b.step (fun u => (22*(b.rate:Int)+3*u)^k):ℝ) ≤
      (jet.mass:ℝ)*(22*(peak:ℝ))^k := by exact_mod_cast h
  rw [endpoint_scaled b k peak hp hd] at cast
  have norm := (mul_le_mul_iff_right₀ (by positivity : 0 < (22*(peak:ℝ))^k)).mp
    (show (22*(peak:ℝ))^k*(normal peak k*gapMoment k b.degree ((b.rate:ℝ)/3) (-1/22) b.step) ≤ (22*(peak:ℝ))^k*jet.mass by simpa only [mul_comm] using cast)
  have rep := normalized_axis b k peak (-1)
  have clean (i : Nat) : (-1:ℝ)^i*amplitude b k peak i*(-1)^i=amplitude b k peak i := by
    rw [mul_right_comm,←mul_pow]; norm_num
  simp only [clean] at rep
  simpa only [←rep] using norm

end
end RefinedBMV.AllNCubic.Interior.Phase4AStrip.Jets
