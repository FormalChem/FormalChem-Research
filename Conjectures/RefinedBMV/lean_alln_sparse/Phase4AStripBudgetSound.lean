import Phase4AStripBudget
import Phase4ADigitDepth
import Phase4AIndexedAll
import Mathlib.Data.Nat.Choose.Bounds
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip

private structure Fits (p : Expression) (d w : Nat) : Prop where
  deg : p.degree ≤ d
  mass : p.bound ≤ w

private theorem sum_fits {α : Type} (xs : List α) (f : α → Expression) (w : α → Nat) (d : Nat)
    (h : ∀ i∈xs, Fits (f i) d (w i)) : Fits (Expression.listSum (xs.map f)) d (xs.map w).sum := by
  induction xs with
  | nil => exact ⟨Nat.zero_le _,le_rfl⟩
  | cons a xs ih =>
    have ha := h a (by simp)
    have hs := ih (fun i hi => h i (by simp [hi]))
    exact ⟨max_le ha.deg hs.deg,Nat.add_le_add ha.mass hs.mass⟩

private theorem kernel_fits (u : Kernel) (k s peak : Nat) (m : Int) (ok : allowedPower s peak m u=true) :
    Fits (kernelExpr k s m u) (32+k) (u.weightMass*(44*peak)^k) := by
  obtain ⟨rate,weights⟩ := Bool.and_eq_true_iff.mp ok
  let expr (v : Nat × Int) := Expression.mul (.constant v.2) (weightExpr v.1)
  have each (v : Nat × Int) (hv : v∈u.weights) : Fits (expr v) 32 (v.2.natAbs*44^(32-v.1)) := by
    have ha : v.1≤32 := of_decide_eq_true (List.all_eq_true.mp weights v hv)
    constructor
    · simp [expr,weightExpr,Expression.degree]; omega
    · simp [expr,weightExpr,Expression.bound]
  have ws := sum_fits u.weights expr _ 32 each
  have power : Fits (powerExpr k s m u.step) k ((44*peak)^k) := by
    constructor
    · simp [powerExpr,Expression.degree]
    · simpa [powerExpr,Expression.bound] using Nat.pow_le_pow_left (of_decide_eq_true rate) k
  exact ⟨Nat.add_le_add ws.deg power.deg,Nat.mul_le_mul ws.mass power.mass⟩

private theorem target_fits (g : Target) (k s peak : Nat) (ok : g.budget s peak=true) :
    Fits (targetExpr k s g) (32+k) (2^200*(44*peak)^k) := by
  obtain ⟨cost,valid⟩ := Bool.and_eq_true_iff.mp ok
  have block (b : Block) (hb : b∈g.blocks) : Fits
      (Expression.listSum (b.kernels.map (kernelExpr k s b.rate))) (32+k) (b.weightMass*(44*peak)^k) := by
    have h := sum_fits b.kernels (kernelExpr k s b.rate) _ _ (fun u hu =>
      kernel_fits u k s peak b.rate (List.all_eq_true.mp (List.all_eq_true.mp valid b hb) u hu))
    simpa only [Block.weightMass,List.sum_map_mul_right] using h
  have h := sum_fits g.blocks _ _ _ block
  constructor
  · exact h.deg
  · apply h.mass.trans
    rw [List.sum_map_mul_right]
    exact Nat.mul_le_mul_right _ (of_decide_eq_true cost)

private theorem control_bound (r : Phase4AChargeRow) (code j : Nat) :
    (tagControl r code j).natAbs ≤ 2^r.bits := by
  have b (p : Nat) : r.digit p j ≤ 2^r.bits := (Nat.mod_lt _ (Nat.two_pow_pos _)).le
  cases code with
  | zero => exact Nat.zero_le _
  | succ code =>
    cases code with
    | zero => exact b _
    | succ code => simpa only [tagControl,Int.natAbs_neg,Int.natAbs_natCast] using b (r.costs[code]?.getD (0,0)).1

private theorem model_fits (d bits : Nat) (c : Nat → Int) (hc : ∀ j,(c j).natAbs≤2^bits) :
    Fits (modelExpr d c) d (modelBudget d bits) := by
  let f (j : Nat) := Expression.mul (.constant (c j*(Nat.fast_choose d j:Int))) (.pow .coord j)
  have h := sum_fits (List.range (d+1)) f (fun _ => 2^bits*2^d) d (by
    intro j hj
    constructor
    · simpa [f,Expression.degree] using (show j≤d by simpa using List.mem_range.mp hj)
    · simpa [f,Expression.bound,Int.natAbs_mul,← Nat.choose_eq_fast_choose] using
        Nat.mul_le_mul (hc j) (Nat.choose_le_two_pow d j))
  simpa [modelExpr,f,modelBudget] using h

private theorem difference_fits (r : Phase4AChargeRow) (p : Placement) (i k s peak : Nat) (g : Target)
    (ok : g.budget s peak=true) :
    Fits (differenceExpr g k s peak (r.controls-1) (tagControl r (p.tag i)))
      (max (k+14) (r.controls-1) + 18) (numericBudget k peak (r.controls-1) r.bits) := by
  let d := r.controls-1
  let c := tagControl r (p.tag i)
  let top := max (k+14) d
  have a := target_fits g k s peak ok
  have b := model_fits d r.bits c (control_bound r (p.tag i))
  have h1 : k+14≤top := le_max_left .. 
  have h2 : d≤top := le_max_right ..
  constructor
  · change max (0+(targetExpr k s g).degree+(top-(k+14))*max 0 1)
        (0+18*1+(top-d)*max 0 1+(modelExpr d c).degree) ≤ top+18
    have ad := a.deg; have bd := b.deg
    simp only [zero_add,show max (0:Nat) 1=1 from rfl,mul_one]
    omega
  · have am := Nat.mul_le_mul (Nat.mul_le_mul_left (2^192) a.mass) (le_refl (2^(top-(k+14))))
    have bm := Nat.mul_le_mul_left ((2*(22*peak)^k)*2^(top-d)) b.mass
    simpa [differenceExpr,Expression.bound,Int.natAbs_mul,Int.natAbs_pow,numericBudget,top,d,c] using
      Nat.add_le_add am bm

theorem list_degree_bound {α : Type} (xs : List α) (f : α → Expression) (w : α → Nat) (d : Nat)
    (h : ∀ x∈xs,(f x).degree≤d ∧ (f x).bound≤w x) :
    (Expression.listSum (xs.map f)).degree≤d ∧ (Expression.listSum (xs.map f)).bound≤(xs.map w).sum := by
  have p := sum_fits xs f w d (fun x hx => ⟨(h x hx).1,(h x hx).2⟩)
  exact ⟨p.deg,p.mass⟩

theorem model_degree_bound (r : Phase4AChargeRow) (code : Nat) :
    (modelExpr (r.controls-1) (tagControl r code)).degree ≤ r.controls-1 ∧
    (modelExpr (r.controls-1) (tagControl r code)).bound ≤ modelBudget (r.controls-1) r.bits := by
  have h := model_fits (r.controls-1) r.bits _ (control_bound r code)
  exact ⟨h.deg,h.mass⟩

theorem lowerCheck_of_fixed (r : Phase4AChargeRow) (p : Placement) (i k s peak : Nat) (g : Target)
    (ok : g.budget s peak=true) (room : rowFits r k peak=true)
    (h : fixedDigits r p i k s peak g=true) : lowerCheck r p i k s peak g=true := by
  have dim := difference_fits r p i k s peak g ok
  apply check_of_budget _ _ _ dim.deg _ h
  have hm : ((differenceExpr g k s peak (r.controls-1) (tagControl r (p.tag i))).bound : Int) ≤
      numericBudget k peak (r.controls-1) r.bits := by exact_mod_cast dim.mass
  unfold rowFits at room
  exact lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left hm (by decide : (0 : Int) ≤ 2))
    (of_decide_eq_true room)

private theorem map_indexed {α : Type} (f h : Nat → α → Bool) (xs : List α) (start : Nat)
    (imp : ∀ i x, x∈xs → f i x=true → h i x=true) (checked : indexedAll f start xs=true) :
    indexedAll h start xs=true := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp checked
    exact Bool.and_eq_true_iff.mpr ⟨imp start x (by simp) a,
      ih (start+1) (fun i y hy => imp i y (by simp [hy])) b⟩

theorem canonical_range {r : Phase4AChargeRow} {p : Placement} {k s peak start n : Nat} {xs : List Target}
    (budget : xs.all (fun g => g.budget s peak)=true) (room : rowFits r k peak=true)
    (h : CheckedRange (fun i g => fixedDigits r p i k s peak g) start n xs) :
    CheckedRange (fun i g => lowerCheck r p i k s peak g) start n xs :=
  ⟨h.length,map_indexed _ _ xs start (fun i g hg => lowerCheck_of_fixed r p i k s peak g
    (List.all_eq_true.mp budget g hg) room) h.checked⟩

end RefinedBMV.AllNCubic.Interior.Phase4AStrip
