module

public import FormalChemResearch.RefinedBMV.Certificates.Packed
public import FormalChemResearch.RefinedBMV.Weights

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Radix
open PowerSeries

def power (f : Format) (p : Packed) : ℕ → Packed
  | 0 => atom f 1 0 0
  | n+1 => times (power f p n) p

theorem Represents.pow {f : Format} {p : Packed} {x y v : ℝ}
    (hp : Represents f p x y v) (n : ℕ) : Represents f (power f p n) x y (v^n) := by
  induction n with
  | zero => simpa [power] using atom_rep f x y 1 0 0
  | succ n ih => rw [power,pow_succ]; exact ih.mul hp

def code (f : Format) (c : ℕ) :=
  let r := plus (atom f 1 0 0) (atom f 1 1 0)
  let s := plus (atom f 1 0 0) (atom f 1 0 1)
  let i := c/100
  let j := c/10%10
  let k := c%10
  plus (plus (atom f i 0 0) (times (atom f j 0 0) (power f r 5)))
    (plus (times (atom f k 0 0) (power f (times r s) 5))
      (times (atom f (-5) 0 0) (times (power f r (j+k)) (power f s k))))

noncomputable def firstWeight (r s : ℝ) (c : ℕ) : ℝ :=
  let i := c/100
  let j := c/10%10
  let k := c%10
  i+j*r^5+(k*(r*s)^5+(-5:ℝ)*(r^(j+k)*s^k))

theorem code_rep (f : Format) (x y : ℝ) (c : ℕ) :
    Represents f (code f c) x y (firstWeight (1+x) (1+y) c) := by
  have a (n : ℤ) : Represents f (atom f n 0 0) x y n := by
    simpa using atom_rep f x y n 0 0
  have r : Represents f (plus (atom f 1 0 0) (atom f 1 1 0)) x y (1+x) := by
    simpa using (a 1).add (atom_rep f x y 1 1 0)
  have s : Represents f (plus (atom f 1 0 0) (atom f 1 0 1)) x y (1+y) := by
    simpa using (a 1).add (atom_rep f x y 1 0 1)
  simpa only [firstWeight,code,Int.cast_natCast,Int.cast_neg,Int.cast_ofNat] using
    ((a (c/100:ℕ)).add ((a (c/10%10:ℕ)).mul (r.pow 5))).add
      (((a (c%10:ℕ)).mul ((r.mul s).pow 5)).add
        ((a (-5)).mul ((r.pow (c/10%10+c%10)).mul (s.pow (c%10)))))

theorem normalized_first {a : Fin 3 → ℝ} {r s : ℝ} (ha : 0 ≤ a 0)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (h₁ : a 1 = a 0*r^5) (h₂ : a 2 = a 0*(r*s)^5)
    (c : ℕ) (hc : realised c) (hd : c/100 + c/10%10 + c%10 = 5) :
    quinticWeight a 1 c = a 0/5 * firstWeight r s c := by
  have e : mon a c = (a 0 * (r^(c/10%10+c%10) * s^(c%10)))^5 := by
    unfold mon
    rw [h₁,h₂,mul_pow,mul_pow,mul_pow r s, pow_add r,mul_pow (a 0) _ 5,
      show (a 0)^5 = a 0^(c/100)*a 0^(c/10%10)*a 0^(c%10) by rw [← pow_add,← pow_add,hd]]
    simp only [mul_pow,← pow_mul]; ring
  rw [quinticWeight,ite_eq_left hc,e,Nat.cast_one,
    ← Real.rpow_natCast_mul (by positivity) (5:ℕ),show (↑(5:ℕ):ℝ)*(1/5) = 1 by norm_num,
    Real.rpow_one]
  simp only [mon,Function.comp_apply,coeff_one_mul,coeff_one_pow,map_mul,map_pow,geom,
    constantCoeff_mk,coeff_mk,pow_zero,pow_one,one_pow,mul_one,h₁,h₂,firstWeight]
  norm_num [Nat.choose]
  ring

abbrev Linear := List (ℤ × ℕ)
abbrev Grid := List (ℕ × ℕ × ℕ × Linear)

def collect (f : Format) (p : ℕ → Packed) : Linear → Packed
  | [] => atom f 0 0 0
  | (c,i)::t => plus (times (atom f c 0 0) (p i)) (collect f p t)

noncomputable def form (w : Weight) : Linear → ℝ
  | [] => 0
  | (c,i)::t => c*w i + form w t

def checkGrid (f : Format) (p : ℕ → Packed) (g : Grid) :=
  g.all fun t => accept f (collect f p t.2.2.2)

noncomputable def homogeneous (w : Weight) (s v z : ℝ) : Grid → ℝ
  | [] => 0
  | (i,j,k,t)::g => form w t * s^i * v^j * z^k + homogeneous w s v z g

theorem collect_rep {f : Format} {x y : ℝ} {p : ℕ → Packed} {w : Weight}
    (hp : ∀ i, Represents f (p i) x y (w i)) (t : Linear) :
    Represents f (collect f p t) x y (form w t) := by
  induction t with
  | nil => simpa [collect,form] using atom_rep f x y 0 0 0
  | cons a t ih =>
    rcases a with ⟨c,i⟩
    simpa [collect,form] using ((atom_rep f x y c 0 0).mul (hp i)).add ih

theorem grid_sound {f : Format} {x y : ℝ} {p : ℕ → Packed} {w : Weight}
    (hp : ∀ i, Represents f (p i) x y (w i)) (hx : 0 ≤ x) (hy : 0 ≤ y) {g : Grid}
    (ok : checkGrid f p g = true) {s v z : ℝ} (hs : 0 ≤ s) (hv : 0 ≤ v) (hz : 0 ≤ z) :
    0 ≤ homogeneous w s v z g := by
  induction g with
  | nil => exact le_rfl
  | cons a g ih =>
    rcases a with ⟨i,j,k,t⟩
    simp only [checkGrid,List.all_cons,Bool.and_eq_true] at ok
    have ht := sound (collect_rep hp t) hx hy ok.1
    rw [homogeneous]
    exact add_nonneg (by positivity) (ih ok.2)

theorem direct_chart {f : Format} {table : Grid} {q : Fin 7} {i : Fin 6}
    (eqn : ∀ (w : Weight) (g : Gaps) (s v z : ℝ),
      let t := chart g q s v z
      row (scale w t.1 t.2.1 t.2.2) i = homogeneous w s v z table)
    (ok : checkGrid f (code f) table = true) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (g : Gaps) : ChartBound g (firstWeight (1+x) (1+y)) q i := by
  intro s v z hs hv hz
  dsimp only
  rw [eqn]
  exact grid_sound (code_rep f x y) hx hy ok hs hv hz

end FormalChemResearch.RefinedBMV.Radix
