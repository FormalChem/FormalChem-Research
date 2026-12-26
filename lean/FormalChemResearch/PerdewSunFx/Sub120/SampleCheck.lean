module

public import FormalChemResearch.PerdewSunFx.Sub120.SineSeries

public section
namespace FormalChemResearch.PerdewSunFx.Sub120.Samples

open Finset
set_option maxHeartbeats 1000000

/-- Store the positive and negative parts separately so that replay uses natural arithmetic. -/
@[expose] def splitEval (z : ℕ) : List ℕ → ℕ × ℕ
  | [] => (0,0)
  | c :: cs =>
    let r := splitEval z cs
    (c + z*r.2,z*r.1)

theorem splitEval_eq (z : ℕ) (cs : List ℕ) :
    ((splitEval z cs).1 : ℝ) - (splitEval z cs).2 =
      ∑ j ∈ range cs.length, ((cs[j]?.getD 0 : ℕ) : ℝ) * (-(z:ℝ))^j := by
  induction cs with
  | nil => simp [splitEval]
  | cons a cs ih =>
    rw [List.length_cons,sum_range_succ']
    simp only [splitEval,List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ,
      pow_zero,mul_one,Nat.cast_add,Nat.cast_mul]
    rw [show (∑ j ∈ range cs.length, ((cs[j]?.getD 0 : ℕ) : ℝ) * (-(z:ℝ))^(j+1)) =
        (∑ j ∈ range cs.length, ((cs[j]?.getD 0 : ℕ) : ℝ) * (-(z:ℝ))^j) * -(z:ℝ) by
          rw [sum_mul]; exact sum_congr rfl fun j _ => by rw [pow_succ, mul_assoc], ← ih]
    ring

structure Series where
  order : ℕ
  scale : ℕ
  magnitudes : List ℕ
  omitted : ℕ

@[expose] def divisor (j : ℕ) := (2*j+1).factorial * (2*j+1) * 4096^(2*j+1)

@[expose] def Series.valid (p : Series) : Bool :=
  0 < p.scale && p.magnitudes.length == 2*p.order+1 &&
  (List.range p.magnitudes.length).all (fun j =>
    p.magnitudes[j]?.getD 0 * divisor j == p.scale) &&
  p.omitted * divisor (2*p.order+1) == p.scale

/-- A sample word contains the abscissa in units of 1/4096 and a lower ordinate
in billionths. The exact origin has zero width. -/
@[expose] def key (w : ℕ) := w / 2^31
@[expose] def lower (w : ℕ) := w % 2^31
@[expose] def upper (w : ℕ) := lower w + if key w = 0 then 0 else 1

@[expose] def accepts (p : Series) (w : ℕ) : Bool :=
  let k := key w
  let r := splitEval (k^2) p.magnitudes
  let a := 10^9 * (r.1 * k)
  let b := 10^9 * (r.2 * k)
  lower w * p.scale + b + 10^9 * (p.omitted * k^(2*(2*p.order+1)+1)) ≤ a &&
    a ≤ upper w * p.scale + b

private theorem term (k j c d : ℕ) (hd : 0 < d) (hc : c * divisor j = d) :
    (c:ℝ) * (-(↑(k^2:ℕ):ℝ))^j * k / d =
    (-1:ℝ)^j * ((k:ℝ)/4096)^(2*j+1) / (((2*j+1).factorial:ℝ)*(2*j+1)) := by
  have e := congrArg (Nat.cast (R := ℝ)) hc
  unfold divisor at e
  push_cast at e ⊢
  have hf : (0:ℝ) < (2*j+1).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [div_pow, pow_succ (k:ℝ) (2*j), pow_mul (k:ℝ) 2 j, ← neg_one_mul ((k:ℝ)^2), mul_pow]
  field_simp
  linear_combination ((k:ℝ)^2)^j * k * e

@[expose] noncomputable def Bounded (w : ℕ) : Prop :=
  (lower w : ℝ) / 10^9 ≤ Si (key w / 4096) ∧ Si (key w / 4096) ≤ (upper w : ℝ) / 10^9

theorem accepts_sound {p : Series} (hp : p.valid = true) {w : ℕ}
    (hw : accepts p w = true) : Bounded w := by
  simp only [Series.valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hp
  obtain ⟨⟨⟨hd,hl⟩,hs⟩,he⟩ := hp
  let k := key w
  let r := splitEval (k^2) p.magnitudes
  have hu : ((r.1:ℝ) - r.2) * k / p.scale = approx (2*p.order) (k / 4096) := by
    unfold r approx
    rw [splitEval_eq, sum_mul, sum_div]
    refine sum_congr (congrArg range hl) fun j hj => ?_
    exact term k j _ _ hd (beq_iff_eq.mp (List.all_eq_true.mp hs j
      (List.mem_range.mpr (by rw [hl]; exact mem_range.mp hj))))
  have ho := term k _ _ _ hd he
  rw [pow_succ (-1:ℝ), pow_mul (-1:ℝ), neg_one_sq,one_pow,one_mul] at ho
  have ht : ((r.1:ℝ) - r.2) * k / p.scale -
      p.omitted * (k:ℝ)^(2*(2*p.order+1)+1) / p.scale =
      approx (2*p.order+1) (k / 4096) := by
    rw [hu]
    conv_rhs => unfold approx; rw [sum_range_succ]
    unfold approx
    rw [pow_succ (-1:ℝ), pow_mul (-1:ℝ),neg_one_sq,one_pow,one_mul, ← ho]
    push_cast
    rw [← neg_one_mul ((k:ℝ)^2),mul_pow, pow_succ (-1:ℝ), pow_mul (-1:ℝ),neg_one_sq,one_pow]
    rw [pow_succ (k:ℝ), pow_mul (k:ℝ)]
    ring
  have h₁ := approximation_sign (2*p.order) (x := k / 4096) (by positivity)
  have h₂ := approximation_sign (2*p.order+1) (x := k / 4096) (by positivity)
  rw [pow_mul,neg_one_sq,one_pow,one_mul,sub_nonneg,← hu] at h₁
  rw [pow_succ,pow_mul,neg_one_sq,one_pow,one_mul,neg_one_mul,neg_sub,sub_nonneg,← ht] at h₂
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at hw
  have h₃ : (lower w:ℝ)*p.scale + 10^9*(r.2*(k:ℝ)) +
      10^9*(p.omitted*(k:ℝ)^(2*(2*p.order+1)+1)) ≤ 10^9*(r.1*(k:ℝ)) := by
    exact_mod_cast hw.1
  have h₄ : (10:ℝ)^9*(r.1*(k:ℝ)) ≤ upper w*(p.scale:ℝ) + 10^9*(r.2*(k:ℝ)) := by
    exact_mod_cast hw.2
  constructor
  · refine le_trans ?_ h₂
    rw [← sub_div]
    apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
    linarith only [h₃]
  · refine h₁.trans ?_
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    linarith only [h₄]

@[expose] def series (m d : ℕ) : Series :=
  ⟨m,d,(List.range (2*m+1)).map fun j => d / divisor j, d / divisor (2*m+1)⟩

theorem certify {p : Series} (hp : p.valid = true) {ws : List ℕ}
    (hs : ws.all (accepts p) = true) : ∀ w ∈ ws, Bounded w :=
  fun _ hw => accepts_sound hp (List.all_eq_true.mp hs _ hw)

end FormalChemResearch.PerdewSunFx.Sub120.Samples
