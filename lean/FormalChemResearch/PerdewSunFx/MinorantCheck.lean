module

public import FormalChemResearch.PerdewSunFx.Minorant
public import FormalChemResearch.PerdewSunFx.D128
public import FormalChemResearch.PerdewSunFx.Reciprocal

public section

namespace FormalChemResearch.PerdewSunFx.Minorant

/-- A signed coordinate occupies 113 bits, with a bias of 2^112. -/
@[expose] def digit (word j : ℕ) : ℤ :=
  (((word >>> (104 + 113*j)) % 2^113 : ℕ) : ℤ) - 2^112

@[expose] def unpack (word : ℕ) : Span :=
  ⟨word % 2^52, (word >>> 52) % 2^52,
    ⟨digit word 0,digit word 1,digit word 2,digit word 3,digit word 4,digit word 5⟩⟩

@[expose] def asSpan (l : ℕ) (p : Panel) : Span :=
  ⟨l,p.right,⟨p.c₀,p.c₁,p.c₂,p.c₃,p.c₄,p.c₅⟩⟩

/-- Both curves use (left,right]. Touching intervals have empty intersection. -/
@[expose] def scan (p : Span) (l : ℕ) : List Panel → Bool
  | [] => false
  | s :: ss =>
    decide (l < s.right) &&
    (decide (s.right ≤ p.l) || check p (asSpan l s)) &&
    (decide (p.r ≤ s.right) || scan p s.right ss)

@[expose] def accepted (word : ℕ) : Bool :=
  let p := unpack word
  decide (p.l < p.r) && scan p 0 D128.panels

theorem scan_sound (p : Span) (hp : p.l < p.r) (l : ℕ) (ps : List Panel)
    (h : scan p l ps = true) (z : ℝ) (hl : l < z) (hz : p.l < z) (hr : z ≤ p.r) :
    ∃ a s, s ∈ ps ∧ a < s.right ∧ (a : ℝ) < z ∧ z ≤ s.right ∧
      evaluate p z ≤ evaluate (asSpan a s) z := by
  induction ps generalizing l with
  | nil => contradiction
  | cons s ss ih =>
    simp only [scan, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨ha,hc⟩,ht⟩
    by_cases hle : z ≤ s.right
    · have he : ¬s.right ≤ p.l := fun e => hz.not_ge (hle.trans (by exact_mod_cast e))
      refine ⟨l,s,List.mem_cons_self,ha,hl,hle,check_sound _ _ hp ha (hc.resolve_left he) z ?_ ?_⟩
      · simp only [asSpan, Nat.cast_max]
        exact max_le hz.le hl.le
      · simp only [asSpan, Nat.cast_min]
        exact le_min hr hle
    · have hn : ¬p.r ≤ s.right := fun e => hle (hr.trans (by exact_mod_cast e))
      obtain ⟨a,q,hq,h₁,h₂,h₃,h₄⟩ := ih _ (ht.resolve_left hn) (lt_of_not_ge hle)
      exact ⟨a,q,List.mem_cons_of_mem _ hq,h₁,h₂,h₃,h₄⟩

theorem panel_value (a : ℕ) (s : Panel) (ha : a < s.right) (x : ℝ)
    (hl : (a:ℝ) < x * 10^9) (hr : x * 10^9 ≤ s.right) :
    evaluate (asSpan a s) (x * 10^9) / 10^36 = Reciprocal.piece a s x := by
  have hx : x ∈ Set.Ioc (Reciprocal.node a) (Reciprocal.node s.right) :=
    ⟨(div_lt_iff₀ (by norm_num : (0 : ℝ) < 10^9)).mpr hl,
      (le_div_iff₀ (by norm_num : (0 : ℝ) < 10^9)).mpr hr⟩
  rw [Reciprocal.piece, Set.indicator_of_mem hx]
  have hd : 0 < (s.right:ℝ)-a := sub_pos.mpr (by exact_mod_cast ha)
  have eq : (x-Reciprocal.node a)/(Reciprocal.node s.right-Reciprocal.node a) =
      (x*10^9-a)/(s.right-(a:ℝ)) := by
    unfold Reciprocal.node
    rw [← sub_div, div_div_eq_mul_div]
    ring
  rw [eq,quintic,evaluate,value,asSpan]
  simp only [Int.cast_natCast]
  rw [show 1-(x*10^9-a)/(s.right-(a:ℝ)) = (s.right-x*10^9)/(s.right-(a:ℝ)) by
    field_simp; ring]
  simp only [div_pow]
  field_simp

end FormalChemResearch.PerdewSunFx.Minorant
