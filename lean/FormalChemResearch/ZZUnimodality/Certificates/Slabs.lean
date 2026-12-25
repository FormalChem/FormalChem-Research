module

public import FormalChemResearch.ZZUnimodality.Certificates.Assembly
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace FormalChemResearch.ZZ.Certificate

def chain (hi num den : ℕ) : ℕ → List Panel → Bool
  | _, [] => false
  | lo, p :: ps => !p.tail && p.lo ≤ lo && p.cap * den ≤ num * 100000 &&
      (hi ≤ p.hi || chain hi num den p.hi ps)

def AtActivity (p : Panel) (t : ℝ) : Prop := p.lo ≤ 100000*t ∧ 100000*t ≤ p.hi

theorem chain_sound {hi num den lo : ℕ} {ps : List Panel} {t : ℝ}
    (h : chain hi num den lo ps) (hl : lo ≤ 100000*t) (hu : 100000*t ≤ hi) :
    ∃ p ∈ ps, p.tail = false ∧ AtActivity p t ∧ p.cap * den ≤ num * 100000 := by
  induction ps generalizing lo with
  | nil => simp [chain] at h
  | cons p ps ih =>
    simp only [chain, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      Bool.or_eq_true] at h
    obtain ⟨⟨⟨ht,hlo⟩,hc⟩,hr⟩ := h
    by_cases he : 100000*t ≤ p.hi
    · exact ⟨p, List.mem_cons_self, ht, ⟨le_trans (by exact_mod_cast hlo) hl, he⟩, hc⟩
    · have hn : ¬ hi ≤ p.hi := fun e => he (hu.trans (by exact_mod_cast e))
      obtain ⟨q,hq,hq'⟩ := ih (hr.resolve_left hn) (le_of_not_ge he)
      exact ⟨q, List.mem_cons_of_mem _ hq, hq'⟩

def bands : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(0,100000,180000,18,25), (1,180000,200000,3,5), (2,200000,215000,13,25),
   (3,215000,230000,23,50), (4,230000,245000,12,25), (5,245000,260000,7,16),
   (6,260000,333334,3,7)]

theorem coverage {i lo hi a b : ℕ} (hb : (i,lo,hi,a,b) ∈ bands) {t : ℝ}
    (hl : lo ≤ 100000*t) (hu : 100000*t ≤ hi) :
    ∃ p ∈ variance, p.tail = false ∧ AtActivity p t ∧ p.cap*b ≤ a*100000 := by
  have h : bands.all (fun r => chain r.2.2.1 r.2.2.2.1 r.2.2.2.2 r.2.1
      (variance.drop r.1)) = true := by decide +kernel
  obtain ⟨p,hp,hp'⟩ := chain_sound (List.all_eq_true.mp h _ hb) hl hu
  exact ⟨p, List.mem_of_mem_drop hp, hp'⟩

theorem tail_point : panel17.tail = true ∧ AtActivity panel17 (10/3) := by
  have h : panel17.lo = 333333 ∧ panel17.hi = 333334 := by decide +kernel
  exact ⟨rfl, by norm_num [AtActivity, h.1, h.2]⟩

inductive Slab where
  | from0 | from1 | from2 | from4 | from8
  deriving DecidableEq

def limits : Slab → ℕ × ℕ
  | .from0 => (0,0)
  | .from1 => (1,1)
  | .from2 => (2,3)
  | .from4 => (4,7)
  | .from8 => (8,16)

def InSlab (s : Slab) (n : ℕ) := (limits s).1 ≤ n ∧ n ≤ (limits s).2

theorem partition (n : ℕ) (h : n ≤ 16) : ∃! s, InSlab s n := by
  let s : Slab := if n = 0 then .from0 else if n = 1 then .from1 else
    if n < 4 then .from2 else if n < 8 then .from4 else .from8
  refine ⟨s, ?_, ?_⟩
  · unfold s
    split_ifs <;> simp only [InSlab, limits] <;> omega
  · intro t ht
    cases t <;> simp only [InSlab, limits] at ht <;> unfold s <;> split_ifs <;>
      first | rfl | omega

end FormalChemResearch.ZZ.Certificate
