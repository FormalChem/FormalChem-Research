module
public import FormalChemResearch.MLIPFaithfulness.FreeEnergy

@[expose] public section
noncomputable section
namespace FormalChemResearch.MLIPFaithfulness

namespace OER
open Finset
abbrev Energy := Fin 3 → ℝ

def coeff : Fin 4 → Energy := ![![1,0,0],![-1,1,0],![0,-1,1],![0,0,-1]]
def offset (U : ℝ) : Fin 4 → ℝ := ![0,0,0,4*U]
def steps (U : ℝ) (G : Energy) (i : Fin 4) := score (coeff i) (offset U i) G
def eta (U : ℝ) (G : Energy) := Finset.univ.sup' univ_nonempty (steps U G)-U
def factor : Fin 4 → ℝ := ![1,2,2,1]
def uniform (e : ℝ) : Energy := fun _ => e

variable (U : ℝ) (G : Energy) (i : Fin 4) {e : ℝ}

theorem affine : steps U G = ![G 0,G 1-G 0,G 2-G 1,4*U-G 2] := by
  funext j
  fin_cases j <;> norm_num [steps,score,coeff,offset,dotProduct,Fin.sum_univ_succ] <;> ring

theorem below : steps U G i-U ≤ eta U G :=
  sub_le_sub (le_sup' (steps U G) (Finset.mem_univ i)) le_rfl

theorem limiting : eta U G = steps U G i-U ↔ ∀ j, steps U G j ≤ steps U G i := by
  unfold eta
  rw [sub_left_inj]
  exact ⟨fun h j => (le_sup' (steps U G) (mem_univ j)).trans h.le,
    fun h => le_antisymm (sup'_le _ _ fun j _ => h j) (le_sup' _ (mem_univ i))⟩

theorem stepRadius (a : ℝ) : rad (coeff i) (uniform a) = factor i*a := by
  fin_cases i <;> norm_num [rad,dotProduct,coeff,uniform,factor,Fin.sum_univ_succ] <;> ring

theorem stepDelta (d : Energy) : steps U (G+d) i-steps U G i = coeff i ⬝ᵥ d := by
  rw [steps,steps,score,score,dotProduct_add]; ring

theorem stepBound {d : Energy} (hd : d ∈ box (uniform e)) :
    |steps U (G+d) i-steps U G i| ≤ factor i*e := by
  rw [stepDelta,← stepRadius]
  exact linearBound _ hd

theorem sharpStep (he : 0 ≤ e) :
    ∃ d ∈ box (uniform e), steps U (G+d) i-steps U G i = factor i*e := by
  obtain ⟨hd,h⟩ := adverse (coeff i) (uniform e) (fun _ => he)
  refine ⟨-worst (coeff i) (uniform e),memBox.mpr fun j => ?_,?_⟩
  · rw [Pi.neg_apply,abs_neg]; exact memBox.mp hd j
  · rw [stepDelta,dotProduct_neg,h,neg_neg,stepRadius]

theorem etaBound {d : Energy} (hd : d ∈ box (uniform e)) :
    |eta U (G+d)-eta U G| ≤ 2*e := by
  have he : 0 ≤ e := (abs_nonneg _).trans (memBox.mp hd 0)
  have h (j : Fin 4) := abs_le.mp ((stepBound U G j hd).trans
    (mul_le_mul_of_nonneg_right (show factor j ≤ 2 by fin_cases j <;> norm_num [factor]) he))
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_sup' univ_nonempty (steps U G)
  obtain ⟨b,_,hb⟩ := Finset.exists_mem_eq_sup' univ_nonempty (steps U (G+d))
  have x := below U G b
  have y := below U (G+d) a
  unfold eta at *
  rw [ha,hb]
  rw [ha] at x
  rw [hb] at y
  rw [abs_le]
  constructor <;> linarith [(h a).1,(h b).2]

theorem sharpMiddle (he : 0 ≤ e) (hi : factor i = 2) (h : eta U G = steps U G i-U) :
    ∃ d ∈ box (uniform e), eta U (G+d)-eta U G = 2*e := by
  obtain ⟨d,m,a⟩ := sharpStep U G i he
  rw [hi] at a
  exact ⟨d,m,le_antisymm (abs_le.mp (etaBound U G m)).2 (by linarith [below U (G+d) i])⟩

theorem sharp (he : 0 ≤ e) : ∃ X d, d ∈ box (uniform e) ∧ eta U (X+d)-eta U X = 2*e := by
  refine ⟨![U,2*U,3*U],sharpMiddle _ _ 1 he rfl ?_⟩
  rw [limiting,affine]
  intro j
  fin_cases j <;> simp <;> linarith

def distance (i j : Fin 4) := rad (coeff i-coeff j) (uniform 1)

theorem separated (j : Fin 4) (h : j ≠ i) : 0 < distance i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [distance,rad,coeff,uniform,dotProduct,Fin.sum_univ_succ] at *

theorem other (i : Fin 4) : (Finset.univ.erase i).Nonempty := by
  obtain ⟨j,h⟩ := exists_ne i
  exact ⟨j,mem_erase.mpr ⟨h,mem_univ _⟩⟩

def margin := (Finset.univ.erase i).inf' (other i)
  (fun j => (steps U G i-steps U G j)/distance i j)

theorem exactPDS (he : 0 ≤ e) :
    (∀ d ∈ box (uniform e), ∀ j ≠ i, steps U (G+d) j < steps U (G+d) i) ↔
    e < margin U G i := by
  unfold margin steps
  rw [winner coeff (offset U) G (uniform e) (fun _ => he) i,lt_inf'_iff]
  simp only [mem_erase,Finset.mem_univ,and_true]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro h
  rw [lt_div_iff₀ (separated i j h),mul_comm e]
  simp [distance,rad,dotProduct,uniform,Finset.sum_mul]

def face (c U a : ℝ) := eta U ![a,a+c/2,a+c]

theorem plateau {a c : ℝ} (h : a ∈ Set.Icc (4*U-3*c/2) (c/2)) : face c U a = c/2-U := by
  unfold face
  have m : ∀ j, steps U ![a,a+c/2,a+c] j ≤ steps U ![a,a+c/2,a+c] 1 := by
    rw [affine]
    intro j
    fin_cases j <;> simp <;> linarith [h.1,h.2]
  rw [(limiting _ _ _).mpr m,affine]
  simp

theorem noWindow {c ρ : ℝ} (h : 4*U-3*c/2 < c/2) (hr : 0 < ρ) (L : ℝ) :
    let a := 4*U-3*c/2
    ∃ b, |b-a| < ρ ∧ face c U b = face c U a ∧ L * |face c U b-face c U a| < |b-a| := by
  obtain ⟨b,l,r⟩ := exists_between (lt_min h (by linarith : 4*U-3*c/2 < 4*U-3*c/2+ρ))
  rw [lt_min_iff] at r
  refine ⟨b,?_⟩
  rw [plateau U (show b ∈ Set.Icc _ _ from ⟨l.le,r.1.le⟩),
    plateau U (show 4*U-3*c/2 ∈ Set.Icc _ _ from ⟨le_rfl,h.le⟩),abs_of_pos (sub_pos.mpr l)]
  simp
  constructor <;> linarith


variable {F H : Fin 3 → Type*} [∀ j, NormedAddCommGroup (F j)]
  [∀ j, InnerProductSpace ℝ (F j)] [∀ j, FiniteDimensional ℝ (F j)]
  [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
  [∀ j, FiniteDimensional ℝ (H j)] (x : ∀ j, Site (F j)) (y : ∀ j, Site (H j))

theorem uniformMem (h : budgets x ≤ uniform e) :
    predicted x-nominal x ∈ box (uniform e) :=
  memBox.mpr fun j => (memBox.mp (siteBox x) j).trans (h j)

theorem pdsTransfer (h : budgets x ≤ uniform e) (m : e < margin U (nominal x) i) :
    (∀ j ≠ i, steps U (predicted x) j < steps U (predicted x) i) ∧
    |eta U (predicted x)-eta U (nominal x)| ≤ 2*e := by
  have he : 0 ≤ e := (abs_nonneg _).trans (memBox.mp (uniformMem x h) 0)
  simpa using And.intro ((exactPDS U _ _ he).mpr m _ (uniformMem x h))
    (etaBound U (nominal x) (uniformMem x h))

def response (d : Energy) := eta U (nominal x+d)

theorem continuousResponse : Continuous (response U x) := by
  unfold response eta
  apply Continuous.sub _ continuous_const
  apply Continuous.finset_sup'_apply (f := fun j d => steps U (nominal x+d) j)
  intro j _
  unfold steps score dotProduct
  fun_prop

theorem independentTransfer
    (h : sSup (response U x '' box (budgets x)) < sInf (response U y '' box (budgets y))) :
    eta U (predicted x) < eta U (predicted y) := by
  have a := (isCompact_Icc.image (continuousResponse U x) :
    IsCompact (response U x '' box (budgets x))).bddAbove
  have b := (isCompact_Icc.image (continuousResponse U y) :
    IsCompact (response U y '' box (budgets y))).bddBelow
  have r := (le_csSup a (Set.mem_image_of_mem _ (siteBox x))).trans_lt
    (h.trans_le (csInf_le b (Set.mem_image_of_mem _ (siteBox y))))
  simpa [response] using r

theorem jointTransfer {C : Set (Energy × Energy)} (hc : IsClosed C)
    (hm : (predicted y-nominal y,predicted x-nominal x) ∈ C)
    (h : 0 < sInf ((fun p : Energy × Energy => response U y p.1-response U x p.2) ''
      ((box (budgets y) ×ˢ box (budgets x)) ∩ C))) :
    eta U (predicted x) < eta U (predicted y) := by
  have cont := ((continuousResponse U y).comp (continuous_fst (Y := Energy))).sub
    ((continuousResponse U x).comp (continuous_snd (X := Energy)))
  have r := h.trans_le (csInf_le (((isCompact_Icc.prod isCompact_Icc).inter_right hc).image
    cont).bddBelow (Set.mem_image_of_mem _ ⟨⟨siteBox y,siteBox x⟩,hm⟩))
  simpa [response,Function.comp_def,sub_pos] using r

theorem gapTransfer {f : ℝ} (a : budgets x ≤ uniform e) (b : budgets y ≤ uniform f)
    (h : 2*e+2*f < eta U (nominal y)-eta U (nominal x)) :
    eta U (predicted x) < eta U (predicted y) := by
  simpa using orderOfGap (etaBound U (nominal x) (uniformMem x a))
    (etaBound U (nominal y) (uniformMem y b)) h
