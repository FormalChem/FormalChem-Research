module

public import FormalChemResearch.Morse8GlobalMin.Full.SevenFrame

@[expose] public section


namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness
set_option maxHeartbeats 2000000

def Tube (d : NewtonData) (X : Septet) :=
  ∀ e ∈ unorderedPairs 7, |q7 X e - d.point e| ≤ (d.tol:ℝ)

namespace NewtonData
variable (d : NewtonData)

def qBand (i j : Vertex7) : Band :=
  if i = j then exactBand 0 else
    let k := (min i j, max i j)
    ⟨d.point k - d.tol,d.point k + d.tol⟩

theorem qBand_holds {X : Septet} (h : Tube d X) (i j : Vertex7) :
    (d.qBand i j).holds (sqDist X i j) := by
  unfold qBand
  split
  · rename_i he
    simp [he,sqDist,Band.holds,exactBand]
  · rename_i he
    have hh : (min i j, max i j) ∈ unorderedPairs 7 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,min_lt_max.mpr he⟩
    have eq : sqDist X i j = q7 X (min i j,max i j) := by
      rcases le_total i j with h'|h'
      · simp [q7,min_eq_left h',max_eq_right h']
      · simp only [q7,min_eq_right h',max_eq_left h']
        exact Finset.sum_congr rfl fun _ _ => sub_sq_comm _ _
    obtain ⟨hl,hu⟩ := abs_le.mp (h _ hh)
    simp only [Band.holds,Rat.cast_sub,Rat.cast_add,eq]
    constructor <;> linarith only [hl,hu]

def gramBand (i j : Vertex7) :=
  (d.qBand 0 i+d.qBand 0 j-d.qBand i j)*exactBand (1/2)

private theorem gram_holds {X : Septet} (h : Tube d X) (i j : Vertex7) :
    (d.gramBand i j).holds (inner7 X i j) := by
  have hv := (((d.qBand_holds h 0 i).add (d.qBand_holds h 0 j)).sub
    (d.qBand_holds h i j)).mul (exact_holds (1/2))
  simpa only [inner7,gramBand,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,
    mul_one_div] using hv

def ra : Band := ⟨95635550609677650684587/10^23,95635550609677650684593/10^23⟩
def rb : Band := ⟨90954813596808876726910/10^23,90954813596808876726930/10^23⟩
def rc : Band := ⟨5462982309416330840318/10^22,5462982309416330840332/10^22⟩

def rangeA (i : Vertex7) := d.gramBand i 1*ra⁻¹
def subA (i j : Vertex7) := d.gramBand i j - d.rangeA i*d.rangeA j
def rangeB (i : Vertex7) := d.subA i 2*rb⁻¹
def subB (i j : Vertex7) := d.subA i j - d.rangeB i*d.rangeB j
def rangeC (i : Vertex7) := d.subB i 5*rc⁻¹
def interval (i : Vertex7) (a : Fin 3) :=
  if i.val ≤ a.val then exactBand 0 else ![d.rangeA i,d.rangeB i,d.rangeC i] a

def brackets (r q : Band) := decide (0 < r.lo ∧ 0 ≤ r.hi ∧ r.lo^2 ≤ q.lo ∧ q.hi ≤ r.hi^2)

def chartOK7 (chart : SmallChart 7) :=
  brackets ra (d.gramBand 1 1) && brackets rb (d.subA 2 2) && brackets rc (d.subB 5 5) &&
    decide (∀ i a, (chart i a).lo ≤ (d.interval i a).lo ∧ (d.interval i a).hi ≤ (chart i a).hi)

private theorem root_holds {r q : Band} (h : brackets r q = true) {x : ℝ} (hx : q.holds x) :
    r.holds (Real.sqrt x) := by
  obtain ⟨_,hp,hl,hu⟩ := of_decide_eq_true h
  exact ⟨Real.le_sqrt_of_sq_le (le_trans (by exact_mod_cast hl) hx.1),
    Real.sqrt_le_iff.mpr ⟨by exact_mod_cast hp,hx.2.trans (by exact_mod_cast hu)⟩⟩

theorem into_chart {chart : SmallChart 7} (ok : d.chartOK7 chart = true)
    {X : Septet} (h : Tube d X) : ∃ Y, congruent X Y ∧ chart.fits Y := by
  simp only [chartOK7,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hv⟩ := ok
  let g := inner7 X
  have ga : ra.holds (axisA g) := root_holds ha (d.gram_holds h 1 1)
  have ea (i) : (d.rangeA i).holds (colA g i) := by
    rw [colA,div_eq_mul_inv]
    exact (d.gram_holds h i 1).mul (ga.inv (by decide +kernel))
  have sa (i j) : (d.subA i j).holds (remA g i j) :=
    (d.gram_holds h i j).sub ((ea i).mul (ea j))
  have gb : rb.holds (axisB g) := root_holds hb (sa 2 2)
  have eb (i) : (d.rangeB i).holds (colB g i) := by
    rw [colB,div_eq_mul_inv]
    exact (sa i 2).mul (gb.inv (by decide +kernel))
  have sb (i j) : (d.subB i j).holds (remB g i j) := (sa i j).sub ((eb i).mul (eb j))
  have gc : rc.holds (axisC g) := root_holds hc (sb 5 5)
  have ec (i) : (d.rangeC i).holds (colC g i) := by
    rw [colC,div_eq_mul_inv]
    exact (sb i 5).mul (gc.inv (by decide +kernel))
  obtain ⟨he,hz⟩ := place_chart X (g := g) rfl (ga.pos (by decide +kernel))
    (gb.pos (by decide +kernel)) (gc.pos (by decide +kernel))
  refine ⟨_,he,?_⟩
  intro i a
  have hi : (d.interval i a).holds (chartPoint g i a) := by
    unfold interval
    split
    · rename_i h'
      simp [hz i a h',Band.holds,exactBand]
    · fin_cases a
      · exact ea i
      · exact eb i
      · exact ec i
  obtain ⟨hl,hu⟩ := of_decide_eq_true hv i a
  exact ⟨le_trans (by exact_mod_cast hl) hi.1,hi.2.trans (by exact_mod_cast hu)⟩

/-- Infeasible paths are pruned by their first cut disjoint from the tube. -/
noncomputable def routes : SevenTree → Bool
  | .nil => false
  | .node (.inr (_,k)) _ _ => decide (k = 2)
  | .node (.inl (e,c)) l r =>
      decide (e ∈ unorderedPairs 7) &&
      (decide (c < d.point e-d.tol) || routes l) &&
      (decide (d.point e+d.tol < c) || routes r)

theorem routed {X : Septet} (h : Tube d X) {t : SevenTree} {i k}
    (hr : SevenRoute X t i k) (ok : d.routes t = true) : k = 2 := by
  induction hr with
  | leaf => exact of_decide_eq_true ok
  | @left e c l r i k hc _ ih =>
    change d.routes (.node (.inl (e,c)) l r) = true at ok
    simp only [routes,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    rcases ok.1.2 with hbad|ht
    · have hn := (Rat.cast_lt (K := ℝ)).mpr hbad
      rw [Rat.cast_sub] at hn
      linarith only [hc,(abs_le.mp (h e ok.1.1)).1,hn]
    · exact ih ht
  | @right e c l r i k hc _ ih =>
    change d.routes (.node (.inl (e,c)) l r) = true at ok
    simp only [routes,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    rcases ok.2 with hbad|ht
    · have hn := (Rat.cast_lt (K := ℝ)).mpr hbad
      rw [Rat.cast_add] at hn
      linarith only [hc,(abs_le.mp (h e ok.1.1)).2,hn]
    · exact ih ht

end NewtonData
end Morse8
