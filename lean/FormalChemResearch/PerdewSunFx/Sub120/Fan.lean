module

public import FormalChemResearch.PerdewSunFx.Sub120.Scattered
public import FormalChemResearch.PerdewSunFx.Sub120.Wedges.Block0
public import FormalChemResearch.PerdewSunFx.Sub120.Wedges.Block1
public import FormalChemResearch.PerdewSunFx.Sub120.Wedges.Block2
public import FormalChemResearch.PerdewSunFx.Sub120.Wedges.Block3
public import FormalChemResearch.PerdewSunFx.Sub120.Wedges.Block4
public import FormalChemResearch.PerdewSunFx.Sub120.Wedges.Block5
public import FormalChemResearch.PerdewSunFx.Sub120.Wedges.Block6
public import FormalChemResearch.PerdewSunFx.Sub120.Wedges.Block7
public import FormalChemResearch.PerdewSunFx.Sub120.Wedges.Block8
public import FormalChemResearch.PerdewSunFx.Sub120.Wedges.Block9
public import FormalChemResearch.PerdewSunFx.Sub120.Wedges.Block10
public import FormalChemResearch.PerdewSunFx.Sub120.Wedges.Block11
public import FormalChemResearch.PerdewSunFx.Sub120.Wedges.Block12
public import FormalChemResearch.PerdewSunFx.Sub120.Wedges.Block13

public section
namespace FormalChemResearch.PerdewSunFx.Sub120

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

@[expose] def chain (l m : ℕ) : List Wedge → Bool
  | [] => l == 1 && m == 1
  | s :: ss => s.l == l && s.m == m && chain s.u s.v ss

theorem chain_cover {a b : ℝ} (hba : b ≤ a) (ss : List Wedge) {l m : ℕ}
    (hc : chain l m ss = true) (hl : l*a ≤ m*b) (last : l*a < m*b ∨ l = 0) :
    ∃ s ∈ ss, s.contains a b := by
  induction ss generalizing l m with
  | nil =>
    simp [chain] at hc
    simp [hc.1,hc.2] at last
    exact (not_lt.mpr hba last).elim
  | cons s ss ih =>
    simp only [chain,Bool.and_eq_true,beq_iff_eq] at hc
    by_cases h : s.v*b ≤ s.u*a
    · exact ⟨s,List.mem_cons_self,by rw [Wedge.contains,hc.1.1,hc.1.2]; exact ⟨hl,h⟩⟩
    obtain ⟨t,ht,hs⟩ := ih hc.2 (le_of_not_ge h) (.inl (lt_of_not_ge h))
    exact ⟨t,List.mem_cons_of_mem _ ht,hs⟩

@[expose] def wedges : List Wedge := [
  wedge0, wedge1, wedge2, wedge3, wedge4, wedge5, wedge6, wedge7,
  wedge8, wedge9, wedge10, wedge11, wedge12, wedge13, wedge14, wedge15,
  wedge16, wedge17, wedge18, wedge19, wedge20, wedge21, wedge22, wedge23,
  wedge24, wedge25, wedge26, wedge27, wedge28, wedge29, wedge30, wedge31,
  wedge32, wedge33, wedge34, wedge35, wedge36, wedge37, wedge38, wedge39,
  wedge40, wedge41, wedge42, wedge43, wedge44, wedge45, wedge46, wedge47,
  wedge48, wedge49, wedge50, wedge51, wedge52, wedge53, wedge54, wedge55,
  wedge56, wedge57, wedge58, wedge59, wedge60, wedge61, wedge62, wedge63,
  wedge64, wedge65, wedge66, wedge67, wedge68, wedge69, wedge70, wedge71,
  wedge72, wedge73, wedge74, wedge75, wedge76, wedge77, wedge78, wedge79,
  wedge80, wedge81, wedge82, wedge83, wedge84, wedge85, wedge86, wedge87,
  wedge88, wedge89, wedge90, wedge91, wedge92, wedge93, wedge94, wedge95,
  wedge96, wedge97, wedge98, wedge99, wedge100, wedge101, wedge102, wedge103,
  wedge104, wedge105, wedge106, wedge107, wedge108, wedge109, wedge110, wedge111,
  wedge112, wedge113, wedge114, wedge115, wedge116, wedge117, wedge118, wedge119,
  wedge120, wedge121, wedge122, wedge123, wedge124, wedge125, wedge126, wedge127,
  wedge128, wedge129, wedge130, wedge131, wedge132, wedge133, wedge134, wedge135,
  wedge136, wedge137, wedge138, wedge139, wedge140, wedge141, wedge142, wedge143,
  wedge144, wedge145, wedge146, wedge147, wedge148, wedge149, wedge150, wedge151,
  wedge152, wedge153, wedge154, wedge155, wedge156, wedge157, wedge158, wedge159,
  wedge160, wedge161, wedge162, wedge163, wedge164, wedge165, wedge166]

theorem continuous_fan : chain 0 1 wedges = true := by decide +kernel

theorem projected : ∀ s ∈ wedges, s.check scattered = true := by
  have step (w : Wedge) (ws : List Wedge) (hw : w.check scattered = true)
      (hs : ∀ s ∈ ws, s.check scattered = true) : ∀ s ∈ w :: ws, s.check scattered = true := by
    intro s h
    rcases List.mem_cons.mp h with rfl|h
    · exact hw
    · exact hs s h
  unfold wedges
  refine step _ _ split0 ?_
  refine step _ _ split1 ?_
  refine step _ _ split2 ?_
  refine step _ _ split3 ?_
  refine step _ _ split4 ?_
  refine step _ _ split5 ?_
  refine step _ _ split6 ?_
  refine step _ _ split7 ?_
  refine step _ _ split8 ?_
  refine step _ _ split9 ?_
  refine step _ _ split10 ?_
  refine step _ _ split11 ?_
  refine step _ _ split12 ?_
  refine step _ _ split13 ?_
  refine step _ _ split14 ?_
  refine step _ _ split15 ?_
  refine step _ _ split16 ?_
  refine step _ _ split17 ?_
  refine step _ _ split18 ?_
  refine step _ _ split19 ?_
  refine step _ _ split20 ?_
  refine step _ _ split21 ?_
  refine step _ _ split22 ?_
  refine step _ _ split23 ?_
  refine step _ _ split24 ?_
  refine step _ _ split25 ?_
  refine step _ _ split26 ?_
  refine step _ _ split27 ?_
  refine step _ _ split28 ?_
  refine step _ _ split29 ?_
  refine step _ _ split30 ?_
  refine step _ _ split31 ?_
  refine step _ _ split32 ?_
  refine step _ _ split33 ?_
  refine step _ _ split34 ?_
  refine step _ _ split35 ?_
  refine step _ _ split36 ?_
  refine step _ _ split37 ?_
  refine step _ _ split38 ?_
  refine step _ _ split39 ?_
  refine step _ _ split40 ?_
  refine step _ _ split41 ?_
  refine step _ _ split42 ?_
  refine step _ _ split43 ?_
  refine step _ _ split44 ?_
  refine step _ _ split45 ?_
  refine step _ _ split46 ?_
  refine step _ _ split47 ?_
  refine step _ _ split48 ?_
  refine step _ _ split49 ?_
  refine step _ _ split50 ?_
  refine step _ _ split51 ?_
  refine step _ _ split52 ?_
  refine step _ _ split53 ?_
  refine step _ _ split54 ?_
  refine step _ _ split55 ?_
  refine step _ _ split56 ?_
  refine step _ _ split57 ?_
  refine step _ _ split58 ?_
  refine step _ _ split59 ?_
  refine step _ _ split60 ?_
  refine step _ _ split61 ?_
  refine step _ _ split62 ?_
  refine step _ _ split63 ?_
  refine step _ _ split64 ?_
  refine step _ _ split65 ?_
  refine step _ _ split66 ?_
  refine step _ _ split67 ?_
  refine step _ _ split68 ?_
  refine step _ _ split69 ?_
  refine step _ _ split70 ?_
  refine step _ _ split71 ?_
  refine step _ _ split72 ?_
  refine step _ _ split73 ?_
  refine step _ _ split74 ?_
  refine step _ _ split75 ?_
  refine step _ _ split76 ?_
  refine step _ _ split77 ?_
  refine step _ _ split78 ?_
  refine step _ _ split79 ?_
  refine step _ _ split80 ?_
  refine step _ _ split81 ?_
  refine step _ _ split82 ?_
  refine step _ _ split83 ?_
  refine step _ _ split84 ?_
  refine step _ _ split85 ?_
  refine step _ _ split86 ?_
  refine step _ _ split87 ?_
  refine step _ _ split88 ?_
  refine step _ _ split89 ?_
  refine step _ _ split90 ?_
  refine step _ _ split91 ?_
  refine step _ _ split92 ?_
  refine step _ _ split93 ?_
  refine step _ _ split94 ?_
  refine step _ _ split95 ?_
  refine step _ _ split96 ?_
  refine step _ _ split97 ?_
  refine step _ _ split98 ?_
  refine step _ _ split99 ?_
  refine step _ _ split100 ?_
  refine step _ _ split101 ?_
  refine step _ _ split102 ?_
  refine step _ _ split103 ?_
  refine step _ _ split104 ?_
  refine step _ _ split105 ?_
  refine step _ _ split106 ?_
  refine step _ _ split107 ?_
  refine step _ _ split108 ?_
  refine step _ _ split109 ?_
  refine step _ _ split110 ?_
  refine step _ _ split111 ?_
  refine step _ _ split112 ?_
  refine step _ _ split113 ?_
  refine step _ _ split114 ?_
  refine step _ _ split115 ?_
  refine step _ _ split116 ?_
  refine step _ _ split117 ?_
  refine step _ _ split118 ?_
  refine step _ _ split119 ?_
  refine step _ _ split120 ?_
  refine step _ _ split121 ?_
  refine step _ _ split122 ?_
  refine step _ _ split123 ?_
  refine step _ _ split124 ?_
  refine step _ _ split125 ?_
  refine step _ _ split126 ?_
  refine step _ _ split127 ?_
  refine step _ _ split128 ?_
  refine step _ _ split129 ?_
  refine step _ _ split130 ?_
  refine step _ _ split131 ?_
  refine step _ _ split132 ?_
  refine step _ _ split133 ?_
  refine step _ _ split134 ?_
  refine step _ _ split135 ?_
  refine step _ _ split136 ?_
  refine step _ _ split137 ?_
  refine step _ _ split138 ?_
  refine step _ _ split139 ?_
  refine step _ _ split140 ?_
  refine step _ _ split141 ?_
  refine step _ _ split142 ?_
  refine step _ _ split143 ?_
  refine step _ _ split144 ?_
  refine step _ _ split145 ?_
  refine step _ _ split146 ?_
  refine step _ _ split147 ?_
  refine step _ _ split148 ?_
  refine step _ _ split149 ?_
  refine step _ _ split150 ?_
  refine step _ _ split151 ?_
  refine step _ _ split152 ?_
  refine step _ _ split153 ?_
  refine step _ _ split154 ?_
  refine step _ _ split155 ?_
  refine step _ _ split156 ?_
  refine step _ _ split157 ?_
  refine step _ _ split158 ?_
  refine step _ _ split159 ?_
  refine step _ _ split160 ?_
  refine step _ _ split161 ?_
  refine step _ _ split162 ?_
  refine step _ _ split163 ?_
  refine step _ _ split164 ?_
  refine step _ _ split165 ?_
  refine step _ _ split166 ?_

  simp

theorem split_correction {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    ∃ s ∈ wedges, s.contains a b ∧
      2^33 * G a b = signal s.left a + signal s.right b := by
  obtain ⟨s,hs,h⟩ := chain_cover hba wedges continuous_fan (by simpa using hb.le) (.inr rfl)
  exact ⟨s,hs,h,(scattered_eq (hb.trans_le hba) hb).trans
    (wedge_split s (projected s hs) (hb.trans_le hba) h)⟩

end FormalChemResearch.PerdewSunFx.Sub120
