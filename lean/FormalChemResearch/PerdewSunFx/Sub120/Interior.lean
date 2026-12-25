module

public import FormalChemResearch.PerdewSunFx.Sub120.Fan
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch0
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch1
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch2
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch3
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch4
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch5
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch6
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch7
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch8
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch9
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch10
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch11
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch12
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch13
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch14
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch15
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch16
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch17
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch18
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch19
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch20
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch21
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch22
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch23
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch24
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch25
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch26
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch27
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch28
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch29
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch30
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch31
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch32
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch33
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch34
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch35
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch36
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch37
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch38
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch39
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch40
public import FormalChemResearch.PerdewSunFx.Sub120.Cover.Batch41

public section
namespace FormalChemResearch.PerdewSunFx.Sub120

open scoped ENNReal
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem all_tiles : ∀ s ∈ wedges, Certified s := by
  have step (w : Wedge) (ws : List Wedge) (hw : Certified w)
      (hs : ∀ s ∈ ws, Certified s) : ∀ s ∈ w :: ws, Certified s := by
    intro s h
    rcases List.mem_cons.mp h with rfl|h
    · exact hw
    · exact hs s h
  unfold wedges
  refine step _ _ certified0 ?_
  refine step _ _ certified1 ?_
  refine step _ _ certified2 ?_
  refine step _ _ certified3 ?_
  refine step _ _ certified4 ?_
  refine step _ _ certified5 ?_
  refine step _ _ certified6 ?_
  refine step _ _ certified7 ?_
  refine step _ _ certified8 ?_
  refine step _ _ certified9 ?_
  refine step _ _ certified10 ?_
  refine step _ _ certified11 ?_
  refine step _ _ certified12 ?_
  refine step _ _ certified13 ?_
  refine step _ _ certified14 ?_
  refine step _ _ certified15 ?_
  refine step _ _ certified16 ?_
  refine step _ _ certified17 ?_
  refine step _ _ certified18 ?_
  refine step _ _ certified19 ?_
  refine step _ _ certified20 ?_
  refine step _ _ certified21 ?_
  refine step _ _ certified22 ?_
  refine step _ _ certified23 ?_
  refine step _ _ certified24 ?_
  refine step _ _ certified25 ?_
  refine step _ _ certified26 ?_
  refine step _ _ certified27 ?_
  refine step _ _ certified28 ?_
  refine step _ _ certified29 ?_
  refine step _ _ certified30 ?_
  refine step _ _ certified31 ?_
  refine step _ _ certified32 ?_
  refine step _ _ certified33 ?_
  refine step _ _ certified34 ?_
  refine step _ _ certified35 ?_
  refine step _ _ certified36 ?_
  refine step _ _ certified37 ?_
  refine step _ _ certified38 ?_
  refine step _ _ certified39 ?_
  refine step _ _ certified40 ?_
  refine step _ _ certified41 ?_
  refine step _ _ certified42 ?_
  refine step _ _ certified43 ?_
  refine step _ _ certified44 ?_
  refine step _ _ certified45 ?_
  refine step _ _ certified46 ?_
  refine step _ _ certified47 ?_
  refine step _ _ certified48 ?_
  refine step _ _ certified49 ?_
  refine step _ _ certified50 ?_
  refine step _ _ certified51 ?_
  refine step _ _ certified52 ?_
  refine step _ _ certified53 ?_
  refine step _ _ certified54 ?_
  refine step _ _ certified55 ?_
  refine step _ _ certified56 ?_
  refine step _ _ certified57 ?_
  refine step _ _ certified58 ?_
  refine step _ _ certified59 ?_
  refine step _ _ certified60 ?_
  refine step _ _ certified61 ?_
  refine step _ _ certified62 ?_
  refine step _ _ certified63 ?_
  refine step _ _ certified64 ?_
  refine step _ _ certified65 ?_
  refine step _ _ certified66 ?_
  refine step _ _ certified67 ?_
  refine step _ _ certified68 ?_
  refine step _ _ certified69 ?_
  refine step _ _ certified70 ?_
  refine step _ _ certified71 ?_
  refine step _ _ certified72 ?_
  refine step _ _ certified73 ?_
  refine step _ _ certified74 ?_
  refine step _ _ certified75 ?_
  refine step _ _ certified76 ?_
  refine step _ _ certified77 ?_
  refine step _ _ certified78 ?_
  refine step _ _ certified79 ?_
  refine step _ _ certified80 ?_
  refine step _ _ certified81 ?_
  refine step _ _ certified82 ?_
  refine step _ _ certified83 ?_
  refine step _ _ certified84 ?_
  refine step _ _ certified85 ?_
  refine step _ _ certified86 ?_
  refine step _ _ certified87 ?_
  refine step _ _ certified88 ?_
  refine step _ _ certified89 ?_
  refine step _ _ certified90 ?_
  refine step _ _ certified91 ?_
  refine step _ _ certified92 ?_
  refine step _ _ certified93 ?_
  refine step _ _ certified94 ?_
  refine step _ _ certified95 ?_
  refine step _ _ certified96 ?_
  refine step _ _ certified97 ?_
  refine step _ _ certified98 ?_
  refine step _ _ certified99 ?_
  refine step _ _ certified100 ?_
  refine step _ _ certified101 ?_
  refine step _ _ certified102 ?_
  refine step _ _ certified103 ?_
  refine step _ _ certified104 ?_
  refine step _ _ certified105 ?_
  refine step _ _ certified106 ?_
  refine step _ _ certified107 ?_
  refine step _ _ certified108 ?_
  refine step _ _ certified109 ?_
  refine step _ _ certified110 ?_
  refine step _ _ certified111 ?_
  refine step _ _ certified112 ?_
  refine step _ _ certified113 ?_
  refine step _ _ certified114 ?_
  refine step _ _ certified115 ?_
  refine step _ _ certified116 ?_
  refine step _ _ certified117 ?_
  refine step _ _ certified118 ?_
  refine step _ _ certified119 ?_
  refine step _ _ certified120 ?_
  refine step _ _ certified121 ?_
  refine step _ _ certified122 ?_
  refine step _ _ certified123 ?_
  refine step _ _ certified124 ?_
  refine step _ _ certified125 ?_
  refine step _ _ certified126 ?_
  refine step _ _ certified127 ?_
  refine step _ _ certified128 ?_
  refine step _ _ certified129 ?_
  refine step _ _ certified130 ?_
  refine step _ _ certified131 ?_
  refine step _ _ certified132 ?_
  refine step _ _ certified133 ?_
  refine step _ _ certified134 ?_
  refine step _ _ certified135 ?_
  refine step _ _ certified136 ?_
  refine step _ _ certified137 ?_
  refine step _ _ certified138 ?_
  refine step _ _ certified139 ?_
  refine step _ _ certified140 ?_
  refine step _ _ certified141 ?_
  refine step _ _ certified142 ?_
  refine step _ _ certified143 ?_
  refine step _ _ certified144 ?_
  refine step _ _ certified145 ?_
  refine step _ _ certified146 ?_
  refine step _ _ certified147 ?_
  refine step _ _ certified148 ?_
  refine step _ _ certified149 ?_
  refine step _ _ certified150 ?_
  refine step _ _ certified151 ?_
  refine step _ _ certified152 ?_
  refine step _ _ certified153 ?_
  refine step _ _ certified154 ?_
  refine step _ _ certified155 ?_
  refine step _ _ certified156 ?_
  refine step _ _ certified157 ?_
  refine step _ _ certified158 ?_
  refine step _ _ certified159 ?_
  refine step _ _ certified160 ?_
  refine step _ _ certified161 ?_
  refine step _ _ certified162 ?_
  refine step _ _ certified163 ?_
  refine step _ _ certified164 ?_
  refine step _ _ certified165 ?_
  refine step _ _ certified166 ?_

  simp

theorem interior (x y : ℝ) (hx : 0 < x) (hy : x ≤ y) (hu : y < 2) :
    x^3*y^3*(1 - x - y + G y x) ≤
      x^6*curve (0,657925) knots x + y^6*curve (0,657925) knots y := by
  obtain ⟨s,hs,hc,he⟩ := split_correction hx hy
  have ok := projected s hs
  simp only [Wedge.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact (all_tiles s hs).bound ok.1.1.1.1 ok.1.1.1.2 hx hy hu hc he

theorem exchange : ExchangeBound (ENNReal.ofReal coefficient) :=
  exchange_of_interior interior

end FormalChemResearch.PerdewSunFx.Sub120
