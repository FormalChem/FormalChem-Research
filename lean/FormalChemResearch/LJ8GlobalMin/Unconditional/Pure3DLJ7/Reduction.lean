module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Graph0
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Graph1
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Graph3
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Graph67
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Graph68
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Graph69
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Graph76
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Graph198
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Graph202
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Graph216
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Graph2248
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Graph2264
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Graph2320
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Graph2321
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Graph2352
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Graph2388
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Graph2416
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Graph2840
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Graph2856
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Graph39456
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Outside0
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Outside1
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Outside4
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Outside5
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Outside7
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Outside9
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Outside10
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Outside12
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Outside13
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Outside14
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Outside15
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Outside16
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Outside17
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Outside18
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Outside19
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Outside20
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Census
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Pentagon

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel Pure3DSubclusters
namespace Pure3DLJ7
noncomputable section
set_option maxRecDepth 32768
open Replay

theorem minimizer_upper {X : Config 7} (h : Minimizer X) : ljEnergy X ≤ upper :=
  (h.2 witness lj3d_n7_witness.1).trans lj3d_n7_witness.2.2.le

theorem replay_context {X : Config 7} (h : Minimizer X) {cap : ℤ}
    (he : ljEnergy X ≤ (cap:ℝ)/100000000000) : Context X cap :=
  context X h he fun i j hij =>
    (sublevel_bounds X h.1 (minimizer_upper h) i j hij).2.le.trans (by norm_num)

/-- Five long diagonals and sixteen short pairs, including the polar axis. -/
structure Region (X : Config 7) : Prop where
  b0 : Range 73000 140000 (sqDist X 0 1)
  b1 : Range 73000 140000 (sqDist X 0 2)
  b2 : Range 196000 600000 (sqDist X 0 3)
  b3 : Range 196000 600000 (sqDist X 0 4)
  b4 : Range 73000 140000 (sqDist X 0 5)
  b5 : Range 73000 140000 (sqDist X 0 6)
  b6 : Range 196000 600000 (sqDist X 1 2)
  b7 : Range 73000 140000 (sqDist X 1 3)
  b8 : Range 196000 600000 (sqDist X 1 4)
  b9 : Range 73000 140000 (sqDist X 1 5)
  b10 : Range 73000 140000 (sqDist X 1 6)
  b11 : Range 196000 600000 (sqDist X 2 3)
  b12 : Range 73000 140000 (sqDist X 2 4)
  b13 : Range 73000 140000 (sqDist X 2 5)
  b14 : Range 73000 140000 (sqDist X 2 6)
  b15 : Range 73000 140000 (sqDist X 3 4)
  b16 : Range 73000 140000 (sqDist X 3 5)
  b17 : Range 73000 140000 (sqDist X 3 6)
  b18 : Range 73000 140000 (sqDist X 4 5)
  b19 : Range 73000 140000 (sqDist X 4 6)
  b20 : Range 73000 140000 (sqDist X 5 6)

set_option maxHeartbeats 15000000 in
theorem candidate {X : Config 7} (h : Minimizer X) (hm : mask X = 2380) :
    Region X := by
  have c : Context X (-1650538416801) := replay_context h (by
    simpa [upper] using minimizer_upper h)
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20⟩ := ranges X h hm
  change Range 73000 196000 _ at b0
  change Range 73000 196000 _ at b1
  change Range 196000 600000 _ at b2
  change Range 196000 600000 _ at b3
  change Range 73000 196000 _ at b4
  change Range 73000 196000 _ at b5
  change Range 196000 600000 _ at b6
  change Range 73000 196000 _ at b7
  change Range 196000 600000 _ at b8
  change Range 73000 196000 _ at b9
  change Range 73000 196000 _ at b10
  change Range 196000 600000 _ at b11
  change Range 73000 196000 _ at b12
  change Range 73000 196000 _ at b13
  change Range 73000 196000 _ at b14
  change Range 73000 196000 _ at b15
  change Range 73000 196000 _ at b16
  change Range 73000 196000 _ at b17
  change Range 73000 196000 _ at b18
  change Range 73000 196000 _ at b19
  change Range 73000 196000 _ at b20
  have b0 := (cut 140000 b0).resolve_right fun t => outside0 c t b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20
  have b1 := (cut 140000 b1).resolve_right fun t => outside1 c b0 t b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20
  have b4 := (cut 140000 b4).resolve_right fun t => outside4 c b0 b1 b2 b3 t b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20
  have b5 := (cut 140000 b5).resolve_right fun t => outside5 c b0 b1 b2 b3 b4 t b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20
  have b7 := (cut 140000 b7).resolve_right fun t => outside7 c b0 b1 b2 b3 b4 b5 b6 t b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20
  have b9 := (cut 140000 b9).resolve_right fun t => outside9 c b0 b1 b2 b3 b4 b5 b6 b7 b8 t b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20
  have b10 := (cut 140000 b10).resolve_right fun t => outside10 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 t b11 b12 b13 b14 b15 b16 b17 b18 b19 b20
  have b12 := (cut 140000 b12).resolve_right fun t => outside12 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 t b13 b14 b15 b16 b17 b18 b19 b20
  have b13 := (cut 140000 b13).resolve_right fun t => outside13 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 t b14 b15 b16 b17 b18 b19 b20
  have b14 := (cut 140000 b14).resolve_right fun t => outside14 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 t b15 b16 b17 b18 b19 b20
  have b15 := (cut 140000 b15).resolve_right fun t => outside15 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 t b16 b17 b18 b19 b20
  have b16 := (cut 140000 b16).resolve_right fun t => outside16 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 t b17 b18 b19 b20
  have b17 := (cut 140000 b17).resolve_right fun t => outside17 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 t b18 b19 b20
  have b18 := (cut 140000 b18).resolve_right fun t => outside18 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 t b19 b20
  have b19 := (cut 140000 b19).resolve_right fun t => outside19 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 t b20
  have b20 := (cut 140000 b20).resolve_right fun t => outside20 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 t
  exact ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20⟩

set_option maxHeartbeats 16000000 in
theorem classify {X : Config 7} (h : Minimizer X) :
    ∃ σ : Perm, Minimizer (X ∘ σ) ∧ Region (X ∘ σ) := by
  obtain ⟨σ,hy,hm⟩ := select X h
  refine ⟨σ,hy,?_⟩
  have c : Context (X ∘ σ) (-1650538416801) := replay_context hy (by
    simpa [upper] using minimizer_upper hy)
  simp only [masks,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h0|h1|h3|h67|h68|h69|h76|h198|h202|h216|h2248|h2264|h2320|h2321|h2352|h2380|h2388|h2416|h2840|h2856|h39456
  · obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20⟩ := ranges _ hy h0
    exact False.elim (leaf0 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20)
  · obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20⟩ := ranges _ hy h1
    exact False.elim (exclude1 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20)
  · obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20⟩ := ranges _ hy h3
    exact False.elim (exclude3 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20)
  · obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20⟩ := ranges _ hy h67
    exact False.elim (exclude67 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20)
  · obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20⟩ := ranges _ hy h68
    exact False.elim (exclude68 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20)
  · obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20⟩ := ranges _ hy h69
    exact False.elim (exclude69 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20)
  · obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20⟩ := ranges _ hy h76
    exact False.elim (exclude76 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20)
  · obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20⟩ := ranges _ hy h198
    exact False.elim (exclude198 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20)
  · obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20⟩ := ranges _ hy h202
    exact False.elim (exclude202 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20)
  · obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20⟩ := ranges _ hy h216
    exact False.elim (exclude216 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20)
  · obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20⟩ := ranges _ hy h2248
    exact False.elim (exclude2248 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20)
  · obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20⟩ := ranges _ hy h2264
    exact False.elim (exclude2264 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20)
  · obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20⟩ := ranges _ hy h2320
    exact False.elim (exclude2320 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20)
  · obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20⟩ := ranges _ hy h2321
    exact False.elim (exclude2321 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20)
  · obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20⟩ := ranges _ hy h2352
    exact False.elim (exclude2352 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20)
  · exact candidate hy h2380
  · obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20⟩ := ranges _ hy h2388
    exact False.elim (exclude2388 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20)
  · obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20⟩ := ranges _ hy h2416
    exact False.elim (exclude2416 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20)
  · obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20⟩ := ranges _ hy h2840
    exact False.elim (exclude2840 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20)
  · obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20⟩ := ranges _ hy h2856
    exact False.elim (exclude2856 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20)
  · obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20⟩ := ranges _ hy h39456
    exact False.elim (exclude39456 c b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20)

theorem support_of_region {X : Config 7} (h : Minimizer X) (r : Region X) :
    -165053841681/10000000000 + LJ8RigidityUniqueness.distanceError X witness / 100 <
      ljEnergy X := by
  have c : Context X (-1650538416801) := replay_context h (by
    simpa [upper] using minimizer_upper h)
  exact pentagon_support c r.b0 r.b1 r.b2 r.b3 r.b4 r.b5 r.b6 r.b7 r.b8 r.b9 r.b10 r.b11 r.b12 r.b13 r.b14 r.b15 r.b16 r.b17 r.b18 r.b19 r.b20

theorem minimizer_lower {X : Config 7} (h : Minimizer X) :
    -165053841681/10000000000 ≤ ljEnergy X := by
  obtain ⟨σ,hy,r⟩ := classify h
  rw [← Pure3DLJ6.energy_perm X σ]
  have hn : 0 ≤ LJ8RigidityUniqueness.distanceError (X ∘ σ) witness :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hn, support_of_region hy r]

theorem lj3d_n7_global_minimizer_exists :
    ∃ X : Config 7, Minimizer X ∧ -165053841681/10000000000 ≤ ljEnergy X ∧
      ljEnergy X < -1650538416801/100000000000 := by
  obtain ⟨X,h,_⟩ := attainment
  exact ⟨X,h,minimizer_lower h,(h.2 witness lj3d_n7_witness.1).trans_lt lj3d_n7_witness.2.2⟩

/-- Unconditional seven-point input for the diameter and separation estimates. -/
theorem lj3d_n7_energy_lower_bound (X : Config 7) (hx : CollisionFree X) :
    -165053841681/10000000000 ≤ ljEnergy X := by
  obtain ⟨Y,h,hl,_⟩ := lj3d_n7_global_minimizer_exists
  exact hl.trans (h.2 X hx)

end
end Pure3DLJ7
