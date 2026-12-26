module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Mask
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Check

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel Pure3DSubclusters Finset MorseAnd2DLJ.Seven
namespace Pure3DLJ7
noncomputable section
set_option maxRecDepth 32768

/-- The first two incident counts suffice in the canonical ordering. -/
def eligible (m : ℕ) : Bool :=
  decide ((bit m 0).toNat + (bit m 1).toNat + (bit m 2).toNat + (bit m 3).toNat + (bit m 4).toNat + (bit m 5).toNat + (bit m 6).toNat + (bit m 7).toNat + (bit m 8).toNat + (bit m 9).toNat + (bit m 10).toNat + (bit m 11).toNat + (bit m 12).toNat + (bit m 13).toNat + (bit m 14).toNat + (bit m 15).toNat + (bit m 16).toNat + (bit m 17).toNat + (bit m 18).toNat + (bit m 19).toNat + (bit m 20).toNat ≤ 5 ∧
    (bit m 0).toNat + (bit m 1).toNat + (bit m 2).toNat + (bit m 3).toNat + (bit m 4).toNat + (bit m 5).toNat ≤ 2 ∧
    (bit m 0).toNat + (bit m 6).toNat + (bit m 7).toNat + (bit m 8).toNat + (bit m 9).toNat + (bit m 10).toNat ≤ 2)

def masks : List ℕ := [0, 1, 3, 67, 68, 69, 76, 198, 202, 216, 2248, 2264, 2320, 2321, 2352, 2380, 2388, 2416, 2840, 2856, 39456]

set_option maxHeartbeats 30000000 in
theorem filtered : representatives.filter eligible = masks := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem select (X : Config 7) (h : Minimizer X) :
    ∃ σ : Perm, Minimizer (X ∘ σ) ∧ mask (X ∘ σ) ∈ masks := by
  obtain ⟨σ,_,hm⟩ := Finset.exists_min_image univ
    (fun σ : Perm => mask (X ∘ σ)) univ_nonempty
  let Y := X ∘ σ
  have hy : Minimizer Y :=
    ⟨fun _ _ ne => h.1 _ _ (σ.injective.ne ne),fun Z hz =>
      (Pure3DLJ6.energy_perm X σ).trans_le (h.2 Z hz)⟩
  have e : ljEnergy Y ≤ upper := (hy.2 witness lj3d_n7_witness.1).trans lj3d_n7_witness.2.2.le
  rw [← filtered]
  refine ⟨σ,hy,List.mem_filter.mpr ⟨canonical Y e (fun τ => hm (τ.trans σ) (mem_univ _)),?_⟩⟩
  change eligible (mask Y) = true
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20⟩ := readMask Y rfl
  unfold eligible
  rw [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20]
  have b := budget Y e
  have d := degree Y hy.1 e 0
  have f := degree Y hy.1 e 1
  norm_num [star,pairs7,add_assoc] at b d f
  exact decide_eq_true (by simp only [add_assoc]; exact ⟨b,d,f⟩)

namespace Replay

def lo (m k : ℕ) : ℤ := if bit m k then 196000 else 73000
def hi (m k : ℕ) : ℤ := if bit m k then 600000 else 196000

theorem ranges (X : Config 7) (h : Minimizer X) {m : ℕ} (hm : mask X = m) :
    Range (lo m 0) (hi m 0) (sqDist X 0 1) ∧
    Range (lo m 1) (hi m 1) (sqDist X 0 2) ∧
    Range (lo m 2) (hi m 2) (sqDist X 0 3) ∧
    Range (lo m 3) (hi m 3) (sqDist X 0 4) ∧
    Range (lo m 4) (hi m 4) (sqDist X 0 5) ∧
    Range (lo m 5) (hi m 5) (sqDist X 0 6) ∧
    Range (lo m 6) (hi m 6) (sqDist X 1 2) ∧
    Range (lo m 7) (hi m 7) (sqDist X 1 3) ∧
    Range (lo m 8) (hi m 8) (sqDist X 1 4) ∧
    Range (lo m 9) (hi m 9) (sqDist X 1 5) ∧
    Range (lo m 10) (hi m 10) (sqDist X 1 6) ∧
    Range (lo m 11) (hi m 11) (sqDist X 2 3) ∧
    Range (lo m 12) (hi m 12) (sqDist X 2 4) ∧
    Range (lo m 13) (hi m 13) (sqDist X 2 5) ∧
    Range (lo m 14) (hi m 14) (sqDist X 2 6) ∧
    Range (lo m 15) (hi m 15) (sqDist X 3 4) ∧
    Range (lo m 16) (hi m 16) (sqDist X 3 5) ∧
    Range (lo m 17) (hi m 17) (sqDist X 3 6) ∧
    Range (lo m 18) (hi m 18) (sqDist X 4 5) ∧
    Range (lo m 19) (hi m 19) (sqDist X 4 6) ∧
    Range (lo m 20) (hi m 20) (sqDist X 5 6) := by
  have hu := sublevel_bounds X h.1 ((h.2 witness lj3d_n7_witness.1).trans lj3d_n7_witness.2.2.le)
  have aux (k : ℕ) (i j : Fin 7) (ne : i ≠ j) (hb : bit m k = edge X i j) :
      Range (lo m k) (hi m k) (sqDist X i j) := by
    obtain ⟨hl,hh⟩ := hu i j ne
    unfold lo hi Range
    rw [hb,edge]
    by_cases ht : 49/25 ≤ sqDist X i j <;> simp [ht] <;> constructor <;> linarith
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20⟩ := readMask X hm
  exact ⟨aux 0 0 1 (by decide) e0,
    aux 1 0 2 (by decide) e1,
    aux 2 0 3 (by decide) e2,
    aux 3 0 4 (by decide) e3,
    aux 4 0 5 (by decide) e4,
    aux 5 0 6 (by decide) e5,
    aux 6 1 2 (by decide) e6,
    aux 7 1 3 (by decide) e7,
    aux 8 1 4 (by decide) e8,
    aux 9 1 5 (by decide) e9,
    aux 10 1 6 (by decide) e10,
    aux 11 2 3 (by decide) e11,
    aux 12 2 4 (by decide) e12,
    aux 13 2 5 (by decide) e13,
    aux 14 2 6 (by decide) e14,
    aux 15 3 4 (by decide) e15,
    aux 16 3 5 (by decide) e16,
    aux 17 3 6 (by decide) e17,
    aux 18 4 5 (by decide) e18,
    aux 19 4 6 (by decide) e19,
    aux 20 5 6 (by decide) e20⟩

end Replay
end
end Pure3DLJ7
