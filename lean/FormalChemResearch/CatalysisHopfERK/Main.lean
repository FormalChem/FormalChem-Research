module

public import FormalChemResearch.CatalysisHopfERK.Companion
public import FormalChemResearch.CatalysisHopfERK.Coordinates
public import FormalChemResearch.CatalysisHopfERK.StableCount
public import FormalChemResearch.CatalysisHopfERK.CertFull1
public import FormalChemResearch.CatalysisHopfERK.CertFull2
public import FormalChemResearch.CatalysisHopfERK.CertFull3
public import FormalChemResearch.CatalysisHopfERK.CertFull4
public import FormalChemResearch.CatalysisHopfERK.CertFull5
public import FormalChemResearch.CatalysisHopfERK.CertKonZero1
public import FormalChemResearch.CatalysisHopfERK.CertKonZero2
public import FormalChemResearch.CatalysisHopfERK.CertKonZero3

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

namespace FullWitness

theorem spectrum_at {i : Fin 5} {u : ℝ} (hu : u ∈ Set.Ioo (lo i) (hi i)) (hp : poly u = 0) :
    Cert.Result (i.val % 2 == 1) (reducedJacMat erkFullNet rates (point u)) := by
  fin_cases i
  · obtain ⟨v,hv,pv,h⟩ := Root1.refined
    rw [unique_in_interval hu hp hv pv]
    exact h
  · obtain ⟨v,hv,pv,h⟩ := Root2.refined
    rw [unique_in_interval hu hp hv pv]
    exact h
  · obtain ⟨v,hv,pv,h⟩ := Root3.refined
    rw [unique_in_interval hu hp hv pv]
    exact h
  · obtain ⟨v,hv,pv,h⟩ := Root4.refined
    rw [unique_in_interval hu hp hv pv]
    exact h
  · obtain ⟨v,hv,pv,h⟩ := Root5.refined
    rw [unique_in_interval hu hp hv pv]
    exact h

end FullWitness

open FullWitness in
theorem full_saddle2_index_one {u : ℝ}
    (hu : u ∈ Set.Ioo (lo 1) (hi 1)) (hp : poly u = 0) :
    IndexOne ((reducedJacMat erkFullNet rates (point u)).map Complex.ofReal) :=
  spectrum_at hu hp

open FullWitness in
theorem full_saddle4_index_one {u : ℝ}
    (hu : u ∈ Set.Ioo (lo 3) (hi 3)) (hp : poly u = 0) :
    IndexOne ((reducedJacMat erkFullNet rates (point u)).map Complex.ofReal) :=
  spectrum_at hu hp

namespace KonZeroWitness

theorem spectrum_at {i : Fin 3} {u : ℝ} (hu : u ∈ Set.Ioo (lo i) (hi i)) (hp : poly u = 0) :
    Cert.Result (i.val % 2 == 1) (reducedJacMat erkKonZeroNet rates (point u)) := by
  fin_cases i
  · obtain ⟨v,hv,pv,h⟩ := Root1.refined
    rw [unique_in_interval hu hp hv pv]
    exact h
  · obtain ⟨v,hv,pv,h⟩ := Root2.refined
    rw [unique_in_interval hu hp hv pv]
    exact h
  · obtain ⟨v,hv,pv,h⟩ := Root3.refined
    rw [unique_in_interval hu hp hv pv]
    exact h

end KonZeroWitness

open KonZeroWitness in
theorem konZero_saddle2_index_one {u : ℝ}
    (hu : u ∈ Set.Ioo (lo 1) (hi 1)) (hp : poly u = 0) :
    IndexOne ((reducedJacMat erkKonZeroNet rates (point u)).map Complex.ofReal) :=
  spectrum_at hu hp

open FullWitness in
theorem erkFull_disproves_conjecture_5_10 :
    ∃ (k : Rates (Fin 18)) (c : State) (x : Fin 5 → State),
      k = rates ∧ PosRates k ∧ IsPos c ∧ totals c = (107/25,37/10,1) ∧
      Function.Injective x ∧
      (∀ i, erkFullNet.PosCompatClass c (x i) ∧ erkFullNet.IsPosEquilibrium k (x i)) ∧
      IsHurwitzStable erkFullNet k (x 0) ∧ IsHurwitzStable erkFullNet k (x 2) ∧
      IsHurwitzStable erkFullNet k (x 4) := by
  choose u hu hp using isolated
  have facts := fun i => physical (hu i) (hp i)
  obtain ⟨inj,all⟩ := family u hu hp
  refine ⟨rates, point (u 0), point ∘ u, rfl, rates_pos, (facts 0).1.1, (facts 0).2.1, inj,
    fun i => (all _).mpr ⟨i,rfl⟩, ?_, ?_, ?_⟩
  · exact ⟨(facts 0).1,spectrum_at (hu 0) (hp 0)⟩
  · exact ⟨(facts 2).1,spectrum_at (hu 2) (hp 2)⟩
  · exact ⟨(facts 4).1,spectrum_at (hu 4) (hp 4)⟩

open KonZeroWitness in
theorem erkKonZero_attains_three_posEquilibria_two_stable :
    ∃ (k : Rates (Fin 17)) (c : State) (x : Fin 3 → State),
      k = rates ∧ PosRates k ∧ IsPos c ∧ totals c = (5,7/5,1) ∧ Function.Injective x ∧
      (∀ y, erkKonZeroNet.PosCompatClass c y ∧ erkKonZeroNet.IsPosEquilibrium k y ↔ ∃ i, y = x i) ∧
      (∀ y, erkKonZeroNet.PosCompatClass c y ∧ IsHurwitzStable erkKonZeroNet k y ↔
        y = x 0 ∨ y = x 2) := by
  choose u hu hp using isolated
  have facts := fun i => physical (hu i) (hp i)
  obtain ⟨inj,all⟩ := family u hu hp
  refine ⟨rates,point (u 0),point ∘ u,rfl,rates_pos,(facts 0).1.1,(facts 0).2.1,inj,all,?_⟩
  intro y
  constructor
  · rintro ⟨hc,he,hs⟩
    obtain ⟨i,rfl⟩ := (all y).mp ⟨hc,he⟩
    fin_cases i
    · exact .inl rfl
    · exact False.elim ((konZero_saddle2_index_one (hu 1) (hp 1)).not_left hs)
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨((all _).mpr ⟨0,rfl⟩).1,(facts 0).1,spectrum_at (hu 0) (hp 0)⟩
    · exact ⟨((all _).mpr ⟨2,rfl⟩).1,(facts 2).1,spectrum_at (hu 2) (hp 2)⟩

open FullWitness in
theorem full_exact :
    ∃ (c : State) (x : Fin 5 → State), IsPos c ∧ totals c = (107/25,37/10,1) ∧
      Function.Injective x ∧
      (∀ y, erkFullNet.PosCompatClass c y ∧ erkFullNet.IsPosEquilibrium rates y ↔
        ∃ i, y = x i) ∧
      (∀ y, erkFullNet.PosCompatClass c y ∧ IsHurwitzStable erkFullNet rates y ↔
        y = x 0 ∨ y = x 2 ∨ y = x 4) := by
  choose u hu hp using isolated
  have facts := fun i => physical (hu i) (hp i)
  obtain ⟨inj,all⟩ := family u hu hp
  refine ⟨point (u 0), point ∘ u, (facts 0).1.1, (facts 0).2.1,inj,all,?_⟩
  intro y
  constructor
  · rintro ⟨hc,he,hs⟩
    obtain ⟨i,rfl⟩ := (all y).mp ⟨hc,he⟩
    fin_cases i
    · exact .inl rfl
    · exact False.elim ((full_saddle2_index_one (hu 1) (hp 1)).not_left hs)
    · exact .inr (.inl rfl)
    · exact False.elim ((full_saddle4_index_one (hu 3) (hp 3)).not_left hs)
    · exact .inr (.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨((all _).mpr ⟨0,rfl⟩).1,(facts 0).1,spectrum_at (hu 0) (hp 0)⟩
    · exact ⟨((all _).mpr ⟨2,rfl⟩).1,(facts 2).1,spectrum_at (hu 2) (hp 2)⟩
    · exact ⟨((all _).mpr ⟨4,rfl⟩).1,(facts 4).1,spectrum_at (hu 4) (hp 4)⟩

end CatalysisHopfERK.ERK
