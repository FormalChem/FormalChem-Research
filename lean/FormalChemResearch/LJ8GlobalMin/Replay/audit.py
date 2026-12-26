"""Check both theorem types, the census and each dependency set in a separate module."""


def audit(root, modules, masks):
    source = '''import FormalChemResearch.LJ8GlobalMin.Replay.Unconditional
import Lean

open LJ8SoundnessKernel Pure3DLJ8
open GeneralRigidityUniqueness (GlobalMinimizer)
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

example : AllNonCandidate.nonCandidateMasks = (__MASKS__ : List ℕ) := rfl
example : ∀ m ∈ AllNonCandidate.nonCandidateMasks, ∀ X : Config 8, CollisionFree X →
    Stationary X → ljEnergy X ≤ U8 → AllNonCandidate.weakMask X = m → False :=
  AllNonCandidate.all___COUNT___non_candidate_excluded
example : ∃ Y : Config 8, CollisionFree Y ∧
    GlobalMinimizer (LJ2DSeparationAndWitness.ljEnergy 3 8) Y ∧
    (∀ X : Config 8, GlobalMinimizer (LJ2DSeparationAndWitness.ljEnergy 3 8) X ↔
      LJ8RigidityUniqueness.congruent X Y) ∧
    exactEnergyLower ≤ ljEnergy Y ∧ ljEnergy Y ≤ exactEnergyUpper :=
  Unconditional.lj8_global_optimality_and_uniqueness_unconditional

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let expected := ("__MODULES__".splitOn " ").map String.toName
  let modules := expected.foldl NameSet.insert NameSet.empty
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut project := NameSet.empty
  let mut runtime := NameSet.empty
  let mut found := 0
  let mut count := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if modules.contains m then
      found := found + 1
      for n in data.constNames do
        let some ci := env.find? n | throwError "missing declaration {n}"
        project := project.insert n
        if ci.isUnsafe || (Compiler.getImplementedBy? env n).isSome || isExtern env n then
          let ms := m.toString
          unless ms.startsWith "FormalChemResearch.LJ8GlobalMin.Unconditional." ||
              ms.startsWith "FormalChemResearch.Common." ||
              (ms.startsWith "FormalChemResearch.LJ8GlobalMin." &&
                !ms.startsWith "FormalChemResearch.LJ8GlobalMin.Replay.") do
            throwError "runtime declaration {n} in replay"
          runtime := runtime.insert n
          IO.println s!"upstream runtime declaration {n}"
        if let .axiomInfo _ := ci then throwError "unproved declaration {n}"
        for a in ← collectAxioms n do
          unless allowed.contains a do throwError "unexpected dependency {a} in {n}"
        count := count + 1
  unless found == expected.length do throwError "missing imports: {found}/{expected.length}"
  -- Check the project dependency graph, including the bodies in the imported
  -- research modules. Mathlib precedes this project and cannot depend on it.
  IO.println s!"Lean.collectAxioms modules={found} declarations={count}"
  for target in [``AllNonCandidate.all___COUNT___non_candidate_excluded,
                 ``Unconditional.lj8_global_optimality_and_uniqueness_unconditional,
                 ``Unconditional.lj8_global_optimality_and_uniqueness_v4_unconditional,
                 ``Unconditional.lj9_deletion_bound_v4_unconditional] do
    let mut pending := [target]
    let mut seen := NameSet.empty
    while !pending.isEmpty do
      let n := pending.head!
      pending := pending.tail!
      if seen.contains n then continue
      seen := seen.insert n
      if runtime.contains n then throwError "runtime dependency {n}"
      let some ci := env.find? n | throwError "missing dependency {n}"
      for dep in ci.getUsedConstantsAsSet do
        if project.contains dep && !seen.contains dep then pending := dep :: pending
    for m in (__MASKS__ : List ℕ) do
      let name := s!"AllNonCandidate.M{m}.tree{m}".toName
      let some (.thmInfo _) := env.find? name | throwError "missing tree {m}"
      unless seen.contains name do throwError "tree {m} absent from {target}"
      unless (← collectAxioms name).qsort Name.lt == allowed.qsort Name.lt do
        throwError "unexpected dependencies for tree {m}"
    let axs ← collectAxioms target
    unless axs.qsort Name.lt == allowed.qsort Name.lt do throwError "unexpected dependencies {axs}"
    IO.println s!"{target} trees={__MASKS_LEN__} runtime_dependencies=0 nonstandard=0 dependencies={seen.toArray.size} axioms={axs}"

#check AllNonCandidate.all___COUNT___non_candidate_excluded
#print axioms AllNonCandidate.all___COUNT___non_candidate_excluded
#check Unconditional.lj8_global_optimality_and_uniqueness_unconditional
#print axioms Unconditional.lj8_global_optimality_and_uniqueness_unconditional
#check Unconditional.lj8_global_optimality_and_uniqueness_v4_unconditional
#print axioms Unconditional.lj8_global_optimality_and_uniqueness_v4_unconditional
#check Unconditional.lj9_deletion_bound_v4_unconditional
#print axioms Unconditional.lj9_deletion_bound_v4_unconditional
'''
    source = source.replace('__MODULES__', ' '.join(sorted(modules)))
    source = source.replace('__COUNT__',str(len(masks))).replace('__MASKS_LEN__',str(len(masks))).replace('__MASKS__', str(masks))
    (root/'Audit.lean').write_text(source)
