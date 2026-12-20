import BoxAxisCache

namespace RefinedBMV.AllNCubic.Interior

/-- Index the two small sets of axis labels once, retaining the integer weight
and epsilon power of every term of the physical factor. -/
structure BoxAxisIndex where
  beta : ℕ
  q : ℕ
  eps : ℕ
  weight : ℤ
  deriving Inhabited, DecidableEq

def BoxAxisIndex.decode (a : BoxAxisIndex) (bs qs : ℕ → BoxQLabel) : BoxAtom :=
  let b := bs a.beta
  let q := qs a.q
  ⟨b.thirds,q.thirds,b.step,q.step,b.degree,q.degree,a.eps,a.weight⟩

def boxIndexPack (indices : List BoxAxisIndex) (b : ℤ) (beta q : ℕ → ℤ) :=
  boxGroupedSum indices BoxAxisIndex.q (fun a => a.weight*b^a.eps*beta a.beta) q

def boxIndexMass (indices : List BoxAxisIndex) (beta q : ℕ → ℤ) :=
  boxGroupedSum indices BoxAxisIndex.q (fun a => |a.weight| * beta a.beta) q

theorem box_index_pack_eq (s : List BoxAtom) (indices : List BoxAxisIndex) (bs qs : ℕ → BoxQLabel)
    (hs : indices.map (fun a => a.decode bs qs) = s) (b : ℤ) (stride kb lb k d : ℕ)
    (beta q : ℕ → ℤ)
    (hb : ∀ a ∈ indices, beta a.beta = (bs a.beta).jet kb k d b)
    (hq : ∀ a ∈ indices, q a.q = (qs a.q).qJet lb d stride b) :
    boxIndexPack indices b beta q = boxEvalRaw s b stride kb lb k d := by
  rw [←hs,boxIndexPack,box_grouped_sum_eq,boxEvalRaw,List.map_map]
  exact congrArg List.sum (List.map_congr_left fun a ha => by rw [hb a ha,hq a ha]; rfl)

theorem box_index_mass_eq (s : List BoxAtom) (indices : List BoxAxisIndex) (bs qs : ℕ → BoxQLabel)
    (hs : indices.map (fun a => a.decode bs qs) = s) (kb lb k d : ℕ)
    (beta q : ℕ → ℤ)
    (hb : ∀ a ∈ indices, beta a.beta = (bs a.beta).mass kb k d)
    (hq : ∀ a ∈ indices, q a.q = (qs a.q).qMass lb d) :
    boxIndexMass indices beta q = boxBoundRaw s kb lb k d := by
  rw [←hs,boxIndexMass,box_grouped_sum_eq,boxBoundRaw,List.map_map]
  exact congrArg List.sum (List.map_congr_left fun a ha => by rw [hb a ha,hq a ha]; rfl)

structure BoxBetaCache (kb d : ℕ) (b : ℤ) where
  label : BoxQLabel
  packed : Array ℤ
  masses : Array ℤ
  correct : ∀ i : Fin (kb+1), label.jet kb i.val d b = packed[i.val]?.getD 0 ∧
    label.mass kb i.val d = masses[i.val]?.getD 0

structure BoxQCache (lb d stride : ℕ) (b : ℤ) where
  label : BoxQLabel
  packed : ℤ
  mass : ℤ
  correct : label.qJet lb d stride b = packed ∧ label.qMass lb d = mass

structure BoxSourceCache (s : List BoxAtom) (kb lb d stride : ℕ) (b : ℤ) where
  indices : List BoxAxisIndex
  beta : ℕ → BoxBetaCache kb d b
  q : ℕ → BoxQCache lb d stride b
  decodes : indices.map (fun a => a.decode (fun i => (beta i).label) (fun j => (q j).label)) = s

def BoxSourceCache.packed {s kb lb d stride b} (D : BoxSourceCache s kb lb d stride b) (k : ℕ) :=
  boxIndexPack D.indices b (fun i => (D.beta i).packed[k]?.getD 0) (fun i => (D.q i).packed)

def BoxSourceCache.mass {s kb lb d stride b} (D : BoxSourceCache s kb lb d stride b) (k : ℕ) :=
  boxIndexMass D.indices (fun i => (D.beta i).masses[k]?.getD 0) (fun i => (D.q i).mass)

theorem box_index_cache_pack {s kb lb d stride b} (D : BoxSourceCache s kb lb d stride b)
    (k : Fin (kb+1)) : D.packed k.val = boxEvalRaw s b stride kb lb k.val d :=
  box_index_pack_eq _ _ _ _ D.decodes _ _ _ _ _ _ _ _
    (fun a _ => ((D.beta a.beta).correct k).1.symm) (fun a _ => (D.q a.q).correct.1.symm)

theorem box_index_cache_mass {s kb lb d stride b} (D : BoxSourceCache s kb lb d stride b)
    (k : Fin (kb+1)) : D.mass k.val = boxBoundRaw s kb lb k.val d :=
  box_index_mass_eq _ _ _ _ D.decodes _ _ _ _ _ _
    (fun a _ => ((D.beta a.beta).correct k).2.symm) (fun a _ => (D.q a.q).correct.2.symm)


def BoxAxisIndex.majorSigned (a : BoxAxisIndex) : BoxAxisIndex :=
  {a with weight := |a.weight| * (-1)^a.eps}

def BoxSourceCache.major {s kb lb d stride b} (D : BoxSourceCache s kb lb d stride b) :
    BoxSourceCache (s.map BoxAtom.majorSigned) kb lb d stride b where
  indices := D.indices.map BoxAxisIndex.majorSigned
  beta := D.beta
  q := D.q
  decodes := by
    have h := congrArg (List.map BoxAtom.majorSigned) D.decodes
    simpa only [List.map_map,Function.comp_def,BoxAxisIndex.decode,BoxAxisIndex.majorSigned,BoxAtom.majorSigned] using h

theorem box_cache_layout_packed (c : BoxSeedLayout) (s : List BoxAtom)
    (D : BoxSourceCache s c.betaCap c.qCap c.degree c.sourceStride c.sourceBase)
    (k : Fin (c.betaCap+1)) : c.groupPacked s k.val = D.packed k.val :=
  (box_grouped_raw_eval c s k.val).trans (box_index_cache_pack D k).symm

theorem box_cache_layout_mass (c : BoxSeedLayout) (s : List BoxAtom)
    (D : BoxSourceCache s c.betaCap c.qCap c.degree c.sourceStride c.sourceBase)
    (k : Fin (c.betaCap+1)) : c.groupMass s k.val = D.mass k.val :=
  (box_grouped_raw_mass c s k.val).trans (box_index_cache_mass D k).symm


end RefinedBMV.AllNCubic.Interior
