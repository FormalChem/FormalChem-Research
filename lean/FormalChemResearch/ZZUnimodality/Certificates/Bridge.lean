module

public import FormalChemResearch.ZZUnimodality.Certificates.Closure
public import FormalChemResearch.ZZUnimodality.Analysis.Propagation
public import FormalChemResearch.ZZUnimodality.Analysis.LVZ

@[expose] public section
noncomputable section
namespace FormalChemResearch.ZZ.Certificate
open Enclosure

variable {p : Panel}

def liftState (v : State) : Sample := ⟨boundsOf v.box,v.occupancy,v.excess⟩

theorem lift_bounds {v : State} (h : State.inPanel p v) : member (sheetOf p) (liftState v) := by
  obtain ⟨hv,l,r,a,b⟩ := h
  refine ⟨List.mem_map_of_mem (f := boundsOf) hv,?_⟩
  simp only [liftState,boundsOf,scaled,Int.cast_natCast]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem floor_sum (cs : List State) : fullFloor (cs.map liftState) = fullSum cs := by
  simp [fullSum,fullFloor,List.map_map,Function.comp_def,liftState,boundsOf,scaled]

theorem node_sum (cs : List State) : ((cs.map liftState).map (fun v => v.row.nodes)).sum =
    ((cs.map (fun v => v.box.nodes)).sum : ℤ) := by
  simp [List.map_map,Function.comp_def,liftState,boundsOf]

theorem lift_next {cs : List State} {k : ℕ} {a u : ℝ}
    (h : Next (sheetOf p) (cs.map liftState) k a u) :
    Output p k cs a (1-(cs.map State.excess).sum) u := by
  obtain ⟨b,⟨hb,lb,ub,lx,ux⟩,hn,hf,he,hc⟩ := h
  obtain ⟨b,hrow,rfl⟩ := List.mem_map.mp hb
  have hd : delta (cs.map liftState) = 1-(cs.map State.excess).sum := by
    simp [delta,List.map_map,Function.comp_def,liftState]
  rw [node_sum] at hn
  simp only [sheetOf,boundsOf,scaled,Int.cast_natCast,hd,floor_sum] at hn hf he hc lb ub lx ux
  refine ⟨b,⟨hrow,by linarith,by linarith,by linarith,by linarith⟩,?_,?_,he,?_⟩
  · apply Int.ofNat_injective
    simpa [Int.ofNat_eq_natCast,List.map_map,Function.comp_def] using hn
  · cases h : b.merged <;> cases h' : (p.tail && decide (0 < k)) <;> simp_all only
      [Bool.false_eq_true, ↓reduceIte, one_ne_zero, zero_ne_one]
  · split
    next ht =>
      rw [ite_eq_left ht] at hc
      rcases hc with h | ⟨xs,z,ys,hz,h⟩
      · exact Or.inl h
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (show z ∈ cs.map liftState by rw [hz]; simp)
      have f : fullSum cs = fullFloor (xs++ys) + (s.box.full:ℝ)/100000 := by
        rw [← floor_sum,hz]
        simp [fullFloor,liftState,boundsOf,scaled]
        ring
      refine Or.inr ⟨s,hs,?_⟩
      have hcost : cliqueCost 2 = 2/5 := by norm_num [cliqueCost]
      simp only [liftState,boundsOf,Int.cast_natCast,hcost,price] at h ⊢
      rw [f,add_sub_cancel_right]
      cases hflag : s.box.merged <;> simp [hflag] at h ⊢ <;> exact h
    next ht =>
      rw [ite_eq_right ht] at hc
      simpa only [varianceReserve,exposedFloor,List.map_map,Function.comp_def,liftState,
        boundsOf,scaled,Int.cast_natCast] using hc

theorem from_signed (h : Closed (sheetOf p)) : ∀ s, SlabClosed p s := by
  apply (assemble p).mpr
  intro L hL t ht cs len mem
  have lo : scaled (sheetOf p).lo ≤ t := by
    simp only [scaled,sheetOf,Int.cast_natCast]; linarith [ht.1]
  have hi : t ≤ scaled (sheetOf p).hi := by
    simp only [scaled,sheetOf,Int.cast_natCast]; linarith [ht.2]
  have all : ∀ v ∈ cs.map liftState, member (sheetOf p) v := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
    exact lift_bounds (mem _ hz)
  have step := h t lo hi _ (by simpa using len : (cs.map liftState).length ≤ 2)
    all ⟨L,by omega⟩
  simp only [angularPart,odds,List.map_map,Function.comp_def,liftState,straightPart] at step ⊢
  intro u l r eq
  apply lift_next
  exact step u l (by split; exact r; exact (eq (by omega)).le)

theorem sheet_positive {s : Sheet} (hs : s ∈ sheets) :
    ∀ row ∈ s.cells, 0 < row.fLo := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
  intro r hr
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
  change 0 < (b.full:ℤ)
  exact_mod_cast floors hp hb

theorem sheet_at {t : ℝ} (h : AtActivity p t) :
    scaled (sheetOf p).lo ≤ t ∧ t ≤ scaled (sheetOf p).hi := by
  simp only [scaled,sheetOf,Int.cast_natCast]
  constructor <;> linarith [h.1,h.2]

theorem sheet_band {t A : ℝ} (h : Tilt.inBand t A) :
    ∃ s ∈ sheets, s.tail = false ∧ scaled s.lo ≤ t ∧ t ≤ scaled s.hi ∧ scaled s.a ≤ A := by
  have aux {i l r a b : ℕ} (hb : (i,l,r,a,b) ∈ bands) (bp : 0 < b)
      (hl : l ≤ 100000*t) (hu : 100000*t ≤ r) (ha : (a:ℝ)/b = A) :
      ∃ s ∈ sheets, s.tail = false ∧ scaled s.lo ≤ t ∧ t ≤ scaled s.hi ∧ scaled s.a ≤ A := by
    obtain ⟨p,hp,hf,ht,hc⟩ := coverage hb hl hu
    have mem : p ∈ panels := List.mem_append_left _ hp
    refine ⟨sheetOf p,List.mem_map_of_mem mem,hf,(sheet_at ht).1,(sheet_at ht).2,?_⟩
    rw [← ha,scaled,div_le_div_iff₀ (by norm_num) (by positivity)]
    simp only [sheetOf,Int.cast_natCast]
    exact_mod_cast hc
  rcases h with h|h|h|h|h|h|h <;> obtain ⟨hl,hu,rfl⟩ := h
  · apply aux (i := 0) (l := 100000) (r := 180000) (a := 18) (b := 25) (by decide) (by decide) <;> norm_num <;> linarith
  · apply aux (i := 1) (l := 180000) (r := 200000) (a := 3) (b := 5) (by decide) (by decide) <;> norm_num <;> linarith
  · apply aux (i := 2) (l := 200000) (r := 215000) (a := 13) (b := 25) (by decide) (by decide) <;> norm_num <;> linarith
  · apply aux (i := 3) (l := 215000) (r := 230000) (a := 23) (b := 50) (by decide) (by decide) <;> norm_num <;> linarith
  · apply aux (i := 4) (l := 230000) (r := 245000) (a := 12) (b := 25) (by decide) (by decide) <;> norm_num <;> linarith
  · apply aux (i := 5) (l := 245000) (r := 260000) (a := 7) (b := 16) (by decide) (by decide) <;> norm_num <;> linarith
  · apply aux (i := 6) (l := 260000) (r := 333334) (a := 3) (b := 7) (by decide) (by decide) <;> norm_num <;> linarith

theorem complete_of_closed (h : ∀ s ∈ sheets, Closed s) : Analysis.Complete := by
  have mem : panel17 ∈ panels := List.mem_append_right _ List.mem_cons_self
  exact ⟨fun s hs => ⟨h s hs,sheet_positive hs⟩,fun h => sheet_band h,
    sheetOf panel17,List.mem_map_of_mem mem,tail_point.1,sheet_at tail_point.2⟩

end FormalChemResearch.ZZ.Certificate

namespace FormalChemResearch.ZZ
open Blocks Analysis

theorem catacondensed_right_half_antitone {H : System} (tree : Catacondensed H)
    (i : ℕ) (hi : (zzPoly H).natDegree ≤ 2*i+1) :
    (zzPoly H).coeff (i+1) ≤ (zzPoly H).coeff i := by
  obtain ⟨s,_,he⟩ := catacondensed_shape_identity tree
  exact shifted_right_half _ he hi

theorem unimodal_of_two_interfaces (cert : Complete) (lvz : LVZGeneralTheorem56) {H : System} (tree : Catacondensed H) :
    Unimodal (zzPoly H) := by
  classical
  obtain ⟨s,_,he⟩ := catacondensed_shape_identity tree
  rw [he]
  have hv : BandBounds (allSets s) := certified_variance cert s
  have hp := certified_tail_price cert s
  rw [total_graph] at hv hp
  exact shift_unimodal_of_variance_and_price s.graph darroch_list lvz hv hp

theorem unimodal_of_enclosure (cert : Complete) {H : System} (tree : Catacondensed H) :
    Unimodal (zzPoly H) :=
  unimodal_of_two_interfaces cert lvzGeneralTheorem56_holds tree

end FormalChemResearch.ZZ
