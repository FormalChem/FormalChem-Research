module

public import FormalChemResearch.RefinedBMV.Tail.Area
public import FormalChemResearch.RefinedBMV.Tail.Coverage

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton Radix

/-- An entire difference stencil dies when all its rates have already occurred. -/
def clip (f : Format) (xs ys : Axis) (x a d y b e : ℕ) (p : Packed) :=
  if spanTest (bits xs) x a d || spanTest (bits ys) y b e then atom f 0 0 0 else p

def short (f : Format) (xs ys : Axis) (z : Block) :=
  clip f xs ys z.x (z.h+z.b) (z.a+z.g) z.y z.k (z.b+z.g) (block f xs ys z)

def sumBlocks (f : Format) (xs ys : Axis) : List Block → Packed
  | [] => Radix.atom f 0 0 0
  | z::zs => plus (short f xs ys z) (sumBlocks f xs ys zs)

def shortWeight (f : Format) (xs ys : Axis) (t : Twist) (u : ℕ) :=
  times (power f (plus (Radix.atom f 51 0 0) (Radix.atom f 1 1 0)) t.n)
    (sumBlocks f xs ys ((table u).map (shift t)))

def sparse (f : Format) (xs ys : Axis) (p : Panel) : List Piece :=
  p.map fun z => ⟨z.s,z.v,z.w,collect f (shortWeight f xs ys z.t) z.l⟩

noncomputable section

theorem delta_zero (f : ℕ → ℝ) (d j : ℕ) (h : ∀ r ≤ d, f (j+r) = 0) : delta f d j = 0 := by
  induction d generalizing j with
  | zero => exact h 0 (by omega)
  | succ d ih =>
    rw [delta,ih (j+1) (by intro r hr; rw [Nat.add_assoc,Nat.add_comm 1 r]; exact h _ (by omega)),
      ih j (fun r hr => h r (by omega)),sub_zero]

theorem wing_zero (M : ℝ) (xs : Axis) (i x d j : ℕ)
    (h : fitsAxis (xs.take i) x d j = true) : wing M xs i x d j = 0 := by
  refine delta_zero _ _ _ fun r hr => ?_
  have he := of_decide_eq_true (List.all_eq_true.mp h r (List.mem_range.mpr (by omega)))
  unfold pivot
  apply List.prod_eq_zero
  rw [← List.map_take]
  exact List.mem_map.mpr ⟨_,List.mem_map_of_mem he,sub_self _⟩

theorem short_rep (f : Format) (M : ℝ) (xs ys : Axis) (i j : ℕ) (z : Block) :
    Represents f (short f (xs.take i) (ys.take j) z) M 0 (slice M xs ys i j z) := by
  unfold short clip
  split
  · rename_i h
    have hd : slice M xs ys i j z = 0 := by
      unfold slice
      rw [delta_zero _ _ _ ?_,mul_zero]
      intro r hr
      simp only [Bool.or_eq_true] at h
      rcases h with h|h
      · have e := span_sound h r z.a (by omega)
        rw [Nat.add_comm z.h z.b] at e
        rw [zero_add,wing_zero _ _ _ _ _ _ e,zero_mul]
      · rw [zero_add,wing_zero M ys j _ z.b _ (span_sound h r z.b (by omega)),mul_zero]
    simpa [hd] using atom_rep f M 0 0 0 0
  · exact block_rep f M xs ys i j z

theorem sumBlocks_rep (f : Format) (M : ℝ) (xs ys : Axis) (i j : ℕ) (zs : List Block) :
    Represents f (sumBlocks f (xs.take i) (ys.take j) zs) M 0 (weight M xs ys i j zs) := by
  induction zs with
  | nil => simpa [sumBlocks,weight] using atom_rep f M 0 0 0 0
  | cons z zs ih => exact (short_rep f M xs ys i j z).add ih

theorem shortWeight_rep (f : Format) (M : ℝ) (xs ys : Axis) (i j : ℕ) (t : Twist) (u : ℕ) :
    Represents f (shortWeight f (xs.take i) (ys.take j) t u) M 0 (adjusted M xs ys i j t u) := by
  refine Represents.mul (Represents.pow ?_ _) (sumBlocks_rep _ _ _ _ _ _ _)
  simpa using (atom_rep f M 0 51 0 0).add (atom_rep f M 0 1 1 0)

theorem sparse_encodes (f : Format) (M : ℝ) (xs ys : Axis) (i j : ℕ) (p : Panel) :
    Encodes f M (sparse f (xs.take i) (ys.take j) p) (sample p (adjusted M xs ys i j)) := by
  induction p with
  | nil => exact Encodes.nil
  | cons z p ih =>
    simp only [sparse,List.map_cons]
    convert Encodes.cons (z := ⟨z.s,z.v,z.w,collect f (shortWeight f (xs.take i) (ys.take j) z.t) z.l⟩)
      (collect_rep (fun u => shortWeight_rep f M xs ys i j z.t u) z.l) ih using 1 <;> rfl

theorem sparse_area {xs ys : Axis} {p : Panel} {qs : List Allocation} {b : Builder}
    (hb : ∀ f x y, b f x y = sparse f x y p)
    {f : Format} {plan : ℕ → ℕ → Cut} {r c m n : ℕ}
    (ok : testArea xs ys qs b f plan r c m n = true) : Area xs ys p qs r c (r+m) (c+n) := by
  intro i hi he j hj hj' M s v w hM hs hv hw
  have e := List.all_eq_true.mp (List.all_eq_true.mp ok (i-r)
    (List.mem_range.mpr (by omega))) (j-c) (List.mem_range.mpr (by omega))
  simp only [Nat.add_sub_of_le hi,Nat.add_sub_of_le hj,hb,inspect,Bool.or_eq_true] at e
  have h := (sparse_encodes f M xs ys i j p).append (accounts_encodes f M i j qs)
  apply sub_nonneg.mp
  rcases e with e|e
  · exact direct h hM e hs hv hw
  · exact box_sound h hM e hs hv hw

end
end FormalChemResearch.RefinedBMV.Sweep
