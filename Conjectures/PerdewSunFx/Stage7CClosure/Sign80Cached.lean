import Stage7CClosure.Sign80Basis

namespace Stage7C.Sign80.Lobatto
open Phase
set_option maxHeartbeats 160000000
set_option maxRecDepth 32768

def data : Nat → Table BasisRow
  | 2 => basis80% 2
  | 4 => basis80% 4
  | 6 => basis80% 6
  | 8 => basis80% 8
  | 10 => basis80% 10
  | 12 => basis80% 12
  | 14 => basis80% 14
  | _ => basis80% 16

def cached (m i : Nat) :=
  let b := (data m) i
  b.angle.lo == (unitNode m i).lo && b.angle.hi == (unitNode m i).hi &&
    each (fun k => b.weights k == basis m i k) (m+1)

theorem data_ok : orders.all (fun m => each (cached m) (m+1)) = true := by decide +kernel

def angle (m i : Nat) :=
  if i ≤ m then ((data m) i).angle else unitNode m i

def weight (m i k : Nat) :=
  if i ≤ m ∧ k ≤ m then ((data m) i).weights k else basis m i k

def fastU (p : Tile) (j : Nat) :=
  let a := rat p.data.lo (2^17)
  let b := rat p.data.cell.hi (2^17)
  a.add (mul (b.sub a) (angle p.n j))

def fastNet (m : Nat) (p : Tile) (i j : Nat) :=
  let b := weight m i
  let row := fun l =>
    (total (fun k => Phase.control p.data.panel k l * (b k).1) (m+1),
     total (fun k => Phase.control p.data.panel k l * (b k).2) (m+1))
  let s := weight p.n j
  let lo := total (fun l => (row l).1 * (s l).1) (p.n+1)
  let hi := total (fun l => (row l).2 * (s l).2) (p.n+1)
  Signed.Range.mk (lo/2^176 : Nat) ((hi+2^176-1)/2^176 : Nat)

def fastNode (w : Packed.Row) (m i : Nat) (p : Tile) (j : Nat) :=
  let u := fastU p j
  let z := (Packed.smooth w (narrow u)).sub (narrow (Packed.fee w.t p.data.panel.prices u))
  let diff := z.add (narrow (fastNet m p i j))
  Packed.smallArg (narrow u) && Nat.ble diff.radius p.tolerance

def fastBatch (w : Packed.Row) (m i : Nat) (ps : List Tile) :=
  ps.all fun p => decide (p.n ∈ orders) && each (fastNode w m i p) (p.n+1)

theorem fast_append {w : Packed.Row} {m i : Nat} {xs ys : List Tile}
    (h : fastBatch w m i xs = true) (g : fastBatch w m i ys = true) :
    fastBatch w m i (xs ++ ys) = true := by
  rw [fastBatch,List.all_append]; exact Bool.and_eq_true_iff.mpr ⟨h,g⟩

end Stage7C.Sign80.Lobatto

namespace Stage7C.Sign80.Lobatto
open Phase

private theorem lookup {n i : Nat} {f : Nat → Bool} (h : each f n = true) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : i = n
    · rw [he]; exact b
    · exact ih a (by omega)

theorem angle_eq {m : Nat} (hm : m ∈ orders) : angle m = unitNode m := by
  funext i
  unfold angle
  split
  · rename_i hi
    have e := lookup (List.all_eq_true.mp data_ok m hm) (Nat.lt_succ_of_le hi)
    simp only [cached,Bool.and_eq_true,beq_iff_eq] at e
    have h {a b : Box} (hl : a.lo = b.lo) (hr : a.hi = b.hi) : a = b := by
      cases a; cases b; simp_all only
    exact h e.1.1 e.1.2
  · rfl

theorem weight_eq {m : Nat} (hm : m ∈ orders) : weight m = basis m := by
  funext i k
  unfold weight
  split
  · rename_i h
    have e := lookup (List.all_eq_true.mp data_ok m hm) (Nat.lt_succ_of_le h.1)
    exact beq_iff_eq.mp (lookup (Bool.and_eq_true_iff.mp e).2 (Nat.lt_succ_of_le h.2))
  · rfl

theorem batch_of_fast {w : Packed.Row} {m i : Nat} {xs : List Tile}
    (hm : m ∈ orders) (h : fastBatch w m i xs = true) : batch w m i xs = true := by
  apply List.all_eq_true.mpr
  intro p hp
  have he := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h p hp)
  have hn := of_decide_eq_true he.1
  have hw : fastNode w m i p = checkNode w m i p := by
    funext j
    simp only [fastNode,checkNode,fastU,axisU,regular,fastNet,collocate,angle_eq hn,weight_eq hm,weight_eq hn]
  rw [← hw]
  exact he.2

end Stage7C.Sign80.Lobatto
