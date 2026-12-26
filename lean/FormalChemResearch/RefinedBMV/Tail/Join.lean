module

public import FormalChemResearch.RefinedBMV.Tail.Grid

public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton Radix

theorem join_test {xs ys : Axis} {g h k : Grid} {lo n : ℕ} (f : Format)
    {a b c : Format → Axis → Axis → Bool}
    (ha : ∀ f xs ys, a f xs ys = checkGrid f (fun u => project f xs ys (table u)) g)
    (hb : ∀ f xs ys, b f xs ys = checkGrid f (fun u => project f xs ys (table u)) h)
    (hc : ∀ f xs ys, c f xs ys = checkGrid f (fun u => project f xs ys (table u)) k)
    (ok : ((List.range n).all fun i => (List.range ys.length).all fun j =>
      let X := xs.take (lo+i)
      let Y := ys.take (0+j)
      a f X Y && b f X Y && c f X Y) = true) :
    Strip xs ys g h k lo (lo+n) := by
  apply strip f
  simpa only [ha,hb,hc,zero_add,line] using ok

end FormalChemResearch.RefinedBMV.Sweep
