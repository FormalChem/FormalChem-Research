import Phase4AAxisBase
import Phase4AStripCharges
namespace RefinedBMV.AllNCubic.Interior.Phase4ARatio
private def fallbackStrip : Witness := ⟨392,20,⟨0,0,0⟩,⟨0,0,0⟩,false,2^96⟩
private theorem fallbackStrip_ok : fallbackStrip.valid = true := by decide +kernel

structure VerifiedBank where
  get : Nat → Witness
  valid : ∀ j, (get j).valid=true

def VerifiedBank.leaf (xs : List Witness) (h : xs.all Witness.valid=true) : VerifiedBank :=
  ⟨fun i => xs[i%8]?.getD fallbackStrip, fun i => by
    cases eq : xs[i%8]? with
    | none => simpa [eq] using fallbackStrip_ok
    | some w => simpa [eq] using List.all_eq_true.mp h w (List.mem_of_getElem? eq)⟩

def VerifiedBank.join (n : Nat) (a b : VerifiedBank) : VerifiedBank :=
  ⟨fun i => if i<n then a.get i else b.get i, fun i => by
    by_cases h : i<n
    · simpa [h] using a.valid i
    · simpa [h] using b.valid i⟩

def tupleAxis (t : Int × Nat × Nat) : NumericAxis := ⟨t.1,t.2.1,t.2.2⟩
def rowAxis (r : Phase4AChargeRow) (i : Nat) := tupleAxis (r.axes[i]?.getD (0,0,0))
def same (a b : NumericAxis) := decide (a.rate=b.rate ∧ a.step=b.step ∧ a.degree=b.degree)
def matchesRow (bank : VerifiedBank) (r : Phase4AChargeRow) (ids : Array Nat)
    (s : Nat) (p : NumericAxis) (i : Nat) :=
  let w := bank.get (ids[i]?.getD 0)
  decide (w.k=r.cutoff ∧ w.s=s ∧ same w.a (rowAxis r i)=true ∧ same w.p p=true ∧
    w.numerator = (r.costs[i]?.getD (0,0)).2)

def coversRow (bank : VerifiedBank) (r : Phase4AChargeRow) (ids : Array Nat)
    (s : Nat) (p : NumericAxis) : Bool :=
  decide (ids.size=r.costs.length ∧ r.axes.length=r.costs.length) &&
    (List.range r.costs.length).all (matchesRow bank r ids s p)

end RefinedBMV.AllNCubic.Interior.Phase4ARatio
