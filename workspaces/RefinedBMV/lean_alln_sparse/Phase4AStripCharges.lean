namespace RefinedBMV.AllNCubic.Interior

/-- Each integer holds the nonnegative magnitudes of the Bernstein controls
for a single tail axis. A slot is extracted before multiplication. -/
structure Phase4AChargeRow where
  cutoff : Nat
  bits : Nat
  controls : Nat
  leader : Nat
  costs : List (Nat × Nat)
  axes : List (Int × Nat × Nat)

namespace Phase4AChargeRow

def digit (r : Phase4AChargeRow) (packed j : Nat) : Nat :=
  (packed >>> (r.bits*j)) % (2^r.bits)

def total (r : Phase4AChargeRow) (j : Nat) : Nat :=
  (r.costs.map fun (packed,ratio) => r.digit packed j * ratio).sum

def check (r : Phase4AChargeRow) : Bool :=
  (List.range r.controls).all fun j => decide (r.total j < 2^96 * r.digit r.leader j)

theorem sound (r : Phase4AChargeRow) (h : r.check = true) (j : Nat) (hj : j < r.controls) :
    r.total j < 2^96 * r.digit r.leader j :=
  of_decide_eq_true (List.all_eq_true.mp h j (List.mem_range.mpr hj))

end Phase4AChargeRow
end RefinedBMV.AllNCubic.Interior
