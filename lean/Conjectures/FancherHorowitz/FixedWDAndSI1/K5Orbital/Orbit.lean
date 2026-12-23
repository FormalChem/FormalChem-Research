import Conjectures.FancherHorowitz.FixedWDAndSI1.K5Orbital.Filter
import Conjectures.FancherHorowitz.FixedWDAndSI1.K5Orbital.Permutations
import Conjectures.FancherHorowitz.FixedWDAndSI1.K5Orbital.Normals

namespace FancherHorowitz.FixedWDAndSI1.K5Orbital

def assemble (i : I) (t : Tail) (r : V) : I :=
  match r.val with
  | 0 => i
  | 1 => t.1
  | 2 => t.2.1
  | 3 => t.2.2.1
  | _ => t.2.2.2

theorem assemble_eq (x : V → I) : assemble (x 0) (x 1, x 2, x 3, x 4) = x := by
  funext r
  fin_cases r <;> rfl

def repId (w : ℕ) : Rep := ⟨w % 256 % 193, Nat.mod_lt _ (by decide)⟩
def action (w : ℕ) := perm ⟨(w >>> 8) % 256 % 120, Nat.mod_lt _ (by decide)⟩

def matchesRep (x : V → I) (w : ℕ) : Bool :=
  let π := action w
  let y := rep (repId w)
  (List.finRange 5).all fun r =>
    let s := π.symm r
    (List.finRange 5).all fun v =>
      parent r (x r) v == π (parent s (y s) (π.symm v))

theorem matchesRep_sound {x : V → I} {w : ℕ} (h : matchesRep x w = true) :
    family x = relabel (action w) (family (rep (repId w))) := by
  funext r
  apply RootedTree.ext
  funext v
  exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp h r
    (List.mem_finRange _)) v (List.mem_finRange _))

/-- Structural recursion on the candidates, so a truncated certificate cannot
shorten the traversal. Even a default zero witness has to pass matchesRep. -/
def verify (i : I) : List Tail → ℕ → Bool
  | [], _ => true
  | t :: ts, w => matchesRep (assemble i t) w && verify i ts (w >>> 16)

theorem verify_sound (i : I) {ts : List Tail} {w : ℕ} (h : verify i ts w = true)
    {t : Tail} (ht : t ∈ ts) :
    ∃ (π : Equiv.Perm V) (k : Rep), family (assemble i t) = relabel π (family (rep k)) := by
  induction ts generalizing w with
  | nil => cases ht
  | cons a ts ih =>
    rw [verify, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ht with rfl | hm
    · exact ⟨_, _, matchesRep_sound h.1⟩
    · exact ih h.2 hm

end FancherHorowitz.FixedWDAndSI1.K5Orbital
