import TailTileSound
import ResidualPieces

namespace RefinedBMV.Phase7H.Newton.Sweep.Tile
open Code
set_option maxHeartbeats 4000000

def keys : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,12,13,14,15,18,19,20,24,25,30]

noncomputable def form (v : ℕ → ℝ) (a b c : ℝ) :=
  (keys.map fun i => v i * gap ⟨0,a,b,c⟩ i).sum

def rotate (o : Orientation) (i j : ℕ) :=
  match o with
  | .original => 6*i+j
  | .swap => 6*j+i
  | .cycle => 6*(5-i-j)+i
  | .reverse => 6*j+(5-i-j)

def square {α : Type} (o : Orientation) (v : ℕ → α) (z : α) : Six (Six α) :=
  let e := fun i j => v (rotate o i j)
  ⟨⟨e 0 0,e 0 1,e 0 2,e 0 3,e 0 4,e 0 5⟩,
   ⟨e 1 0,e 1 1,e 1 2,e 1 3,e 1 4,z⟩,
   ⟨e 2 0,e 2 1,e 2 2,e 2 3,z,z⟩,
   ⟨e 3 0,e 3 1,e 3 2,z,z,z⟩,
   ⟨e 4 0,e 4 1,z,z,z,z⟩,
   ⟨e 5 0,z,z,z,z,z⟩⟩

theorem form_eq (o : Orientation) (v : ℕ → ℝ) (a b c : ℝ) :
    form v a b c = match o with
    | .original => quintic (square o v 0) a b c
    | .swap => quintic (square o v 0) b a c
    | .cycle => quintic (square o v 0) b c a
    | .reverse => quintic (square o v 0) c a b := by
  cases o <;>
    simp only [form,keys,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      quintic,square,rotate,gap] <;> norm_num <;> ring

/-- Split the degree range only where the subdivision instructions change. -/
inductive Plan
  | one (o : Orientation) (p : Program)
  | cut (k : ℕ) (lo hi : Plan)

def runPlan (w h : ℕ) : Plan → ℕ → (ℕ → ℤ) → Bool
  | .one o p, n, z =>
    checkSlot ⟨n,1,w⟩ (square o (fun m => Cell.ofInt h (z m)) Cell.zero) p
  | .cut k l r, n, z =>
    let b := (2^(w+1))^k
    Nat.ble k n && runPlan w h l k (fun m => (z m).bmod b) &&
      runPlan w h r (n-k) (fun m => (z m).bdiv b)

theorem plan_sound {w h n : ℕ} {M : ℝ} {z : ℕ → ℤ} {v : ℕ → ℝ}
    (p : Plan) (hb : 2*h < 2^(w+1)) (hp : ∀ m, Poly (2^(w+1)) M n h (z m) (v m))
    (hr : runPlan w h p n z = true) (hm : 0 ≤ M)
    {a b c : ℝ} (ha : 0 ≤ a) (hb' : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ form v a b c := by
  induction p generalizing v z n with
  | one o p =>
    have ok : GridOK ⟨n,1,w⟩ M (square o (fun m => Cell.ofInt h (z m)) Cell.zero)
        (square o v 0) := by
      simp only [GridOK,LineOK,Along,square]
      repeat' first | apply And.intro | exact Cell.Valid.zero | exact Cell.Valid.of_poly (hp _)
    have ht := slot_sound hm ok p hr
    rw [form_eq o]
    cases o
    · exact ht a b c ha hb' hc
    · exact ht b a c hb' ha hc
    · exact ht b c a hb' hc ha
    · exact ht c a b hc ha hb'
  | cut k l r ih jh =>
    simp only [runPlan,Bool.and_eq_true,Nat.ble_eq] at hr
    choose x y hx hy he using fun m => (hp m).split hb hr.1.1
    have eq : form v a b c = form x a b c + M^k * form y a b c := by
      unfold form
      generalize keys = ks
      induction ks with
      | nil => simp
      | cons m ks hi =>
        simp only [List.map_cons,List.sum_cons,hi,he m]
        ring
    rw [eq]
    exact add_nonneg (ih hx hr.1.2) (mul_nonneg (pow_nonneg hm _) (jh hy hr.2))

end RefinedBMV.Phase7H.Newton.Sweep.Tile
