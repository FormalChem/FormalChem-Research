import Slot
import Charts

namespace RefinedBMV.Phase7H
set_option maxHeartbeats 3000000

noncomputable def Payload.val (f : Format) (i : Coord) (w : Payload) : Weights :=
  ⟨w.w014.val f i,
   w.w023.val f i,
   w.w032.val f i,
   w.w041.val f i,
   w.w104.val f i,
   w.w113.val f i,
   w.w122.val f i,
   w.w131.val f i,
   w.w140.val f i,
   w.w203.val f i,
   w.w212.val f i,
   w.w221.val f i,
   w.w230.val f i,
   w.w302.val f i,
   w.w311.val f i,
   w.w320.val f i,
   w.w401.val f i,
   w.w410.val f i⟩

noncomputable def atOrder (q : Chart) (A B C : ℝ) (s v w : ℝ) : ℝ × ℝ × ℝ :=
  match q with
  | .first => (A*(s+v)+B*v+C*w,B*v+C*w,C*w)
  | .second => (A*v+B*(s+v)+C*w,B*(s+v)+C*w,C*w)
  | .c102 => (B*v+C*w,A*s+B*v+C*w,C*w)
  | .c120 => (C*w,A*s+B*v+C*w,B*v+C*w)
  | .c201 => (B*v+C*w,C*w,A*s+B*v+C*w)
  | .c210 => (C*w,B*v+C*w,A*s+B*v+C*w)
  | .c021 => (A*s+B*v+C*w,C*w,B*v+C*w)

noncomputable def orderedScale (f : Format) (i : Coord) (d : Form × Form × Form)
    (q : Chart) (w : Weights) (s v u : ℝ) :=
  let p := atOrder q (d.1.val f i) (d.2.1.val f i) (d.2.2.val f i) s v u
  w.scale p.1 p.2.1 p.2.2

def Checked (n : ℕ) (q : Chart) (r : Weights → ℝ) : Prop :=
  ∀ i : Coord, i.Valid → ∀ f : Format, On (fun s v w =>
    0 ≤ r (orderedScale f i (gapScales n q) q ((finiteWeights n).val f i) s v w))

end RefinedBMV.Phase7H
