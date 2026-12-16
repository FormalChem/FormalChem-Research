import Stage7CClosure.PhaseNodes

noncomputable section
namespace Stage7C.Phase
open PerdewSunSchurPSD6
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- The four rational line parameters serve both the exact profile checks
and the rounded nodal calculation. -/
structure Data where
  lo : ℕ
  cell : Cell
  sd : ℚ
  yd : ℚ
  ss : ℚ
  ys : ℚ
  controls : Array ℕ

def ofRat (r : ℚ) := rat r.num r.den

def Data.panel (w : Data) : Panel :=
  ⟨w.lo,w.cell.hi,w.cell.negTop,⟨ofRat w.sd,ofRat w.yd,ofRat w.ss,ofRat w.ys⟩,w.controls⟩

def Data.sample (w : Data) : Sample := ⟨w.sd,w.yd,w.ss,w.ys,net w.panel⟩

def Data.box (w : Data) (a b : ℕ) := Stage7C.box (scale a) (scale b) w.lo w.cell

def Data.cost (w : Data) (a b : ℕ) :=
  let z := w.box a b
  lineOK z.uc z.ud w.sd w.yd &&
  lineOK (z.ta*z.uc) (z.tb*z.ud) w.ss w.ys &&
  ((Reflect.remainderEval z).sub (Reflect.Encl.ofRat z.rem)).check

def accepts (a b : ℕ) (ws : List Data) : Bool :=
  ws.all (fun w => w.cost a b) && check a b (ws.map Data.panel)

theorem ofRat_has (x : ℚ) : Has (ofRat x) (x:ℝ) := by
  simpa only [ofRat,← Rat.cast_def] using rat_has x.num x.den_pos

theorem sound {b : S6Band} {z : S6Box} {l r : ℕ} {ws : List Data}
    (hb : b ∈ spec.bands) (hz : z ∈ b.boxes)
    (hc : accepts l r ws = true) (hw : z ∈ ws.map (fun w => w.box l r)) : LeafBound z := by
  obtain ⟨w,hmem,rfl⟩ := List.mem_map.mp hw
  obtain ⟨hcost,hpass⟩ := Bool.and_eq_true_iff.mp hc
  have hl := List.all_eq_true.mp hcost w hmem
  simp only [Data.cost,Bool.and_eq_true] at hl
  have he := sub_nonpos.mp (Reflect.Encl.le_zero hl.2)
  exact checked (p := w.panel) (a := l) (b := r) (rem := w.cell.err)
    (s := w.sample) hb hz
    ⟨ofRat_has _,ofRat_has _,ofRat_has _,ofRat_has _⟩ rfl hl.1.1 hl.1.2 he
    (List.mem_map_of_mem hmem) hpass

end Stage7C.Phase
