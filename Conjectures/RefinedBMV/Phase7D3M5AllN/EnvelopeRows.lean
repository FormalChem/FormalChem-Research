import EnvelopeComparison

namespace RefinedBMV.Phase7H.Envelope
noncomputable section
set_option maxHeartbeats 1800000

structure Related (k : ℕ) (p q : Weights) : Prop where
  w014 : Rel (negative k 14) p.w014 q.w014
  w023 : Rel (negative k 23) p.w023 q.w023
  w032 : Rel (negative k 32) p.w032 q.w032
  w041 : Rel (negative k 41) p.w041 q.w041
  w104 : Rel (negative k 104) p.w104 q.w104
  w113 : Rel (negative k 113) p.w113 q.w113
  w122 : Rel (negative k 122) p.w122 q.w122
  w131 : Rel (negative k 131) p.w131 q.w131
  w140 : Rel (negative k 140) p.w140 q.w140
  w203 : Rel (negative k 203) p.w203 q.w203
  w212 : Rel (negative k 212) p.w212 q.w212
  w221 : Rel (negative k 221) p.w221 q.w221
  w230 : Rel (negative k 230) p.w230 q.w230
  w302 : Rel (negative k 302) p.w302 q.w302
  w311 : Rel (negative k 311) p.w311 q.w311
  w320 : Rel (negative k 320) p.w320 q.w320
  w401 : Rel (negative k 401) p.w401 q.w401
  w410 : Rel (negative k 410) p.w410 q.w410

theorem related {n : ℕ} (hn : 25 ≤ n) (f : Format) (i : Coord) (hi : i.Valid) (k : ℕ) :
    Related k ((weights n k).val f (delta i)) (corrected n f i) := by
  have h1 : (1:Form).val f (delta i) = ((1:Form).val f i)^5 := by
    change ((1:ℕ):ℝ) = ((1:ℕ):ℝ)^5
    simp
  have hr : rootsX.val f (delta i) = (rootsX.val f i)^5 := by
    simp [rootsX, Form.val, delta]
  have ht : (rootsX*rootsY).val f (delta i) = ((rootsX*rootsY).val f i)^5 := by
    simp [rootsX, rootsY, Form.val, delta, mul_pow]
  constructor
  · exact compare_kernel hn f i hi rootsX (rootsX*rootsY) (rootsX*rootsY) (rootsX*rootsY) (rootsX*rootsY)
      rootsX (rootsX*rootsY) (rootsX*rootsY) (rootsX*rootsY) (rootsX*rootsY) hr ht ht ht ht 5 4
      (by simp [rootsX, rootsY, Form.val]; ring) (negative k 14)
  · exact compare_kernel hn f i hi rootsX rootsX (rootsX*rootsY) (rootsX*rootsY) (rootsX*rootsY)
      rootsX rootsX (rootsX*rootsY) (rootsX*rootsY) (rootsX*rootsY) hr hr ht ht ht 5 3
      (by simp [rootsX, rootsY, Form.val]; ring) (negative k 23)
  · exact compare_kernel hn f i hi rootsX rootsX rootsX (rootsX*rootsY) (rootsX*rootsY)
      rootsX rootsX rootsX (rootsX*rootsY) (rootsX*rootsY) hr hr hr ht ht 5 2
      (by simp [rootsX, rootsY, Form.val]; ring) (negative k 32)
  · exact compare_kernel hn f i hi rootsX rootsX rootsX rootsX (rootsX*rootsY)
      rootsX rootsX rootsX rootsX (rootsX*rootsY) hr hr hr hr ht 5 1
      (by simp [rootsX, rootsY, Form.val]; ring) (negative k 41)
  · exact compare_kernel hn f i hi 1 (rootsX*rootsY) (rootsX*rootsY) (rootsX*rootsY) (rootsX*rootsY)
      1 (rootsX*rootsY) (rootsX*rootsY) (rootsX*rootsY) (rootsX*rootsY) h1 ht ht ht ht 4 4
      (by simp [rootsX, rootsY, Form.val]; ring) (negative k 104)
  · exact compare_kernel hn f i hi 1 rootsX (rootsX*rootsY) (rootsX*rootsY) (rootsX*rootsY)
      1 rootsX (rootsX*rootsY) (rootsX*rootsY) (rootsX*rootsY) h1 hr ht ht ht 4 3
      (by simp [rootsX, rootsY, Form.val]; ring) (negative k 113)
  · exact compare_kernel hn f i hi 1 rootsX rootsX (rootsX*rootsY) (rootsX*rootsY)
      1 rootsX rootsX (rootsX*rootsY) (rootsX*rootsY) h1 hr hr ht ht 4 2
      (by simp [rootsX, rootsY, Form.val]; ring) (negative k 122)
  · exact compare_kernel hn f i hi 1 rootsX rootsX rootsX (rootsX*rootsY)
      1 rootsX rootsX rootsX (rootsX*rootsY) h1 hr hr hr ht 4 1
      (by simp [rootsX, rootsY, Form.val]; ring) (negative k 131)
  · exact compare_kernel hn f i hi 1 rootsX rootsX rootsX rootsX
      1 rootsX rootsX rootsX rootsX h1 hr hr hr hr 4 0
      (by simp [rootsX, Form.val]; ring) (negative k 140)
  · exact compare_kernel hn f i hi 1 1 (rootsX*rootsY) (rootsX*rootsY) (rootsX*rootsY)
      1 1 (rootsX*rootsY) (rootsX*rootsY) (rootsX*rootsY) h1 h1 ht ht ht 3 3
      (by simp [rootsX, rootsY, Form.val]; ring) (negative k 203)
  · exact compare_kernel hn f i hi 1 1 rootsX (rootsX*rootsY) (rootsX*rootsY)
      1 1 rootsX (rootsX*rootsY) (rootsX*rootsY) h1 h1 hr ht ht 3 2
      (by simp [rootsX, rootsY, Form.val]; ring) (negative k 212)
  · exact compare_kernel hn f i hi 1 1 rootsX rootsX (rootsX*rootsY)
      1 1 rootsX rootsX (rootsX*rootsY) h1 h1 hr hr ht 3 1
      (by simp [rootsX, rootsY, Form.val]; ring) (negative k 221)
  · exact compare_kernel hn f i hi 1 1 rootsX rootsX rootsX
      1 1 rootsX rootsX rootsX h1 h1 hr hr hr 3 0
      (by simp [rootsX, Form.val]; ring) (negative k 230)
  · exact compare_kernel hn f i hi 1 1 1 (rootsX*rootsY) (rootsX*rootsY)
      1 1 1 (rootsX*rootsY) (rootsX*rootsY) h1 h1 h1 ht ht 2 2
      (by simp [rootsX, rootsY, Form.val]; ring) (negative k 302)
  · exact compare_kernel hn f i hi 1 1 1 rootsX (rootsX*rootsY)
      1 1 1 rootsX (rootsX*rootsY) h1 h1 h1 hr ht 2 1
      (by simp [rootsX, rootsY, Form.val]; ring) (negative k 311)
  · exact compare_kernel hn f i hi 1 1 1 rootsX rootsX
      1 1 1 rootsX rootsX h1 h1 h1 hr hr 2 0
      (by simp [rootsX, Form.val]; ring) (negative k 320)
  · exact compare_kernel hn f i hi 1 1 1 1 (rootsX*rootsY)
      1 1 1 1 (rootsX*rootsY) h1 h1 h1 h1 ht 1 1
      (by simp [rootsX, rootsY, Form.val]) (negative k 401)
  · exact compare_kernel hn f i hi 1 1 1 1 rootsX
      1 1 1 1 rootsX h1 h1 h1 h1 hr 1 0
      (by simp [rootsX, Form.val]) (negative k 410)

theorem Related.scale {k : ℕ} {p q : Weights} (h : Related k p q) {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : Related k (p.scale x y z) (q.scale x y z) := by
  have aux {a b : ℝ} {neg : Bool} (he : Rel neg a b) {u : ℝ} (hu : 0 ≤ u) :
      Rel neg (a*u) (b*u) := by
    cases neg <;> exact mul_le_mul_of_nonneg_right he hu
  constructor
  · exact aux (aux h.w014 (by positivity)) (by positivity)
  · exact aux (aux h.w023 (by positivity)) (by positivity)
  · exact aux (aux h.w032 (by positivity)) (by positivity)
  · exact aux (aux h.w041 (by positivity)) (by positivity)
  · exact aux (aux h.w104 (by positivity)) (by positivity)
  · exact aux (aux (aux h.w113 (by positivity)) (by positivity)) (by positivity)
  · exact aux (aux (aux h.w122 (by positivity)) (by positivity)) (by positivity)
  · exact aux (aux (aux h.w131 (by positivity)) (by positivity)) (by positivity)
  · exact aux (aux h.w140 (by positivity)) (by positivity)
  · exact aux (aux h.w203 (by positivity)) (by positivity)
  · exact aux (aux (aux h.w212 (by positivity)) (by positivity)) (by positivity)
  · exact aux (aux (aux h.w221 (by positivity)) (by positivity)) (by positivity)
  · exact aux (aux h.w230 (by positivity)) (by positivity)
  · exact aux (aux h.w302 (by positivity)) (by positivity)
  · exact aux (aux (aux h.w311 (by positivity)) (by positivity)) (by positivity)
  · exact aux (aux h.w320 (by positivity)) (by positivity)
  · exact aux (aux h.w401 (by positivity)) (by positivity)
  · exact aux (aux h.w410 (by positivity)) (by positivity)

theorem Related.row113_le {p q : Weights} (h : Related 113 p q) : row113 p ≤ row113 q := by
  have h032 : p.w032 ≤ q.w032 := h.w032
  have h041 : p.w041 ≤ q.w041 := h.w041
  have h122 : p.w122 ≤ q.w122 := h.w122
  have h131 : q.w131 ≤ p.w131 := h.w131
  have h140 : p.w140 ≤ q.w140 := h.w140
  have h212 : p.w212 ≤ q.w212 := h.w212
  have h221 : q.w221 ≤ p.w221 := h.w221
  have h230 : p.w230 ≤ q.w230 := h.w230
  have h302 : p.w302 ≤ q.w302 := h.w302
  have h311 : q.w311 ≤ p.w311 := h.w311
  have h320 : p.w320 ≤ q.w320 := h.w320
  have h401 : p.w401 ≤ q.w401 := h.w401
  have h410 : p.w410 ≤ q.w410 := h.w410
  unfold row113
  linarith only [h032, h041, h122, h131, h140, h212, h221, h230, h302, h311, h320, h401, h410]

theorem Related.row122_le {p q : Weights} (h : Related 122 p q) : row122 p ≤ row122 q := by
  have h023 : p.w023 ≤ q.w023 := h.w023
  have h032 : p.w032 ≤ q.w032 := h.w032
  have h113 : p.w113 ≤ q.w113 := h.w113
  have h122 : q.w122 ≤ p.w122 := h.w122
  have h131 : p.w131 ≤ q.w131 := h.w131
  have h203 : p.w203 ≤ q.w203 := h.w203
  have h212 : q.w212 ≤ p.w212 := h.w212
  have h221 : q.w221 ≤ p.w221 := h.w221
  have h230 : p.w230 ≤ q.w230 := h.w230
  have h302 : p.w302 ≤ q.w302 := h.w302
  have h311 : q.w311 ≤ p.w311 := h.w311
  have h320 : p.w320 ≤ q.w320 := h.w320
  have h401 : p.w401 ≤ q.w401 := h.w401
  have h410 : p.w410 ≤ q.w410 := h.w410
  unfold row122
  linarith only [h023, h032, h113, h122, h131, h203, h212, h221, h230, h302, h311, h320, h401, h410]

theorem Related.row131_le {p q : Weights} (h : Related 131 p q) : row131 p ≤ row131 q := by
  have h014 : p.w014 ≤ q.w014 := h.w014
  have h023 : p.w023 ≤ q.w023 := h.w023
  have h104 : p.w104 ≤ q.w104 := h.w104
  have h113 : q.w113 ≤ p.w113 := h.w113
  have h122 : p.w122 ≤ q.w122 := h.w122
  have h203 : p.w203 ≤ q.w203 := h.w203
  have h212 : q.w212 ≤ p.w212 := h.w212
  have h221 : p.w221 ≤ q.w221 := h.w221
  have h302 : p.w302 ≤ q.w302 := h.w302
  have h311 : q.w311 ≤ p.w311 := h.w311
  have h320 : p.w320 ≤ q.w320 := h.w320
  have h401 : p.w401 ≤ q.w401 := h.w401
  have h410 : p.w410 ≤ q.w410 := h.w410
  unfold row131
  linarith only [h014, h023, h104, h113, h122, h203, h212, h221, h302, h311, h320, h401, h410]

theorem Related.row212_le {p q : Weights} (h : Related 212 p q) : row212 p ≤ row212 q := by
  have h023 : p.w023 ≤ q.w023 := h.w023
  have h032 : p.w032 ≤ q.w032 := h.w032
  have h041 : p.w041 ≤ q.w041 := h.w041
  have h113 : p.w113 ≤ q.w113 := h.w113
  have h122 : q.w122 ≤ p.w122 := h.w122
  have h131 : q.w131 ≤ p.w131 := h.w131
  have h140 : p.w140 ≤ q.w140 := h.w140
  have h203 : p.w203 ≤ q.w203 := h.w203
  have h212 : q.w212 ≤ p.w212 := h.w212
  have h221 : q.w221 ≤ p.w221 := h.w221
  have h230 : p.w230 ≤ q.w230 := h.w230
  have h302 : p.w302 ≤ q.w302 := h.w302
  have h311 : p.w311 ≤ q.w311 := h.w311
  have h320 : p.w320 ≤ q.w320 := h.w320
  unfold row212
  linarith only [h023, h032, h041, h113, h122, h131, h140, h203, h212, h221, h230, h302, h311, h320]

theorem Related.row221_le {p q : Weights} (h : Related 221 p q) : row221 p ≤ row221 q := by
  have h014 : p.w014 ≤ q.w014 := h.w014
  have h023 : p.w023 ≤ q.w023 := h.w023
  have h032 : p.w032 ≤ q.w032 := h.w032
  have h104 : p.w104 ≤ q.w104 := h.w104
  have h113 : q.w113 ≤ p.w113 := h.w113
  have h122 : q.w122 ≤ p.w122 := h.w122
  have h131 : p.w131 ≤ q.w131 := h.w131
  have h203 : p.w203 ≤ q.w203 := h.w203
  have h212 : q.w212 ≤ p.w212 := h.w212
  have h221 : q.w221 ≤ p.w221 := h.w221
  have h230 : p.w230 ≤ q.w230 := h.w230
  have h302 : p.w302 ≤ q.w302 := h.w302
  have h311 : p.w311 ≤ q.w311 := h.w311
  have h320 : p.w320 ≤ q.w320 := h.w320
  unfold row221
  linarith only [h014, h023, h032, h104, h113, h122, h131, h203, h212, h221, h230, h302, h311, h320]

theorem Related.row311_le {p q : Weights} (h : Related 311 p q) : row311 p ≤ row311 q := by
  have h014 : p.w014 ≤ q.w014 := h.w014
  have h023 : p.w023 ≤ q.w023 := h.w023
  have h032 : p.w032 ≤ q.w032 := h.w032
  have h041 : p.w041 ≤ q.w041 := h.w041
  have h104 : p.w104 ≤ q.w104 := h.w104
  have h113 : q.w113 ≤ p.w113 := h.w113
  have h122 : q.w122 ≤ p.w122 := h.w122
  have h131 : q.w131 ≤ p.w131 := h.w131
  have h140 : p.w140 ≤ q.w140 := h.w140
  have h203 : p.w203 ≤ q.w203 := h.w203
  have h212 : p.w212 ≤ q.w212 := h.w212
  have h221 : p.w221 ≤ q.w221 := h.w221
  have h230 : p.w230 ≤ q.w230 := h.w230
  unfold row311
  linarith only [h014, h023, h032, h041, h104, h113, h122, h131, h140, h203, h212, h221, h230]

theorem original_rows {n : ℕ} (hn : 25 ≤ n) (f : Format) (i : Coord) (hi : i.Valid)
    (h : Rows (corrected n f i)) : Rows (slots n (spectrum ((i.x+1)^5) ((i.y+1)^5))) := by
  have hx : 1 ≤ i.x+1 := by linarith [hi.1]
  have hy : 1 ≤ i.y+1 := by linarith [hi.2]
  have hx' (a : ℕ) : 0 ≤ leftError f i n a :=
    (error_nonneg hn hx f (delta i) .X rfl a).1
  have hy' (a : ℕ) : 0 ≤ rightError f i n a :=
    (error_nonneg hn hy f (delta i) .Y rfl a).1
  have hp := rows_of_adjusted _ _ _ hx' hy' (by positivity) (by positivity) (by positivity) h
  rw [finiteWeights_val _ _ hi] at hp
  refine rows_of_mul ?_ (rows_of_mul (by unfold den; positivity) hp)
  rw [card_compositions _ _ (by decide)]
  exact_mod_cast Nat.choose_pos (by omega)

end

end RefinedBMV.Phase7H.Envelope
