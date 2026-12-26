module

public import FormalChemResearch.PerdewSunFx.Sub120.Samples

public section
namespace FormalChemResearch.PerdewSunFx.Sub120.Samples

/-- Binary index for abscissas. A hit must also agree with the full key,
so a missing key or collision can never validate an unrelated interval. -/
inductive Index where
  | empty
  | fork (left right : Index)
  | item (w : ℕ)

@[expose] def child (b : Bool) : Index → Index
  | .fork l r => if b then r else l
  | _ => .empty

@[expose] def put (w : ℕ) : ℕ → ℕ → Index → Index
  | 0, _, _ => .item w
  | n+1, k, t =>
    if k%2 == 0 then .fork (put w n (k/2) (child false t)) (child true t)
    else .fork (child false t) (put w n (k/2) (child true t))

@[expose] def atKey : Index → ℕ → Option ℕ
  | .empty, _ => none
  | .item w, _ => some w
  | .fork l r, k => if k%2 == 0 then atKey l (k/2) else atKey r (k/2)

@[expose] def table (ws : List ℕ) (depth : ℕ) := ws.foldr (fun w t => put w depth (key w) t) Index.empty

@[expose] def query (ws : List ℕ) (n : ℕ) : Option ℕ := do
  let w ← atKey (table ws 20) (n/32)
  if 32*key w == n then some w else none

private def Correct (t : Index) := ∀ k w, atKey t k = some w → Bounded w

private theorem descend (b : Bool) {t : Index} (h : Correct t) : Correct (child b t) := by
  intro k w hw
  cases t with
  | empty | item => simp [child,atKey] at hw
  | fork l r =>
    cases b
    · apply h (2*k) w
      simpa [atKey,child] using hw
    · apply h (2*k+1) w
      simp only [atKey,show (2*k+1)%2 = 1 by omega,show (2*k+1)/2 = k by omega]
      exact hw

private theorem correct_put (n k w : ℕ) (hw : Bounded w) {t : Index} (h : Correct t) :
    Correct (put w n k t) := by
  induction n generalizing k t with
  | zero =>
    intro i v hv
    simp [put,atKey] at hv
    exact hv ▸ hw
  | succ n ih =>
    have branch {l r : Index} (hl : Correct l) (hr : Correct r) : Correct (.fork l r) := by
      intro i v hv
      rw [atKey] at hv
      split at hv
      · exact hl _ v hv
      · exact hr _ v hv
    rw [put]
    split
    · exact branch (ih _ (descend false h)) (descend true h)
    · exact branch (descend false h) (ih _ (descend true h))

theorem query_sound {ws : List ℕ} (hs : ∀ z ∈ ws, Bounded z) {n w : ℕ} (h : query ws n = some w) :
    (lower w:ℝ)/10^9 ≤ Si (n/131072) ∧ Si (n/131072) ≤ (upper w:ℝ)/10^9 := by
  have sound (depth : ℕ) (ws : List ℕ) (hs : ∀ z ∈ ws, Bounded z) : Correct (table ws depth) := by
    induction ws with
    | nil => intro k u hu; simp [table,atKey] at hu
    | cons z zs ih =>
      exact correct_put depth (key z) z (hs z List.mem_cons_self)
        (ih fun u hu => hs u (List.mem_cons_of_mem z hu))
  cases hv : atKey (table ws 20) (n/32) with
  | none => simp [query,hv] at h
  | some v =>
    rw [query,hv] at h
    change (if 32*key v == n then some v else none) = some w at h
    split at h
    · rename_i eq
      cases h
      rw [← beq_iff_eq.mp eq, Nat.cast_mul,Nat.cast_ofNat]
      rw [show 32*(key w:ℝ)/131072 = key w/4096 by ring]
      exact sound 20 _ hs (n/32) w hv
    · contradiction

end FormalChemResearch.PerdewSunFx.Sub120.Samples
