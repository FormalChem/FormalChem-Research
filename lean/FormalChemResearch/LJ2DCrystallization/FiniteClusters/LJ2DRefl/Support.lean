module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ2DRefl.Strip

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness
namespace MorseAnd2DLJ.Replay
noncomputable section
set_option maxHeartbeats 1500000

-- Both deletion inequalities have the same five-edge star budget.
structure Side (q : ℝ) (p : Bool → Site) : Prop where
  shape : ∀ i, (p i).realized q
  nearPos : ∀ i, 0 < (p i).near
  weak : ∀ i, 269/100 ≤ (p i).far
  cap : ∀ i, ljPair (p i).near + ljPair q ≤ -98025/100000
  outer : ∀ i, ljPair (p i).far + ljPair q ≤ -8025/100000
  both : ljPair (p false).far + ljPair (p true).far + ljPair q ≤ -18025/100000
  apart : Within q (p false) (p true)

structure Frame (q : ℝ) (p r : Bool → Site) (s : Bool → Bool → ℝ) : Prop where
  pos : 269/100 ≤ q
  weak : -1/10 ≤ ljPair q
  left : Side q p
  right : Side q r
  cross : ∀ i j, Across q (p i) (r j) (s i j)
  limits : ∀ i j, 4/5 ≤ s i j ∧ s i j ≤ 2692/1000
  cost : ljPair q + ljPair (s false false) + ljPair (s false true) +
    ljPair (s true false) + ljPair (s true true) ≤ -295827/100000

variable {q L U a b F h l u v k c : ℝ} {p r : Bool → Site} {s : Bool → Bool → ℝ}

theorem Side.bounds (g : Side q p) (en : c ≤ ljPair q)
    (a0 : 0 < a) (a1 : a ≤ 1) (b1 : 1 ≤ b)
    (al : -98025/100000 - c ≤ ljPair a) (bh : -98025/100000 - c ≤ ljPair b)
    (i : Bool) : a ≤ (p i).near ∧ (p i).near ≤ b := by
  have e := g.cap i
  refine ⟨?_,clipUpper b1 bh (by linarith)⟩
  by_contra! hn
  have m := ljPair_strictAntiOn (show (p i).near ∈ Set.Ioc (0:ℝ) 1 from
    ⟨g.nearPos i,hn.le.trans a1⟩) ⟨a0,a1⟩ hn
  linarith

theorem Side.short (g : Side q p) (en : -12/1000 ≤ ljPair q) :
    ∃ i, (p i).far ≤ 286/100 := by
  by_contra! hn
  have e (i : Bool) := ljPair_strictMonoOn (show (1:ℝ) ≤ 286/100 by norm_num)
    (show 1 ≤ (p i).far by linarith [g.weak i]) (hn i)
  have c : -84/1000 < ljPair (286/100) := by norm_num [ljPair]
  linarith [e false,e true,g.both]

theorem Side.raise (g : Side q p) (lo : 6500/1000 ≤ q)
    (t : ∀ i, (p i).strip (1628/1000) (2050/1000) (0/1000) (2610/1000)) :
    ∀ i, (p i).strip (1628/1000) (2050/1000) 1 (2610/1000) := by
  have a := g.apart
  unfold Within at a
  obtain ⟨h₁,h₂,_,h₃⟩ := t false
  obtain ⟨h₄,h₅,_,h₆⟩ := t true
  have hd : ((p false).d-(p true).d)^2 ≤ (1/2:ℝ)^2 := by apply sq_le_sq' <;> linarith
  have hy : 4 ≤ |(p false).y-(p true).y| := by
    by_contra! hn
    have z := pow_lt_pow_left₀ hn (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)
    rw [sq_abs] at z
    linarith
  have hz := abs_sub _ _ |>.trans' hy
  intro i
  exact ⟨(t i).1,(t i).2.1,by cases i <;> linarith,(t i).2.2.2⟩

theorem Frame.low (g : Frame q p r s)
    (a : ∀ i, (p i).strip l h u v) (b : ∀ i, (r i).strip l h u v)
    (lo : L ≤ q) (hi : q ≤ U) (l0 : 0 ≤ l) (u0 : 0 ≤ u)
    (gap : (h-l)^2+(v-u)^2 < 4*L*(4/5))
    (k1 : 1 ≤ k) (far : U*k ≤ l^2+u^2)
    (en : c ≤ ljPair q) (budget : -295827/100000 < c + 2*ljPair k - 2) : False := by
  have pos : 0 < q := by linarith [g.pos]
  have hr := different (b false) (b true) g.right.apart lo gap
  have row (i : Bool) : ljPair k - 1 ≤ ljPair (s i false) + ljPair (s i true) := by
    have one (j : Bool) (hs : (p i).y*(r j).y < 0) : ljPair k ≤ ljPair (s i j) := by
      have d := farAcross (a i) (b j) (g.cross i j) pos hi l0 u0 (by linarith : 0 ≤ k) far hs
      exact ljPair_strictMonoOn.monotoneOn k1 (k1.trans d) d
    have hp := different (a false) (a true) g.left.apart lo gap
    have hn : (p i).y ≠ 0 := by cases i <;> intro he <;> rw [he] at hp <;> simp at hp
    rcases lt_or_ge ((p i).y*(r false).y) 0 with t|t
    · linarith only [one false t,ljPair_ge_neg_one (s i true)]
    · have e : (p i).y*(r true).y < 0 := by
        by_contra! he
        nlinarith only [mul_nonneg t he,mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hn) hr]
      linarith only [one true e,ljPair_ge_neg_one (s i false)]
  linarith only [row true,row false,g.cost,budget,en]

theorem Frame.high (g : Frame q p r s)
    (a : ∀ i, (p i).strip l h u v) (b : ∀ i, (r i).strip l h u v)
    (lo : L ≤ q) (l0 : 0 ≤ l) (gap : (h-l)^2+(v-u)^2 < 4*L*(4/5))
    (en : -12/1000 ≤ ljPair q) (small : ∀ i, k ≤ (p i).near)
    (tight : (286/100-k+h)^2+(v-u)^2 < 4*L*(4/5)) : False := by
  obtain ⟨i,hi⟩ := g.left.short en
  have cut : (p i).d ≤ 286/100-k := sub_le_sub hi (small i)
  have f (j : Bool) := closeAcross (a i) (b j) (g.cross i j) lo l0 (g.limits i j).1
    (by linarith [g.pos]) cut tight
  exact orientationCycle (f false) (f true) (different (b false) (b true) g.right.apart lo gap)

end
end MorseAnd2DLJ.Replay
