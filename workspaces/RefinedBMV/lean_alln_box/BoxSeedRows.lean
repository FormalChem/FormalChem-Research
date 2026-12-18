import BoxKernelData
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace RefinedBMV.AllNCubic.Interior
open Finset

structure BoxQLabel where
  thirds : ℤ
  step : ℕ
  degree : ℕ
  deriving DecidableEq, Inhabited

def BoxAtom.qLabel (a : BoxAtom) : BoxQLabel := ⟨a.qThirds,a.qStep,a.qDegree⟩

def boxGroupedSum {α κ : Type} [DecidableEq κ] (s : List α) (key : α → κ)
    (f : α → ℤ) (g : κ → ℤ) : ℤ :=
  ∑ label ∈ (s.map key).toFinset,
    (s.map (fun a => if key a = label then f a else 0)).sum * g label

theorem box_grouped_sum_eq {α κ : Type} [DecidableEq κ] (s : List α) (key : α → κ)
    (f : α → ℤ) (g : κ → ℤ) :
    boxGroupedSum s key f g = (s.map (fun a => f a*g (key a))).sum := by
  have h (ks : Finset κ) (v : List α) (hv : ∀ a ∈ v, key a ∈ ks) :
      (∑ k ∈ ks, (v.map (fun a => if key a=k then f a else 0)).sum*g k) =
      (v.map (fun a => f a*g (key a))).sum := by
    induction v with
    | nil => simp
    | cons a t ih =>
      have ha := hv a (by simp)
      simp only [List.map_cons,List.sum_cons,add_mul,sum_add_distrib]
      rw [ih (fun z hz => hv z (by simp [hz]))]
      simp [ite_mul,Finset.sum_ite_eq,ha]
  exact h _ s (fun a ha => by simp [List.mem_map_of_mem ha])

structure BoxSeedLayout where
  betaCap : ℕ
  qCap : ℕ
  degree : ℕ
  precision : ℕ
  sourceWidth : ℕ
  sourceStride : ℕ
  jetWidth : ℕ
  jetStride : ℕ
  deriving Inhabited

def BoxSeedLayout.sourceBase (c : BoxSeedLayout) : ℤ := (1 <<< c.sourceWidth : ℕ)

def BoxSeedLayout.groupPacked (c : BoxSeedLayout) (s : List BoxAtom) (k : ℕ) :=
  let b := c.sourceBase
  boxGroupedSum s BoxAtom.qLabel
    (fun a => a.weight*b^a.epsDegree *
      boxAxisPack b c.degree (boxAxisInt a.betaThirds c.betaCap k a.betaDegree a.betaStep))
    (fun q => ∑ l ∈ range (c.qCap+1),
      boxAxisPack b c.degree (boxAxisInt q.thirds c.qCap l q.degree q.step)*b^(c.sourceStride*l))

def BoxSeedLayout.groupMass (c : BoxSeedLayout) (s : List BoxAtom) (k : ℕ) :=
  boxGroupedSum s BoxAtom.qLabel
    (fun a => |a.weight| * boxAxisMass c.degree (boxAxisInt a.betaThirds c.betaCap k a.betaDegree a.betaStep))
    (fun q => ∑ l ∈ range (c.qCap+1), boxAxisMass c.degree (boxAxisInt q.thirds c.qCap l q.degree q.step))

def BoxSeedLayout.round (c : BoxSeedLayout) (raw : ℤ) (k l j : ℕ) : ℤ :=
  raw * ((2^c.precision*c.betaCap^k*c.qCap^l:ℕ):ℤ) / (boxSeedDen c.betaCap c.qCap k l j:ℤ)

def boxHorner (b : ℤ) (m : ℕ) (f : ℕ → ℤ) :=
  (List.range m).foldr (fun i t => f i + b*t) 0

def BoxSeedLayout.makeRow (c : BoxSeedLayout) (s : List BoxAtom) (k : ℕ) : ℤ :=
  let bits := c.sourceWidth
  let b := c.sourceBase
  let x := c.groupPacked s k + boxLaneBias bits (c.sourceStride*(c.qCap+1))
  let target : ℤ := (1 <<< c.jetWidth : ℕ)
  boxHorner (target^c.jetStride) (c.qCap+1) fun l =>
    let col := (x / ((1 <<< (bits*(c.sourceStride*l)) : ℕ):ℤ))
                 % ((1 <<< (bits*(c.degree+1)) : ℕ):ℤ)
    boxHorner target (c.degree+1) fun j =>
      let lane := (col / ((1 <<< (bits*j) : ℕ):ℤ)) % b - b/2
      c.round lane k l j

theorem box_grouped_raw_eval (c : BoxSeedLayout) (s : List BoxAtom) (k : ℕ) :
    c.groupPacked s k = boxEvalRaw s c.sourceBase c.sourceStride c.betaCap c.qCap k c.degree := by
  unfold BoxSeedLayout.groupPacked
  rw [box_grouped_sum_eq]
  rfl

theorem box_grouped_raw_mass (c : BoxSeedLayout) (s : List BoxAtom) (k : ℕ) :
    c.groupMass s k = boxBoundRaw s c.betaCap c.qCap k c.degree := by
  unfold BoxSeedLayout.groupMass
  rw [box_grouped_sum_eq]
  rfl

end RefinedBMV.AllNCubic.Interior
