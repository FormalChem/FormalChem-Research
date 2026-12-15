import Conjectures.CoupledCluster.CCBeH2ContinuousBranchModel

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

namespace W4_CoupledCluster.CCBeH2ContinuousBranch

open CCIntervalNorm CCBeH2ActiveBridge CCBeH2RHFBranch.MO

noncomputable section

structure RealIntegrals where
  h : Orb → Orb → ℝ
  g : Orb → Orb → Orb → Orb → ℝ

/-- Independent chemists' integrals in the frozen-core active space. -/
def entries (a : RealIntegrals) : Fin 27 → ℝ := Fin.append
  (fun i => a.h (hKeys i).1 (hKeys i).2)
  (fun j => let k := gKeys j; a.g k.1 k.2.1 k.2.2.1 k.2.2.2)

def realPoly (a : RealIntegrals) (t : E 6) : E 6 :=
  WithLp.toLp 2 fun j => (jet j 0).eval (entries a) t

variable (I : BeH2ActiveIntegrals)

/-- Integer data in the bridge are in units of 10⁻¹² hartree. -/
def ofInteger : RealIntegrals :=
  ⟨fun p q => hartree (I.h p q), fun p q r s => hartree (I.g p q r s)⟩

private theorem swapFirst (p q r s : Orb) : I.g p q r s = I.g q p r s :=
  (I.symG p q r s).1

private theorem swapPairs (p q r s : Orb) : I.g p q r s = I.g r s p q :=
  (I.symG p q r s).2

private theorem swapLast (p q r s : Orb) : I.g p q r s = I.g p q s r := by
  rw [swapPairs,swapFirst I r,swapPairs]

-- BEGIN ENTRIES
private theorem elem00 : entry I ref ref =
    ((I.h 0 0 + ((I.g 0 0 0 0 - 0) + ((I.g 0 0 1 1 - I.g 0 1 1 0) + ((I.g 0 0 1 1 - 0) + 0)))) + ((I.h 0 0 + ((I.g 0 0 1 1 - 0) + ((I.g 0 0 1 1 - I.g 0 1 1 0) + 0))) + ((I.h 1 1 + ((I.g 1 1 1 1 - 0) + 0)) + ((I.h 1 1 + 0) + 0)))) := rfl
private theorem elem01 : entry I ref (sd 0) =
    (1) * (I.h 0 2 + ((I.g 0 2 0 0 - 0) + ((I.g 0 2 1 1 - I.g 0 1 1 2) + ((I.g 0 2 1 1 - 0) + 0)))) := rfl
private theorem elem02 : entry I ref (sd 1) =
    (1) * (I.h 0 2 + ((I.g 0 2 0 0 - 0) + ((I.g 0 2 1 1 - 0) + ((I.g 0 2 1 1 - I.g 0 1 1 2) + 0)))) := rfl
private theorem elem03 : entry I ref (sd 2) =
    (1) * (I.g 0 2 0 2 - 0) := rfl
private theorem elem04 : entry I ref (sd 3) =
    (1) * (I.g 0 3 0 3 - 0) := rfl
private theorem elem05 : entry I ref (sd 4) =
    (1) * (I.g 1 2 1 2 - 0) := rfl
private theorem elem06 : entry I ref (sd 5) =
    (1) * (I.g 1 3 1 3 - 0) := rfl
private theorem elem07 : entry I ref ta =
    0 := rfl
private theorem elem08 : entry I ref tb =
    0 := rfl
private theorem elem09 : entry I ref topDet =
    0 := rfl
private theorem elem10 : entry I (sd 0) ref =
    (1) * (I.h 2 0 + ((I.g 2 0 0 0 - 0) + ((I.g 2 0 1 1 - I.g 2 1 1 0) + ((I.g 2 0 1 1 - 0) + 0)))) := rfl
private theorem elem11 : entry I (sd 0) (sd 0) =
    ((I.h 0 0 + ((I.g 0 0 1 1 - 0) + ((I.g 0 0 1 1 - I.g 0 1 1 0) + ((I.g 0 0 2 2 - 0) + 0)))) + ((I.h 1 1 + ((I.g 1 1 1 1 - 0) + ((I.g 1 1 2 2 - I.g 1 2 2 1) + 0))) + ((I.h 1 1 + ((I.g 1 1 2 2 - 0) + 0)) + ((I.h 2 2 + 0) + 0)))) := rfl
private theorem elem12 : entry I (sd 0) (sd 1) =
    (-1) * (0 - I.g 0 2 2 0) := rfl
private theorem elem13 : entry I (sd 0) (sd 2) =
    (1) * (I.h 0 2 + ((I.g 0 2 1 1 - 0) + ((I.g 0 2 1 1 - I.g 0 1 1 2) + ((I.g 0 2 2 2 - 0) + 0)))) := rfl
private theorem elem14 : entry I (sd 0) (sd 3) =
    (-1) * (0 - I.g 0 3 2 3) := rfl
private theorem elem15 : entry I (sd 0) (sd 4) =
    (-1) * (I.g 1 0 1 2 - 0) := rfl
private theorem elem16 : entry I (sd 0) (sd 5) =
    0 := rfl
private theorem elem17 : entry I (sd 0) ta =
    (1) * (I.g 1 3 1 3 - 0) := rfl
private theorem elem18 : entry I (sd 0) tb =
    0 := rfl
private theorem elem19 : entry I (sd 0) topDet =
    0 := rfl
private theorem elem20 : entry I (sd 1) ref =
    (1) * (I.h 2 0 + ((I.g 2 0 0 0 - 0) + ((I.g 2 0 1 1 - 0) + ((I.g 2 0 1 1 - I.g 2 1 1 0) + 0)))) := rfl
private theorem elem21 : entry I (sd 1) (sd 0) =
    (-1) * (0 - I.g 0 2 2 0) := rfl
private theorem elem22 : entry I (sd 1) (sd 1) =
    ((I.h 0 0 + ((I.g 0 0 1 1 - I.g 0 1 1 0) + ((I.g 0 0 1 1 - 0) + ((I.g 0 0 2 2 - 0) + 0)))) + ((I.h 1 1 + ((I.g 1 1 1 1 - 0) + ((I.g 1 1 2 2 - 0) + 0))) + ((I.h 1 1 + ((I.g 1 1 2 2 - I.g 1 2 2 1) + 0)) + ((I.h 2 2 + 0) + 0)))) := rfl
private theorem elem23 : entry I (sd 1) (sd 2) =
    (1) * (I.h 0 2 + ((I.g 0 2 1 1 - I.g 0 1 1 2) + ((I.g 0 2 1 1 - 0) + ((I.g 0 2 2 2 - 0) + 0)))) := rfl
private theorem elem24 : entry I (sd 1) (sd 3) =
    (1) * (I.g 0 3 2 3 - 0) := rfl
private theorem elem25 : entry I (sd 1) (sd 4) =
    (1) * (0 - I.g 1 2 1 0) := rfl
private theorem elem26 : entry I (sd 1) (sd 5) =
    0 := rfl
private theorem elem27 : entry I (sd 1) ta =
    0 := rfl
private theorem elem28 : entry I (sd 1) tb =
    (1) * (I.g 1 3 1 3 - 0) := rfl
private theorem elem29 : entry I (sd 1) topDet =
    0 := rfl
private theorem elem30 : entry I (sd 2) ref =
    (1) * (I.g 2 0 2 0 - 0) := rfl
private theorem elem31 : entry I (sd 2) (sd 0) =
    (1) * (I.h 2 0 + ((I.g 2 0 1 1 - 0) + ((I.g 2 0 1 1 - I.g 2 1 1 0) + ((I.g 2 0 2 2 - 0) + 0)))) := rfl
private theorem elem32 : entry I (sd 2) (sd 1) =
    (1) * (I.h 2 0 + ((I.g 2 0 1 1 - I.g 2 1 1 0) + ((I.g 2 0 1 1 - 0) + ((I.g 2 0 2 2 - 0) + 0)))) := rfl
private theorem elem33 : entry I (sd 2) (sd 2) =
    ((I.h 1 1 + ((I.g 1 1 1 1 - 0) + ((I.g 1 1 2 2 - I.g 1 2 2 1) + ((I.g 1 1 2 2 - 0) + 0)))) + ((I.h 1 1 + ((I.g 1 1 2 2 - 0) + ((I.g 1 1 2 2 - I.g 1 2 2 1) + 0))) + ((I.h 2 2 + ((I.g 2 2 2 2 - 0) + 0)) + ((I.h 2 2 + 0) + 0)))) := rfl
private theorem elem34 : entry I (sd 2) (sd 3) =
    (1) * (I.g 2 3 2 3 - 0) := rfl
private theorem elem35 : entry I (sd 2) (sd 4) =
    (1) * (I.g 1 0 1 0 - 0) := rfl
private theorem elem36 : entry I (sd 2) (sd 5) =
    0 := rfl
private theorem elem37 : entry I (sd 2) ta =
    0 := rfl
private theorem elem38 : entry I (sd 2) tb =
    0 := rfl
private theorem elem39 : entry I (sd 2) topDet =
    (1) * (I.g 1 3 1 3 - 0) := rfl
private theorem elem40 : entry I (sd 3) ref =
    (1) * (I.g 3 0 3 0 - 0) := rfl
private theorem elem41 : entry I (sd 3) (sd 0) =
    (-1) * (0 - I.g 3 2 3 0) := rfl
private theorem elem42 : entry I (sd 3) (sd 1) =
    (1) * (I.g 3 0 3 2 - 0) := rfl
private theorem elem43 : entry I (sd 3) (sd 2) =
    (1) * (I.g 3 2 3 2 - 0) := rfl
private theorem elem44 : entry I (sd 3) (sd 3) =
    ((I.h 1 1 + ((I.g 1 1 1 1 - 0) + ((I.g 1 1 3 3 - I.g 1 3 3 1) + ((I.g 1 1 3 3 - 0) + 0)))) + ((I.h 1 1 + ((I.g 1 1 3 3 - 0) + ((I.g 1 1 3 3 - I.g 1 3 3 1) + 0))) + ((I.h 3 3 + ((I.g 3 3 3 3 - 0) + 0)) + ((I.h 3 3 + 0) + 0)))) := rfl
private theorem elem45 : entry I (sd 3) (sd 4) =
    0 := rfl
private theorem elem46 : entry I (sd 3) (sd 5) =
    (1) * (I.g 1 0 1 0 - 0) := rfl
private theorem elem47 : entry I (sd 3) ta =
    (-1) * (0 - I.g 1 2 1 0) := rfl
private theorem elem48 : entry I (sd 3) tb =
    (1) * (I.g 1 0 1 2 - 0) := rfl
private theorem elem49 : entry I (sd 3) topDet =
    (1) * (I.g 1 2 1 2 - 0) := rfl
private theorem elem50 : entry I (sd 4) ref =
    (1) * (I.g 2 1 2 1 - 0) := rfl
private theorem elem51 : entry I (sd 4) (sd 0) =
    (-1) * (I.g 0 1 2 1 - 0) := rfl
private theorem elem52 : entry I (sd 4) (sd 1) =
    (1) * (0 - I.g 0 1 2 1) := rfl
private theorem elem53 : entry I (sd 4) (sd 2) =
    (1) * (I.g 0 1 0 1 - 0) := rfl
private theorem elem54 : entry I (sd 4) (sd 3) =
    0 := rfl
private theorem elem55 : entry I (sd 4) (sd 4) =
    ((I.h 0 0 + ((I.g 0 0 0 0 - 0) + ((I.g 0 0 2 2 - I.g 0 2 2 0) + ((I.g 0 0 2 2 - 0) + 0)))) + ((I.h 0 0 + ((I.g 0 0 2 2 - 0) + ((I.g 0 0 2 2 - I.g 0 2 2 0) + 0))) + ((I.h 2 2 + ((I.g 2 2 2 2 - 0) + 0)) + ((I.h 2 2 + 0) + 0)))) := rfl
private theorem elem56 : entry I (sd 4) (sd 5) =
    (1) * (I.g 2 3 2 3 - 0) := rfl
private theorem elem57 : entry I (sd 4) ta =
    (-1) * (I.g 0 3 2 3 - 0) := rfl
private theorem elem58 : entry I (sd 4) tb =
    (1) * (0 - I.g 0 3 2 3) := rfl
private theorem elem59 : entry I (sd 4) topDet =
    (1) * (I.g 0 3 0 3 - 0) := rfl
private theorem elem60 : entry I (sd 5) ref =
    (1) * (I.g 3 1 3 1 - 0) := rfl
private theorem elem61 : entry I (sd 5) (sd 0) =
    0 := rfl
private theorem elem62 : entry I (sd 5) (sd 1) =
    0 := rfl
private theorem elem63 : entry I (sd 5) (sd 2) =
    0 := rfl
private theorem elem64 : entry I (sd 5) (sd 3) =
    (1) * (I.g 0 1 0 1 - 0) := rfl
private theorem elem65 : entry I (sd 5) (sd 4) =
    (1) * (I.g 3 2 3 2 - 0) := rfl
private theorem elem66 : entry I (sd 5) (sd 5) =
    ((I.h 0 0 + ((I.g 0 0 0 0 - 0) + ((I.g 0 0 3 3 - I.g 0 3 3 0) + ((I.g 0 0 3 3 - 0) + 0)))) + ((I.h 0 0 + ((I.g 0 0 3 3 - 0) + ((I.g 0 0 3 3 - I.g 0 3 3 0) + 0))) + ((I.h 3 3 + ((I.g 3 3 3 3 - 0) + 0)) + ((I.h 3 3 + 0) + 0)))) := rfl
private theorem elem67 : entry I (sd 5) ta =
    (1) * (I.h 0 2 + ((I.g 0 2 0 0 - 0) + ((I.g 0 2 3 3 - I.g 0 3 3 2) + ((I.g 0 2 3 3 - 0) + 0)))) := rfl
private theorem elem68 : entry I (sd 5) tb =
    (1) * (I.h 0 2 + ((I.g 0 2 0 0 - 0) + ((I.g 0 2 3 3 - 0) + ((I.g 0 2 3 3 - I.g 0 3 3 2) + 0)))) := rfl
private theorem elem69 : entry I (sd 5) topDet =
    (1) * (I.g 0 2 0 2 - 0) := rfl

private theorem row0 (a : RealIntegrals) (t : E 6) : realPoly a t 0 =
    (a.h 0 2) + (a.g 0 0 0 2) - (a.g 0 1 1 2) + (a.g 0 2 1 1) + (a.g 0 2 1 1) - ((a.h 0 0) - (a.h 2 2) + (a.g 0 0 0 0) + (a.g 0 0 1 1) + (a.g 0 0 1 1) - (a.g 0 0 2 2) - (a.g 0 1 0 1) - (a.g 1 1 2 2) - (a.g 1 1 2 2) + (a.g 1 2 1 2)) * t 0 + (a.g 0 2 0 2) * t 1 + ((a.h 0 2) - (a.g 0 1 1 2) + (a.g 0 2 1 1) + (a.g 0 2 1 1) + (a.g 0 2 2 2)) * t 2 + (a.g 0 3 2 3) * t 3 - (a.g 0 1 1 2) * t 4 - ((a.h 0 2) + (a.g 0 0 0 2) - (a.g 0 1 1 2) + (a.g 0 2 1 1) + (a.g 0 2 1 1)) * t 0 * t 0 - ((a.g 0 0 0 2) - (a.g 0 2 2 2)) * t 0 * t 1 - (a.g 0 2 0 2) * t 0 * t 2 - (a.g 0 3 0 3) * t 0 * t 3 - (a.g 1 2 1 2) * t 0 * t 4 - (a.g 0 2 0 2) * t 0 * t 0 * t 1 := rfl
private theorem row1 (a : RealIntegrals) (t : E 6) : realPoly a t 1 =
    (a.h 0 2) + (a.g 0 0 0 2) - (a.g 0 1 1 2) + (a.g 0 2 1 1) + (a.g 0 2 1 1) + (a.g 0 2 0 2) * t 0 - ((a.h 0 0) - (a.h 2 2) + (a.g 0 0 0 0) + (a.g 0 0 1 1) + (a.g 0 0 1 1) - (a.g 0 0 2 2) - (a.g 0 1 0 1) - (a.g 1 1 2 2) - (a.g 1 1 2 2) + (a.g 1 2 1 2)) * t 1 + ((a.h 0 2) - (a.g 0 1 1 2) + (a.g 0 2 1 1) + (a.g 0 2 1 1) + (a.g 0 2 2 2)) * t 2 + (a.g 0 3 2 3) * t 3 - (a.g 0 1 1 2) * t 4 - ((a.g 0 0 0 2) - (a.g 0 2 2 2)) * t 0 * t 1 - ((a.h 0 2) + (a.g 0 0 0 2) - (a.g 0 1 1 2) + (a.g 0 2 1 1) + (a.g 0 2 1 1)) * t 1 * t 1 - (a.g 0 2 0 2) * t 1 * t 2 - (a.g 0 3 0 3) * t 1 * t 3 - (a.g 1 2 1 2) * t 1 * t 4 - (a.g 0 2 0 2) * t 0 * t 1 * t 1 := rfl
private theorem row2 (a : RealIntegrals) (t : E 6) : realPoly a t 2 =
    (a.g 0 2 0 2) - ((a.g 0 0 0 2) - (a.g 0 2 2 2)) * t 0 - ((a.g 0 0 0 2) - (a.g 0 2 2 2)) * t 1 - ((a.h 0 0) + (a.h 0 0) - (a.h 2 2) - (a.h 2 2) + (a.g 0 0 0 0) + (a.g 0 0 1 1) + (a.g 0 0 1 1) + (a.g 0 0 1 1) + (a.g 0 0 1 1) - (a.g 0 1 0 1) - (a.g 0 1 0 1) - (a.g 1 1 2 2) - (a.g 1 1 2 2) - (a.g 1 1 2 2) - (a.g 1 1 2 2) + (a.g 1 2 1 2) + (a.g 1 2 1 2) - (a.g 2 2 2 2)) * t 2 + (a.g 2 3 2 3) * t 3 + (a.g 0 1 0 1) * t 4 - (a.g 0 2 0 2) * t 0 * t 0 + ((a.g 0 0 0 0) - (a.g 0 0 2 2) - (a.g 0 0 2 2) + (a.g 2 2 2 2)) * t 0 * t 1 - ((a.h 0 2) + (a.h 0 2) + (a.g 0 0 0 2) - (a.g 0 1 1 2) - (a.g 0 1 1 2) + (a.g 0 2 1 1) + (a.g 0 2 1 1) + (a.g 0 2 1 1) + (a.g 0 2 1 1) + (a.g 0 2 2 2)) * t 0 * t 2 - (a.g 0 3 2 3) * t 0 * t 3 + (a.g 0 1 1 2) * t 0 * t 4 - (a.g 0 2 0 2) * t 1 * t 1 - ((a.h 0 2) + (a.h 0 2) + (a.g 0 0 0 2) - (a.g 0 1 1 2) - (a.g 0 1 1 2) + (a.g 0 2 1 1) + (a.g 0 2 1 1) + (a.g 0 2 1 1) + (a.g 0 2 1 1) + (a.g 0 2 2 2)) * t 1 * t 2 - (a.g 0 3 2 3) * t 1 * t 3 + (a.g 0 1 1 2) * t 1 * t 4 - (a.g 0 2 0 2) * t 2 * t 2 - (a.g 0 3 0 3) * t 2 * t 3 - (a.g 1 2 1 2) * t 2 * t 4 + (a.g 1 3 1 3) * t 3 * t 4 + ((a.g 0 0 0 2) - (a.g 0 2 2 2)) * t 0 * t 0 * t 1 + ((a.g 0 0 0 2) - (a.g 0 2 2 2)) * t 0 * t 1 * t 1 + (a.g 0 3 0 3) * t 0 * t 1 * t 3 + (a.g 1 2 1 2) * t 0 * t 1 * t 4 + (a.g 0 2 0 2) * t 0 * t 0 * t 1 * t 1 := rfl
private theorem row3 (a : RealIntegrals) (t : E 6) : realPoly a t 3 =
    (a.g 0 3 0 3) + (a.g 0 3 2 3) * t 0 + (a.g 0 3 2 3) * t 1 + (a.g 2 3 2 3) * t 2 - ((a.h 0 0) + (a.h 0 0) - (a.h 3 3) - (a.h 3 3) + (a.g 0 0 0 0) + (a.g 0 0 1 1) + (a.g 0 0 1 1) + (a.g 0 0 1 1) + (a.g 0 0 1 1) - (a.g 0 1 0 1) - (a.g 0 1 0 1) - (a.g 1 1 3 3) - (a.g 1 1 3 3) - (a.g 1 1 3 3) - (a.g 1 1 3 3) + (a.g 1 3 1 3) + (a.g 1 3 1 3) - (a.g 3 3 3 3)) * t 3 + (a.g 0 1 0 1) * t 5 + (a.g 2 3 2 3) * t 0 * t 1 - ((a.h 0 2) + (a.g 0 0 0 2) - (a.g 0 1 1 2) + (a.g 0 2 1 1) + (a.g 0 2 1 1)) * t 0 * t 3 + (a.g 0 1 1 2) * t 0 * t 5 - ((a.h 0 2) + (a.g 0 0 0 2) - (a.g 0 1 1 2) + (a.g 0 2 1 1) + (a.g 0 2 1 1)) * t 1 * t 3 + (a.g 0 1 1 2) * t 1 * t 5 - (a.g 0 2 0 2) * t 2 * t 3 + (a.g 1 2 1 2) * t 2 * t 5 - (a.g 0 3 0 3) * t 3 * t 3 - (a.g 1 3 1 3) * t 3 * t 5 - (a.g 0 2 0 2) * t 0 * t 1 * t 3 + (a.g 1 2 1 2) * t 0 * t 1 * t 5 := rfl
private theorem row4 (a : RealIntegrals) (t : E 6) : realPoly a t 4 =
    (a.g 1 2 1 2) - (a.g 0 1 1 2) * t 0 - (a.g 0 1 1 2) * t 1 + (a.g 0 1 0 1) * t 2 - ((a.h 1 1) + (a.h 1 1) - (a.h 2 2) - (a.h 2 2) + (a.g 0 0 1 1) + (a.g 0 0 1 1) + (a.g 0 0 1 1) + (a.g 0 0 1 1) - (a.g 0 0 2 2) - (a.g 0 0 2 2) - (a.g 0 0 2 2) - (a.g 0 0 2 2) - (a.g 0 1 0 1) - (a.g 0 1 0 1) + (a.g 0 2 0 2) + (a.g 0 2 0 2) + (a.g 1 1 1 1) - (a.g 2 2 2 2)) * t 4 + (a.g 2 3 2 3) * t 5 + (a.g 0 1 0 1) * t 0 * t 1 - ((a.h 0 2) + (a.g 0 0 0 2) - (a.g 0 1 1 2) + (a.g 0 2 1 1) + (a.g 0 2 1 1)) * t 0 * t 4 - (a.g 0 3 2 3) * t 0 * t 5 - ((a.h 0 2) + (a.g 0 0 0 2) - (a.g 0 1 1 2) + (a.g 0 2 1 1) + (a.g 0 2 1 1)) * t 1 * t 4 - (a.g 0 3 2 3) * t 1 * t 5 - (a.g 0 2 0 2) * t 2 * t 4 + (a.g 0 3 0 3) * t 2 * t 5 - (a.g 1 2 1 2) * t 4 * t 4 - (a.g 1 3 1 3) * t 4 * t 5 - (a.g 0 2 0 2) * t 0 * t 1 * t 4 + (a.g 0 3 0 3) * t 0 * t 1 * t 5 := rfl
private theorem row5 (a : RealIntegrals) (t : E 6) : realPoly a t 5 =
    (a.g 1 3 1 3) + (a.g 0 1 0 1) * t 3 + (a.g 2 3 2 3) * t 4 - ((a.h 1 1) + (a.h 1 1) - (a.h 3 3) - (a.h 3 3) + (a.g 0 0 1 1) + (a.g 0 0 1 1) + (a.g 0 0 1 1) + (a.g 0 0 1 1) - (a.g 0 0 3 3) - (a.g 0 0 3 3) - (a.g 0 0 3 3) - (a.g 0 0 3 3) - (a.g 0 1 0 1) - (a.g 0 1 0 1) + (a.g 0 3 0 3) + (a.g 0 3 0 3) + (a.g 1 1 1 1) - (a.g 3 3 3 3)) * t 5 + ((a.g 0 1 1 2) - (a.g 0 2 1 1) - (a.g 0 2 1 1) + (a.g 0 2 3 3) + (a.g 0 2 3 3) - (a.g 0 3 2 3)) * t 0 * t 5 + ((a.g 0 1 1 2) - (a.g 0 2 1 1) - (a.g 0 2 1 1) + (a.g 0 2 3 3) + (a.g 0 2 3 3) - (a.g 0 3 2 3)) * t 1 * t 5 + (a.g 0 2 0 2) * t 3 * t 4 - (a.g 0 3 0 3) * t 3 * t 5 - (a.g 1 2 1 2) * t 4 * t 5 - (a.g 1 3 1 3) * t 5 * t 5 := rfl
-- END ENTRIES

/-- Agreement on every integral table, at arbitrary real amplitudes. -/
theorem beh2ContinuousCCSD_eq_bridge (t : E 6) :
    realPoly (ofInteger I) t = beh2Poly6 I t := by
  ext j
  fin_cases j <;>
    simp [row0, row1, row2, row3, row4, row5, ofInteger, beh2Poly6, ci, hop, Fin.sum_univ_six,
      elem00, elem01, elem02, elem03, elem04, elem05, elem06, elem07, elem08, elem09,
      elem10, elem11, elem12, elem13, elem14, elem15, elem16, elem17, elem18, elem19,
      elem20, elem21, elem22, elem23, elem24, elem25, elem26, elem27, elem28, elem29,
      elem30, elem31, elem32, elem33, elem34, elem35, elem36, elem37, elem38, elem39,
      elem40, elem41, elem42, elem43, elem44, elem45, elem46, elem47, elem48, elem49,
      elem50, elem51, elem52, elem53, elem54, elem55, elem56, elem57, elem58, elem59,
      elem60, elem61, elem62, elem63, elem64, elem65, elem66, elem67, elem68, elem69,
      I.symH, swapFirst, swapLast, swapPairs, hartree] <;> ring

/-- Keeping the integer units in the real input multiplies the entire
residual by the integral scale, independently of the amplitudes. -/
theorem beh2ContinuousCCSD_raw_cast (t : E 6) :
    realPoly ⟨fun p q => (I.h p q : ℝ),fun p q r s => (I.g p q r s : ℝ)⟩ t =
      (scale : ℝ) • beh2Poly6 I t := by
  rw [← beh2ContinuousCCSD_eq_bridge]
  ext j
  fin_cases j <;>
    simp [row0, row1, row2, row3, row4, row5, ofInteger, hartree, scale] <;> ring

end
end W4_CoupledCluster.CCBeH2ContinuousBranch
