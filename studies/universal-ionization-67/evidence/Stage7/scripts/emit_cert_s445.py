"""Generate the Lean wave certificate for the four-channel s = 4.45 bound."""

import argparse
from fractions import Fraction
from functools import cache
import json
import math
from pathlib import Path

from emit_universal_certs import BASE, OUTPUT, SCALE, enclosure, rat


SOURCE = BASE / "probes/universal_break_1052/channel_4_4.45.json"
WEIGHT_SCALE = 10_000_000_000
GRID = 8192
INCREMENT = Fraction(1, 10**9) + Fraction(6, SCALE)
PARTS = 4
FAST_RATE = Fraction(69, 20)


def bernstein_positive(coefficients, margin, depth=16):
    if min(coefficients) >= margin:
        return True
    a, b, c, d = coefficients
    if depth == 0 or min(a, d) < margin:
        return False
    mid = a + 3*b + 3*c + d
    return (
        bernstein_positive((8*a, 4*(a+b), 2*(a+2*b+c), mid), 8*margin, depth-1)
        and bernstein_positive((mid, 2*(b+2*c+d), 4*(c+d), 8*d), 8*margin, depth-1)
    )


def scaled_weight(coefficient):
    value = coefficient * WEIGHT_SCALE
    if value.denominator != 1:
        raise ValueError(f"Nonintegral wave weight for {coefficient}")
    return value.numerator


def propose_path(waves, kappa, curvature, total_weight):
    # Floating point only proposes fixed-point phases. The Lean checker validates
    # the rotations, every transition, and both endpoints of every accepted cell.
    @cache
    def row(index):
        u = Fraction(3*index, GRID)
        return [phase(rate, frequency, u) for _, rate, frequency, _ in waves]

    @cache
    def ordinates(index):
        sums = [0]*4
        for (degree, _, _, coefficient), (real, _) in zip(waves, row(index), strict=True):
            sums[degree] += scaled_weight(coefficient)*real
        a, b, c, d = sums
        return (3*a-3*b+3*c-3*d, 3*a-b-3*c+9*d, 3*a+b-3*c-9*d, 3*a+3*b+3*c+3*d)

    leaves = []
    stack = [(0, GRID)]
    while stack:
        a, b = stack.pop()
        width = b-a
        if width <= 32:
            error = len(leaves)*INCREMENT
            u = Fraction(3*a, GRID)
            bound = sum(weight*Fraction(enclosure(False, -rate*u)[1], SCALE)
                        for weight, rate in zip(curvature, (2, FAST_RATE), strict=True))
            penalty = bound*Fraction(3*width, GRID)**2/8

            def accept(index, error):
                target = 3*WEIGHT_SCALE*SCALE*(penalty+error*total_weight-(1-kappa)/2)
                return bernstein_positive(ordinates(index), math.ceil(target))

            if accept(a, error) and accept(b, error+INCREMENT):
                leaves.append((a, b))
                continue
        if width == 1:
            raise ValueError(f"Wave interval could not be certified at grid index {a}")
        middle = (a+b)//2
        stack.extend([(middle, b), (a, middle)])

    encoded = []
    for a, b in leaves:
        jump = (b-a).bit_length()-1
        real = imag = 0
        for j, (x, y) in enumerate(row(b)):
            real |= (x+SCALE) << (42*j)
            imag |= (y+SCALE) << (42*j)
        encoded.append((jump, f"⟨0x{real:x}, 0x{imag:x}⟩", Fraction(3*b, GRID)))
    return encoded


def phase(rate, frequency, u):
    magnitude = SCALE*math.exp(-float(rate*u))
    angle = float(frequency*u)
    return math.trunc(magnitude*math.cos(angle)), math.trunc(magnitude*math.sin(angle))


def lean_term(term):
    degree, rate, frequency, weight = term
    return f"⟨{degree}, {rat(rate)}, {rat(frequency)}, {rat(weight)}⟩"


def lean_entry(term):
    _, rate, frequency, coefficient = term
    rotations = [phase(rate, frequency, Fraction(3*2**j, GRID)) for j in range(6)]
    shifts = ", ".join(f"({x}, {y})" for x, y in rotations)
    return f"⟨{lean_term(term)}, {scaled_weight(coefficient)}, ![{shifts}]⟩"


def emit(output):
    data = json.loads(SOURCE.read_text())
    s, kappa = Fraction(data["s"]), Fraction(data["kappa"])
    if (s, kappa, data["channels"]) != (Fraction(89, 20), Fraction(94807, 100000), 4):
        raise ValueError("The source does not match the s = 4.45 four-channel theorem")
    half = Fraction(1, 2)
    dictionary = []
    for degree, kind, arg, weight in data["terms"]:
        value, coefficient = Fraction(arg), Fraction(weight)
        if not (0 <= degree < 4 and kind in {"cos", "exp"} and min(value, coefficient) >= 0):
            raise ValueError(f"Invalid certificate term {(degree, kind, arg, weight)}")
        rate, frequency = (value, 0) if kind == "exp" else (0, value)
        dictionary.append((degree, rate, frequency, coefficient))
    waves = [(0, 2*s, 0, half), (0, 2*(s-1), 0, -kappa*half)]
    for degree in range(1, 4):
        waves.extend([(degree, 2*degree, 0, half), (degree, 2*s+2*degree, 0, half)])
    waves.extend((l, r+s-1, f, -c) for l, r, f, c in dictionary)
    slow, fast = 0, 0
    for _, r, f, c in waves:
        weight = abs(c)*(r+abs(f))**2
        if r < FAST_RATE:
            slow += weight
        else:
            fast += weight
    curvature = (slow, fast)
    total = sum(abs(c) for _, _, _, c in waves)
    path = propose_path(waves, kappa, curvature, total)
    print(f"s={s}, kappa={kappa}, dictionary terms={len(dictionary)}, waves={len(waves)}, "
          f"Lean intervals={len(path)}, source intervals={data['proof']['compact_leaves']}")
    output.mkdir(parents=True, exist_ok=True)

    def write(module, source):
        (output / f"{module}.lean").write_text(source, encoding="utf-8")

    dictionary_text = ",\n   ".join(map(lean_term, dictionary))
    entries_text = ",\n   ".join(map(lean_entry, waves))
    exponent, bound = rat(s), rat(kappa)
    write("CertS445Base", f"""import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.FourChannelArith

namespace W4Ionization.Universal

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def dictionaryS445 : List FourTerm :=
  [{dictionary_text}]

def entriesS445 : List FourChannel.Entry :=
  [{entries_text}]

def curvatureS445 : ℚ × ℚ := ({rat(slow)}, {rat(fast)})

def absWeightS445 : ℚ := {rat(total)}

theorem entriesS445_valid : entriesS445.all FourChannel.Entry.check = true := by
  decide +kernel

theorem curvatureS445_eq :
    FourChannel.curvature (entriesS445.map FourChannel.Entry.term) = curvatureS445 := by
  decide +kernel

theorem absWeightS445_eq : FourChannel.absWeight entriesS445 = absWeightS445 := by
  decide +kernel

theorem tailS445_ok :
    FourChannel.tailCheck ({bound}) (fourResidualTerms ({exponent}) ({bound}) dictionaryS445) = true := by
  decide +kernel

theorem termsS445_ok :
    decide (entriesS445.map FourChannel.Entry.term =
      fourResidualTerms ({exponent}) ({bound}) dictionaryS445) = true := by
  decide +kernel

theorem dictionaryS445_valid : ∀ d ∈ dictionaryS445, 0 ≤ d.rate ∧ 0 ≤ d.coefficient := by
  have h : dictionaryS445.all (fun d => decide (0 ≤ d.rate ∧ 0 ≤ d.coefficient)) = true := by
    decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

end W4Ionization.Universal
""")
    state = "0 0 none"
    imports, paths, proofs = [], [], []
    for part in range(1, PARTS+1):
        module = f"CertS445Part{part}"
        first = len(path)*(part-1)//PARTS
        stop = len(path)*part//PARTS
        _, row, radius = path[stop-1]
        end_state = f"({rat(radius)}) ({rat(stop*INCREMENT)}) (some {row})"
        finish = f"(waveEnd {end_state})" if part < PARTS else "(fun a _ _ => decide (a = 3))"
        name = f"pathS445_{part}"
        steps = ",\n    ".join(f"({jump}, {row})" for jump, row, _ in path[first:stop])
        write(module, f"""import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.CertS445Base

namespace W4Ionization.Universal

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def {name} : List WaveStep := [
    {steps}]

theorem {name}_ok :
    FourChannel.checkWavePath ({bound}) absWeightS445 curvatureS445 entriesS445 {finish}
      {state} {name} = true := by
  decide +kernel

end W4Ionization.Universal
""")
        imports.append(f"import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.{module}")
        paths.append(name)
        proofs.append(f"{name}_ok")
        state = end_state

    path_text = paths[-1]
    proof_text = proofs[-1]
    for name, proof in reversed(list(zip(paths[:-1], proofs[:-1], strict=True))):
        path_text = f"{name} ++ ({path_text})"
        proof_text = f"FourChannel.checkWavePath_append {proof}\n    ({proof_text})"
    imports_text = "\n".join(imports)
    write("CertS445", f"""{imports_text}
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.FourChannelLower
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.HPSAlgebraS445
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.VariationalBridge

namespace W4Ionization.Universal

open scoped ENNReal

private def pathS445 : List WaveStep := {path_text}

private theorem gridS445_pass : FourChannel.checkWaveGrid ({bound}) entriesS445 pathS445 = true := by
  unfold FourChannel.checkWaveGrid pathS445
  rw [entriesS445_valid, Bool.true_and, curvatureS445_eq, absWeightS445_eq]
  exact {proof_text}

def certS445 : FourChannel.Certificate :=
  {{ exponent := {exponent}, kappa := {bound}, dictionary := dictionaryS445,
    waves := entriesS445, path := pathS445 }}

theorem check_s445 : FourChannel.checkWaveCert certS445 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨tailS445_ok, termsS445_ok⟩, gridS445_pass⟩

theorem residual_s445_nonneg (u t : ℝ) (hu : 0 ≤ u) (ht : |t| ≤ 1) :
    0 ≤ scaledFourResidual ({exponent}) ({bound}) dictionaryS445 u t :=
  FourChannel.checkWaveCert_sound certS445 check_s445 u t hu ht

theorem beta3D_s445_ge_ennreal : ({bound} : ℝ≥0∞) ≤ beta3D ({exponent}) := by
  have h := beta3D_ge_of_four_channel (s := ({exponent} : ℚ)) (κ := ({bound} : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    dictionaryS445 residual_s445_nonneg dictionaryS445_valid
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  rw [ENNReal.ofReal_div_of_pos (by norm_num)] at h
  norm_num at h
  exact h

theorem beta3D_s445_ge : ({bound} : ℝ) ≤ (beta3D ({exponent})).toReal := by
  have hfinite := (variational_ceiling_bound ({exponent}) (by norm_num)).trans_lt
    (show (4769/5000 : ℝ≥0∞) < ⊤ from ENNReal.div_lt_top (by simp) (by norm_num))
  have h : ENNReal.ofReal ({bound} : ℝ) ≤ beta3D ({exponent}) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simpa using beta3D_s445_ge_ennreal
  exact (ENNReal.ofReal_le_iff_le_toReal hfinite.ne).mp h

theorem fermion_ionization_s445_Z1_of_beta3D {{Z β A : ℝ}} {{N : ℕ}} (hz : 1 ≤ Z)
    (inp : HPSAtomInputS445 Z N β A) (hβ : (beta3D ({exponent})).toReal ≤ β) :
    (N : ℝ) < (100000 / 94807 : ℝ) * Z + (34 / 5 : ℝ) * Z ^ ((1 : ℝ) / 3) :=
  fermion_ionization_s445_Z1 hz inp (beta3D_s445_ge.trans hβ)

end W4Ionization.Universal
""")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=OUTPUT)
    emit(parser.parse_args().output)
