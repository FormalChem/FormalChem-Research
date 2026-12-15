"""Emit exact Lean dictionaries from the verified extended candidates."""

from fractions import Fraction
import json
import math
from functools import lru_cache
from pathlib import Path


BASE = Path(__file__).resolve().parents[1]
OUTPUT = BASE / "lean/W4Ionization/Universal"


def rat(q):
    value = Fraction(q)
    if value.denominator == 1:
        return str(value.numerator)
    return f"{value.numerator}/{value.denominator}"


SCALE = 1 << 40


def ceil_div(a, b):
    return -((-a)//b)


@lru_cache(maxsize=131072)
def enclosure(cosine, arg):
    p, q = arg.as_integer_ratio()
    steps = 0
    while 4*abs(p) > q:
        q *= 2
        steps += 1
    lo = hi = SCALE
    a = b = SCALE
    if cosine:
        for n in range(1, 7):
            den = q*q*(2*n-1)*(2*n)
            lo, hi = lo*p*p//den, ceil_div(hi*p*p, den)
            if n % 2:
                a -= hi
                b -= lo
            else:
                if n != 6:
                    a += lo
                b += hi
        a, b = max(-SCALE, a), min(SCALE, b)
        for _ in range(steps):
            low = max(0, a, -b)
            high = max(-a, b)
            a, b = max(-SCALE, 2*low**2//SCALE-SCALE), min(SCALE, ceil_div(2*high**2,SCALE)-SCALE)
    else:
        for n in range(1, 11):
            lo, hi = min(lo*p,hi*p)//(q*n), ceil_div(max(lo*p,hi*p),q*n)
            a += lo
            b += hi
        error = ceil_div(2*max(abs(lo),abs(hi))*abs(p),q*11)
        a, b = max(0,a-error), b+error
        for _ in range(steps):
            a, b = a*a//SCALE, ceil_div(b*b,SCALE)
    return a, b


def propose_knots(data):
    s, k = Fraction(data["s"]), Fraction(data["kappa"])
    half = Fraction(1, 2)
    terms = [(0, 2*s, 0, half), (0, 2*(s-1), 0, -k/2),
             (1, 2, 0, half), (1, 2*s+2, 0, half),
             (2, 4, 0, half), (2, 2*s+4, 0, half)]
    for channel, kind, f, w in data["terms"]:
        rate = (s-1) + (Fraction(f) if kind == "exp" else 0)
        terms.append((channel, rate, Fraction(f) if kind == "cos" else 0, -Fraction(w)))
    curvature = sum(abs(c)*(r+abs(f))**2 for _,r,f,c in terms)

    def minimum(u):
        abc = [(1-k)/2, 0, 0]
        for channel,r,f,c in terms:
            e1, e2 = enclosure(False, -r*u)
            c1, c2 = enclosure(True, f*u)
            abc[channel] += c*e1*c1/(SCALE*SCALE)
            abc[0] -= abs(c)*((e2-e1)+(c2-c1))/SCALE
        a, b, c = abc
        t = min(1, max(-1, -b/(3*c))) if c > 0 else (-1 if b > 0 else 1)
        return a + b*t + c*(3*t*t-1)/2

    grid = 4096
    stack = [(0, grid, minimum(Fraction(0)), minimum(Fraction(3)))]
    knots = []
    while stack:
        l, r, fl, fr = stack.pop()
        if min(fl, fr) >= curvature*Fraction(3*(r-l),grid)**2/8:
            knots.append(r)
        else:
            if r-l == 1:
                raise ValueError("insufficient grid")
            m = (l+r)//2
            fm = minimum(Fraction(3*m, grid))
            stack.extend([(m, r, fm, fr), (l, m, fl, fm)])
    return knots


def dictionary_valid(suffix):
    return f"""private theorem dictionary_valid : ∀ d ∈ dictionaryS{suffix}, 0 ≤ d.rate ∧ 0 ≤ d.coefficient := by
  have h : dictionaryS{suffix}.all (fun d => decide (0 ≤ d.rate ∧ 0 ≤ d.coefficient)) = true := by
    decide +kernel
  simpa only [List.all_eq_true,decide_eq_true_eq] using h"""


def energy_bounds(s, k, suffix, validity):
    s_text = rat(s).replace("/", " / ")
    kappa = rat(k).replace("/", " / ")
    exponent = s_text if s.denominator == 1 else f"({s_text})"
    if suffix == "43":
        kernel_exponent = f"(({rat(s)}:ℚ):ℝ)"
        discrete_proof = "\n  discrete_three_channel_bound"
    else:
        kernel_exponent = f"({rat(s)})"
        discrete_proof = " by\n  exact\n    discrete_three_channel_bound"
    return f"""theorem discrete_truncated_s{suffix} {{ι : Type*}} [Fintype ι] (u w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (x : ι → Direction) (hx : ∀ i, directionDot (x i) (x i) = 1) :
    ∑ i, ∑ j, w i*w j*((({rat(k)}:ℚ):ℝ)*Real.cosh (((({rat(s)}:ℚ):ℝ)-1)*|u i-u j|)) ≤
      ∑ i, ∑ j, w i*w j*threeChannelKernel {kernel_exponent} |u i-u j| (directionDot (x i) (x j)) :={discrete_proof} certS{suffix} check_s{suffix} {validity} u w hw x hx

theorem measure_truncated_s{suffix} {{α : Type*}} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (u w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (x : α → Direction) (hx : ∀ a, directionDot (x a) (x a) = 1)
    (hk : Integrable (truncatedDifference ({rat(s)}) ({rat(k)}) u w x) (μ.prod μ))
    (hd : Integrable (fun a => truncatedDifference ({rat(s)}) ({rat(k)}) u w x (a,a)) μ) :
    0 ≤ ∫ p, truncatedDifference ({rat(s)}) ({rat(k)}) u w x p ∂(μ.prod μ) :=
  measure_three_channel_bound μ certS{suffix} check_s{suffix} {validity} u w hw x hx hk hd

theorem beta3D_s{suffix}_ge : ({kappa} : ℝ≥0∞) ≤ beta3D {exponent} := by
  have h := beta3D_ge_of_three_channel (s := ({s_text} : ℚ)) (κ := ({kappa} : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    dictionaryS{suffix} residual_s{suffix}_nonneg {validity}
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  rw [ENNReal.ofReal_div_of_pos (by norm_num)] at h
  norm_num at h
  exact h"""


def emit(exponent, suffix, output=OUTPUT):
    data = json.loads((BASE / "probes/universal_slope_3ch" /
                       f"candidate_{exponent}_extended.json").read_text())
    terms = []
    for channel, kind, frequency, weight in data["terms"]:
        angle = [".mono", ".dipole", ".quadrupole"][channel]
        if kind == "cos":
            rate, osc = "0", rat(frequency)
        elif kind == "exp":
            rate, osc = rat(frequency), "0"
        else:
            raise ValueError(kind)
        terms.append(f"⟨{angle}, {rate}, {osc}, {rat(weight)}⟩")
    s, k = rat(data["s"]), rat(data["kappa"])
    body = ",\n   ".join(terms)
    knots = propose_knots(data)
    blocks = [knots[i:i+8] for i in range(0, len(knots), 8)]
    block_defs = []
    block_checks = []
    start = 0
    series = f"residualTerms ({s}) ({k}) dictionaryS{suffix}"
    for i, block in enumerate(blocks):
        block_defs.append(f"private def knots{i} : List ℚ := [" +
                          ", ".join(rat(Fraction(3*j,4096)) for j in block) + "]")
        block_checks.append(f"private theorem segment{i} : checkCells ({k}) ({series}) "
                            f"(curvature ({series})) ({rat(Fraction(3*block[-1],4096))}) "
                            f"({rat(Fraction(3*start,4096))}) knots{i} = true := by\n  decide +kernel")
        start = block[-1]
    knot_expr = " ++ (".join(f"knots{i}" for i in range(len(blocks))) + ")"*(len(blocks)-1)
    check_proof = "checkCells_append segment0 (" + "".join(
        f"checkCells_append segment{i} (" for i in range(1,len(blocks)-1)) + (
        f"segment{len(blocks)-1}" + ")"*(len(blocks)-1))
    declarations = "\n\n".join(block_defs + block_checks)
    text = f"""import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.ThreeChannelEnergy
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.CoulombLower

namespace W4Ionization.Universal

open MeasureTheory
open scoped ENNReal

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def dictionaryS{suffix} : List DampedTerm :=
  [{body}]

{declarations}

private def directS{suffix} : TaylorCertificate where
  exponent := {s}
  kappa := {k}
  dictionary := dictionaryS{suffix}
  knots := {knot_expr}

def certS{suffix} : ThreeChannelCert := .taylor directS{suffix}

theorem check_s{suffix} : check3ChCert certS{suffix} = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, {check_proof}⟩

theorem residual_s{suffix}_nonneg (u t : ℝ) (hu : 0 ≤ u) (ht : |t| ≤ 1) :
    0 ≤ scaledResidual ({s}) ({k}) dictionaryS{suffix} u t :=
  check3ChCert_sound check_s{suffix} u t hu ht

theorem residual_s{suffix}_tail (u t : ℝ) (hu : 3 ≤ u) (ht : |t| ≤ 1) :
    0 ≤ scaledResidual ({s}) ({k}) dictionaryS{suffix} u t :=
  certified_tail _ _ _ (by decide +kernel) u t hu ht

{dictionary_valid(suffix)}

{energy_bounds(Fraction(s), Fraction(k), suffix, "dictionary_valid")}

end W4Ionization.Universal
"""
    (output / f"CertS{suffix}.lean").write_text(text)


def wave_path(encoded):
    return "[\n    " + ",\n    ".join(f"({h}, {bits})" for h, bits in encoded) + "]"


def emit_split_s43(output, s, k, dict_text, entry_text, curvature, total, encoded, leaves, grid, increment):
    # The four kernel checks meet at the same radius, accumulated error and packed row.
    base = f"""import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.ThreeChannelEnergy

namespace W4Ionization.Universal

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def dictionaryS43 : List DampedTerm :=
  [{dict_text}]

def entriesS43 : List WaveEntry :=
  [{entry_text}]

def curvS43 : ℚ := {rat(curvature)}

def absWeightS43 : ℚ := {rat(total)}

theorem entriesS43_valid : entriesS43.all WaveEntry.check = true := by
  decide +kernel

theorem curvS43_eq : curvature (entriesS43.map WaveEntry.term) = curvS43 := by
  decide +kernel

theorem absWeightS43_eq : absWeight entriesS43 = absWeightS43 := by
  decide +kernel

theorem tailS43_ok : tailCheck ({rat(k)}) (residualTerms ({rat(s)}) ({rat(k)}) dictionaryS43) = true := by
  decide +kernel

theorem termsS43_ok : decide (entriesS43.map WaveEntry.term = residualTerms ({rat(s)}) ({rat(k)}) dictionaryS43) = true := by
  decide +kernel

theorem dictionaryS43_valid : ∀ d ∈ dictionaryS43, 0 ≤ d.rate ∧ 0 ≤ d.coefficient := by
  have h : dictionaryS43.all (fun d => decide (0 ≤ d.rate ∧ 0 ≤ d.coefficient)) = true := by
    decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

end W4Ionization.Universal
"""
    (output / "CertS43Base.lean").write_text(base)
    start_state = "(0) (0) (none)"
    for part in range(1, 5):
        first = len(encoded) * (part - 1) // 4
        stop = len(encoded) * part // 4
        radius = Fraction(3 * leaves[stop - 1][1], grid)
        end_state = f"({rat(radius)}) ({rat(stop * increment)}) (some {encoded[stop - 1][1]})"
        finish = f"(waveEnd {end_state})" if part < 4 else "(fun a _ _ => decide (a = 3))"
        module = f"""import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.CertS43Base

namespace W4Ionization.Universal

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def pathS43_{part} : List WaveStep := {wave_path(encoded[first:stop])}

theorem pathS43_{part}_ok :
    checkWavePath ({rat(k)}) curvS43 absWeightS43 entriesS43 {finish}
      {start_state} pathS43_{part} = true := by
  decide +kernel

end W4Ionization.Universal
"""
        (output / f"CertS43Part{part}.lean").write_text(module)
        start_state = end_state

    module = f"""import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.CertS43Part1
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.CertS43Part2
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.CertS43Part3
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.CertS43Part4
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.CoulombLower

namespace W4Ionization.Universal

open MeasureTheory
open scoped ENNReal

def pathS43 : List WaveStep :=
  pathS43_1 ++ (pathS43_2 ++ (pathS43_3 ++ pathS43_4))

private theorem gridPass : checkWaveGrid ({rat(k)}) entriesS43 pathS43 = true := by
  unfold checkWaveGrid pathS43
  rw [entriesS43_valid, Bool.true_and, curvS43_eq, absWeightS43_eq]
  exact checkWavePath_append pathS43_1_ok
    (checkWavePath_append pathS43_2_ok
      (checkWavePath_append pathS43_3_ok pathS43_4_ok))

def certS43 : ThreeChannelCert := .grid
  {{ exponent := {rat(s)}, kappa := {rat(k)}, dictionary := dictionaryS43,
    waves := entriesS43, path := pathS43 }}

theorem check_s43 : check3ChCert certS43 = true := by
  exact Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨tailS43_ok, termsS43_ok⟩, gridPass⟩

theorem residual_s43_nonneg (u t : ℝ) (hu : 0 ≤ u) (ht : |t| ≤ 1) :
    0 ≤ scaledResidual ({rat(s)}) ({rat(k)}) dictionaryS43 u t :=
  check3ChCert_sound check_s43 u t hu ht

theorem residual_s43_tail (u t : ℝ) (hu : 3 ≤ u) (ht : |t| ≤ 1) :
    0 ≤ scaledResidual ({rat(s)}) ({rat(k)}) dictionaryS43 u t :=
  residual_s43_nonneg u t (by linarith) ht

{energy_bounds(s, k, "43", "dictionaryS43_valid")}

end W4Ionization.Universal
"""
    (output / "CertS43.lean").write_text(module)


def wave_certificate(exponent, suffix, output=OUTPUT):
    data = json.loads((BASE / "probes/universal_slope_3ch" /
                       f"candidate_{exponent}_extended.json").read_text())
    s, k = Fraction(data["s"]), Fraction(data["kappa"])
    half = Fraction(1, 2)
    terms = [(0,2*s,0,half), (0,2*(s-1),0,-k/2),
             (1,2,0,half), (1,2*s+2,0,half), (2,4,0,half), (2,2*s+4,0,half)]
    for l, kind, f, w in data["terms"]:
        terms.append((l,s-1+(Fraction(f) if kind == "exp" else 0),
                      Fraction(f) if kind == "cos" else 0,-Fraction(w)))
    W = 2_000_000_000
    grid = 8192
    rotations = []
    entries = []
    weights = []
    sigma = Fraction(1, 10**9)
    increment = sigma + Fraction(6, SCALE)
    half_pi = Fraction(157079632679489661923,10**20)

    def wave(r, f, u):
        amp = SCALE * math.exp(-float(r*u))
        return math.trunc(amp*math.cos(float(f*u))), math.trunc(amp*math.sin(float(f*u)))

    def component_error(r, arg, guess):
        el, eh = enclosure(False,-r)
        cl, ch = enclosure(True,arg)
        return Fraction(abs(guess*SCALE-el*cl), SCALE**2) + Fraction(eh-el+ch-cl,SCALE)

    for l,r,f,c in terms:
        w = c*W
        if w.denominator != 1:
            raise ValueError("nonintegral scaled coefficient")
        w = int(w)
        weights.append(w)
        shifts = []
        for h in range(6):
            delta = Fraction(3*2**h,grid)
            a,b = wave(r,f,delta)
            error = (component_error(r*delta,f*delta,a) +
                     component_error(r*delta,half_pi-f*delta,b) + Fraction(1,10**20))
            if a*a+b*b > SCALE*SCALE or error > sigma:
                raise ValueError(("rotation",float(error), h, str(f)))
            shifts.append((a,b))
        rotations.append(shifts)
        angle = [".mono", ".dipole", ".quadrupole"][l]
        rotations_lean = ", ".join(f"({a}, {b})" for a,b in shifts)
        entries.append(f"⟨⟨{angle}, {rat(r)}, {rat(f)}, {rat(c)}⟩, {w}, ![{rotations_lean}]⟩")
    M = sum(abs(c)*(r+abs(f))**2 for _,r,f,c in terms)
    total = sum(abs(c) for _,_,_,c in terms)

    @lru_cache(None)
    def row(n):
        u = Fraction(3*n,grid)
        return [wave(r,f,u) for _,r,f,_ in terms]

    @lru_cache(None)
    def lower(n):
        abc = [(1-k)/2,0,0]
        for (l,_,_,_),w,(a,_) in zip(terms,weights,row(n)):
            abc[l] += Fraction(a*w,SCALE*W)
        a,b,c = abc
        t = min(1,max(-1,-b/(3*c))) if c > 0 else (-1 if b>0 else 1)
        return a+b*t+c*(3*t*t-1)/2

    leaves = []
    stack = [(0,grid)]
    while stack:
        a,b = stack.pop()
        delta = Fraction(3*(b-a),grid)
        if (b-a <= 32 and min(lower(a),lower(b)) >=
                M*delta**2/8 + (len(leaves)+1)*increment*total):
            leaves.append((a,b))
        else:
            if b-a == 1:
                raise ValueError(("unresolved leaf",a))
            m = (a+b)//2
            stack.extend([(m,b),(a,m)])
    encoded = []
    for a,b in leaves:
        h = (b-a).bit_length()-1
        re = im = 0
        for j,((x,y),(X,Y),shifts) in enumerate(zip(row(a),row(b),rotations)):
            U,V = shifts[h]
            if abs(X*SCALE-x*U+y*V) + abs(Y*SCALE-x*V-y*U) > 6*SCALE:
                raise ValueError(("rotation residual", a,b,j))
            re |= (X+SCALE) << (42*j)
            im |= (Y+SCALE) << (42*j)
        encoded.append((h, f"⟨0x{re:x}, 0x{im:x}⟩"))
    entry_text = ",\n   ".join(entries)
    original = []
    for channel, kind, f, c in data["terms"]:
        angle = [".mono", ".dipole", ".quadrupole"][channel]
        rate = "0" if kind == "cos" else rat(f)
        freq = rat(f) if kind == "cos" else "0"
        original.append(f"⟨{angle}, {rate}, {freq}, {rat(c)}⟩")
    dict_text = ",\n   ".join(original)
    print(f"s={s}: {len(terms)} damped waves, {len(leaves)} intervals")
    if suffix == "43":
        emit_split_s43(output, s, k, dict_text, entry_text, M, total, encoded, leaves, grid, increment)
        return
    path = wave_path(encoded)
    module = f"""import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.ThreeChannelEnergy
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.CoulombLower

namespace W4Ionization.Universal

open MeasureTheory
open scoped ENNReal

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def dictionaryS{suffix} : List DampedTerm :=
  [{dict_text}]

private def entries : List WaveEntry :=
  [{entry_text}]

private def path : List WaveStep := {path}

private theorem gridPass : checkWaveGrid ({rat(k)}) entries path = true := by
  decide +kernel

def certS{suffix} : ThreeChannelCert := .grid
  {{ exponent := {rat(s)}, kappa := {rat(k)}, dictionary := dictionaryS{suffix},
     waves := entries, path := path }}

theorem check_s{suffix} : check3ChCert certS{suffix} = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide +kernel, by decide +kernel⟩, gridPass⟩

theorem residual_s{suffix}_nonneg (u t : ℝ) (hu : 0 ≤ u) (ht : |t| ≤ 1) :
    0 ≤ scaledResidual ({rat(s)}) ({rat(k)}) dictionaryS{suffix} u t :=
  check3ChCert_sound check_s{suffix} u t hu ht

theorem residual_s{suffix}_tail (u t : ℝ) (hu : 3 ≤ u) (ht : |t| ≤ 1) :
    0 ≤ scaledResidual ({rat(s)}) ({rat(k)}) dictionaryS{suffix} u t :=
  residual_s{suffix}_nonneg u t (by linarith) ht

{dictionary_valid(suffix)}

{energy_bounds(s, k, suffix, "dictionary_valid")}

end W4Ionization.Universal
"""
    (output / f"CertS{suffix}.lean").write_text(module)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("--direct", action="store_true", help="check Taylor enclosures at every knot")
    parser.add_argument("--output", type=Path, default=OUTPUT, help="directory for generated Lean modules")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    generate = emit if args.direct else wave_certificate
    generate("4.0", "40", args.output)
    generate("4.3", "43", args.output)
