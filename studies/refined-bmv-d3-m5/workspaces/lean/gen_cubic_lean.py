"""Regenerate the exact certificate data and applications after the Lean source marker."""
import json
from fractions import Fraction
from math import comb, lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "AllDimCubic.lean"
CERTS = HERE.parent / "assault_cubic"
MARK = "-- BEGIN GENERATED CERTIFICATES"
GENERIC = "{R : Type} [Mul R] [Add R] [Sub R] [Pow R ℕ] [IntCast R] [Zero R]"


def lean_list(items):
    return "[" + ", ".join(items) + "]"


def ldl_rows(block):
    """Use columns of L, combining the given feature basis before clearing denominators."""
    features = block["feature_combinations"]
    rows = []
    for j, pivot in enumerate(block["ldl"]["D"]):
        coeff = {}
        for i in range(j, len(features)):
            v = 1 if i == j else Fraction(block["ldl"]["L"][i][j])
            for k, a in features[i]:
                coeff[k] = coeff.get(k, 0) + v * Fraction(a)
        d = lcm(*(v.denominator for v in coeff.values()))
        f = [(int(d * v), block["feature_degree"] - k, k)
             for k, v in sorted(coeff.items()) if v]
        rows.append((Fraction(pivot) / d**2, f))
    return rows


def right_sum(xs):
    return xs[0] if len(xs) == 1 else xs[0] + " + (" + right_sum(xs[1:]) + ")"


def emit_cert(data):
    n, r = data["degree"], data["root"]
    a, b = (data["common_denominator_powers"][i] for i in (2, 6))
    count = comb(n + 2, 2)
    blocks = data["blocks"]
    rows = list(map(ldl_rows, blocks))
    scale = lcm(*(w.denominator for rs in rows for w, _ in rs))
    assert all(w > 0 and (w * scale).denominator == 1 for rs in rows for w, _ in rs)
    out = [f"namespace Degree{n}", f"private def scale : ℤ := {scale}"]
    cs = [f"({i},{j},{n-i-j})" for i in range(n+1) for j in range(n+1-i)]
    out.append("private def cs : Triples :=\n  " + lean_list(cs))
    for k, rs in enumerate(rows):
        fields = [f"({int(w*scale)}, " + lean_list(f"({v},{i},{j})" for v,i,j in f) + ")"
                  for w, f in rs]
        out.append(f"private def rows{k} : Rows := [\n  " + ",\n  ".join(fields) + "]")
    fterms, gterms, proofs = [], [], []
    for k, block in enumerate(blocks):
        p, q = (block["denominator_powers"][i] for i in (2, 6))
        assert block["denominator_powers"] == [a,a,p,0,b,b,q,0,0]
        m = block["center_power"]
        term = f"(c^{m} * gram c s t rows{k})"
        proof = f"(gram_scale (pow_nonneg hc.le {m}) (gram_rows c rows{k}))"
        for power, base, v, hv in [(p, "(s+t)", "(fun s => s)", "(fun _ hs => hs)"),
                                   (q, "(s^3+t^3)", "(fun s => s^3)", "(fun _ hs => pow_pos hs 3)")]:
            for _ in range(power):
                term = f"({term} / {base})"
                proof = f"(gram_cauchy {proof} {v} {hv})"
        fterms.append(term)
        proofs.append(proof)
        gterms.append(f"(pair {a-p} {b-q} s t * (c^{m} * gram c s t rows{k}))")
    out.append("private def F (c s t : ℝ) :=\n  " + right_sum(fterms))
    out.append(f"private def G {GENERIC} (c s t : R) :=\n  " + right_sum(gterms))
    proof = proofs[-1]
    for p in reversed(proofs[:-1]):
        proof = f"(gram_add {p}\n    {proof})"
    out.append("private theorem gramF (c : ℝ) (hc : 0 < c) : admitsGram (F c) :=\n  " + proof)
    out.append(f"""private theorem clearF (c s t : ℝ) (_hc : 0 < c) (hs : 0 < s) (ht : 0 < t) :
    pair {a} {b} s t * F c s t = G c s t := by
  unfold F G pair
  field_simp""")
    simplify_first_power = "simp only [pow_one] at hd\n  " if r == 1 else ""
    out.append(f"""private def lhs {GENERIC} (x y z : R) :=
  (pair {a} {b} x y * pair {a} {b} y z * pair {a} {b} z x) *
    ((scale : R) * (symSum (x^{r}) (y^{r}) (z^{r}) cs - (({count} : ℤ) : R) * (x*y*z)^{r*n//3}))
private def rhs {GENERIC} (x y z : R) :=
  (y-x)*(z-x)*G x y z + (z-y)*(x-y)*G y z x + (x-z)*(y-z)*G z x y

private theorem identity_check :
    ((lhs (.var 0 : Poly3) (.var 1) (.var 2)).toPoly ==
      (rhs (.var 0 : Poly3) (.var 1) (.var 2)).toPoly) = true := by decide +kernel

private theorem identity_real (x y z : ℝ) : lhs x y z = rhs x y z := by
  have h := polynomial_identity _ _ identity_check (coord x y z)
  simpa only [lhs, rhs, G, pair, eval_add, eval_sub, eval_mul, eval_pow, eval_int,
    eval_symSum, eval_gram, show eval3 (coord x y z) (.var 0) = x by rfl,
    show eval3 (coord x y z) (.var 1) = y by rfl, show eval3 (coord x y z) (.var 2) = z by rfl] using h

private theorem delta (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ({count} : ℝ) * deltaKernel {n} 3 ![x^{r},y^{r},z^{r}] =
      symSum (x^{r}) (y^{r}) (z^{r}) cs - {count} * (x*y*z)^{r*n//3} := by
  exact cubic_delta cs (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) x y z hx hy hz

end Degree{n}

open Degree{n} in
theorem conjectureE_allDim_{n}_3 (d : ℕ) : ConjectureE d {n} 3 := by
  apply {'cubic_root_bound' if r == 3 else 'cubic_bound'} (N := (scale : ℝ) * {count}) (by unfold scale; positivity)
    (center {a} {b} F) (fun c hc => gram_congr _ (gramF c hc))
  intro x y z hx hy hz
  have hd := delta x y z hx hy hz
  {simplify_first_power}rw [mul_assoc, hd]
  apply center_cycle {a} {b} F Degree{n}.G clearF x y z _ hx hy hz
  simpa only [lhs, rhs, Int.cast_ofNat, Nat.cast_ofNat{', pow_one' if r == 1 else ''}] using identity_real x y z

theorem conjectureL_allDim_{n}_3 (d : ℕ) : ConjectureL d {n} 3 :=
  conjectureE_implies_conjectureL (by decide) (conjectureE_allDim_{n}_3 d)

theorem conjectureL_allDim_3_{n} (d : ℕ) : ConjectureL d 3 {n} :=
  conjectureL_symm (conjectureL_allDim_{n}_3 d)""")
    if r == 1:
        out.append(f"""theorem refinedBMV_E_allDim_{n}_3 {{d : ℕ}} (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (((A ^ {n//3} * B) ^ 3).trace).re ≤ (wordAvg {n} 3 A B).re := by
  have h := conjectureE_allDim_{n}_3 d A B hA hB
  simpa only [show (({n} : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = (({n//3} : ℕ) : ℝ) by norm_num,
    CFC.rpow_natCast _ _ hA.nonneg] using h""")
    return "\n\n".join(out)


if __name__ == "__main__":
    summary = json.loads((CERTS / "verification_summary.json").read_text())
    files = {entry["degree"]: entry["certificate"] for entry in summary["rational_gram_ldl"]}
    preamble, _ = SOURCE.read_text().split(MARK, 1)
    code = [emit_cert(json.loads((CERTS / files[n]).read_text())) for n in (15,18,11,13)]
    SOURCE.write_text(preamble + MARK + "\n\n" + "\n\n".join(code) + "\n\nend\nend RefinedBMV\n")
