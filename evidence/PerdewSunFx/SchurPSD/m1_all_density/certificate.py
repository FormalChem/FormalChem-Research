"""Prepare a rational Gram certificate and pass it to the continuum verifier."""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


DENOMINATOR = 10**9


def verify_pi_enclosure():
    def atan_bounds(q, terms):
        partial = sum(Fraction((-1)**n, (2*n+1)*q**(2*n+1)) for n in range(terms))
        adjacent = partial + Fraction((-1)**terms, (2*terms+1)*q**(2*terms+1))
        return min(partial, adjacent), max(partial, adjacent)

    a, b = atan_bounds(5, 24), atan_bounds(239, 24)
    lo, hi = 8*a[0] - 2*b[1], 8*a[1] - 2*b[0]  # Machin's formula for pi/2.
    if not (Fraction(float.fromhex("0x1.921fb54442d18p+0")) < lo < hi
            < Fraction(float.fromhex("0x1.921fb54442d19p+0"))
            < Fraction(355, 226)):
        raise ArithmeticError("pi enclosures do not hold")


def prepare(candidate, alpha_buffer, h_buffer):
    if any(candidate.get("geometry_weights", [])):
        raise ValueError("The verifier does not cover the geometry correction.")
    knots = candidate["knots"]
    return {
        "denominator": DENOMINATOR,
        "edges": [round(x * DENOMINATOR) for x in candidate["edges"]],
        "norms": [round(x * DENOMINATOR) for x in candidate["norms"]],
        "gaussian_widths": [round(x * DENOMINATOR) for x in candidate.get("gaussian_widths", [])],
        "gram_factors": [[round(x * DENOMINATOR) for x in row] for row in candidate["gram_factors"]],
        "alpha": round((candidate["alpha"] + alpha_buffer) * DENOMINATOR),
        "knots": [round(x * DENOMINATOR) for x in knots],
        "h": [round((max(0, y) + h_buffer * max(0, min(1, (1.65 - x) / 0.2))) * DENOMINATOR)
              for x, y in zip(knots, candidate["h"])],
    }


def verify(certificate, executable):
    verify_pi_enclosure()
    fields = ["edges", "norms", "knots", "h"]
    n = len(certificate["norms"])
    is_gaussian = bool(certificate.get("gaussian_widths"))
    if is_gaussian:
        fields[1] = "gaussian_widths"
    k = len(certificate["knots"])
    rank = len(certificate["gram_factors"])
    data = [str(x) for x in (certificate["denominator"], -n if is_gaussian else n, k, rank, certificate["alpha"])]
    for field in fields:
        data.extend(str(x) for x in certificate[field])
    for row in certificate["gram_factors"]:
        data.extend(str(x) for x in row)
    subprocess.run([str(Path(executable).resolve())], input=" ".join(data), text=True, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input")
    parser.add_argument("--output")
    verification = parser.add_mutually_exclusive_group()
    verification.add_argument("--verify", help="Run a compiled verifier.")
    verification.add_argument("--build", action="store_true", help="Compile and run the verifier.")
    parser.add_argument("--alpha-buffer", type=float, default=0.003)
    parser.add_argument("--h-buffer", type=float, default=0.00125)
    args = parser.parse_args()
    data = json.loads(Path(args.input).read_text())
    if "denominator" not in data:
        data = prepare(data, args.alpha_buffer, args.h_buffer)
    if args.verify:
        verify(data, args.verify)
    if args.build:
        directory = Path(__file__).resolve().parent
        with TemporaryDirectory(dir=directory) as temp:
            executable = Path(temp) / "verify_mellin"
            subprocess.run(["g++", "-pipe", "-O3", "-std=c++17", "-ffp-contract=off", "-fno-fast-math",
                            "-Wall", "-Wextra", str(directory / "verify_mellin.cpp"), "-o", str(executable)], check=True)
            verify(data, executable)
    if args.output:
        Path(args.output).write_text(json.dumps(data, indent=2) + "\n")
    d = data["denominator"]
    h = [Fraction(v, d) for v in data["h"]]
    u = [Fraction(v, d) for v in data["knots"]]
    radial = sum(
        (y - x) * (a * (2 * x + y) + b * (x + 2 * y)) / 6
        for x, y, a, b in zip(u, u[1:], h, h[1:])
    )
    upper = Fraction(data["alpha"], d) + Fraction(355, 113) * 4 * radial
    decimal_places = 10**12
    ceiling = (upper.numerator * decimal_places + upper.denominator - 1) // upper.denominator
    whole, fractional = divmod(ceiling, decimal_places)
    label = "C" if args.verify or args.build else "Certificate objective"
    print(f"{label} <= {upper} <= {whole}.{fractional:012d}", flush=True)


if __name__ == "__main__":
    main()
