"""Round Gram factors and replay the continuum verifier on exact inputs."""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys

sys.path.append(str(Path(__file__).resolve().parent.parent / "m1_all_density"))
from certificate import verify_pi_enclosure

D = 10**9


def fmt12(n):
    q, r = divmod(n, 10**12)
    return f"{q}.{r:012d}"


def prepare(raw, alpha_buffer, h_buffer, short_buffer, short_cutoff=.18):
    if any(b["kind"] != "exchange" and len(b["factors"]) for b in raw["blocks"]):
        raise ValueError("The continuum verifier covers exchange Gram blocks.")
    if "denominator" in raw:
        return raw
    knots = raw["knots"]
    out = dict(denominator=D, alpha=round(D*(raw["alpha"]+alpha_buffer)),
               knots=[], h=[], blocks=[])
    for x, h in zip(knots, raw["h"]):
        extra = h_buffer*max(0, min(1, (1.66-x)/.18))
        extra += short_buffer*max(0, min(1, (short_cutoff-x)/(.75*short_cutoff)))
        node, height = round(D*x), round(D*(max(h, 0)+extra))
        if out["knots"] and node == out["knots"][-1]:
            out["h"][-1] = max(out["h"][-1], height)
        else:
            out["knots"].append(node)
            out["h"].append(height)
    out["h"][-1] = 0
    for b in raw["blocks"]:
        if len(b["factors"]):
            out["blocks"].append(dict(kind=b["kind"], widths=[round(x*D) for x in b["widths"]],
                                      orders=b["orders"],
                                      factors=[[round(x*D) for x in row] for row in b["factors"]]))
    return out


def numbers(data):
    verify_pi_enclosure()
    d = data["denominator"]
    h = [Fraction(v, d) for v in data["h"]]
    u = [Fraction(v, d) for v in data["knots"]]
    radial = sum((y-x)*(a*(2*x+y)+b*(x+2*y))/6 for x,y,a,b in zip(u,u[1:],h,h[1:]))
    upper = Fraction(data["alpha"],d)+Fraction(1420,113)*radial
    places = 10**12
    q, r = divmod(upper.numerator*places, upper.denominator)
    number = q+bool(r)
    # C/[(3/4)(6/pi)^(1/3)] via an exact rational cubed comparison.
    fx_cube = (upper*Fraction(4,3))**3*Fraction(355,678)
    approx = int(float(fx_cube)**(1/3)*places)
    while Fraction(approx, places)**3 < fx_cube:
        approx += 1
    return upper, str(Fraction(number, places)), fmt12(number), fmt12(approx)


def encode(cert):
    k = len(cert["knots"])
    blocks = cert["blocks"]
    values = [cert["denominator"], cert["alpha"], k, len(blocks), *cert["knots"], *cert["h"]]
    for b in blocks:
        values += [len(b["widths"]), len(b["factors"]), *b["widths"], *b["orders"]]
        values += [x for row in b["factors"] for x in row]
    return " ".join(map(str, values))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("input", type=Path)
    p.add_argument("--output", type=Path)
    p.add_argument("--verify", type=Path)
    p.add_argument("--cover", type=Path)
    p.add_argument("--limit", type=int, default=5000000)
    p.add_argument("--ratio", type=float, default=1.25)
    p.add_argument("--jets", action="store_true")
    p.add_argument("--alpha-buffer", type=float, default=.0001)
    p.add_argument("--h-buffer", type=float, default=.00002)
    p.add_argument("--short-buffer", type=float, default=0)
    p.add_argument("--short-cutoff", type=float, default=.18)
    arg = p.parse_args()
    raw = json.loads(arg.input.read_text())
    if "denominator" not in raw:
        from optimize import load
        raw = load(arg.input)
    cert = prepare(raw, arg.alpha_buffer, arg.h_buffer, arg.short_buffer, arg.short_cutoff)
    upper, _, c, fx = numbers(cert)
    print(f"rational objective {upper} <= {c}; F_x <= {fx} if verification succeeds", flush=True)
    if arg.output:
        temporary = arg.output.with_suffix(".partial")
        temporary.write_text(json.dumps(cert, indent=2)+"\n")
        temporary.replace(arg.output)
    if arg.verify:
        subprocess.run([str(arg.verify.resolve()), str(arg.cover or "-"),
                        str(arg.limit), str(arg.ratio), "jets" if arg.jets else "cauchy"], input=encode(cert), text=True, check=True)
        print(f"certified C <= {upper} <= {c}; F_x <= {fx}", flush=True)


if __name__ == "__main__":
    main()
