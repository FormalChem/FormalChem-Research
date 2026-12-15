"""Re-derive the BinaryEdge strict-positivity witnesses directly from the R5
AffineSource payloads (the exact d=3 quartic four-cycle expansion behind
`general_m_frontier_r5`).

Reproduces, from scratch, the same computation as `probes_5b/affine_probe.py`
(`edge` / `determinant` / `exact`) but additionally extracts the *constant
term* (M^0 coefficient) of the first strictly-positive pivot, which is the
witness that makes `> 0` (not merely `>= 0`) hold. No build is performed here.

Run with: <math-cert-venv>/bin/python -B derive_binary_edge_witnesses.py
"""
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROBES = (HERE.parent / "phase5_design" / "probes_5b").resolve()
if str(PROBES) not in sys.path:
    sys.path.insert(0, str(PROBES))

from flint import fmpz_poly as P  # noqa: E402

# `affine_probe` has no import-time side effects beyond defining helpers and
# importing the read-only `finite` / `lean_probe` modules.
from affine_probe import determinant, edge, exact  # noqa: E402


def first_positive_pivot(table):
    """Mirror `affine_probe.exact` while capturing the first nonzero pivot's
    full M-polynomial so its constant term can be read off exactly."""
    work = dict(table)
    for k, (i, p) in enumerate(sorted(table)):
        z = sum(work.values(), P([]))
        if z:
            coeffs = [int(c) for c in z.coeffs()]
            while coeffs and coeffs[-1] == 0:
                coeffs.pop()
            return dict(
                index=k,
                key=[i, p],
                constant_term=(coeffs[0] if coeffs else 0),
                degree=(len(coeffs) - 1 if coeffs else -1),
                coefficients=coeffs,
                nonneg=(min(coeffs) >= 0) if coeffs else True,
                strictly_positive=(coeffs and coeffs[0] > 0),
            )
        del work[i, p]
        for j, q in work:
            work[j, q] *= P([j + q - i - p, j - i])
    return None


def main():
    w1 = edge(1)
    w3 = edge(3)
    det = determinant()

    w1_exact = exact(w1)
    det_exact = exact(det)

    w1_pivot = first_positive_pivot(w1)
    det_pivot = first_positive_pivot(det)

    result = {
        "w1": dict(
            rates=len(w1),
            exact=w1_exact,
            first_positive_pivot=w1_pivot,
            expected_index=5,
            expected_constant_term=276480,
            index_ok=(w1_pivot["index"] == 5),
            constant_term_ok=(w1_pivot["constant_term"] == 276480),
            strictly_positive_ok=bool(w1_pivot["strictly_positive"]),
        ),
        "w3": dict(rates=len(w3), exact=exact(w3)),
        "det": dict(
            rates=len(det),
            exact=det_exact,
            first_positive_pivot=det_pivot,
            expected_index=10,
            expected_constant_term=42807066624000,
            index_ok=(det_pivot["index"] == 10),
            constant_term_ok=(det_pivot["constant_term"] == 42807066624000),
            strictly_positive_ok=bool(det_pivot["strictly_positive"]),
        ),
    }

    out = HERE / "binary_edge_witnesses.json"
    out.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n")

    ok = all(
        [
            result["w1"]["index_ok"],
            result["w1"]["constant_term_ok"],
            result["w1"]["strictly_positive_ok"],
            result["det"]["index_ok"],
            result["det"]["constant_term_ok"],
            result["det"]["strictly_positive_ok"],
        ]
    )
    print(json.dumps(result, indent=2, ensure_ascii=False))
    print("VERDICT:", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
