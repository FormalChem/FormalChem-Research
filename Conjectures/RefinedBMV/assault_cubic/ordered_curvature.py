import argparse
import json

from flint import fmpz_mpoly_ctx

from upper_kernel import mixed_terms


def ordered_polynomials(degree, root, normalization):
    ctx = fmpz_mpoly_ctx.get(("a", "u", "v"))
    a, u, v = ctx.gens()
    x, y = a+u, a+u+v

    def polynomials(terms, dx=0, dy=0):
        entries = {}
        for (i, j, k), coefficient in terms:
            key = (i, j, k)
            entries[key] = entries.get(key, 0) + coefficient*(j if dx else 1)*(k if dy else 1)
        return ctx.from_dict(entries).compose(a, x, y)

    mixed, first, second, weight1, weight2 = mixed_terms(degree, root)
    d, dx, dy, dxy = (polynomials(mixed, i, j) for i, j in ((0, 0), (1, 0), (0, 1), (1, 1)))
    h, hy = polynomials(first), polynomials(first, dy=1)
    j, jx, jy, jxy = (polynomials(second, i, k) for i, k in ((0, 0), (1, 0), (0, 1), (1, 1)))
    q, qx, qy, qxy = h*j, h*jx, h*jy+hy*j, h*jxy+hy*jx
    if normalization == "defect":
        w, wx = polynomials(weight1), polynomials(weight1, dx=1)
        r, ry = polynomials(weight2), polynomials(weight2, dy=1)
    else:
        w = r = 1
        wx = ry = root*degree
    z = -(4*w*r*dxy - 2*w*ry*dx - 2*r*wx*dy + wx*ry*d)
    p = -(w*r*(2*q*qxy-qx*qy) - w*ry*q*qx - r*wx*q*qy + wx*ry*q*q)
    gap = (u+v)*v
    p, rem = divmod(p, gap**3)
    assert not rem
    q, rem = divmod(q, gap**2)
    assert not rem
    return z, p, z*z*q**3-p*p


def coefficient_summary(polynomial):
    entries = list(polynomial.terms())
    negatives = [list(key) for key, c in entries if c < 0]
    return {"coefficients": len(entries), "negative_coefficients": len(negatives),
            "first_negative_exponents": negatives[:8]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("degrees", type=int, nargs="+")
    parser.add_argument("--cube-root", action="store_true")
    parser.add_argument("--normalization", choices=("monomial", "defect"), default="monomial")
    args = parser.parse_args()
    records = [{"degree": n, "root_substitution": root, "normalization": args.normalization,
                "negative_Z": coefficient_summary(z), "negative_P_without_gaps": coefficient_summary(p),
                "squared_difference": coefficient_summary(square)}
               for n in args.degrees for root in [3 if args.cube_root or n % 3 else 1]
               for z, p, square in [ordered_polynomials(n, root, args.normalization)]]
    print(json.dumps(records, indent=2))
