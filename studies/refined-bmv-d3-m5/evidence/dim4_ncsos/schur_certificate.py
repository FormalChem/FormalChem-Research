"""Exact cubic coefficient and counterexample verification.

D(x,y,z) = sum(x^3) + sum_sym(x^2*y) - 9*x*y*z.
F = (1/3) sum_{ijk} D(a_i,a_j,a_k) B_ij B_jk B_ki.
K_c(s,t) = c*u_c(s)*u_c(t) + 8*w_c(s)*w_c(t)/(s+t),
u_c(s) = (c+3*s)/(c+s), w_c(s) = s^2/(c+s), with 0/0 = 0.
D(x,y,z) = sum_cyclic (y-x)*(z-x)*K_x(y,z).

v_i(j) = (a_j-a_i)*B_ji.
F = sum_i v_i^* (B Hadamard K_{a_i}) v_i
  = sum_i (a_i * ||B^(1/2) diag(u_{a_i}) v_i||^2
      + 8 * integral_0^infinity ||B^(1/2) diag(w_{a_i} exp(-t*a)) v_i||^2 dt).

If F=0, group each vanishing integral by distinct positive eigenvalues r.
Linear independence of exp(-t*r) gives B^(1/2) P_r B e_i = 0 for r != a_i.
Taking the inner product with B^(1/2)e_i gives ||P_r B e_i||^2 = 0.
Hermiticity also covers all cross-eigenspace entries incident to the zero eigenspace.
Thus F=0 iff AB=BA, and on the PSD trace-one slice the minimum is zero.

Delta = D/10. In d=4, Amean - Tr((AB)^3) equals
  3*sum_{p != q} Delta(a_p,a_p,a_q) B_pp |B_pq|^2
  + 6*sum_{i<j<k} Delta(a_i,a_j,a_k) Re(B_ij B_jk B_ki),
where 10*Delta(p,p,q) = (p-q)^2*(4*p+q).
The quadratic form for center i allocates the diagonal term j=k to the
ordered pair with singleton i and repeated j. Its off-diagonal entries
allocate the triangle terms incident to i. All three centered allocations
of a triangle sum to its original coefficient.

For A=exp(H), B=exp(K), Araki--Lieb--Thirring gives
Tr((exp(3*H/N) exp(3*K/N))^N) <= Tr((A B)^3) for N >= 3,
by taking power N/3 with outer trace power 3. The Lie--Trotter limit
gives Tr(exp(3*H+3*K)) <= Tr((A B)^3) <= Amean.
"""

from fractions import Fraction
from itertools import combinations, permutations, product
import json

import numpy as np


SOURCE_REF = "131bffa85f7409708215064b652bafc68b95fcdb"
SOURCE_URL = f"https://github.com/the-omega-institute/trureturing/blob/{SOURCE_REF}/D5/S3/Quantum/Analysis"
WORD_EXPONENTS = ((3, 0, 0), (2, 1, 0), (2, 0, 1), (1, 1, 1))
PSD_SAMPLE_COUNT = 64
SEED = 20261210


def defect(x, y, z):
    return x**3 + y**3 + z**3 + (x+y)*(y+z)*(z+x) - 11*x*y*z


def scaled_kernel(c, s, t):
    # (c+s)(s+t)(t+c) * K_c(s,t).
    return c*(c+3*s)*(c+3*t)*(s+t) + 8*s*s*t*t


def ratio(num, den):
    return num / den if den else 0


def kernel(c, s, t):
    return (c * ratio(c+3*s, c+s) * ratio(c+3*t, c+t)
            + 8 * ratio(ratio(s*s, c+s) * ratio(t*t, c+t), s+t))


def verify_coefficient_identities():
    # Once denominators are cleared, each polynomial has degree at most 6
    # in each variable. Seven distinct nodes per axis determine it exactly.
    for x, y, z in product(range(1, 8), repeat=3):
        assert defect(x, y, z) * (x+y)*(y+z)*(z+x) == (
            (y-x)*(z-x)*scaled_kernel(x, y, z)
            + (z-y)*(x-y)*scaled_kernel(y, z, x)
            + (x-z)*(y-z)*scaled_kernel(z, x, y)
        )
        complete_cubic = sum(x**i*y**j*z**(3-i-j) for i in range(4) for j in range(4-i))
        assert defect(x, y, z) == complete_cubic - 10*x*y*z
    for x, y, z in product(map(Fraction, range(7)), repeat=3):
        assert defect(x, y, z) == (
            (y-x)*(z-x)*kernel(x, y, z)
            + (z-y)*(x-y)*kernel(y, z, x)
            + (x-z)*(y-z)*kernel(z, x, y)
        )
        assert defect(x, x, y) == (x-y)**2 * (4*x+y)
        assert kernel(x, y, y) == x + 4*y
    return {
        "cleared_denominators_polynomial_degree_per_variable_at_most": 6,
        "exact_positive_grid_points": 343,
        "exact_rational_grid_points_including_zero": 343,
    }


def traces(a, b):
    powers_a = [np.diag(a**i) for i in range(4)]
    return [np.trace(powers_a[i] @ b @ powers_a[j] @ b @ powers_a[k] @ b)
            for i, j, k in WORD_EXPONENTS]


def gap(word_traces):
    return sum(word_traces[:3]) - 3*word_traces[3]


def path_gap(a, b):
    d = len(a)
    pairs = sum(defect(a[i], a[i], a[j]) * b[i, i] * b[i, j] * b[j, i]
                for i, j in permutations(range(d), 2))
    triangles = sum(defect(a[i], a[j], a[k]) * (b[i, j]*b[j, k]*b[k, i]).real
                    for i, j, k in combinations(range(d), 3))
    return (pairs + 2*triangles).real


def mixed_counterexample():
    b = np.array([[1669, 18, 2], [18, 1, Fraction(-7, 8)], [2, Fraction(-7, 8), 1]], dtype=object)
    # Leading principal minors for Sylvester's criterion.
    determinant = sum(b[0, i] * (b[1, j]*b[2, k] - b[1, k]*b[2, j])
                      for i, j, k in ((0, 1, 2), (1, 2, 0), (2, 0, 1)))
    leading_minors = [b[0, 0], b[0, 0]*b[1, 1] - b[0, 1]**2, determinant]
    assert leading_minors == [1669, 1345, Fraction(11, 64)]
    examples = []
    for shift in (Fraction(0), Fraction(1, 100000)):
        a = np.array([shift, 1+shift, 4+shift], dtype=object)
        word_traces = traces(a, b)
        mixed = word_traces[1] + word_traces[2] - 2*word_traces[3]
        assert mixed < 0 < gap(word_traces)
        assert gap(word_traces) == path_gap(a, b)
        assert sum(
            (a[j]-a[i])*(a[k]-a[i])*kernel(a[i], a[j], a[k])*b[i, j]*b[j, k]*b[k, i]
            for i, j, k in product(range(3), repeat=3)
        ) == gap(word_traces)
        examples.append({
            "diagonal_A": list(map(str, a)),
            "word_traces": list(map(str, word_traces)),
            "lieb_thirring_gap": str(word_traces[0]-word_traces[3]),
            "mixed_gap": str(mixed),
            "F": str(gap(word_traces)),
            "four_dimensional_extension": "A direct_sum [1], B direct_sum [1]",
        })
    assert examples[0]["mixed_gap"] == "-995/32"
    return {"B": [list(map(str, row)) for row in b],
            "B_leading_principal_minors": list(map(str, leading_minors)), "examples": examples}


def centered_gap(a, b):
    value = 0.0
    min_kernel_eigenvalue = np.inf
    for i, c in enumerate(a):
        sums = c+a
        u = np.divide(c+3*a, sums, out=np.zeros_like(a), where=sums != 0)
        w = np.divide(a*a, sums, out=np.zeros_like(a), where=sums != 0)
        pair_sum = a[:, None] + a[None, :]
        cauchy = np.divide(np.outer(w, w), pair_sum, out=np.zeros_like(b.real), where=pair_sum != 0)
        k = c*np.outer(u, u) + 8*cauchy
        min_kernel_eigenvalue = min(min_kernel_eigenvalue, np.linalg.eigvalsh(k)[0])
        v = (a-c)*b[:, i]
        value += (v.conj() @ (k*b) @ v).real
    return value, min_kernel_eigenvalue


def numerical_crosscheck():
    rng = np.random.default_rng(SEED)
    results = {}
    for d in (3, 4, 8):
        max_path_error = max_centered_error = 0.0
        min_gap = min_kernel_eigenvalue = np.inf
        count = 0
        for rank, complex_case in product((1, 2, d), (False, True)):
            for sample in range(PSD_SAMPLE_COUNT):
                a = np.sort(rng.random(d))
                a[-1] = 1
                if sample % 2 == 0:
                    a[0] = 0
                if sample % 4 == 0:
                    a[1] = a[0]
                v = rng.normal(size=(d, rank))
                if complex_case:
                    v = v + 1j*rng.normal(size=(d, rank))
                b = v @ v.conj().T
                b /= np.trace(b).real
                trace_value = gap(traces(a, b)).real
                path_value = path_gap(a, b)
                centered_value, kernel_min = centered_gap(a, b)
                max_path_error = max(max_path_error, abs(trace_value-path_value))
                max_centered_error = max(max_centered_error, abs(trace_value-centered_value))
                min_gap = min(min_gap, centered_value)
                min_kernel_eigenvalue = min(min_kernel_eigenvalue, kernel_min)
                count += 1
        results[str(d)] = {"draws": count, "max_absolute_path_error": float(max_path_error),
                           "max_absolute_centered_error": float(max_centered_error),
                           "min_centered_F": float(min_gap),
                           "min_kernel_eigenvalue": float(min_kernel_eigenvalue)}
    return {"seed": SEED, "by_dimension": results}


def main():
    print(json.dumps({
        "sources": {
            "E33_all": f"{SOURCE_URL}/RefinedBMV33.lean",
            "coefficient_identity": f"{SOURCE_URL}/RefinedBMVCoefficients.lean",
            "Schur_kernel": f"{SOURCE_URL}/RefinedBMVKernel.lean",
            "L33_all": f"{SOURCE_URL}/RefinedBMVLowerBound.lean",
        },
        "normalization": "F = (10/3)*(Amean - Tr((AB)^3)); Amean gap uses Delta=D/10",
        "proof_status": "exact_schur_identity_and_laplace_gram",
        "source_lean_rebuild": "not_run",
        "edge_splitting_optimization": "not_run_dimension_free_proof",
        "minimizers": "PSD B commuting with A, all ranks on the trace-one slice",
        "coefficient_verification": verify_coefficient_identities(),
        "mixed_gap_counterexample": mixed_counterexample(),
        "numerical_crosscheck": numerical_crosscheck(),
    }, indent=2))


if __name__ == "__main__":
    main()
