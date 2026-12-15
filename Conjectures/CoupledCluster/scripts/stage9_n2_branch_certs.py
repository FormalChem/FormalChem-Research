"""Exact integer witnesses for the STO-3G N2 CCD continuation.

Only the proposed centres and preconditioners use floating point. Lean verifies
the basis, both Gram identities, the projected residuals and every inequality.
"""
import argparse
import json
from fractions import Fraction
from math import isqrt
from pathlib import Path

import stage7_n2_active_mo as stage7
import numpy as np
from flint import fmpz_mat

ROOT = Path(__file__).resolve().parents[1]
NAME = "CCN2ContinuousBranch"
C, S = 10**9, 10**6
QIDX = [16, 17, 18, 19, 20, 21, 22, 30, 31, 32, 33, 34, 39, 40, 41]


def basis(keys):
    # A single Slater-Condon evaluation in a signed radix encodes every basis.
    h = [256**i for i in range(6)]
    g = np.zeros((6,) * 4, object)
    for i, (p, q, r, s) in enumerate(keys):
        for u, v in ((p, q), (q, p)):
            for w, z in ((r, s), (s, r)):
                g[u, v, w, z] = g[w, z, u, v] = 256**(i + 6)
    lin, src, quad, _, jump = stage7.ccd(h, g, stage7.excitations())

    def split(arr):
        result = np.zeros((51, *arr.shape), dtype=np.int64)
        for ix in zip(*np.nonzero(arr)):
            x = arr[ix]
            for j in range(51):
                x, digit = divmod(x + 128, 256)
                result[(j, *ix)] = digit - 128
            assert x == 0
        return result

    L, b = split(lin), split(src[:, 0])
    # Stage 7 flattens pairs in Fortran order.
    Q = split(quad).reshape(51, 51, 51, 51).swapaxes(-1, -2)
    U = np.zeros((51, 51, 51), dtype=np.int64)
    for j, k in zip(*np.nonzero(jump)):
        t = Q[:, :, j, k].copy()
        t[:, j] += b[:, k]
        t[:, k] += b[:, j]
        U[:, :, abs(jump[j, k])-1] = t * (1 if jump[j, k] > 0 else -1)
    return L, b, Q, U, jump


def header(module):
    return f"""import Conjectures.CoupledCluster.{NAME}{module}

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000

namespace W4_CoupledCluster.CCN2ContinuousBranch
open CCBeH2N2TensorCert CCIntervalNorm.PackedInt CCRealSlaterCondonBridge

"""


END = "\nend W4_CoupledCluster.CCN2ContinuousBranch\n"


def array(lines):
    return "![\n  " + ",\n  ".join(lines) + "]"


def sparse(matrix):
    def row(a):
        return "[" + ",".join(f"({k},{a[k]})" for k in np.flatnonzero(a)) + "]"
    if matrix.ndim == 2:
        return array(row(a) for a in matrix.T)
    return array("![" + ",".join(row(a) for a in r.T) + "]" for r in matrix.swapaxes(0, 1))


def basis_table(L, b, U):
    return (header("Model") + "def linear : Idx → Idx → Row 51 := " + sparse(L) +
            "\n\ndef source : Idx → Row 15 := " + sparse(b[QIDX]) +
            "\n\ndef connect : Idx → Idx → Row 15 := " + sparse(U[QIDX]) + "\n" + END)


def packed(m):
    width = max(abs(int(x)).bit_length() for row in m for x in row) + 1
    def row(r):
        return hex(sum((2*abs(int(x)) + (x < 0)) << (width*j) for j, x in enumerate(r)))
    return f"unpack {width} " + array(row(r) for r in m)


def table(i, d):
    return f"""def cert{i} : Cert where
  c := ![{', '.join(map(str, d['c']))}]
  P := {packed(d['P'])}
  W := {packed(d['W'])}
  G := {packed(d['G'])}
  H := {packed(d['H'])}
  tr := ![{', '.join(map(str, d['tr']))}]
  B := {packed(d['B'])}

"""


def integer_tables(L, b, Q, v):
    lin = (v @ L.reshape(51, -1)).reshape(51, 51)
    quad = (v[QIDX] @ Q[QIDX].reshape(15, -1)).reshape(51, 51, 51)
    t = np.zeros(51)
    for _ in range(10):
        t -= np.linalg.solve(lin + quad @ t, v @ b + (lin + .5*(quad @ t)) @ t)
    c = np.rint(C*t).astype(np.int64)
    P = np.rint(S*np.linalg.inv(lin + quad @ t)).astype(np.int64)
    W = P.T @ P
    # The input slots are ordered. No factorial is removed from the Hessian.
    J = C*L
    J[QIDX] += Q[QIDX] @ c
    PJ = P @ J
    flat = fmpz_mat(PJ.reshape(51, -1).tolist())
    G = flat * flat.transpose()
    # The total packed Gram integer is too large for a single kernel pass.
    # Split over the 51 amplitude columns, preserving every mixed term.
    chunks = []
    for k in range(0, 51, 9):
        block = fmpz_mat(PJ[:, :, k:k+9].reshape(51, -1).tolist())
        gram = block * block.transpose()
        chunks.append(hex(sum(int(x) << (148*i) for i, x in enumerate(gram.entries()))))
    # Contract the output slot first, using W = PᵀP. Only the 15 occupied–
    # virtual ERIs contribute. The Lean check recomputes the same contraction
    # from the signed determinant steps and the two source terms.
    H = np.zeros((15, 15), dtype=np.int64)
    for j, A in enumerate(Q[QIDX]):
        ii, kk, ll = np.nonzero(A)
        H[j] = ((W[ii] * A[ii, kk, ll, None]).T * Q[QIDX][:, :, kk, ll]).sum(axis=(1, 2))
    F = 2*C**2*b.astype(object) + (C*L+J).astype(object) @ c.astype(object)
    def pack(row):
        return hex(sum(int(x) << (148*i) for i, x in enumerate(row)))
    raw = [pack(row) for row in F.T]
    trace = [pack(np.trace(PJ[:, j:j+9, j:j+9], axis1=1, axis2=2)) for j in range(0, 51, 9)]
    return dict(chunks=chunks, raw=raw, trace=trace, c=c.tolist(), P=P.tolist(),
                W=W.tolist(), G=[[int(x) for x in r] for r in G.tolist()], H=H.tolist(),
                tr=np.trace(PJ, axis1=1, axis2=2).tolist(), B=(P @ F.T).tolist())


def anchor(a, i):
    if i == 20:
        data = json.loads((ROOT/'data/stage7_n2_active_mo.json').read_text())
        return np.array(data['h_diagonal_num'] + [v[-1] for v in data['g_num']])/10**12
    s = a['subintervals'][i//10]
    x = (1915 + 30*i - (2052 if i < 10 else 2348))/154
    return np.array([v['coeff'] for v in s['h'] + s['g']], float) @ (x**np.arange(8))/a['denominator']


def proof_header(modules, heartbeats):
    return ("".join(f"import Conjectures.CoupledCluster.{NAME}{m}\n" for m in modules) + f"""
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats {heartbeats}

namespace W4_CoupledCluster.CCN2ContinuousBranch
open CCIntervalNorm CCIntervalNorm.PackedInt CCBeH2N2TensorCert CCRealSlaterCondonBridge

""")


def linear_proofs(j):
    return (proof_header(['Basis'], 80000000) +
            ''.join(f"\ntheorem basis{i} : ∀ (k a : Idx), Row.get (linear {i} k) a = n2LinBasis a {i} k ∧\n"
                    f"    |Row.get (linear {i} k) a| ≤ 4 := by decide +kernel\n"
                    for i in range(j*17, (j+1)*17)) + END)


def bank():
    imports = ['Geometry'] + [f'Checks{i}' for i in range(3, 64, 3)]
    return (proof_header(imports, 16000000) +
            "theorem patch_certified (i : Patch) :\n"
            "    (certificate i).Algebra ∧ (certificate i).Bounds (model i) 1400000 := by\n"
            "  fin_cases i\n" +
            ''.join(f"  · exact ⟨algebra{i},bounds{i}⟩\n" for i in range(20)) + END)


def gram_blocks(i, chunks, indices):
    return ''.join(f'def part{i}_{a} : ℤ := {chunks[a]}\n'
                   f'theorem subGram{i}_{a} : cert{i}.jacPart {a} = part{i}_{a} := by decide +kernel\n'
                   for a in indices)


def assemble(i):
    names = ', '.join(f'subGram{i}_{a}' for a in range(6))
    return (f'theorem jacobian{i} : pack2 Rj cert{i}.G = cert{i}.jacGram := by\n'
            f'  rw [Cert.jacGram, sum6, {names}]\n'
            '  decide +kernel\n'
            f'theorem algebra{i} : cert{i}.Algebra := ⟨basic{i}, projection{i}, jacobian{i}, quadratic{i}⟩\n')


def coefficients(a):
    raw = [s['h'] + s['g'] for s in a['subintervals']]
    data = array(packed([v['coeff'] for v in s]) for s in raw)
    return header('Bounds') + "def coeff : Fin 2 → ZMat 51 8 := " + data + "\n" + END


def outward_metrics(defect, drift, hessian, square, D):
    # Enclose the individual norms with integer square roots. These tighter
    # diagnostics are separate from the uniform constants used by Lean.
    def upper(s, den):
        return Fraction(isqrt(s * 10**32) + 1, den * 10**16)

    loss = upper(defect, C*S*D) + upper(drift, C*S*D)
    beta = upper(square, 2*C*C*S*D) / (1-loss)
    m2 = upper(hessian, S*D) / (1-loss)
    values = dict(delta=loss, beta=beta, M2=m2, twice_beta_M2=2*beta*m2)
    return {k: -(-v.numerator*10**12 // v.denominator) for k, v in values.items()}


def bounds(a, i, d):
    D = 2**72 * 10**12 * 308**7
    if i < 20:
        s = a['subintervals'][i // 10]
        m = 2*(1915 + 30*i - (2052 if i < 10 else 2348))
        A = np.array([x['coeff'] for x in s['h']+s['g']], dtype=object)
        v = A @ np.array([10**12*m**k*308**(7-k) for k in range(8)], object)
        variation = A * np.array([10**12*308**6*k*31 for k in range(8)], object)
        err = np.array([D//200000000]*51, object)
    else:
        data = json.loads((ROOT/'data/stage7_n2_active_mo.json').read_text())
        v = np.array(data['h_diagonal_num'] + [x[-1] for x in data['g_num']], object)*(D//10**12)
        variation = np.zeros((51, 8), object)
        err = np.array([D//250000000]*6 + [D//1000000000]*45, object)
    G, H, tr, B = (np.array(d[k], object) for k in ('G', 'H', 'tr', 'B'))
    rad = np.abs(variation).sum(1) + err
    q = (abs(v)+rad)[QIDX]
    residual = abs(B @ v) + abs(B @ variation).sum(1) + abs(B) @ err
    T = C*S*D
    defect = 51*T*T - 2*T*(tr @ v) + v @ G @ v
    drift = rad @ abs(G) @ rad
    hessian = q @ abs(H) @ q
    square = residual @ residual
    beta = 1400000 if i < 20 else 4
    assert 0 <= defect*10000**2 <= T**2
    assert drift*10000**2 <= (4399*T)**2
    assert hessian*100**2 <= (1134*D*S)**2
    assert square*10**20 <= (56*beta*2*C*C*S*D)**2
    return dict(nominal_defect_sq=defect, variation_sq=drift, hessian_sq=hessian,
                projected_residual_sq=square, beta_num=beta,
                upper_num=outward_metrics(defect, drift, hessian, square, D))



def contractions(U, jump):
    def row(a):
        return "[" + ",".join(f"({k},{a[k]})" for k in np.flatnonzero(a)) + "]"

    u = U[QIDX]
    columns = []
    for q in range(51):
        columns.append("[" + ",".join(f"({i},{row(u[:, i, q])})" for i in range(51)
                                      if u[:, i, q].any()) + "]")
    actions = []
    for i in range(51):
        entries = []
        for k in range(51):
            terms = []
            for j in np.flatnonzero(jump[:, k]):
                z = int(jump[j, k])
                r = u[:, i, abs(z)-1]
                if r.any():
                    terms.append(f"({j},{1 if z > 0 else -1},{row(r)})")
            entries.append("[" + ",".join(terms) + "]")
        actions.append("![" + ",".join(entries) + "]")
    return (header('Basis') + "def columns : Idx → List (Idx × Row 15) := " +
            array(columns) + "\n\ndef actions : Idx → Idx → List (Idx × ℤ × Row 15) := " +
            array(actions) + "\n" + END)


def projection(i, d):
    result = [f"def raw{i} : Idx → ℤ := " + array(d.pop('raw')),
              f"def traces{i} : Fin 6 → ℤ := " + array(d.pop('trace'))]
    for j in range(6):
        result.append(f"theorem segment{i}_{j} : cert{i}.Segment raw{i} traces{i} {j} := by decide +kernel")
    result.append(f"theorem projection{i} : cert{i}.Projection := by")
    result.append(f"  refine cert{i}.projection_from_segments raw{i} traces{i} ?_ (by decide +kernel) (by decide +kernel)")
    result.append("  intro u\n  fin_cases u")
    result.extend(f"  · exact segment{i}_{j}" for j in range(6))
    m = f"(model {i})" if i < 20 else "point"
    result.append(f"theorem bounds{i} : cert{i}.Bounds {m} {d['beta_num']} := by decide +kernel")
    return '\n'.join(result) + '\n'


def generate():
    a = json.loads((ROOT/'data/stage9_n2_rhf_active.json').read_text())
    L, b, Q, U, jump = basis(a['g_keys'])
    files = {}

    def lean(label, text):
        files[ROOT/(NAME+label+'.lean')] = text

    lean('Basis', basis_table(L, b, U))
    for j in range(3):
        lean('Linear'+str(j), linear_proofs(j))
    lean('Bank', bank())
    lean('Actions', contractions(U, jump))
    lean('Inputs', coefficients(a))
    moves = []
    for k in range(51):
        row = [f"({j},{1 if z>0 else -1},{abs(z)-1})"
               for j, z in enumerate(jump[:, k]) if z]
        moves.append("[" + ",".join(row) + "]")
    lean('Moves', header('Packed') +
         'def moves : Idx → List (Idx × ℤ × Idx) := ' + array(moves) +
         '\n\ntheorem moves_eq : ∀ k, moves k = jumps (fun j => CCN2ActiveBridge.step j k) := by decide +kernel\n' + END)
    out = dict(center_den=C, preconditioner_den=S, integral_den=2**72 * 10**12 * 308**7,
               jacobian_gram_den=(S*C)**2, hessian_gram_den=S**2,
               trace_den=S*C, residual_den=2*C*C*S, quadratic_indices=QIDX,
               delta="44/100", beta="14/1000", hessian="81/4", twice_beta_hessian="567/1000",
               inner_radius="2/100", outer_radius="7/100", beta_den=10**8,
               upper_den=10**12, point_radius="5/100000000", separation="1/10000000", patches=[])
    tables = []
    for i in range(21):
        d = integer_tables(L, b, Q, anchor(a, i))
        if i < 20:
            d['open_interval_num'] = [3799+60*i, 3861+60*i]
            d['interval_den'] = 2000
            d['side'] = i//10
            if i:
                dist = sum((u-v)**2 for u, v in zip(tables[-1]['c'], d['c']))
                assert dist <= 12000000**2
                d['adjacent_distance_sq_num'] = dist
            out['patches'].append(d)
        else:
            assert sum(u*u for u in d['c']) <= 300000000**2
            assert sum((u-v)**2 for u,v in zip(tables[5]['c'], d['c'])) <= 10000000**2
            out['point_2068'] = d
        d.update(bounds(a, i, d))
        tables.append(d)
    out['max_upper_num'] = {k: max(x['upper_num'][k] for x in out['patches'])
                            for k in out['patches'][0]['upper_num']}
    for j in range(7):
        lean('Data'+str(j), header('Model') +
             ''.join(table(i, tables[i]) for i in range(3*j, 3*j+3)) + END)
    for i, d in enumerate(tables):
        text = f'import Conjectures.CoupledCluster.{NAME}Data{i//3}\n' + header('Packed')
        chunks = d.pop('chunks')
        lean('Checks'+str(3*i+1), text +
             f'theorem basic{i} : cert{i}.Basic := by decide +kernel\n' +
             gram_blocks(i, chunks, range(3)) + END)
        lean('Checks'+str(3*i+2), text +
             f'theorem quadratic{i} : pack2 Rq cert{i}.H = cert{i}.quadGram := by decide +kernel\n' +
             gram_blocks(i, chunks, range(3, 6)) + END)
        imports = ''.join(f'import Conjectures.CoupledCluster.{NAME}Checks{3*i+t}\n' for t in (1, 2))
        lean('Checks'+str(3*i+3), imports + f'import Conjectures.CoupledCluster.{NAME}Projection\n' +
             header('Charts') + projection(i, d) + assemble(i) + END)
    files[ROOT/'data/stage9_n2_branch_certs.json'] = json.dumps(out, indent=2) + '\n'
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='compare output bytes without writing')
    check = parser.parse_args().check
    files = generate()
    for path, text in files.items():
        data = text.encode('utf-8')
        if check:
            if not path.is_file() or path.read_bytes() != data:
                raise SystemExit(f'mismatch: {path.name}')
        elif not path.exists() or path.read_bytes() != data:
            path.write_bytes(data)
    info = json.loads(files[ROOT/'data/stage9_n2_branch_certs.json'])
    print('20 overlapping patches and R=2.068: exact integer inequalities passed')
    print('delta <= 44/100, beta <= 14/1000, M2 <= 81/4, 2*beta*M2 <= 567/1000')
    print('r0 = 2/100, r1 = 7/100, separation <= 1/10000000')
    print(f"outward bounds over the 20 patches (denominator {info['upper_den']}): {info['max_upper_num']}")
    print(f'{len(files)-1} Lean files and 1 JSON file: ' +
          ('byte-for-byte identical' if check else 'generated'))


if __name__ == '__main__':
    main()
