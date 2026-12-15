"""WP-A1 reproducible CPU run. Execute run.sh from this directory."""
import json
import os
from pathlib import Path
import resource
import time

import numpy as np
import scipy

from fit import setup, archived_basis, high_ok, separate
from lift import (SHELLS, extension, geometric, mark_slack, mark_specs, projected,
                  SHORT, LONG)
from physical import regression
from schur import Schur, archived_check, atoms, cartesian

HERE = Path(__file__).resolve().parent


def quadrature_check():
    """Independent integration of every projected geometric row on selected
    atoms. Split both random sides at the mark jumps, integrate the original
    pointwise gain with the other edge variables zero. Three Gauss points
    suffice for the remaining fourth-degree polynomials.
    """
    t = np.array([.31, .57, .75, .91, 1., 1.])
    u = np.array([.56, .72, .37, .597, .068, .139])
    rows = geometric(t, u)
    x, w = np.polynomial.legendre.leggauss(3)
    err = 0.
    for r, (A, B, L) in enumerate(mark_specs()):
        def indicator(v, J):
            return ((J[0] <= v) & (v < J[1])).astype(float)
        cap = (A[0]**-4-A[1]**-4+(B[0]**-4-B[1]**-4)/(4*L))/4
        for th, radius, val in zip(t, u, rows[r]):
            total = 0.
            for side, interval in enumerate((None, SHORT, LONG)):
                if interval is None:
                    ell = wt = np.ones(1)
                else:
                    a, b = interval
                    nodes = sorted({a, b, *(v/h for v in [radius, th*radius]
                                            for h in (*A, *B) if a < v/h < b)})
                    half = np.diff(nodes)/2
                    ell = (nodes[:-1] + half)[:, None] + half[:, None]*x
                    wt = half[:, None]*w/(b-a)
                for left, right in ((radius, radius*th), (radius*th, radius)):
                    one = np.eye(3)[side]
                    marks = ([indicator(left/ell, A), indicator(right/ell, B), 0.]
                             if side == 0 else
                             [indicator(left/ell, A), 0., indicator(right/ell, B)]
                             if side == 1 else
                             [0., indicator(left/ell, B), indicator(right/ell, B)])
                    gain = mark_slack(*marks, [0., 0., 0.], L)-mark_slack(*marks, one, L)
                    total += np.sum(wt*ell**4*gain)/2
            ref = total/(cap*2*np.pi*radius**6*th**3)
            err = max(err, abs(val-ref)/(1+abs(ref)))
    assert err < 3e-11
    return err


def finite_state(m, spec, archive, Z):
    H = spec.matrix(m.e)
    full = np.linalg.eigvalsh(H)
    compressed = np.linalg.eigvalsh(spec.compressed(H))
    scores = Z@m.e
    geom = scores[3*len(SHELLS):]
    j = int(np.argmax(geom))
    return dict(H_513_min=float(full[0]), H_513_negatives=int(sum(full < -5e-8)),
                H_compressed_min=float(min(compressed)), archived_direction_min=float(
                    min(archive[1]-archive[0]@m.e)),
                original_worst=float(spec.ref@H@spec.ref),
                max_anchored_ratio=float(max(scores[:3*len(SHELLS)])),
                max_marked_triangle_ratio=float(geom[j]),
                max_marked_triangle=list(mark_specs())[j])


def record(m, t, u, schur, spec, A, basal, archive, Z, rays, local=None):
    """Reconstruct the max-primal/min-dual sign pairing without solver slack."""
    v = m.dual[basal]*m.basal_scale
    w = np.zeros(len(Z)) if local is None else m.dual[local]
    K = np.zeros((spec.ann.n, spec.ann.n))
    used = 0
    for s, V in rays:
        z = m.dual[s]
        used += int(sum(z > 1e-12))
        K += V.T @ (z[:, None]*V)
    cover = v@A+w@Z-spec.x@K.ravel()
    price = v@schur.cost+sum(w)+K[0, 0]
    pos = (m.e > 0) & (u > 0)
    details = finite_state(m, spec, archive, Z)
    details.update(formal_objective=m.value, dual=float(price), dual_minus_primal=float(price-m.value),
                   positive_radius_energy=float(sum(m.e[u > 0])),
                   endpoint_price=float(sum(m.e[u == 0])),
                   endpoint_theta_price=np.c_[t[(u == 0) & (m.e > 0)],
                                              m.e[(u == 0) & (m.e > 0)]].tolist(),
                   max_training_deficit=float(max(0., max((1-cover)*t**3))),
                   max_scaled_training_deficit=float(max(0., max(1-cover))),
                   rayleigh_priced=used, spectral_contact=float(K[0, 0]),
                   row_error=float(abs(A[0]@m.e-1)),
                   max_base_violation=float(max(0., max(A@m.e-schur.cost))),
                   min_dual_nonfree=float(min(m.dual[1:])),
                   min_atom_energy=float(min(m.e)), solver=m.errors,
                   positive_atoms=int(sum(pos)),
                   theta_u_energy=np.c_[t[pos], u[pos], m.e[pos]].tolist(),
                   multipliers=dict(schur=v.tolist(), projected=[[i, float(c)]
                                    for i, c in enumerate(w) if c != 0]))
    if local is not None:
        details["anchored_completion"] = extension(t, u, m.e)
        for data in details["anchored_completion"]:
            assert min(*data["car"].values(), *data["hadamard"].values(),
                       data["volume_slack"]) >= -2e-7
            assert max(data["row_error"], data["contraction_error"]) <= 2e-7
    print("energy", details["positive_radius_energy"], "price", price, "H_min",
          details["H_compressed_min"], "H_513", details["H_513_min"],
          "geometric", details["max_marked_triangle_ratio"], flush=True)
    return details, (v.copy(), w.copy(), K)


def validate(t, u, schur, spec, candidates):
    """Independent interleaved points, extra small-theta and tail probes.
    Positive deficit is in the original u-multiplied convention.
    """
    T = np.unique(t)
    U = np.unique(u)
    tt = np.unique(np.r_[np.sqrt(T[1:]*T[:-1]), np.geomspace(1.e-5, .009, 6),
                         np.linspace(.103, .9999, 30), 1.])
    uu = np.unique(np.r_[(U[1:]+U[:-1])/2, np.geomspace(1.5e-6, .048, 48),
                         np.linspace(.053, 2., 135), 98., 112., 127., 150.])
    V = np.asarray([x[0] for x in candidates])
    W = np.asarray([x[1] for x in candidates])
    K = np.array([x[2].ravel() for x in candidates])
    worst = [(-np.inf, 0., 0.) for _ in V]
    for start in range(0, len(tt), 6):
        a, b = cartesian(tt[start:start+6], uu)
        cover = V @ schur.rows(a, b) + W @ projected(a, b)
        for th in np.unique(a):
            mask = a == th
            cover[:, mask] -= (spec.ann.design(th, b[mask]) @ K.T).T/th**3
        err = (1-cover)*a**3
        for i, row in enumerate(err):
            j = row.argmax()
            worst[i] = max(worst[i], (float(row[j]), float(a[j]), float(b[j])))
    return dict(count=len(tt)*len(uu), theta=len(tt), radius=len(uu),
                max_signed_deficit_theta_u=worst)


def ablate(endpoint):
    m, t, u, schur, spec, A, basal = setup(12, endpoint)
    archive = archived_basis(spec, t, u)
    Z = projected(t, u)
    loss = float(max((1-schur.embedding@A)*t**3))
    assert loss <= 0
    m.solve()
    baseline, c0 = record(m, t, u, schur, spec, A, basal, archive, Z, [])
    # Reprice 4 worst eigenvectors per step before completing separation
    # over the declared subspace and the entire frozen eigensystem.
    hist, rays = separate(m, spec, archive, refine=20)
    pre = finite_state(m, spec, archive, Z)
    pre["formal_objective"] = m.value
    loc = m.add(Z, np.ones(len(Z)))
    hist_joint, new = separate(m, spec, archive, refine=5)
    rays.extend(new)
    # Symmetric replay: put the same final spectral cuts on both LPs.
    # Rows discovered on either side are visible on both sides.
    polish = []
    for _ in range(6):
        for enabled in [False, True]:
            for i in range(loc.start, loc.stop):
                high_ok(m.m.changeRowBounds(i, -np.inf, 1. if enabled else np.inf))
            h, new = separate(m, spec, archive)
            rays.extend(new)
            polish.append([enabled, len(h)-1, *h[-1]])
            if not enabled:
                pair, c1 = record(m, t, u, schur, spec, A, basal, archive, Z, rays)
        if not new:  # joint side added no rows after the last pair solve
            break
    else:
        raise RuntimeError("spectral rows did not stabilize")
    joint, c2 = record(m, t, u, schur, spec, A, basal, archive, Z, rays, loc)
    for z in (pair, joint):
        assert z["H_compressed_min"] >= -5.1e-8
        assert z["archived_direction_min"] >= -5.1e-8
    embedded = (schur.embedding, np.zeros(len(Z)), np.zeros_like(c0[2]))
    fine = validate(t, u, schur, spec, [embedded, c0, c1, c2])
    print("heldout", fine, flush=True)
    for z, worst in zip([baseline, pair, joint], fine["max_signed_deficit_theta_u"][1:]):
        z["positive_holdout_deficit"] = max(0., worst[0])
    assert fine["max_signed_deficit_theta_u"][0][0] <= 0
    spectral_delta = baseline["dual"] - pair["dual"]
    extra_delta = pair["dual"] - joint["dual"]
    base_holdout_def = float(fine["max_signed_deficit_theta_u"][1][0])
    spec_holdout_def = float(fine["max_signed_deficit_theta_u"][2][0])
    joint_holdout_def = float(fine["max_signed_deficit_theta_u"][3][0])
    return dict(common_grid=dict(theta=np.unique(t).tolist(), radius=np.unique(u).tolist(),
                                 pair_variables=len(t), row="equality, finite projections",
                                 radial_hats=len(schur.k)-1,
                                 base_rays=56, dual_endpoint_condition=endpoint,
                                 endpoint_contributes_to_pair_moments=False),
                resolution=dict(annulus_indices=spec.ids.tolist(), contact=True,
                                orthogonalized_archive_min=True,
                                complete_matrix_dimension=spec.project.shape[1],
                                eigenvalue_tolerance=5e-8, archived_eigenrays=513,
                                generated_rays=sum(len(v) for _, v in rays),
                                full_513_PSD_converged=bool(
                                    min(pair["H_513_min"], joint["H_513_min"]) >= -5.1e-8)),
                projected_rows=dict(local=3*len(SHELLS), geometric=len(list(mark_specs())),
                                    local_variables="eliminated via explicit conditional completion",
                                    sides=[1., SHORT, LONG]),
                embedding_max_training_residual=loss,
                ablation_scope="training_grid_only_unverified_on_holdout",
                baseline=baseline, spectral=pair, joint=joint,
                spectral_delta=spectral_delta,
                extra_delta=extra_delta,
                holdout_positive_deficits_exceed_deltas=bool(
                    min(base_holdout_def, spec_holdout_def, joint_holdout_def)
                    > max(abs(spectral_delta), abs(extra_delta))),
                baseline_positive_holdout_deficit=base_holdout_def,
                spectral_positive_holdout_deficit=spec_holdout_def,
                joint_positive_holdout_deficit=joint_holdout_def,
                validation_order=["embedded", "baseline", "spectral", "joint"],
                holdout=fine, pre_joint=pre, history_pair=hist,
                history_joint=hist_joint, same_bank_replay=polish)


def main():
    if not set(os.sched_getaffinity(0)) <= {0, 1, 2}:
        raise RuntimeError("use run.sh")
    start = time.monotonic()
    out = dict(classification="UNDECIDED",
               target="(1174/1000)*(3/4)*(6/pi)^(1/3)",
               closest_continuum_upper=Schur().exact,
               scope="finite projection moment relaxation, no all-rank improvement",
               software=dict(numpy=np.__version__, scipy=scipy.__version__),
               physical_scope="sampled finite-volume states and infinite gas local kernels",
               residual_scope="full eigencone on 14 modes plus 513 fixed directions and adaptive cuts",
               not_run=["continuum interval certification of new fits", "Lean", "all triangle moments"])
    out["physical"] = regression()
    out["geometric_marginal_error"] = float(quadrature_check())
    out["archive"] = archived_check()
    ta, ua, ea, _ = atoms()
    out["archive"]["geometric_max_ratio"] = float(max(geometric(ta, ua)@ea))
    print("archive check", out["archive"], "marginal error", out["geometric_marginal_error"], flush=True)
    endpoint = os.environ.get("A1_OMIT_ENDPOINT") != "1"
    print("dual u=0 endpoint condition", endpoint, flush=True)
    out["ablation"] = ablate(endpoint)
    a = out["ablation"]
    print("deltas", a["spectral_delta"], a["extra_delta"], flush=True)
    out["elapsed_seconds"] = time.monotonic()-start
    out["peak_rss_kib"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    name = "summary.json" if endpoint else "without_endpoint.json"
    (HERE/name).write_text(json.dumps(out, indent=2, allow_nan=False)+"\n")
    print(out["classification"], "RSS KiB", out["peak_rss_kib"], flush=True)


if __name__ == "__main__":
    main()

