"""WP-5D-1 self-test harness.

Validates the numerics and the fail-closed gate/summary machinery:
  1. exact analytical single 1s Gaussian ratio (< 1e-10);
  2. H-atom aug-cc-pV5Z Slater ratio and X = 5/16 (< 1e-4);
  3. complex antisymmetric P_I get_jk(hermi=0) sign vs the exact 4-index int2e
     contraction, and Route-1 vs Route-2 vs direct X on a complex state;
  4. memory-safe chunked MO Route-2 vs the dense int2e contraction, and
     Route-1 vs Route-2 on a large-AO (160) state;
  5. non-negative normalized real-space ring invariant >= 0 and 60-digit Decimal
     agreement with the binary64 search value;
  6. adversarial fail-closed behaviour of verify_gate and make_summary (malformed
     JSON, planted raw exceedance incl. overflowing integer, missing coverage,
     tampered gate) -> GATE_FAILED with exit code 0 and every raw exceedance
     preserved verbatim and identically across both tools.

Run:
    OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2 \
    PYTHONDONTWRITEBYTECODE=1 python -B selftest.py
Exit code 0 iff every check passes.
"""
from __future__ import annotations

import json
import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np
from pyscf import gto, scf
from pyscf.scf import hf

import ps_core as core
import verify_gate as vg
import make_summary as ms

HERE = Path(__file__).resolve().parent
PY = sys.executable
CHECKS = []


def check(name, passed, detail=""):
    CHECKS.append(dict(name=name, passed=bool(passed), detail=detail))
    print(f"[{'PASS' if passed else 'FAIL'}] {name}  {detail}")
    return passed


# --------------------------------------------------------------------------
def test_gaussian():
    errs = []
    for alpha in (0.5, 3.0, 40.0):
        mol = gto.M(atom="H 0 0 0", basis={"H": [[0, [alpha, 1.0]]]}, spin=1, verbose=0)
        S = mol.intor("int1e_ovlp")
        C, occ = core.natorb(S, np.array([[1.0 / S[0, 0]]]))
        r = core.eval_state(mol, C, occ, want_ring=False, want_direct=True)
        errs.append(abs(r["ratio"] - core.CAL_GAUSSIAN))
    check("gaussian_1s_primitive_exact (<1e-10)", max(errs) < 1e-10,
          f"max_abs_err={max(errs):.2e} vs 2^(-1/2)(4/3)^(3/2)={core.CAL_GAUSSIAN:.12f}")


def test_h_slater():
    mol = gto.M(atom="H 0 0 0", basis="aug-cc-pv5z", spin=1, verbose=0)
    mf = scf.UHF(mol)
    mf.kernel()
    C, occ = core.natorb(mol.intor("int1e_ovlp"), mf.make_rdm1()[0])
    r = core.eval_state(mol, C, occ, want_ring=False)
    err = abs(r["ratio"] - core.CAL_H_SLATER)
    xerr = abs(r["X"] - 5.0 / 16.0)
    check("hydrogen_1s_slater_aug5z (<1e-4)", err < 1e-4 and xerr < 1e-4,
          f"ratio_err={err:.2e} (exact (20/27)pi^(1/3)), X_err={xerr:.2e} (exact 5/16)")


def _complex_state(sym, basis, spin):
    mol = gto.M(atom=f"{sym} 0 0 0", basis=basis, spin=spin, verbose=0)
    mf = scf.UHF(mol)
    mf.kernel()
    Ca = mf.mo_coeff[0]
    S = mol.intor("int1e_ovlp")
    lab = mol.ao_labels()
    idx = lambda s: [i for i, l in enumerate(lab) if s in l][0]
    raw = np.zeros(mol.nao, complex)
    raw[idx("2px")] = 1.0
    raw[idx("2py")] = 1.0j
    vpp = raw / np.sqrt((raw.conj() @ S @ raw).real)
    cols = np.stack([Ca[:, 0] + 0j, Ca[:, 1] + 0j, vpp], axis=1)
    cols = cols @ core.mat_pow(cols.conj().T @ S @ cols, -0.5)
    P = cols @ cols.conj().T
    C, occ = core.natorb(S, P)
    return mol, P, C, occ


def test_imaginary_sign_and_routes():
    mol, P, C, occ = _complex_state("C", "cc-pvdz", 2)
    # exact int2e sign convention for the antisymmetric imaginary part
    eri = mol.intor("int2e")
    PI = np.ascontiguousarray(P.imag)
    term_direct = 0.5 * float(np.einsum("mlnk,mn,lk->", eri, PI, PI))
    KI = hf.get_jk(mol, PI, hermi=0, with_j=False)[1]
    term_getjk = -0.5 * float(np.einsum("ij,ji->", PI, KI))
    sign_err = abs(term_getjk - term_direct) / max(abs(term_direct), 1e-30)
    xd = core.X_direct(mol, P)
    x1 = core.X_route1_getjk(mol, P)
    x2 = core.X_route2_mo(mol, C, occ, ao_budget=int(mol.nao))
    d1 = abs(x1 - xd) / abs(xd)
    d2 = abs(x2 - xd) / abs(xd)
    check("complex_PI_getjk_hermi0_sign (<1e-9)", sign_err < 1e-9,
          f"-1/2 Tr(PI K[PI])={term_getjk:.8f} vs +1/2 sum(ml|nk)PI PI={term_direct:.8f} rel={sign_err:.2e}")
    check("complex_X_route1_route2_vs_direct (<1e-9)", d1 < 1e-9 and d2 < 1e-9,
          f"route1_rel={d1:.2e} route2_rel={d2:.2e}")


def test_chunked_large_ao():
    # dense-vs-chunked on a mid-size complex state (full int2e feasible)
    mol, P, C, occ = _complex_state("Ne", "cc-pvdz", 0)
    xd = core.X_direct(mol, P)
    x_chunk = core.X_route2_mo(mol, C, occ, ao_budget=1)   # one shell at a time
    dc = abs(x_chunk - xd) / abs(xd)
    check("chunked_MO_route2_vs_dense_int2e (<1e-9)", dc < 1e-9,
          f"nao={mol.nao} chunk(ao_budget=1) rel={dc:.2e}")
    # 160-AO H2/aug-cc-pV5Z: route1 vs memory-safe chunked route2 (no dense tensor)
    mol2 = gto.M(atom="H 0 0 0; H 0 0 0.74", basis="aug-cc-pv5z", spin=0, verbose=0)
    mf = scf.UHF(mol2)
    mf.kernel()
    C2, occ2 = core.natorb(mol2.intor("int1e_ovlp"), mf.make_rdm1()[0])
    x1 = core.X_route1_getjk(mol2, (C2 * occ2) @ C2.conj().T)
    x2 = core.X_route2_mo(mol2, C2, occ2, ao_budget=8)
    d = abs(x1 - x2) / abs(x1)
    check("large_AO_160_route1_vs_chunked_route2 (<1e-6)", d < 1e-6,
          f"nao={mol2.nao} route1={x1:.8f} route2={x2:.8f} rel={d:.2e}")


def test_ring_decimal():
    mol, P, C, occ = _complex_state("O", "cc-pvdz", 2)
    val, wit, _ = core.realspace_ring(mol, C, occ)
    hp = core.realspace_ring_hp(mol, C, occ, wit)
    dev = abs(hp - val) / max(abs(val), 1e-30)
    nonneg = val >= 0.0 and hp >= 0.0
    check("ring_nonneg_and_hp_decimal_agree (>=0, <1e-9)", nonneg and val > 1e-6 and dev < 1e-9,
          f"ring={val:.9f} (>=0) hp60={hp:.9f} rel_dev={dev:.2e}")
    # rank-1 (single complex orbital) has a pure-gauge global phase -> ring == 0
    mol1 = gto.M(atom="C 0 0 0", basis="cc-pvdz", spin=2, verbose=0)
    S = mol1.intor("int1e_ovlp")
    lab = mol1.ao_labels()
    v = np.zeros(mol1.nao, complex)
    v[[i for i, l in enumerate(lab) if "2px" in l][0]] = 1.0
    v[[i for i, l in enumerate(lab) if "2py" in l][0]] = 1.0j
    v = v / np.sqrt((v.conj() @ S @ v).real)
    C1 = v.reshape(-1, 1)
    val1, _, _ = core.realspace_ring(mol1, C1, np.array([1.0]))
    check("rank1_complex_ring_is_zero (gauge)", val1 <= 1e-6, f"rank1 ring={val1:.2e}")


# --------------------------------------------------------------------------
# adversarial fail-closed gate / summary checks
# --------------------------------------------------------------------------
def _valid_row(axis, label, params, ratio=1.0):
    X = ratio * 0.5
    return dict(axis=axis, label=label, params=params, atom="He 0 0 0", basis="cc-pvdz",
                charge=0, spin=0, cart=False, method="UHF", spin_channel="a",
                e_tot=-1.0, converged=True, nao=1, nocc=1,
                target_N_sigma=1.0, state_origin="molecular_scf_channel", N_sigma=1.0,
                occ_min=1.0, occ_max=1.0, hermiticity=0.0,
                X=X, X_route1=X, X_route2=X, X_rel_diff=0.0,
                I=0.5, I_treutler_L5=0.5, I_mura_knowles_L7=0.5, I_spread=0.0, neg_rho_mass=0.0,
                ratio=ratio, cube_test=core.cube_test(ratio), margin_C_PS=core.C_PS - ratio,
                margin_C_1=core.C_1_REF - ratio, verdict="BELOW_C_PS",
                ring_invariant=0.0, ring_witness=None, genuinely_complex=False,
                ring_hp_decimal=None, ring_hp_rel_dev=None,
                occ=[1.0], orb_coeff_re=[[1.0]], orb_coeff_im=[[0.0]])


def test_overflow_stringified_identically():
    big = 10 ** 320                                    # finite python int, float -> inf
    row = dict(axis="A1", label="x", params="p", ratio=big, cube_test=big)
    a = vg._compact(row)["ratio"]                      # verify_gate compaction path
    b = ms._compact_raw(row)["ratio"]                  # make_summary compaction path
    c = core._normalize_raw_scalar(big)
    ok = a == b == c == str(big) and vg._pos_overflow_int(big) and vg._scan_raw_exceed(row)
    check("overflow_int_stringified_identically", ok,
          f"verify_gate/make_summary/core all == str(10**320) (len {len(str(big))}) and flagged exceedance")


def test_malformed_json_gate_failed_exit0():
    with tempfile.TemporaryDirectory() as d:
        d = Path(d)
        bad = d / "scan.json"
        bad.write_text('{"rows": [1,2], "n_states": 2, "n_states": 3}')   # duplicate key
        gate_out = d / "gate.json"
        r = subprocess.run([PY, "-B", str(HERE / "verify_gate.py"), "--scan", str(bad),
                            "--out", str(gate_out)], cwd=str(HERE), capture_output=True, text=True,
                           env={"PYTHONPATH": str(HERE), "PATH": "/usr/bin:/bin",
                                "PYTHONDONTWRITEBYTECODE": "1", "OMP_NUM_THREADS": "2"})
        g = json.loads(gate_out.read_text())
        # malformed scan -> summary too must be a clean GATE_FAILED
        sum_out = d / "summary.json"
        r2 = subprocess.run([PY, "-B", str(HERE / "make_summary.py"), "--scan", str(bad),
                             "--gate", str(gate_out), "--out", str(sum_out)], cwd=str(HERE),
                            capture_output=True, text=True,
                            env={"PYTHONPATH": str(HERE), "PATH": "/usr/bin:/bin",
                                 "PYTHONDONTWRITEBYTECODE": "1", "OMP_NUM_THREADS": "2"})
        s = json.loads(sum_out.read_text())
        ok = (r.returncode == 0 and g["verdict"] == "GATE_FAILED"
              and r2.returncode == 0 and s["verdict"] == "GATE_FAILED")
        check("malformed_json_gate_and_summary_GATE_FAILED_exit0", ok,
              f"gate rc={r.returncode} verdict={g['verdict']}; summary rc={r2.returncode} verdict={s['verdict']}")


def test_planted_exceedance_preserved_end_to_end():
    with tempfile.TemporaryDirectory() as d:
        d = Path(d)
        rows = [_valid_row("A1", "clean", "p0", 1.0),
                _valid_row("A3", "planted_exceed", "p1", 1.5)]      # ratio 1.5 > C_PS
        scan = dict(work_package="WP-5D-1", n_states=len(rows),
                    raw_exceedances=[dict(axis="A9", label="overflow", params="pbig",
                                          ratio=10 ** 320, cube_test=10 ** 320)],
                    rows=rows)
        scan_f = d / "scan.json"
        scan_f.write_text(json.dumps(scan))
        gate_f = d / "gate.json"
        sum_f = d / "summary.json"
        env = {"PYTHONPATH": str(HERE), "PATH": "/usr/bin:/bin",
               "PYTHONDONTWRITEBYTECODE": "1", "OMP_NUM_THREADS": "2"}
        rg = subprocess.run([PY, "-B", str(HERE / "verify_gate.py"), "--scan", str(scan_f),
                             "--out", str(gate_f)], cwd=str(HERE), capture_output=True, text=True, env=env)
        g = json.loads(gate_f.read_text())
        rs = subprocess.run([PY, "-B", str(HERE / "make_summary.py"), "--scan", str(scan_f),
                             "--gate", str(gate_f), "--out", str(sum_f)], cwd=str(HERE),
                            capture_output=True, text=True, env=env)
        s = json.loads(sum_f.read_text())
        # coverage is deficient (missing axes, < 200) -> GATE_FAILED, but the raw
        # exceedances (finite 1.5 AND the overflow int) must be preserved verbatim.
        gate_raw = g.get("raw_exceedances_scan", [])
        gate_ratios = {str(e.get("ratio")) for e in gate_raw}
        sum_raw = s.get("raw_exceedances_scan", []) or s.get("verification", {}).get("raw_exceedances_scan", [])
        ok = (rg.returncode == 0 and g["verdict"] == "GATE_FAILED"
              and rs.returncode == 0 and s["verdict"] == "GATE_FAILED"
              and "1.5" in gate_ratios and str(10 ** 320) in gate_ratios
              and any(str(e.get("ratio")) == str(10 ** 320) for e in sum_raw)
              and any(str(e.get("ratio")) == "1.5" for e in sum_raw))
        check("planted_exceedance_preserved_verbatim_both_tools", ok,
              f"gate rc={rg.returncode} verdict={g['verdict']} raw={len(gate_raw)}; "
              f"summary rc={rs.returncode} verdict={s['verdict']} raw={len(sum_raw)}")


def test_validate_catches_coverage_and_schema():
    rows = [_valid_row("A1", "a", "p", 1.0)]
    issues = vg.validate_scan(dict(n_states=1, rows=rows))
    has_axis = any("axis A" in i for i in issues)
    has_target = any("target" in i for i in issues)
    # verdict assembly: a global issue forces GATE_FAILED while keeping raw_scan
    raw = [dict(axis="A3", label="x", params="p", ratio=1.5, cube_test=1.0)]
    verdict, rs, rr, bad = vg.assemble_verdict(["forced issue"], [], raw)
    check("validate_scan_catches_missing_axis_and_target", has_axis and has_target,
          f"{len(issues)} issues incl missing-axis and <{vg.TARGET_DISTINCT} target")
    check("assemble_verdict_global_issue_forces_GATE_FAILED_keeps_raw",
          verdict == "GATE_FAILED" and rs == raw, f"verdict={verdict} raw_preserved={rs==raw}")


def test_tampered_gate_escalates():
    # gate lies "UNDECIDED" with no exceedances, but the scan carries one.
    rows = [_valid_row("A1", "a", "p", 1.0), _valid_row("A3", "boom", "p", 1.5)]
    scan = dict(n_states=len(rows), rows=rows, raw_exceedances=[])
    fake_gate = dict(verdict="UNDECIDED", n_scanned=len(rows), n_verified=0,
                     global_issues=[], n_invalid=0, n_precision_failures=0,
                     report=[], raw_exceedances_scan=[], raw_exceedances_rebuilt=[],
                     all_complex_hp_audit=dict(n_checked=0, n_passed=0, n_failed=0))
    verdict, issues, raw_scan, raw_rebuilt = ms.unified_verdict(scan, fake_gate)
    ok = verdict == "GATE_FAILED" and any(str(e.get("ratio")) == "1.5" for e in raw_scan)
    check("tampered_gate_escalated_and_exceedance_recovered", ok,
          f"unified verdict={verdict} (gate claimed UNDECIDED), raw_scan recovered={len(raw_scan)}")


def test_r3_adversarial_hardening():
    # 1) basis internal whitespace & strict bool cart
    C = np.array([[1.0]], dtype=complex)
    occ = np.array([1.0])
    fp1 = core.state_fingerprint("H 0 0 0", "cc-pvdz", 0, 1, C, occ, cart=False)
    fp2 = core.state_fingerprint("H 0 0 0", "cc-p vdz", 0, 1, C, occ, cart=False)
    cart_rejected = False
    try:
        core.state_fingerprint("H 0 0 0", "cc-pvdz", 0, 1, C, occ, cart="false")
    except TypeError:
        cart_rejected = True
    check("basis_whitespace_canon_and_strict_cart_bool",
          fp1 == fp2 and cart_rejected,
          f"fp_equal={fp1 == fp2} cart_str_rejected={cart_rejected}")

    # 2) bidirectional axis <-> state_origin & physical axis invariants
    fake_a5 = _valid_row("A5", "spoof_H", "p", 1.0)
    fake_a5["state_origin"] = "molecular_scf_channel"
    fake_a5["genuinely_complex"] = False
    fake_a4 = _valid_row("A4", "spoof_uhf", "p", 1.0)
    fake_a4["method"] = "UHF"
    errs_a5 = vg._row_schema(fake_a5)
    errs_a4 = vg._row_schema(fake_a4)
    check("axis_origin_and_method_binding_rejects_spoof",
          bool(errs_a5) and bool(errs_a4),
          f"A5_errs={len(errs_a5)} A4_errs={len(errs_a4)}")

    # 3) invalid raw_exceedances identifier types (list/dict) fail validation
    bad_item = dict(axis=["A3"], label={"x": 1}, params="p", ratio=1.5)
    errs_ex = vg.validate_raw_exceedance_item(bad_item, "raw_exceedances[0]")
    check("malformed_raw_exceedance_types_rejected",
          len(errs_ex) >= 2,
          f"errs={len(errs_ex)} ({'; '.join(errs_ex[:2])})")

    # 4) X/I overflow exceedances & conflicting cube_test preservation
    r_ov1 = dict(axis="A3", label="ov1", params="p", ratio=1.0, X=1e308, I=1e-10)
    r_ov2 = dict(axis="A3", label="ov2", params="p", ratio=1.0, X=10 ** 320, I=1)
    hit1, hit2 = vg._scan_raw_exceed(r_ov1), vg._scan_raw_exceed(r_ov2)
    scan_conf = dict(
        rows=[dict(axis="A3", label="cf", params="p", ratio=1.2, cube_test=10.0)],
        raw_exceedances=[dict(axis="A3", label="cf", params="p", ratio=1.2, cube_test=20.0)],
    )
    merged = vg.extract_raw_scan_exceedances(scan_conf)
    cubes = sorted(m.get("cube_test") for m in merged)
    check("xi_overflow_and_conflicting_cube_preserved",
          hit1 and hit2 and cubes == [10.0, 20.0],
          f"ov1={hit1} ov2={hit2} merged_cubes={cubes}")


def main():
    test_gaussian()
    test_h_slater()
    test_imaginary_sign_and_routes()
    test_chunked_large_ao()
    test_ring_decimal()
    test_overflow_stringified_identically()
    test_validate_catches_coverage_and_schema()
    test_tampered_gate_escalates()
    test_malformed_json_gate_failed_exit0()
    test_planted_exceedance_preserved_end_to_end()
    test_r3_adversarial_hardening()
    n_pass = sum(1 for c in CHECKS if c["passed"])
    doc = dict(work_package="WP-5D-1", n_checks=len(CHECKS), n_passed=n_pass,
               n_failed=len(CHECKS) - n_pass, all_passed=n_pass == len(CHECKS), checks=CHECKS)
    core.dump_json_strict(core.clean_for_json(doc), HERE / "selftest_results.json")
    print(f"\n{n_pass}/{len(CHECKS)} checks passed -> {'ALL PASS' if doc['all_passed'] else 'FAILURES'}")
    sys.exit(0 if doc["all_passed"] else 1)


if __name__ == "__main__":
    main()
