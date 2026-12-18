"""Part 2 final: scan with the per-centre partition moment + large-d supplement."""
import json, time
from pathlib import Path
import a3core as core, run_part2 as P2
OUT=Path(__file__).resolve().parent
lines=[]
def log(m):
    print(m,flush=True); lines.append(m)
t0=time.time()
log("=== WP-A3 Part 2 (final): N-scan with per-centre partition quadrature ===")
log(f"C_1={core.C_1_PLAN:.15f} C_PS={core.C_PS:.15f}")
rows=P2.scan(log)
for N in (1,2,4,8,16):
    for d in (1.6,2.2,3.0,4.0):
        centres=[(0.,0.,0.)] if N==1 else P2.chain(N,d)
        st=P2.State(centres,[1.0]*max(N,1))
        r,X,I=st.ratio()
        chk=st.checks()
        N_phys=float(chk["trace_PS"])
        rows.append(dict(N=N,N_phys=N_phys,N_target=N,n_sites=N,n_orbitals=int(len(st.occ)),
                         is_integer_N=True,family="chain_large_d",params=f"d={d}",ratio=r,X=X,I=I,
                         n_basis=int(st.g.n),checks=chk))
        log(f"  N_phys={N:2d} chain d={d}: X/I={r:.10f} margin {core.ratio_margin(r):+.3e}")
for na in (3,5,7,9):
    al=list(P2.ALPHAS[:na]); st=P2.State([(0.,0.,0.)]*na,al)
    r,X,I=st.ratio()
    chk=st.checks()
    N_phys=float(chk["trace_PS"])
    rows.append(dict(N=na,N_phys=N_phys,N_target=na,n_sites=1,n_orbitals=int(len(st.occ)),
                     is_integer_N=True,family="single_centre_cusp",params=f"{na} alphas",ratio=r,X=X,I=I,
                     n_basis=int(st.g.n),checks=chk))
    log(f"  N_phys={na:2d} single-centre {na} alphas: X/I={r:.10f} margin {core.ratio_margin(r):+.3e}")
for r in rows:
    if r["N"] is not None:
        assert abs(r["N_phys"] - r["N"]) < 1e-6, f"trace/N mismatch: {r}"
TARGET_NS={1,2,3,4,5,6,8,10,12,16}
best={}
best_all_int={}
for r in rows:
    if r["N"] is None:
        continue
    if r["N"] not in best_all_int or r["ratio"]>best_all_int[r["N"]]["ratio"]:
        best_all_int[r["N"]]=r
    if r["N"] in TARGET_NS and (r["N"] not in best or r["ratio"]>best[r["N"]]["ratio"]):
        best[r["N"]]=r
overall=max(rows,key=lambda r:r["ratio"])
frac_rows=[r for r in rows if not r["is_integer_N"]]
best_frac=max(frac_rows,key=lambda r:r["ratio"]) if frac_rows else None
summary=dict(part="2",C_PS=core.C_PS,C_1=core.C_1_PLAN,
             particle_count_convention="N_phys = tr(P S) is the physical particle number; N is int(round(N_phys)) for integer-trace states and null for fractional-trace states (ring_frac); n_sites and n_basis record geometry/basis sizes separately.",
             rows=rows,
             best_by_N={str(k):v for k,v in sorted(best.items())},
             best_by_N_all_integer={str(k):v for k,v in sorted(best_all_int.items())},
             best_fractional=best_frac,
             best_overall=overall,
             max_ratio=overall["ratio"],exceeds_C1=bool(overall["ratio"]>core.C_1_PLAN),
             exceeds_CPS=bool(core.exceeds_ps(overall["ratio"])),seconds=time.time()-t0)
(OUT/"part2_results.json").write_text(json.dumps(summary,indent=2,allow_nan=False)+"\n")
(OUT/"part2_log.txt").write_text("\n".join(lines)+"\n")
for N in sorted(best,key=int):
    b=best[N]; log(f"  BEST N={N:2d}: {b['ratio']:.12f} ({b['family']}, {b['params']})")
log(f"max {overall['ratio']:.12f} N_phys={overall['N_phys']:.6f} {overall['family']} {overall['params']}")
