"""Build and measure the pure Init Li- certificate. Run with python3 -B."""
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time
from fractions import Fraction as Q
from itertools import product
from math import lcm

import replay

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
WORKSPACE = HERE.parents[4]
TRIAL = 'pair_product_9s7p4d'

# A primitive has code n + 11 e with e=0,1. Adding codes gives the exact
# density index (no carry). A two-coordinate coefficient is at 33*i+j.
# At B=2^1536 multiplication is bivariate convolution by Kronecker substitution.
# The reflected radial table selects the coefficient at 33^2-1. Lower digits
# are rounded away, so negative coefficients are allowed in every position.
LEAN = r"""import Init
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

def D : Nat := @DEN@
def scale : Nat := @SCALE@
def bits : Nat := 1536
def base : Nat := 1 <<< bits
def bias : Nat := 1 <<< (bits-1)
def radix : Int := Int.ofNat base
def residue (x : Int) : Nat := (x % radix).toNat
def centered (x : Nat) := (x + bias) % base
def signed (x : Nat) : Int := Int.ofNat (centered x) - Int.ofNat bias
def center : Int := Int.ofNat (1 <<< (1088*bits))
def digit (p : Int) : Int :=
  ((p + center/2) / center + radix/2) % radix - radix/2

-- All arguments x are doubled exponents. Integration by parts on r > t.
def moment (x : Nat) : Nat → Nat
  | 0 => scale * 2 / x
  | n+1 => moment x n * (2*(n+1)) / x
def tri (x y j : Nat) : Nat → Nat
  | 0 => moment (x+y) j * 2 / x
  | i+1 => ((i+1) * tri x y j i + moment (x+y) (i+1+j)) * 2 / x
def exp2 (u : Nat) : Nat := 2 + 7*(u/11)
def halfK (l u v : Nat) : Nat :=
  tri (exp2 u) (exp2 v) (v%11+2+l) (u%11+1-l)
def rawK (l u v : Nat) := (halfK l u v + halfK l v u) * D
def kernel (l u v : Nat) := rawK l u v / scale

-- Each bit mask specifies the supported columns of one density row.
def indices := List.range 33
def krow (l u mask : Nat) : Nat :=
  if mask == 0 then 0 else
  indices.foldl (fun acc v =>
    (acc <<< bits) + if (mask >>> v) % 2 == 0 then 0
                     else kernel l (min u v) (max u v)) 0
def table (l : Nat) (masks : List Nat) : Int :=
  Int.ofNat ((List.zipWith (krow l) indices masks).foldl
    (fun acc row => (acc <<< (33*bits)) + row) 0)

def validRow (l u mask : Nat) : Bool :=
  mask == 0 || indices.all fun v =>
    v < u || (mask >>> v) % 2 == 0 ||
    (kernel l u v * scale == rawK l u v && kernel l u v < (1 <<< 320))
def validTable (l : Nat) (masks : List Nat) : Bool :=
  (List.zipWith (validRow l) indices masks).all id

@TABLES@
def validKernels : Bool := @VALID@

abbrev Row := List Nat
abbrev Mat := List Row
abbrev Blocks := List Mat
def basis : List (List Nat) := @BASIS@
def encode (a : List (List (List Int))) := a.map fun m => m.map fun r => r.map residue
def X : Blocks := encode @X@
def Y : Blocks := encode @Y@
def weights : Row := [1,3,5]
def block (f : Nat → Nat → Nat → Int) : Blocks :=
  List.zipWith (fun a g => g.map fun u => g.map fun v => residue (f a u v)) [0,1,2] basis
def rawMom (u v k : Nat) := moment (exp2 (u+v)) (u%11 + v%11 + k) * D
def mom (u v k : Nat) : Int := Int.ofNat (rawMom u v k / scale)
def validMoments := basis.all fun g => g.all fun u => g.all fun v =>
  [0,1,2].all fun k => rawMom u v k % (8*scale) == 0
def S := block fun _ u v => mom u v 2
def H := block fun a u v =>
  let m : Int := Int.ofNat (v%11)
  let y : Int := Int.ofNat (1 + 7*(v/11))
  let z : Int := Int.ofNat (a*(a+1))
  (4*(z-m*(m+1))*mom u v 0 + 4*((m+1)*y-6)*mom u v 1 - y*y*mom u v 2)/8

-- The sum of absolute entries is submultiplicative. Every W/J input
-- product uses at most four geminals and two overlaps. Including all
-- 1089 kernel positions and angular factors, the coefficient bound is
-- 2^(4*48 + 2*320 + 320 + 11 + 8) < B/4, also for negative terms.
def norm (a : Blocks) := ((a.flatten.flatten.map fun v => (signed v).natAbs).foldl Nat.add 0)
-- A trace has at most four geminals, four overlaps/H and weight <= 5:
-- 2^(4*48 + 4*320 + 3) < B/2. Lift residues at traces and before packing.
def dot : Row → Row → Nat
  | x::xs, y::ys => x*y + dot xs ys
  | _, _ => 0
def trans (a : Mat) : Mat :=
  (List.range a.length).map fun j => a.map fun r => r[j]?.getD 0
def mul (a b : Mat) : Mat :=
  let cols := trans b
  a.map fun r => cols.map fun c => dot r c % base
def mm (a b : Blocks) := List.zipWith mul a b
def sand (a b : Blocks) := mm (mm a S) b
def tr (a b : Blocks) : Int :=
  signed (dot weights (List.zipWith (fun p q => dot p.flatten q.flatten) a b))

-- S and H are symmetric, so trace uses the same index order on both sides.
-- Evaluate a block at (B^r,B^s). J uses (1,1) and (33,33) to form
-- two independent densities. W uses (33,1) on both sides.
def powers (r : Nat) : List Row := basis.map fun g => g.map fun i => 1 <<< (bits*r*i)
def packOne (x y : Row) (m : Mat) : Int :=
  Int.ofNat (dot x (m.map fun row => dot y (row.map centered))) -
  Int.ofNat (bias * x.sum * y.sum)
def pack (r s : Nat) (a : Blocks) : List Int :=
  List.zipWith (fun f m => f m) (List.zipWith packOne (powers r) (powers s)) a
def direct (r : Nat) (a : Blocks) : Int :=
  match pack r r a with
  | [p,q,t] => p + 3*q + 5*t
  | _ => 0
def J (a b : Blocks) : Int := digit (K0 * direct 33 a * direct 1 b)
-- Angular multipliers are 35*(2a+1)*(2b+1)*c_L/(2L+1).
def W (a b : Blocks) : Int :=
  match pack 33 1 a, pack 33 1 b with
  | [p,q,r], [x,y,z] =>
    digit (K0 * (35*p*x + 105*q*y + 175*r*z)
         + K1 * (35*(p*y + q*x) + 70*(q*z + r*y))
         + K2 * (35*(p*z + r*x) + 42*q*y + 50*r*z)
         + K3 * (45*(q*z + r*y)) + K4 * (50*r*z)) / 35
  | _, _ => 0

structure Parts where
  mass : Int
  one : Int
  within : Int
  between : Int
def piece (C E F G : Blocks) : Parts :=
  let cf := sand C F
  let eg := sand E G
  let cg := sand C G
  let fe := sand F E
  let feg := sand fe G
  let cgef := sand cg (sand E F)
  let m := tr eg S
  ⟨tr cf S*m - tr cgef S, 4*(tr cf H*m - tr cgef H),
   (D : Int)*(2*W C F*m - 4*W C feg),
   (D : Int)*(4*J cf eg - 2*W cg fe)⟩
def parts : List Parts :=
  [piece X Y X Y, piece X Y Y X, piece Y X X Y, piece Y X Y X]
def total (f : Parts → Int) : Int := (parts.map f).foldl Int.add 0
def mass := total Parts.mass
def one := total Parts.one
def within := total Parts.within
def between := total Parts.between
def numerator := one + within + between
theorem liCert :
    validKernels = true ∧ norm X < (1 <<< 48) ∧ norm Y < (1 <<< 48) ∧
    validMoments = true ∧ norm S < (1 <<< 320) ∧ norm H < (1 <<< 320) ∧
    0 < mass ∧ 50000 * numerator ≤ -374851 * mass ∧
    mass = @MASS@ ∧ numerator = @NUM@ ∧
    -374851 * mass - 50000 * numerator = @GAP@ ∧
    one = @ONE@ ∧ within = @WITHIN@ ∧ between = @BETWEEN@ := by
  decide +kernel
#print axioms liCert
"""


def generate(rec, rep):
    basis = [[n + 11 * {Q(1, 2): 0, Q(4): 1}[Q(z)] for n, z in g]
             for g in rec['basis']]
    (x, y), = rec['integer_geminals']
    support = [set() for _ in range(5)]
    direct = set()
    for a, g in enumerate(basis):
        for b, h in enumerate(basis[:a+1]):
            dens = {u+v for u, v in product(g, h)}
            if a == b:
                direct.update(dens)
            for ell in replay.products[b, a]:
                support[ell].update(product(dens, repeat=2))
    support[0].update(product(direct, repeat=2))
    tables = []
    for ell, uv in enumerate(support):
        masks = [sum(1 << v for u, v in uv if u == i) for i in range(33)]
        tables.append(f'def masks{ell} : List Nat := {masks}')
        tables.append(f'def K{ell} := table {ell} masks{ell}')
    # Every recurrence divides at most 25+12 times by a doubled exponent
    # or a sum of two doubled exponents. The extra factor clears all of them.
    scale = lcm(2, 9, 16, 4, 11, 18, 25, 32)**37
    d = int(rep['common_denominator'])
    def scaled(key):
        q = Q(rec[key]) * d**4
        if q.denominator != 1:
            raise ValueError(key)
        return q.numerator
    valid = ' && '.join(f'validTable {l} masks{l}' for l in range(5))
    values = dict(VALID=valid, DEN=d, SCALE=scale, BASIS=basis, X=x, Y=y,
                  TABLES='\n'.join(tables), MASS=rep['mass_times_D4'],
                  NUM=rep['numerator_times_D4'], GAP=rep['target_cross_product'],
                  ONE=scaled('one_body'),
                  WITHIN=scaled('coulomb_within_minus_cycle_edges'),
                  BETWEEN=scaled('coulomb_between_minus_cycle_diagonals'))
    source = LEAN
    for key, value in values.items():
        source = source.replace('@'+key+'@', str(value))
    counts = [sum(u <= v for u, v in uv) for uv in support]
    raw = 16 * sum(len(g)**2 for g in basis)**2
    compressed = 12*sum(counts) + 4*counts[0]
    return source, dict(densities=len({u for uv in support for u, _ in uv}),
                        direct_densities=len(direct), kernels_by_L=counts,
                        unique_radial_kernels=sum(counts), raw_terms=raw,
                        compressed_terms=compressed, compression=raw/compressed)


def sample(pid, peaks):
    path = Path('/proc') / str(pid)
    try:
        status = (path / 'status').read_text()
        name = status.splitlines()[0].split()[1]
        if name in ('lean', 'lake'):
            row = peaks.setdefault(name, dict(RssAnon_KiB=0, VmHWM_KiB=0, samples=0))
            row['samples'] += 1
            now = time.monotonic()
            row['observed_s'] = round(now - row.setdefault('first', now), 3)
            for key in ('RssAnon', 'VmHWM'):
                hit = re.search(r'^'+key+r':\s+(\d+)', status, re.M)
                if hit:
                    row[key+'_KiB'] = max(row[key+'_KiB'], int(hit[1]))
            if name == 'lean' and row['RssAnon_KiB'] >= 4000000:
                os.kill(pid, 15)
        for children in (path / 'task').glob('*/children'):
            for child in children.read_text().split():
                sample(child, peaks)
    except (FileNotFoundError, ProcessLookupError):
        pass


def bench(source):
    env = dict(os.environ, LC_ALL='C', CRNT_BUILD_SLOTS='8',
               CRNT_LEAN_THREADS='2', CRNT_LAKE_JOBS='1')
    peaks = {}
    with tempfile.TemporaryDirectory(dir='/tmp') as tmp:
        f = Path(tmp) / 'ProtoCert.lean'
        f.write_text(source)
        cmd = [str(ROOT/'scripts/build_queue.sh'), '/usr/bin/time', '-v',
               'lake', 'env', 'lean', '-DwarningAsError=true', str(f)]
        with (Path(tmp)/'log').open('w+') as log:
            proc = subprocess.Popen(cmd, cwd=WORKSPACE, env=env, stdout=log, stderr=log)
            while proc.poll() is None:
                sample(proc.pid, peaks)
                time.sleep(0.02)
            log.seek(0)
            out = log.read()
    for row in peaks.values():
        row.pop('first')
    print(out[:2500], out[2500:][-1300:], peaks, flush=True)
    if proc.returncode:
        raise SystemExit(proc.returncode)
    def field(label):
        return re.search(re.escape(label)+r':\s*(\S+)', out).group(1)
    wall = field('Elapsed (wall clock) time (h:mm:ss or m:ss)')
    wall = sum(float(t)*60**i for i,t in enumerate(reversed(wall.split(':'))))
    cpu = float(field('User time (seconds)')) + float(field('System time (seconds)'))
    ax = next(s for s in out.splitlines() if "'liCert'" in s)
    if ax not in ("'liCert' does not depend on any axioms", "'liCert' depends on axioms: [propext]"):
        raise ValueError(ax)
    if 'lean' not in peaks:
        raise ValueError('missing Lean process measurements')
    version = subprocess.check_output([str(Path.home()/'.elan/bin/lean'), '--version'],
                                      cwd=WORKSPACE, text=True).strip()
    return dict(parent_cpus=sorted(os.sched_getaffinity(0)),
                queue=next(line for line in out.splitlines() if 'acquired slot=' in line),
                lean_version=version, cwd='<repo>', sample_interval_ms=20,
                env={k: env[k] for k in ('CRNT_BUILD_SLOTS','CRNT_LEAN_THREADS','CRNT_LAKE_JOBS')},
                command=' '.join([os.path.relpath(cmd[0], ROOT)]+cmd[1:-1]+['<tmp>/ProtoCert.lean']), wall_s=wall,
                cpu_s=round(cpu, 2), max_rss_KiB=int(field('Maximum resident set size (kbytes)')),
                sampled_peaks=peaks, line_count=len(source.splitlines()),
                RssAnon_KiB=peaks['lean']['RssAnon_KiB'], VmHWM_KiB=peaks['lean']['VmHWM_KiB'],
                exit_code=proc.returncode, max_heartbeats=12000000,
                axioms=['propext'] if 'propext' in ax else [], print_axioms=ax)


if __name__ == '__main__':
    rec = json.loads((HERE/'results.json').read_text())['trials'][TRIAL]
    rep = replay.replay(rec)
    if rep != rec['integer_replay'] or not rep['agrees_fraction']:
        raise ValueError('results.json replay mismatch')
    source, counts = generate(rec, rep)
    print(counts, flush=True)
    metrics = bench(source)
    data = dict(trial=TRIAL, packed_digit_bits=1536, common_denominator=rep['common_denominator'],
                import_modules=['Init'], proof='decide +kernel',
                memory_within_limits=(metrics['RssAnon_KiB'] < 4*2**20 and metrics['VmHWM_KiB'] < 11*2**20),
                compressed_terms_basis='12 W and 4 J, upper bound counting unordered radial kernel pairs',
                elapsed_under_30s=metrics['wall_s'] < 30, **counts, **metrics, exact_match_replay=True,
                **{k: rep[k] for k in ('mass_times_D4', 'numerator_times_D4', 'target_cross_product')})
    (HERE/'proto_cert_bench.json').write_text(json.dumps(data, indent=2)+'\n')
