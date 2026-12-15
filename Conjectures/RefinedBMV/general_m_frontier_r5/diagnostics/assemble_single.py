"""Assemble the readable single-file verifier from the independent development modules."""
import ast
from pathlib import Path


def extract(file,names):
    source=Path(file).read_text()
    lines=source.splitlines(keepends=True)
    collected={}
    for node in ast.parse(source).body:
        if isinstance(node,ast.FunctionDef):
            name=node.name; first=min([node.lineno]+[n.lineno for n in node.decorator_list])
        elif isinstance(node,ast.Assign) and isinstance(node.targets[0],ast.Name):
            name=node.targets[0].id; first=node.lineno
        else:continue
        collected[name]=''.join(lines[first-1:node.end_lineno])
    return '\n\n'.join(collected[k] for k in names.split())+'\n'


header='''#!/usr/bin/env python3
"""Self-contained exact certificate for the d=3 quartic, finite and continuous.

Run with python3 -B. The embedded C++ backend uses only system libgmp.so.10.
All symbolic expressions are regenerated from the four-cycle expansion.
"""
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, prod
from pathlib import Path
from time import monotonic
import json
import os
import resource
import subprocess
import sys
import tempfile
'''
blocks=[header]
def part(title,filename,names,replace=()):
    body=extract(filename,names)
    for a,b in replace:body=body.replace(a,b)
    blocks.append('# '+title+'\n\n'+body)
part('Exact finite pole expansion and the original-chart pilot.', 'affine.py',
     'EDGES ROOT ZERO border charts mul key unpack gaps pole_data local expansion source_bound coefficients pilot',
     [('ROOT','ROOT_POWERS')])
part('Independent construction of the bordered matrix and its three-variable charts.', 'finite_prefix.py',
     'edges unit zero border_terms emission')
part('Discrete and affine Newton transforms.', 'mixed.py','axes_of transform')
part('Uniform integer backend and its source polynomial bounds.', 'uniform.py','start_order run',
     [('def run(', 'def uniform_run(')])
part('Three weighted AM-GM comparisons.', 'circuits.py','POS power packed_chart PAIRS weights_ok rows bridge',
     [('def rows(', 'def certificate_rows('),('power(', 'edge_exponent(')])
part('Independent continuum certificate in the two log gaps.', 'continuum_plane.py',
     'encode decode add_shift multiply powers weight raw plane_rows reduce_factors verify_plane_row')
part('Oriented cycles and a second bordered determinant calculation.', 'cycle_audit.py','cycles det plane_charts',
     [('    import continuum_plane as cp\n',''),('cp.raw()', 'raw()'),('cp.decode(', 'decode(')])
part('Binary matrix proof, rational checks and derivations.', 'algebra.py','binary direct_weights audit PROOF',
     [('    from affine import local, pole_data\n','')])
blocks.append("CPP_SOURCE = r'''"+Path('uniform.cpp').read_text()+"'''\n")
runner=Path('replay_modules.py').read_text()
runner=runner[runner.index('ROOT=Path('):]
for a,b in [('algebra.audit()', 'audit()'),('algebra.PROOF','PROOF'),('circuits.PAIRS','PAIRS'),('circuits.POS','POS'),
            ('circuits.power(', 'edge_exponent('),('circuits.weights_ok(', 'weights_ok('),('circuits.rows()', 'certificate_rows()'),
            ('circuits.bridge(', 'bridge('),('uniform.start_order(', 'start_order('),('uniform.run(', 'uniform_run('),
            ('    from continuum_plane import plane_rows,verify_plane_row\n',''),('    from cycle_audit import plane_charts\n',''),
            ("        subprocess.run(['g++'","        (tmp/'uniform.cpp').write_text(CPP_SOURCE)\n        subprocess.run(['g++'"),
            ("str(ROOT/'uniform.cpp')","str(tmp/'uniform.cpp')")]:
    runner=runner.replace(a,b)
# Check every complete GMP rectangle against a separate fixed-order implementation.
spot="""            witness_order=first+1
            bound=source_bound(first,chart)
            test_radix=1<<(64*((bound.bit_length()+64)//64))
            support,_,_=expansion(first+test_radix,chart,4)
            fixed,_,_=expansion(witness_order,chart,4)
            witness=transform(fixed,axes_of(support),witness_order)
            require(witness['passed'] and witness['positive']==r['nonzero_pivots'],
                    ('independent fixed-order support count mismatch',key))
            r['independent_fixed_order_check']=dict(n=witness_order,**witness)
"""
needle="            result['uniform_certificates'][key]=r"
runner=runner.replace(needle,spot+needle)
runner=runner.replace("Python 3.9+, g++ C++17, 64-bit libgmp.so.10, Linux; no external certificate files.",
                      "Python 3.9+, C++17 compiler g++, 64-bit libgmp.so.10 and Linux. The verifier embeds all sources and reads no stored certificate.")
runner=runner.replace("    result['derivations']['three_AM_GM_comparisons']=",'''    result['method']={'finite_gain':'g_ij=(1-(r_i/r_j)^4)r_j^(2n)', 'edge_order':['01','02','12'],
        'uniform_parameter':'M=n-N with the strict-order threshold checked separately for each array',
        'original_pilot_gain':'g_ij=(1-r_i/r_j)r_j^(2n)',
        'independent_checks':['direct homogeneous sums','oriented cycle enumeration','two border constructions',
            'Python/GMP affine pilot','Python fixed-order transform at M=1 for every uniform rectangle',
            '88 continuous charts and a separate closed-form limit']}
    result['derivations']['independent_continuum_replay']=[
        'With h=(0,4u,4u+4v), multiply the continuum weight by 64[u v(u+v)]^3. The simplex exponential mean is six times the confluent divided difference of exp on the four nodes. The pole expansion in weight() follows from the partial fractions of prod(z-h_i)^(-m_i), taking the exponential derivative of residual order m_i-1-sum r_j at each pole.',
        'At positive gaps use gains u exp(2u),(u+v)exp(2u+2v),v exp(2u+2v). Factor positive ordinary powers, exponentials and (u+v) from the row. A rate r with polynomial degree d is repeated d+1 times, since (D-r)(x^d exp(rx))=d x^(d-1) exp(rx). Backward integration works unchanged. The packed column radix exceeds twice an a priori bound on every mixed value. All 120 nonstructural projections are enumerated; only identical coefficient vectors are deduplicated.'
    ]
    result['derivations']['three_AM_GM_comparisons']=''')
runner=runner.replace('ProcessPoolExecutor(max_workers=2)','ProcessPoolExecutor(max_workers=1)')
runner=runner.replace('    # Two independent single-core replays accompany the one GMP backend.','    # One worker replays the finite and continuum checks while GMP checks the tail.')
start=runner.index('        finite=pool.submit')
end=runner.index("        (tmp/'uniform.cpp').write_text",start)
jobs=runner[start:end]
runner=runner[:start]+runner[end:]
at=runner.index('        # Independent Python')
runner=runner[:at]+jobs+runner[at:]
runner=runner.replace("        emit(dict(python_gmp_pilot=p))","""        emit(dict(python_gmp_pilot=p))
        result['additional_original_pilots']=[pilot(t) for t in (128,256)]
        for extra in result['additional_original_pilots']:
            require(extra['negative']==0 and extra['positive']>0,'additional pilot failed')
            emit(dict(original_pilot=extra))""")
blocks.append(runner)
out='\n\n'.join(blocks)
compile(out,'standalone verifier','exec')
Path('verify_d3_quartic_zero_gap.py').write_text(out)
