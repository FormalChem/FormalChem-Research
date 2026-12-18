import sys, json, gzip, math, time, random
from pathlib import Path
from collections import Counter
HERE=Path(__file__).resolve().parent
S4=HERE.parent/"stage4_li5_corner_probe"
sys.path.insert(0,str(S4))
from forest import sample,geo,Q,TARGET
import support,propose
def data():
    roots,nodes,leaves,_=sample()
    merges=json.loads(gzip.decompress((S4/'merges.json.gz').read_bytes()))
    after={}
    def visit(p):
        if p in merges or p in leaves:
            after[p]=merges[p][0] if p in merges else leaves[p][0]
            return 1
        return visit(p+'0')+visit(p+'1')
    sizes=[visit(p) for p in roots]
    return roots,nodes,leaves,merges,after,sizes
def merged(p,leaves,merges):
    path,(k,s),planes=merges[p][2]
    d=geo.decode_cert(leaves[path][1]) if path else dict(U=[],V=[])
    return (list(map(Q,k)),list(map(Q,s)),d['U'],d['V']),[tuple(map(Q,x)) for x in planes]
