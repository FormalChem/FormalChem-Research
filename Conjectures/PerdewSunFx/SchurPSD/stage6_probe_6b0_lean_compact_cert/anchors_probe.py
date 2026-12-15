"""Stage 5 Hermite fixed-center anchor primitives, batched on the actual rank-7 grid."""
from pathlib import Path
import json,sys
ROOT=Path(__file__).resolve().parent
W=ROOT/'.work'
C=ROOT.parent/'stage5_track_5c_lean_1100'
sys.path.insert(0,str(C/'cover'))
from anchors import centers,Engine,envelope
def emit(name,count):
    f=Engine('1.0999')
    data=json.loads((C/'cover/1.0999_d6.json').read_text())
    xs=sorted(set(z if z<32 else z/16 for z in centers(f,data)))
    out='import Init\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
    out+=(C/'proto/M1IntExp.lean').read_text()+'\nopen PerdewSunSchurPSD.M1IntExp\nnamespace ExpProbe\nnoncomputable section\n'
    for i in range(0,count,32):
        rows=[]
        for j in range(i,i+32):
            z=xs[len(xs)*(2*j+1)//(2*count)]
            lo,hi=envelope(z)
            rows.append(f'⟨{z.numerator},{z.denominator},{lo},{hi}⟩')
        out+=f'def g{i} : List Anchor := [\n'+',\n'.join(rows)+']\n'
        out+=f'theorem ok{i} : g{i}.all Anchor.check = true := by decide +kernel\n#print axioms ok{i}\n'
    (W/(name+'.lean')).write_text(out+'end\nend ExpProbe\n')
    (W/(name+'.json')).write_text(json.dumps(dict(count=count,unique=len(xs)),allow_nan=False)+'\n')
if __name__=='__main__':emit(sys.argv[1],int(sys.argv[2]))
