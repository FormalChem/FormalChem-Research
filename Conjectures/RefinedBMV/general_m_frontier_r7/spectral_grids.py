"""Find sextic finite-spectrum matrices by alternating conic and affine projections."""
from fractions import Fraction as F
from pathlib import Path
import json,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'general_m_frontier'))
from gauge import solve

if __name__=='__main__':
    n,d=int(sys.argv[1]),int(sys.argv[2])
    roots=[F(10+i,10) for i in range(d)]
    data=solve(n,6,roots,1500,equilibrate=True,margin_factor=.01)
    print({k:v for k,v in data.items() if k not in ('grams_packed','minimum_pivot')},flush=True)
    (HERE/f'grid_{n}_{d}.json').write_text(json.dumps(data)+'\n')
