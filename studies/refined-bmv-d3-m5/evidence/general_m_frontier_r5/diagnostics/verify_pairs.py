from pathlib import Path
from fractions import Fraction as Q
from uniform import run
from pair_jobs import packed_chart
import json,sys
for arg in sys.argv[1:]:
    p,g,r=arg.split(',')
    print(json.dumps(dict(p=p,g=g,r=r,**run(Path(__file__).resolve().with_name('uniform'),packed_chart(p,g,Q(r)),64,4))),flush=True)
