from collections import defaultdict
from pathlib import Path
import json,sys
from affine import expansion
from mixed import axes_of,transform
from cone import select,power
from uniform import run


def packed_chart(p,g,r):
    return ((power(p),r.denominator),(power(g),r.numerator))


def fixed_rows(binary_order=64, gain_step=1):
    for p,g,r in select()[0]:
        chart=packed_chart(p,g,r)
        co,den,gain=expansion(binary_order,chart,gain_step)
        z=defaultdict(int)
        for (i,j,a,b),v in co.items():z[0,0,i*binary_order+a,j*binary_order+b]+=v
        z={k:v for k,v in z.items() if v}
        yield dict(p=p,g=g,r=str(r),n=binary_order,terms=len(co),shape=list(map(len,axes_of(co))),**transform(z,axes_of(z),0))


if __name__=='__main__':
    for row in fixed_rows(*map(int,sys.argv[1:])):print(json.dumps(row),flush=True)
